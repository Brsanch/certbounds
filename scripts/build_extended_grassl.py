#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Build and verify the Grassl-scale tables/extended/ sidecar archive.

Expands the standalone archive to per-alphabet Grassl block-length coverage:
  - q = 2:            n = 1..256  (33,152 cells)
  - q in {3,4,5,7,8,9}: n = 1..100  (5,150 cells each = 30,900 cells)
  - q in {11..32}:    n = 1..60   (1,890 cells each = 20,790 cells)
  Total: 84,842 cells across 18 prime powers.

Preserves all existing verified raw-matrix lower witnesses and exact-Q Farkas
upper certificates, optionally adds newly verified raw-matrix seeds for n > 60
(quantum Hamming / affine-space Hermitian / CSS BCH / Hermitian GRS, all
independently verified by distance_checker.cpp), generates exact-Q Shor-Laflamme
+ Rains shadow Farkas dual certificates on the upper frontier via HiGHS exact
simplex basis + python-flint rational linear algebra, replays full propagation
(including sound symbol_split and quantum concatenation), emits the canonical
topological propagation_dag.jsonl + bounds_table.json, and updates manifest.json.
Notes on dependencies:
  - Running with ``--skip-lp-sweep`` requires only Python 3 stdlib + a C++17 compiler (``c++``).
  - Generating new exact-Q Farkas dual certificates (without ``--skip-lp-sweep``) requires
    the optional ``lp-gen`` extra (``pip install -e ".[lp-gen]"``: ``numpy``, ``highspy``,
    and ``python-flint``).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import fcntl
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
EXTENDED_DIR = REPO_ROOT / "tables" / "extended"
sys.dont_write_bytecode = True
sys.path.insert(0, str(EXTENDED_DIR))
import verify as ext_verify  # noqa: E402

DEFAULT_QS = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32]
DEFAULT_MAX_N_BY_Q = {q: (256 if q == 2 else (100 if q <= 9 else 60)) for q in DEFAULT_QS}

# Primitive polynomials for GF(p^r) needed by new raw-matrix constructions.
# Represented as list of coeffs [c0, c1, ..., c_{r-1}] where x^r + sum c_i x^i = 0 (or x^r = -sum c_i x^i).
_PRIM_POLY: dict[tuple[int, int], list[int]] = {
    (2, 2): [1, 1, 1],          # x^2 + x + 1
    (2, 3): [1, 1, 0, 1],       # x^3 + x + 1
    (2, 4): [1, 1, 0, 0, 1],    # x^4 + x + 1
    (2, 6): [1, 1, 0, 0, 0, 0, 1],  # x^6 + x + 1
    (3, 2): [2, 1, 1],          # x^2 + x + 2
    (3, 4): [2, 1, 0, 0, 1],    # x^4 + x + 2
    (5, 2): [2, 1, 1],          # x^2 + x + 2
    (7, 2): [3, 1, 1],          # x^2 + x + 3
}


class SmallField:
    """Exact finite field GF(p^deg) with primitive element alpha = x."""

    def __init__(self, p: int, deg: int) -> None:
        self.p = p
        self.deg = deg
        self.size = p ** deg
        if deg == 1:
            self.mod = [0, 1]
            self._init_prime()
            return
        poly = _PRIM_POLY[(p, deg)]
        self.mod = poly
        # Represent elements as integers 0..size-1 in base p (little-endian coeffs).
        self.vecs: list[tuple[int, ...]] = []
        self.v2i: dict[tuple[int, ...], int] = {}
        for idx in range(self.size):
            x = idx
            v = []
            for _ in range(deg):
                v.append(x % p)
                x //= p
            tv = tuple(v)
            self.vecs.append(tv)
            self.v2i[tv] = idx

        # Build multiplication by x and full mul/add/pow tables.
        self.add = [[0] * self.size for _ in range(self.size)]
        self.neg = [0] * self.size
        for a in range(self.size):
            va = self.vecs[a]
            self.neg[a] = self.v2i[tuple((-c) % p for c in va)]
            for b in range(self.size):
                vb = self.vecs[b]
                self.add[a][b] = self.v2i[tuple((va[i] + vb[i]) % p for i in range(deg))]

        self.mul = [[0] * self.size for _ in range(self.size)]
        for a in range(self.size):
            va = self.vecs[a]
            for b in range(self.size):
                vb = self.vecs[b]
                prod = [0] * (2 * deg - 1)
                for i in range(deg):
                    if va[i]:
                        for j in range(deg):
                            if vb[j]:
                                prod[i + j] = (prod[i + j] + va[i] * vb[j]) % p
                for k in range(2 * deg - 2, deg - 1, -1):
                    c = prod[k]
                    if c:
                        for j in range(deg):
                            prod[k - deg + j] = (prod[k - deg + j] - c * poly[j]) % p
                self.mul[a][b] = self.v2i[tuple(prod[:deg])]

        self.inv = [0] * self.size
        for a in range(1, self.size):
            for b in range(1, self.size):
                if self.mul[a][b] == 1:
                    self.inv[a] = b
                    break
        # Find a primitive element.
        self.gen = 1
        order = self.size - 1
        pfactors = [d for d in range(2, order + 1) if order % d == 0 and ext_verify._is_prime(d)]
        for cand in range(2, self.size):
            if all(self.pow(cand, order // f) != 1 for f in pfactors):
                self.gen = cand
                break

    def _init_prime(self) -> None:
        p = self.p
        self.vecs = [(i,) for i in range(p)]
        self.v2i = {(i,): i for i in range(p)}
        self.add = [[(a + b) % p for b in range(p)] for a in range(p)]
        self.neg = [(-a) % p for a in range(p)]
        self.mul = [[(a * b) % p for b in range(p)] for a in range(p)]
        self.inv = [0] + [pow(a, p - 2, p) for a in range(1, p)]
        self.gen = 1
        order = p - 1
        pfactors = [d for d in range(2, order + 1) if order % d == 0 and ext_verify._is_prime(d)]
        for cand in range(1, p):
            if order == 1 or all(pow(cand, order // f, p) != 1 for f in pfactors):
                self.gen = cand
                break

    def pow(self, a: int, e: int) -> int:
        res = 1
        base = a
        while e > 0:
            if e & 1:
                res = self.mul[res][base]
            base = self.mul[base][base]
            e >>= 1
        return res

    def sub(self, a: int, b: int) -> int:
        return self.add[a][self.neg[b]]


def _hermitian_to_fp_block(
    F2: SmallField,
    q: int,
    p: int,
    m: int,
    H_q2: list[list[int]],
) -> tuple[list[list[int]], list[list[int]]]:
    """Convert an r_q2 x n Hermitian self-orthogonal matrix H over GF(q^2) to F_p [H_X | H_Z].

    Uses an explicit symplectic basis of GF(q^2) over F_p under the alternating form
    <x, y> = Tr_{GF(q^2)/F_p}(zeta * (x * y^q - x^q * y)) where zeta != 0 satisfies
    zeta^q = -zeta (or for p = 2, zeta in GF(q^2) \\ GF(q) with Tr(zeta + zeta^q) != 0,
    using <x, y> = Tr_{GF(q^2)/F_p}(w * x * y^q) with w + w^q = 1? Wait:
    Tr_{GF(q^2)/F_p}(x * y^q - x^q * y) is alternating over F_p for ALL p > 2 if multiplied
    by a nonzero beta with beta^q = -beta, and for p = 2, Tr_{GF(q^2)/F_2}(beta * x * y^q)
    with beta^q = beta (wait: Tr(x y^q + x^q y) = Tr((x y^q) + (x y^q)^q) = 0 in char 2!).
    Instead, use the universal exact formula: pick any element omega in GF(q^2) \\ GF(q)
    and define phi(x, y) = Tr_{GF(q)/F_p}(alpha_0 * (x * y^q - x^q * y) / (omega - omega^q))
    where alpha_0 = 1! Since (x y^q - x^q y) / (omega - omega^q) is ALWAYS in GF(q)
    and skew-symmetric (for p=2, (x y^q + x^q y)/(omega + omega^q) is alternating and vanishes
    on x=y since x^{q+1} + x^{q+1} = 0!), this gives a non-degenerate alternating F_p-form
    on GF(q^2) that vanishes identically whenever sum_i x_i y_i^q = 0!
    """
    deg = 2 * m
    n = len(H_q2[0])
    # Compute F_p trace of elements in GF(q) <= GF(q^2): Tr_{GF(q)/F_p}(u) = sum_{j=0}^{m-1} u^{p^j}
    def tr_fq_fp(u: int) -> int:
        acc = 0
        cur = u
        for _ in range(m):
            acc = F2.add[acc][cur]
            cur = F2.pow(cur, p)
        # acc is in prime subfield F_p (coordinate 0)
        return F2.vecs[acc][0]

    # Pick omega in GF(q^2) \ GF(q) so denom = omega - omega^q != 0.
    omega = next(x for x in range(1, F2.size) if F2.pow(x, q) != x)
    denom = F2.sub(omega, F2.pow(omega, q))
    inv_denom = F2.inv[denom]

    def symp(x: int, y: int) -> int:
        xyq = F2.mul[x][F2.pow(y, q)]
        xqy = F2.mul[F2.pow(x, q)][y]
        diff = F2.sub(xyq, xqy)
        in_fq = F2.mul[diff][inv_denom]
        return tr_fq_fp(in_fq)

    # Build a canonical symplectic basis (e_0, ..., e_{m-1}, f_0, ..., f_{m-1}) of GF(q^2) over F_p
    # with symp(e_a, f_b) = delta_{ab}, symp(e_a, e_b) = symp(f_a, f_b) = 0.
    # Start from standard F_p basis {p^j}_j of GF(q^2).
    pool = [p ** j for j in range(deg)]
    e_bas: list[int] = []
    f_bas: list[int] = []

    def f_scale(c: int, elem: int) -> int:
        c %= p
        if c == 0:
            return 0
        acc = 0
        for _ in range(c):
            acc = F2.add[acc][elem]
        return acc

    rem = list(pool)
    for _ in range(m):
        u = rem.pop(0)
        # Find v in rem with symp(u, v) != 0
        v_idx = next(i for i, cand in enumerate(rem) if symp(u, cand) != 0)
        v = rem.pop(v_idx)
        s_uv = symp(u, v)
        inv_s = pow(s_uv, p - 2, p)
        v = f_scale(inv_s, v)
        assert symp(u, v) == 1
        # Project remaining vectors to orthogonal complement of span(u, v).
        new_rem = []
        for w in rem:
            suw = symp(u, w)
            svw = symp(v, w)
            # w' = w - suw * v + svw * u -> symp(u, w') = suw - suw*1 = 0, symp(v, w') = svw + svw*(-1) = 0
            wp = F2.sub(w, f_scale(suw, v))
            wp = F2.add[wp][f_scale(svw, u)]
            new_rem.append(wp)
        e_bas.append(u)
        f_bas.append(v)
        rem = new_rem

    # Express any elem in GF(q^2) in the symplectic basis:
    # elem = sum_a x_a e_a + sum_a z_a f_a where x_a = -symp(f_a, elem) = symp(elem, f_a), z_a = symp(e_a, elem).
    coords_x: list[list[int]] = []
    coords_z: list[list[int]] = []
    for elem in range(F2.size):
        cx = [symp(elem, f_bas[a]) % p for a in range(m)]
        cz = [symp(e_bas[a], elem) % p for a in range(m)]
        coords_x.append(cx)
        coords_z.append(cz)

    # Expand each row of H_q2 by multiplying by every F_p basis element {p^j}_{j=0..2m-1} of GF(q^2).
    # Wait: the GF(q^2)-span of H_q2 has F_p dimension 2*m*len(H_q2) = m*(n - k) where n - k = 2*len(H_q2)!
    basis_mults = [p ** j for j in range(deg)]
    H_X: list[list[int]] = []
    H_Z: list[list[int]] = []
    for row in H_q2:
        for mult in basis_mults:
            rx: list[int] = []
            rz: list[int] = []
            for val in row:
                prod = F2.mul[mult][val]
                rx.extend(coords_x[prod])
                rz.extend(coords_z[prod])
            H_X.append(rx)
            H_Z.append(rz)
    return H_X, H_Z


def _css_to_fp_block(H_c: list[list[int]], p: int) -> tuple[list[list[int]], list[list[int]]]:
    """Convert a classical F_p self-orthogonal parity-check matrix H_c (H_c H_c^T = 0) to CSS [H_X | H_Z]."""
    r = len(H_c)
    n = len(H_c[0])
    z = [0] * n
    H_X = [list(row) for row in H_c] + [list(z) for _ in range(r)]
    H_Z = [list(z) for _ in range(r)] + [list(row) for row in H_c]
    return H_X, H_Z


def _nullspace_vector_nonzero_field(F: SmallField, mat: list[list[int]], seed_offset: int = 0) -> list[int] | None:
    """Find a vector mu in (F^*)^n such that mat @ mu == 0 over F."""
    import random

    nrows = len(mat)
    ncols = len(mat[0])
    M = [list(row) for row in mat]
    piv_cols: list[int] = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = next((i for i in range(r, nrows) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = F.inv[M[r][c]]
        M[r] = [F.mul[v][inv] for v in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [F.sub(M[i][j], F.mul[fac][M[r][j]]) for j in range(ncols)]
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    rng = random.Random(20261222 + seed_offset)
    for _ in range(400):
        vec = [0] * ncols
        for fc in free_cols:
            vec[fc] = rng.randrange(1, F.size)
        ok = True
        for row_i, pc in enumerate(piv_cols):
            acc = 0
            for fc in free_cols:
                if M[row_i][fc]:
                    acc = F.add[acc][F.mul[M[row_i][fc]][vec[fc]]]
            val = F.neg[acc]
            if val == 0:
                ok = False
                break
            vec[pc] = val
        if ok:
            return vec
    return None


def _build_weighted_hermitian_d3(q: int, p: int, m: int, n: int, rows_q2: int = 3) -> dict[str, Any] | None:
    """Build a pure [[n, n - 2*rows_q2, 3]]_q Hermitian self-orthogonal code over GF(q^2)."""
    F2 = SmallField(p, 2 * m)
    Fq = SmallField(p, m)
    # Build subfield embedding Fq -> GF(q^2) (elements x with x^q == x).
    sub_elems = [x for x in range(F2.size) if F2.pow(x, q) == x]
    assert len(sub_elems) == q
    # Find generator image of Fq in sub_elems matching Fq's minimal polynomial.
    if m == 1:
        emb = {i: i for i in range(p)}
    else:
        alpha_img = None
        for cand in sub_elems:
            if cand == 0:
                continue
            acc = 0
            pw = 1
            for coeff in Fq.mod:
                if coeff:
                    term = 0
                    for _ in range(coeff):
                        term = F2.add[term][pw]
                    acc = F2.add[acc][term]
                pw = F2.mul[pw][cand]
            if acc == 0:
                alpha_img = cand
                break
        assert alpha_img is not None
        emb = {}
        for idx, vec in enumerate(Fq.vecs):
            acc = 0
            pw = 1
            for coeff in vec:
                if coeff:
                    term = 0
                    for _ in range(coeff):
                        term = F2.add[term][pw]
                    acc = F2.add[acc][term]
                pw = F2.mul[pw][alpha_img]
            emb[idx] = acc
    inv_emb = {v: k for k, v in emb.items()}

    # Pick a fixed Fq-basis {1, omega} of GF(q^2) over Fq to project GF(q^2) -> Fq^2.
    omega = next(x for x in range(1, F2.size) if F2.pow(x, q) != x)
    # Every elem in GF(q^2) = a + b * omega uniquely with a, b in Fq.
    proj_fq: dict[int, tuple[int, int]] = {}
    for a in range(q):
        ea = emb[a]
        for b in range(q):
            val = F2.add[ea][F2.mul[emb[b]][omega]]
            proj_fq[val] = (a, b)
    assert len(proj_fq) == F2.size

    # Pick n distinct affine points (1, x_1, ..., x_{rows_q2 - 1}) in GF(q^2)^{rows_q2}.
    pts: list[tuple[int, ...]] = []
    if rows_q2 == 3:
        for x in range(F2.size):
            for y in range(F2.size):
                pts.append((1, x, y))
                if len(pts) == n:
                    break
            if len(pts) == n:
                break
    elif rows_q2 == 4:
        for x in range(F2.size):
            for y in range(F2.size):
                for z in range(F2.size):
                    pts.append((1, x, y, z))
                    if len(pts) == n:
                        break
                if len(pts) == n:
                    break
            if len(pts) == n:
                break
    if len(pts) < n:
        return None

    eqs: list[list[int]] = []
    for a in range(rows_q2):
        for b in range(a, rows_q2):
            row0: list[int] = []
            row1: list[int] = []
            for pt in pts:
                prod = F2.mul[pt[a]][F2.pow(pt[b], q)]
                c0, c1 = proj_fq[prod]
                row0.append(c0)
                row1.append(c1)
            if any(row0):
                eqs.append(row0)
            if any(row1):
                eqs.append(row1)
    mu = _nullspace_vector_nonzero_field(Fq, eqs, seed_offset=q * 1000 + n + rows_q2)
    if mu is None:
        return None
    norm_lift: dict[int, int] = {}
    for w in range(1, F2.size):
        nm_f2 = F2.pow(w, q + 1)
        nm_fq = inv_emb[nm_f2]
        if nm_fq not in norm_lift:
            norm_lift[nm_fq] = w
    H_q2 = [
        [F2.mul[norm_lift[mu[i]]][pts[i][a]] for i in range(n)]
        for a in range(rows_q2)
    ]
    for a in range(rows_q2):
        for b in range(rows_q2):
            acc = 0
            for i in range(n):
                acc = F2.add[acc][F2.mul[H_q2[a][i]][F2.pow(H_q2[b][i], q)]]
            assert acc == 0, f"Hermitian orthogonality failed for q={q}, n={n}"
    H_X, H_Z = _hermitian_to_fp_block(F2, q, p, m, H_q2)
    return {
        "q": q, "p": p, "m": m, "n": n, "k": n - 2 * rows_q2, "d": 3, "pure": True,
        "H_X": H_X, "H_Z": H_Z,
    }


def _build_q2_perfect_and_affine_hamming() -> list[dict[str, Any]]:
    """Build exact pure [[85, 77, 3]]_2 (PG(3,4)) and [[256, 246, 3]]_2 (AG(4,4)) over GF(4)."""
    F4 = SmallField(2, 2)
    out: list[dict[str, Any]] = []

    # 1. PG(3, 4): 85 points in GF(4)^4 -> 4 x 85 Hermitian self-orthogonal -> [[85, 77, 3]]_2
    pts85: list[tuple[int, ...]] = []
    for lead in range(4):
        for rest in range(4 ** (3 - lead)):
            vec = [0] * lead + [1]
            x = rest
            for _ in range(3 - lead):
                vec.append(x % 4)
                x //= 4
            pts85.append(tuple(vec))
    assert len(pts85) == 85
    H85 = [[pts85[i][r] for i in range(85)] for r in range(4)]
    hx85, hz85 = _hermitian_to_fp_block(F4, 2, 2, 1, H85)
    out.append({"q": 2, "p": 2, "m": 1, "n": 85, "k": 77, "d": 3, "pure": True, "H_X": hx85, "H_Z": hz85})

    # 2. AG(4, 4) = PG(4, 4) \ PG(3, 4): 256 points (1, x1, x2, x3, x4) -> 5 x 256 -> [[256, 246, 3]]_2
    pts256: list[tuple[int, ...]] = []
    for idx in range(256):
        x = idx
        v = [1]
        for _ in range(4):
            v.append(x % 4)
            x //= 4
        pts256.append(tuple(v))
    H256 = [[pts256[i][r] for i in range(256)] for r in range(5)]
    hx256, hz256 = _hermitian_to_fp_block(F4, 2, 2, 1, H256)
    out.append({"q": 2, "p": 2, "m": 1, "n": 256, "k": 246, "d": 3, "pure": True, "H_X": hx256, "H_Z": hz256})
    return out


def _build_q3_perfect_hamming_91() -> dict[str, Any]:
    """Build exact pure [[91, 85, 3]]_3 from weighted PG(2, 9) Hermitian self-orthogonal matrix."""
    F9 = SmallField(3, 2)
    F3 = SmallField(3, 1)
    pts91: list[tuple[int, int, int]] = []
    for lead in range(3):
        for rest in range(9 ** (2 - lead)):
            vec = [0] * lead + [1]
            x = rest
            for _ in range(2 - lead):
                vec.append(x % 9)
                x //= 9
            pts91.append((vec[0], vec[1], vec[2]))
    assert len(pts91) == 91
    eqs: list[list[int]] = []
    for a in range(3):
        for b in range(a, 3):
            for coord in range(2):
                row = [F9.vecs[F9.mul[pt[a]][F9.pow(pt[b], 3)]][coord] for pt in pts91]
                if any(row):
                    eqs.append(row)
    mu = _nullspace_vector_nonzero_field(F3, eqs, seed_offset=3091)
    assert mu is not None, "Failed to find nonzero F_3 weights for PG(2, 9)"
    norm_lift: dict[int, int] = {}
    for w in range(1, F9.size):
        nm = F9.pow(w, 4)
        if nm < 3 and nm not in norm_lift:
            norm_lift[nm] = w
    H91 = [[F9.mul[norm_lift[mu[i]]][pts91[i][r]] for i in range(91)] for r in range(3)]
    hx91, hz91 = _hermitian_to_fp_block(F9, 3, 3, 1, H91)
    return {"q": 3, "p": 3, "m": 1, "n": 91, "k": 85, "d": 3, "pure": True, "H_X": hx91, "H_Z": hz91}


def _build_css_bch_q2_seeds() -> list[dict[str, Any]]:
    """Build dual-containing binary CSS BCH codes at n=127, 255, 256 (d=4, 5)."""
    out: list[dict[str, Any]] = []

    def binary_bch_parity_matrix(m_ext: int, poly_bits: int, roots: list[int]) -> list[list[int]]:
        n = (1 << m_ext) - 1
        # Represent GF(2^m_ext) via bitmask with primitive poly_bits (degree m_ext).
        # Build powers of alpha = 2.
        pows = [1] * n
        for i in range(1, n):
            v = pows[i - 1] << 1
            if v & (1 << m_ext):
                v ^= poly_bits
            pows[i] = v
        # Collect unique binary rows from H_j[i] = alpha^{j*i} expanded in F_2^{m_ext}.
        raw_rows: list[list[int]] = []
        for r_exp in roots:
            if r_exp == 0:
                raw_rows.append([1] * n)
                continue
            for bit in range(m_ext):
                row = [(pows[(r_exp * i) % n] >> bit) & 1 for i in range(n)]
                raw_rows.append(row)
        # Keep linearly independent rows over F_2.
        basis: dict[int, int] = {}
        indep: list[list[int]] = []
        for row in raw_rows:
            v = 0
            for c, val in enumerate(row):
                if val:
                    v |= 1 << c
            orig_v = v
            while v:
                lb = v & -v
                if lb in basis:
                    v ^= basis[lb]
                else:
                    basis[lb] = v
                    indep.append(row)
                    break
            _ = orig_v
        return indep

    # 1. m=7 (n=127), primitive poly x^7 + x + 1 = 0b10000011 = 0x83.
    # Roots {0, 1, 3} -> d >= 6? Wait: roots {1, 3} -> d >= 5 ([[127, 99, 5]]_2);
    # roots {0, 1} -> d >= 4 ([[127, 111, 4]]_2? Wait: adding all-ones row makes n=127 odd -> 1.1=1 != 0!).
    # So extend to n=128 (append overall parity bit -> all rows even weight, all-1s row self-orthogonal!).
    # First: roots {1, 3} at n=127 (all-1s NOT included, H_1 and H_3 satisfy H H^T = 0 since 1+1, 1+3, 3+3 != 0 mod 127):
    h127_d5 = binary_bch_parity_matrix(7, 0x83, [1, 3])
    hx, hz = _css_to_fp_block(h127_d5, 2)
    out.append({"q": 2, "p": 2, "m": 1, "n": 127, "k": 127 - 2 * len(h127_d5), "d": 5, "pure": True, "H_X": hx, "H_Z": hz})

    # Extended [[128, 112, 4]]_2: take H_1 (7 x 127) with 0 column appended + all-ones row of length 128 -> 8 x 128!
    h127_d3 = binary_bch_parity_matrix(7, 0x83, [1])
    h128_d4 = [row + [0] for row in h127_d3] + [[1] * 128]
    hx4, hz4 = _css_to_fp_block(h128_d4, 2)
    out.append({"q": 2, "p": 2, "m": 1, "n": 128, "k": 128 - 2 * len(h128_d4), "d": 4, "pure": True, "H_X": hx4, "H_Z": hz4})

    # Extended [[128, 98, 6]]_2: H_{1,3} + all-ones -> 15 x 128 (d=6? C(128,5)=265M — test d=5 or keep [[128, 112, 4]]_2!)
    # 2. m=8 (n=255), primitive poly x^8 + x^4 + x^3 + x^2 + 1 = 0x11D.
    # Extended [[256, 238, 4]]_2: H_1 (8 x 255) + 0 col + all-ones row -> 9 x 256 (C(256, 3) = 2.76M, ~0.2s in C++!).
    h255_d3 = binary_bch_parity_matrix(8, 0x11D, [1])
    h256_d4 = [row + [0] for row in h255_d3] + [[1] * 256]
    hx256, hz256 = _css_to_fp_block(h256_d4, 2)
    out.append({"q": 2, "p": 2, "m": 1, "n": 256, "k": 256 - 2 * len(h256_d4), "d": 4, "pure": True, "H_X": hx256, "H_Z": hz256})
    return out


def _build_hermitian_grs_q8_q9_seeds() -> list[dict[str, Any]]:
    """Build pure Hermitian MDS GRS codes at n = 65 (q=8) and n = 82 (q=9) for d = 4, 5."""
    out: list[dict[str, Any]] = []
    # For prime power q, Hermitian GRS of length n = q^2 + 1 over GF(q^2) exists for r <= q - 1 (actually r <= q
    # for Hermitian self-orthogonal if weights w_i^{q+1} = 1 / prod_{j != i} (a_i - a_j) lie in GF(q)^*!).
    # On P^1(GF(q^2)) = GF(q^2) U {inf}, for ANY r <= q - 1, the Vandermonde rows [x^0, ..., x^{r-1}] on GF(q^2)
    # satisfy sum_{x in GF(q^2)} x^a * x^{b*q} = 0 whenever a + b*q is NOT a positive multiple of q^2 - 1!
    # Since max(a + b*q) = (r-1)(q+1) < q^2 - 1 for ALL r <= q - 1, EVERY pair of rows is automatically
    # Hermitian orthogonal on ALL q^2 affine points with weight 1 (n = q^2, pure [[q^2, q^2 - 2r, r + 1]]_q)!
    for (q, p, m, ds) in [(8, 2, 3, [4, 5]), (9, 3, 2, [4, 5])]:
        F2 = SmallField(p, 2 * m)
        n = q * q  # 64 for q=8, 81 for q=9
        pts = list(range(F2.size))
        for d in ds:
            r = d - 1
            assert (r - 1) * (q + 1) < q * q - 1
            H_q2 = [[F2.pow(x, a) if a > 0 else 1 for x in pts] for a in range(r)]
            hx, hz = _hermitian_to_fp_block(F2, q, p, m, H_q2)
            out.append({
                "q": q, "p": p, "m": m, "n": n, "k": n - 2 * r, "d": d, "pure": True,
                "H_X": hx, "H_Z": hz,
            })
    return out


def generate_new_lower_candidates() -> list[dict[str, Any]]:
    """Construct verified-by-checker raw-matrix lower witnesses for n = 61..256."""
    cands: list[dict[str, Any]] = []
    cands.extend(_build_q2_perfect_and_affine_hamming())
    cands.extend(_build_css_bch_q2_seeds())
    cands.append(_build_q3_perfect_hamming_91())
    for (q, p, m, n, r2) in [
        (3, 3, 1, 100, 4),
        (4, 2, 2, 100, 3),
        (5, 5, 1, 100, 3),
        (7, 7, 1, 100, 3),
        (8, 2, 3, 100, 3),
        (9, 3, 2, 100, 3),
    ]:
        rec = _build_weighted_hermitian_d3(q, p, m, n, rows_q2=r2)
        if rec is not None:
            cands.append(rec)
    cands.extend(_build_hermitian_grs_q8_q9_seeds())
    return cands


# =============================================================================
# Exact-Q Shor-Laflamme + Rains Shadow Farkas LP Dual Solver (HiGHS + Flint)
# =============================================================================

def _int_to_ldexp(c: int, exp2: int) -> float:
    if c == 0:
        return 0.0
    bl = abs(c).bit_length()
    if bl + exp2 < -1000:
        return 0.0
    if bl > 55:
        shift = bl - 53
        return math.ldexp(float(c >> shift), shift + exp2)
    return math.ldexp(float(c), exp2)


def _solve_exact_flint_square(mat_int: list[list[int]], rhs_int: list[int]) -> list[Fraction] | None:
    import flint

    m = len(mat_int)
    n = len(mat_int[0]) if m else 0
    if m == 0 or n == 0:
        return None
    aug = flint.fmpq_mat(m, n + 1, [val for row, b in zip(mat_int, rhs_int) for val in (*row, b)])
    R, rk = aug.rref()
    pivs: list[int] = []
    for i in range(rk):
        piv = None
        for c in range(n):
            if R[i, c] != 0:
                piv = c
                break
        if piv is None:
            return None
        pivs.append(piv)
    for i in range(rk, m):
        if R[i, n] != 0:
            return None
    sol = [Fraction(0)] * n
    for i, c in enumerate(pivs):
        v = R[i, n]
        sol[c] = Fraction(int(v.p), int(v.q))
    return sol


def _fmt_frac(fr: Fraction) -> int | str:
    if fr.denominator == 1:
        return int(fr.numerator)
    return f"{fr.numerator}/{fr.denominator}"


def solve_farkas_dual_exact(
    q: int,
    n: int,
    k: int,
    d: int,
    *,
    time_limit: float = 1.5,
) -> dict[str, Any] | None:
    """Attempt to certify general-quantum nonexistence of ((n, q^k, d))_q in exact Q."""
    import highspy
    import numpy as np

    pure = k == 0
    z = d - 1
    K = ext_verify._krawtchouk_q2(q, n)
    S = ext_verify._shadow_tilde_q(q, n)
    q_pow = q ** (n - k)

    eq_rows: list[list[int]] = []
    eq_rhs: list[int] = []
    eq_meta: list[tuple[str, int]] = []
    ub_rows: list[list[int]] = []
    ub_rhs: list[int] = []
    ub_meta: list[tuple[str, int]] = []

    eq_rows.append([1 if r == 0 else 0 for r in range(n + 1)])
    eq_rhs.append(1)
    eq_meta.append(("y_a0", 0))

    eq_rows.append([1] * (n + 1))
    eq_rhs.append(q_pow)
    eq_meta.append(("y_sum", 0))

    if pure:
        for j in range(1, z + 1):
            eq_rows.append([1 if r == j else 0 for r in range(n + 1)])
            eq_rhs.append(0)
            eq_meta.append(("y_pure_zero", j))

    if k >= 1:
        for j in range(0, z + 1):
            kj = K[j]
            eq_rows.append([kj[r] - (q_pow if r == j else 0) for r in range(n + 1)])
            eq_rhs.append(0)
            eq_meta.append(("y_macwilliams_eq", j))
        for j in range(z + 1, n + 1):
            kj = K[j]
            ub_rows.append([(q_pow if r == j else 0) - kj[r] for r in range(n + 1)])
            ub_rhs.append(0)
            ub_meta.append(("y_macwilliams_ub", j))
    else:
        for j in range(0, n + 1):
            kj = K[j]
            eq_rows.append([kj[r] - (q_pow if r == j else 0) for r in range(n + 1)])
            eq_rhs.append(0)
            eq_meta.append(("y_macwilliams_eq", j))

    for j in range(0, n + 1):
        sj = S[j]
        c = [sj[r] if (r & 1) else -sj[r] for r in range(n + 1)]
        if k == 0 and (n - j) % 2 == 1:
            eq_rows.append(c)
            eq_rhs.append(0)
            eq_meta.append(("y_shadow_eq", j))
        else:
            ub_rows.append(c)
            ub_rhs.append(0)
            ub_meta.append(("y_shadow_ub", j))

    q_nk_bl = (q ** (n + k)).bit_length()
    binom_bl = [(math.comb(n, r) * ((q * q - 1) ** r)).bit_length() for r in range(n + 1)]
    col_exps = [
        [0] + [max(0, binom_bl[r] - q_nk_bl) for r in range(1, n + 1)],
        [0] + [binom_bl[r] // 2 for r in range(1, n + 1)],
    ]
    m_eq, m_ub, ncol = len(eq_rows), len(ub_rows), n + 1
    nvars = 2 * m_eq + m_ub

    for col_exp in col_exps:
        def build_scaled(rows: list[list[int]], rhss: list[int]) -> tuple[Any, Any]:
            M = np.zeros((len(rows), ncol), dtype=np.float64)
            b = np.zeros(len(rows), dtype=np.float64)
            for i, (row, rh) in enumerate(zip(rows, rhss)):
                best = -10**9
                for r, c in enumerate(row):
                    if c != 0:
                        e = abs(c).bit_length() + col_exp[r]
                        if e > best:
                            best = e
                if rh != 0:
                    e = abs(rh).bit_length()
                    if e > best:
                        best = e
                for r, c in enumerate(row):
                    if c != 0:
                        M[i, r] = _int_to_ldexp(c, col_exp[r] - best)
                if rh != 0:
                    b[i] = _int_to_ldexp(rh, -best)
            return M, b

        es, bes = build_scaled(eq_rows, eq_rhs)
        us, bus = build_scaled(ub_rows, ub_rhs)

        h = highspy.Highs()
        h.silent()
        h.setOptionValue("presolve", "off")
        h.setOptionValue("time_limit", float(time_limit))
        inf = highspy.kHighsInf
        h.addVars(nvars, np.zeros(nvars), np.full(nvars, inf))
        for j in range(nvars):
            h.changeColCost(j, 1.0)

        a_mat = np.hstack([es.T, -es.T, us.T])
        rnorm = np.maximum(1e-300, np.max(np.abs(a_mat), axis=1))
        a_mat = a_mat / rnorm[:, None]
        for r in range(ncol):
            nz = np.nonzero(a_mat[r])[0]
            h.addRow(0.0, inf, len(nz), nz.astype(np.int32), a_mat[r, nz])
        eq_vec = np.concatenate([bes, -bes, bus])
        nz = np.nonzero(eq_vec)[0]
        h.addRow(-1.0, -1.0, len(nz), nz.astype(np.int32), eq_vec[nz])

        h.run()
        status = h.getModelStatus()
        if status != highspy.HighsModelStatus.kOptimal:
            continue

        basis = h.getBasis()
        col_st = basis.col_status
        row_st = basis.row_status
        basic_eq = [
            i for i in range(m_eq)
            if col_st[i] == highspy.HighsBasisStatus.kBasic
            or col_st[m_eq + i] == highspy.HighsBasisStatus.kBasic
        ]
        basic_ub = [
            j for j in range(m_ub)
            if col_st[2 * m_eq + j] == highspy.HighsBasisStatus.kBasic
        ]
        tight_cols = [r for r in range(ncol) if row_st[r] != highspy.HighsBasisStatus.kBasic]

        sys_rows = [
            [eq_rows[i][col] for i in basic_eq] + [ub_rows[j][col] for j in basic_ub]
            for col in tight_cols
        ]
        sys_rhs = [0] * len(tight_cols)
        sys_rows.append([eq_rhs[i] for i in basic_eq] + [ub_rhs[j] for j in basic_ub])
        sys_rhs.append(-1)

        sol = _solve_exact_flint_square(sys_rows, sys_rhs)
        if sol is None:
            continue
        ye = sol[: len(basic_eq)]
        yu = sol[len(basic_eq) :]
        if any(val < 0 for val in yu):
            continue

        cols = [Fraction(0)] * ncol
        for idx_i, val in zip(basic_eq, ye):
            if val == 0:
                continue
            row = eq_rows[idx_i]
            for r in range(ncol):
                if row[r]:
                    cols[r] += val * row[r]
        for idx_j, val in zip(basic_ub, yu):
            if val == 0:
                continue
            row = ub_rows[idx_j]
            for r in range(ncol):
                if row[r]:
                    cols[r] += val * row[r]
        if not all(cr >= 0 for cr in cols):
            continue
        exact_rhs = sum(val * eq_rhs[i] for i, val in zip(basic_eq, ye)) + sum(
            val * ub_rhs[j] for j, val in zip(basic_ub, yu)
        )
        if exact_rhs >= 0:
            continue

        # Normalize to primitive integer dual (much smaller JSON!)
        nz_vals = [v for v in ye + yu if v != 0]
        den_lcm = math.lcm(*(v.denominator for v in nz_vals)) if nz_vals else 1
        int_vals = [int(v * den_lcm) for v in ye + yu]
        g = math.gcd(*[abs(x) for x in int_vals if x != 0]) or 1
        ye_i = [x // g for x in int_vals[: len(ye)]]
        yu_i = [x // g for x in int_vals[len(ye) :]]

        dual: dict[str, Any] = {}
        subdicts: dict[str, dict[str, int | str]] = {
            "y_pure_zero": {},
            "y_macwilliams_eq": {},
            "y_macwilliams_ub": {},
            "y_shadow_eq": {},
            "y_shadow_ub": {},
        }
        for idx_i, val in zip(basic_eq, ye_i):
            if val == 0:
                continue
            fam, j_idx = eq_meta[idx_i]
            if fam in ("y_a0", "y_sum"):
                dual[fam] = val
            else:
                subdicts[fam][str(j_idx)] = val
        for idx_j, val in zip(basic_ub, yu_i):
            if val == 0:
                continue
            fam, j_idx = ub_meta[idx_j]
            subdicts[fam][str(j_idx)] = val
        for fam, mp in subdicts.items():
            if mp:
                dual[fam] = mp
        return {"q": q, "n": n, "k": k, "d": d, "pure": pure, "dual": dual}
    return None


def _sweep_upper_frontier_for_q(args: tuple[int, int, list[dict[str, Any]], float, int]) -> list[dict[str, Any]]:
    """Sweep one alphabet q descending in n using plateau right-endpoint + binary search."""
    q, q_max_n, existing_u_q, lp_timeout, stride_gt_100 = args
    is_p = ext_verify._is_prime(q)
    uppers: dict[tuple[int, int], int] = {
        (n, k): ext_verify._quantum_singleton(n, k)
        for n in range(1, q_max_n + 1)
        for k in range(0, n + 1)
    }
    for u in existing_u_q:
        key = (u["n"], u["k"])
        if u["d"] - 1 < uppers[key]:
            uppers[key] = u["d"] - 1

    def propagate_from(seeds: list[tuple[int, int]]) -> None:
        pend = set(seeds)
        while pend:
            snap = [(key, uppers[key]) for key in pend]
            pend.clear()
            for (n, k), u in snap:
                cands = []
                if k >= 1 and n - 1 >= max(1, k):
                    cands.append(((n - 1, k), u))
                if k >= 1 and k + 1 <= n:
                    cands.append(((n, k + 1), u))
                if k >= 1 and n + 1 <= q_max_n and is_p:
                    cands.append(((n + 1, k), u + 1))
                for tgt, nu in cands:
                    if nu < uppers[tgt]:
                        uppers[tgt] = nu
                        pend.add(tgt)

    propagate_from(list(uppers.keys()))

    new_certs: list[dict[str, Any]] = []
    t0 = time.monotonic()

    # For q >= 7, Rains LP only beats Singleton when n > q^2 + 1 (tm-002).
    min_n = 1 if q <= 5 else (q * q + 2)
    if min_n > q_max_n:
        return []

    n_list = []
    for n in range(q_max_n, min_n - 1, -1):
        if n > 100 and n != q_max_n and ((q_max_n - n) % stride_gt_100 != 0):
            continue
        n_list.append(n)

    for n in n_list:
        # Repeat plateau pass until no plateau in row n can be tightened further.
        while True:
            improved_row = False
            # Group k in 1..n-2 into contiguous plateaus of equal uppers[(n, k)] >= 3.
            k = 1
            while k <= n - 2:
                u_val = uppers[(n, k)]
                k_lo = k
                while k + 1 <= n - 2 and uppers[(n, k + 1)] == u_val:
                    k += 1
                k_hi = k
                k += 1
                if u_val <= 2:
                    continue
                # Test rightmost endpoint k_hi first: if k_hi cannot exclude d = u_val,
                # by subcode_upper monotonicity NO k in [k_lo, k_hi] can either!
                cert_hi = solve_farkas_dual_exact(q, n, k_hi, u_val, time_limit=lp_timeout)
                if cert_hi is None:
                    continue
                # Binary search [k_lo, k_hi] for leftmost k_star that excludes d = u_val.
                best_k = k_hi
                best_cert = cert_hi
                lo_k, hi_k = k_lo, k_hi - 1
                while lo_k <= hi_k:
                    mid_k = (lo_k + hi_k) // 2
                    cm = solve_farkas_dual_exact(q, n, mid_k, u_val, time_limit=lp_timeout)
                    if cm is not None:
                        best_k = mid_k
                        best_cert = cm
                        hi_k = mid_k - 1
                    else:
                        lo_k = mid_k + 1
                # Tighten d further at best_k (in case d drops by >= 2 in one shot, e.g. at n=256).
                lo_d, hi_d = 2, best_cert["d"]
                while lo_d < hi_d:
                    mid_d = (lo_d + hi_d) // 2
                    cd = solve_farkas_dual_exact(q, n, best_k, mid_d, time_limit=lp_timeout)
                    if cd is not None:
                        best_cert = cd
                        hi_d = mid_d
                    else:
                        lo_d = mid_d + 1
                new_u = best_cert["d"] - 1
                if new_u < uppers[(n, best_k)]:
                    uppers[(n, best_k)] = new_u
                    new_certs.append(best_cert)
                    propagate_from([(n, best_k)])
                    improved_row = True
            if not improved_row:
                break

    # Self-dual k = 0 across ALL n in [min_n, q_max_n] independently of stride_gt_100
    # (upper propagation excludes k=0, so skipped lengths cannot be recovered from neighbors).
    for n in range(q_max_n, min_n - 1, -1):
        cur_u = uppers[(n, 0)]
        if cur_u > 2:
            cert_top = solve_farkas_dual_exact(q, n, 0, cur_u, time_limit=lp_timeout)
            if cert_top is not None:
                best_cert = cert_top
                lo_d, hi_d = 2, cur_u
                while lo_d < hi_d:
                    mid = (lo_d + hi_d) // 2
                    cmid = solve_farkas_dual_exact(q, n, 0, mid, time_limit=lp_timeout)
                    if cmid is not None:
                        best_cert = cmid
                        hi_d = mid
                    else:
                        lo_d = mid + 1
                new_u = best_cert["d"] - 1
                if new_u < uppers[(n, 0)]:
                    uppers[(n, 0)] = new_u
                    new_certs.append(best_cert)

    # Deduplicate & keep only non-dominated new certs at each (n, k)
    best_by_nk: dict[tuple[int, int], dict[str, Any]] = {}
    for c in new_certs:
        key = (c["n"], c["k"])
        if key not in best_by_nk or c["d"] < best_by_nk[key]["d"]:
            best_by_nk[key] = c
    kept = list(best_by_nk.values())
    print(
        f"  [LP q={q}, n<={q_max_n}] found {len(kept)} frontier exact-Q Farkas duals in {time.monotonic()-t0:.1f}s",
        flush=True,
    )
    return kept


def prune_dominated_upper_certificates(
    qs: list[int],
    max_n_by_q: dict[int, int],
    upper_records: list[dict[str, Any]],
) -> tuple[list[dict[str, Any]], int]:
    """Losslessly prune upper certificates implied by Singleton or strictly dominating neighbors.

    Because every upper propagation rule strictly increases the lexicographic potential
    (u, -n, k) (lengthening_upper decreases n; subcode_upper increases k; puncturing_upper
    increases u by +1), the upper propagation graph is strictly acyclic. Removing any
    certificate whose bound u = d - 1 is >= Singleton or already implied by an immediate
    predecessor in the converged upper grid is guaranteed lossless (re-verified by exact
    replay).
    """
    by_q: dict[int, list[dict[str, Any]]] = {q: [] for q in qs}
    for rec in upper_records:
        if rec["q"] not in by_q:
            raise ValueError(f"Upper certificate {rec.get('id')} has unknown q={rec['q']}")
        by_q[rec["q"]].append(rec)

    def _compute_hi_grid(q: int, q_max_n: int, recs: list[dict[str, Any]]) -> dict[tuple[int, int], int]:
        is_p = ext_verify._is_prime(q)
        hi: dict[tuple[int, int], int] = {
            (n, k): ext_verify._quantum_singleton(n, k)
            for n in range(1, q_max_n + 1)
            for k in range(0, n + 1)
        }
        pend: set[tuple[int, int]] = set()
        for r in recs:
            key = (r["n"], r["k"])
            u = r["d"] - 1
            if u < hi[key]:
                hi[key] = u
                pend.add(key)
        while pend:
            snap = [(key, hi[key]) for key in pend]
            pend.clear()
            for (n, k), u in snap:
                if k >= 1 and n - 1 >= max(1, k) and u < hi[(n - 1, k)]:
                    hi[(n - 1, k)] = u
                    pend.add((n - 1, k))
                if k >= 1 and k + 1 <= n and u < hi[(n, k + 1)]:
                    hi[(n, k + 1)] = u
                    pend.add((n, k + 1))
                if k >= 1 and n + 1 <= q_max_n and is_p and u + 1 < hi[(n + 1, k)]:
                    hi[(n + 1, k)] = u + 1
                    pend.add((n + 1, k))
        return hi

    kept_all: list[dict[str, Any]] = []
    for q in qs:
        q_max_n = max_n_by_q[q]
        is_p = ext_verify._is_prime(q)
        recs_q = by_q[q]
        if not recs_q:
            continue
        hi_orig = _compute_hi_grid(q, q_max_n, recs_q)
        # Keep only the tightest certificate per (n, k) (ties broken deterministically by id).
        best_nk: dict[tuple[int, int], dict[str, Any]] = {}
        for r in recs_q:
            key = (r["n"], r["k"])
            prev = best_nk.get(key)
            if prev is None or (r["d"], r["id"]) < (prev["d"], prev["id"]):
                best_nk[key] = r

        kept_q: list[dict[str, Any]] = []
        for (n, k), r in sorted(best_nk.items()):
            u = r["d"] - 1
            if u >= ext_verify._quantum_singleton(n, k):
                continue
            if u > hi_orig[(n, k)]:
                continue
            # Check immediate acyclic predecessors with strictly smaller (u, -n, k).
            implied = False
            if k >= 1 and n + 1 <= q_max_n and hi_orig[(n + 1, k)] <= u:
                implied = True
            elif k >= 2 and hi_orig[(n, k - 1)] <= u:
                implied = True
            elif is_p and k >= 1 and n - 1 >= k and hi_orig[(n - 1, k)] + 1 <= u:
                implied = True
            if not implied:
                kept_q.append(r)

        # Defense-in-depth: confirm exact bit-for-bit preservation of hi grid.
        hi_pruned = _compute_hi_grid(q, q_max_n, kept_q)
        if hi_pruned != hi_orig:
            raise AssertionError(f"Upper certificate pruning altered hi grid for q={q}")
        kept_all.extend(kept_q)

    # Preserve original deterministic ordering (by id numeric order or original appearance).
    kept_ids = {r["id"] for r in kept_all}
    ordered_kept = [r for r in upper_records if r["id"] in kept_ids]
    pruned_count = len(upper_records) - len(ordered_kept)
    return ordered_kept, pruned_count


# =============================================================================
# Topological Propagation DAG Builder (Exact Parity with verify.py)
# =============================================================================

def build_full_dag_and_table(
    qs: list[int],
    max_n_by_q: dict[int, int],
    lower_records: list[dict[str, Any]],
    upper_records: list[dict[str, Any]],
    algebraic_records: list[dict[str, Any]] | None = None,
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Run exact textbook propagation and record a canonical, minimal topological DAG."""
    max_q_val = max(qs)
    l_seeds_q: dict[int, list[dict[str, Any]]] = {q: [] for q in qs}
    u_seeds_q: dict[int, list[dict[str, Any]]] = {q: [] for q in qs}
    for s in lower_records:
        l_seeds_q[s["q"]].append(s)
    if algebraic_records:
        for s in algebraic_records:
            l_seeds_q[s["q"]].append(s)
    for s in upper_records:
        u_seeds_q[s["q"]].append(s)

    dag_edges: list[dict[str, Any]] = []
    edge_seq = 0

    def next_eid() -> str:
        nonlocal edge_seq
        edge_seq += 1
        return f"e-{edge_seq:05d}"

    frontiers_by_q: dict[int, dict[tuple[int, int], list[tuple[int, float | int, str]]]] = {}
    lo_by_q: dict[int, dict[tuple[int, int], int]] = {}
    hi_by_q: dict[int, dict[tuple[int, int], int]] = {}

    def _insert_frontier_ref(
        frontier: list[tuple[int, float | int, str]],
        item: tuple[int, float | int, str],
    ) -> bool:
        d_pt = (item[0], item[1])
        if any(ext_verify._covers_lower((x[0], x[1]), d_pt) for x in frontier):
            return False
        new_f = [x for x in frontier if not ext_verify._covers_lower(d_pt, (x[0], x[1]))]
        new_f.append(item)
        frontier[:] = new_f
        return True

    for q in sorted(qs, reverse=True):
        q_max_n = max_n_by_q[q]
        is_p = ext_verify._is_prime(q)
        ds_table = [[ext_verify._quantum_singleton(n, k) for k in range(n + 1)] for n in range(q_max_n + 1)]
        frontiers: dict[tuple[int, int], list[tuple[int, float | int, str]]] = {}
        cov_pure: dict[tuple[int, int], int] = {}
        best_d: dict[tuple[int, int], int] = {}
        for n in range(1, q_max_n + 1):
            for k in range(0, n + 1):
                frontiers[(n, k)] = [(1, math.inf if k == n else 1, "")]
                cov_pure[(n, k)] = 1 if k == n else 0
                best_d[(n, k)] = 1

        def add_cand(
            tgt: tuple[int, int],
            nd: int,
            npt: float | int,
            rule: str | None,
            parents: list[str],
            seed_id: str | None = None,
        ) -> bool:
            if nd < 2 or nd > ds_table[tgt[0]][tgt[1]]:
                return False
            if nd <= cov_pure[tgt] and npt <= nd:
                return False
            # Pre-check coverage before allocating an edge ID.
            if any(ext_verify._covers_lower((x[0], x[1]), (nd, npt)) for x in frontiers[tgt]):
                return False
            if seed_id is not None:
                ref_id = seed_id
            else:
                assert rule is not None
                ref_id = next_eid()
                dag_edges.append({
                    "id": ref_id,
                    "dir": "lower",
                    "q": q,
                    "n": tgt[0],
                    "k": tgt[1],
                    "cell": f"q{q}-n{tgt[0]}-k{tgt[1]}",
                    "rule": rule,
                    "value": nd,
                    "pure_to": "inf" if math.isinf(npt) else int(npt),
                    "parents": list(parents),
                })
            _insert_frontier_ref(frontiers[tgt], (nd, npt, ref_id))
            if nd > best_d[tgt]:
                best_d[tgt] = nd
            if npt >= nd and nd > cov_pure[tgt]:
                cov_pure[tgt] = nd
            return True

        pending: set[tuple[int, int]] = set()
        pending_sums: set[tuple[int, int]] = set()
        for s in l_seeds_q[q]:
            n, k, d = s["n"], s["k"], s["d"]
            pt = d if (k == 0 or s["pure"]) else 1
            if add_cand((n, k), d, pt, None, [], seed_id=s["id"]):
                pending.add((n, k))
                pending_sums.add((n, k))

        outer_by_k: dict[int, int] = {}
        r_exp = 2
        while q ** r_exp <= max_q_val:
            big_q = q ** r_exp
            if big_q in frontiers_by_q:
                outer_by_k[r_exp] = big_q
                o_front = frontiers_by_q[big_q]
                o_max_n = min(max_n_by_q[big_q], q_max_n // r_exp)
                for n_out in range(1, o_max_n + 1):
                    nt = r_exp * n_out
                    for k_out in range(0, n_out + 1):
                        kt = r_exp * k_out
                        for d_out, pt_out, o_ref in o_front[(n_out, k_out)]:
                            if d_out >= 2 and o_ref:
                                if add_cand((nt, kt), d_out, pt_out, "symbol_split", [o_ref]):
                                    pending.add((nt, kt))
                                    pending_sums.add((nt, kt))
            r_exp += 1

        def is_ds_redundant(n: int, k: int, d: int, pt: float | int) -> bool:
            if k >= 1 and pt == 1 and n > k and best_d[(n - 1, k)] >= d:
                return True
            if k >= 1 and k + 1 <= n:
                for dh, pth, _ in frontiers[(n, k + 1)]:
                    if dh >= d and pth >= pt and (pt < d or (dh == d and pth >= dh)):
                        return True
            return False

        while pending or pending_sums:
            if pending:
                snap = [(key, list(frontiers[key])) for key in sorted(pending)]
                pending.clear()
                for (n, k), fl in snap:
                    for d, pt, ref_id in fl:
                        if d < 2 or not ref_id:
                            continue
                        cands: list[tuple[tuple[int, int], int, float | int, str]] = []
                        if k >= 1 and n + 1 <= q_max_n:
                            cands.append(((n + 1, k), d, 1, "lengthening"))
                        if k >= 1:
                            if k >= 2:
                                cands.append(((n, k - 1), d, min(pt, d), "subcode"))
                            elif pt >= d:
                                cands.append(((n, 0), d, d, "subcode"))
                        if n >= 2 and d >= 2 and k <= n - 1:
                            if k == 0:
                                if pt >= d:
                                    cands.append(((n - 1, 0), d - 1, max(1, pt - 1), "puncturing"))
                            elif is_p or pt >= 2:
                                cands.append(((n - 1, k), d - 1, max(1, pt - 1), "puncturing"))
                        if n >= 2 and d >= 2 and k + 1 <= n - 1 and pt >= d:
                            cands.append(((n - 1, k + 1), d - 1, d - 1, "shortening"))
                        for tgt, nd, npt, rule in cands:
                            if add_cand(tgt, nd, npt, rule, [ref_id]):
                                pending.add(tgt)
                                pending_sums.add(tgt)
            if pending_sums:
                active_keys = sorted(pending_sums)
                pending_sums.clear()
                by_n: list[list[tuple[int, int, float | int, str]]] = [[] for _ in range(q_max_n + 1)]
                for n in range(1, q_max_n):
                    lst = by_n[n]
                    for k in range(0, n + 1):
                        if best_d[(n, k)] >= 2:
                            for d, pt, ref_id in frontiers[(n, k)]:
                                if d >= 2 and ref_id and not is_ds_redundant(n, k, d, pt):
                                    lst.append((k, d, pt, ref_id))
                for key1 in active_keys:
                    n1, k1 = key1
                    ws1 = [
                        (d, pt, ref_id) for d, pt, ref_id in frontiers[key1]
                        if d >= 2 and ref_id and not is_ds_redundant(n1, k1, d, pt)
                    ]
                    if not ws1:
                        continue
                    for n2 in range(1, q_max_n - n1 + 1):
                        ws2 = by_n[n2]
                        if not ws2:
                            continue
                        nt = n1 + n2
                        for d1, pt1, r1 in ws1:
                            for k2, d2, pt2, r2 in ws2:
                                nd = d1 if d1 < d2 else d2
                                tgt = (nt, k1 + k2)
                                if nd <= cov_pure[tgt] or nd > ds_table[nt][k1 + k2]:
                                    continue
                                npt = pt1 if pt1 < pt2 else pt2
                                if add_cand(tgt, nd, npt, "direct_sum", [r1, r2]):
                                    pending.add(tgt)
                                    pending_sums.add(tgt)

                # Cross-alphabet concatenation
                for key1 in active_keys:
                    n_in, k_in = key1
                    if n_in < 2 or k_in not in outer_by_k:
                        continue
                    big_q = outer_by_k[k_in]
                    o_max_n = min(max_n_by_q[big_q], q_max_n // n_in)
                    if o_max_n < 2:
                        continue
                    o_front = frontiers_by_q[big_q]
                    ws1 = [(d, pt, ref_id) for d, pt, ref_id in frontiers[key1] if d >= 2 and ref_id]
                    if not ws1:
                        continue
                    for n_out in range(2, o_max_n + 1):
                        nt = n_in * n_out
                        for k_out in range(1, n_out + 1):
                            kt = k_in * k_out
                            for d_out, pt_out, r_out in o_front[(n_out, k_out)]:
                                if d_out < 2 or not r_out:
                                    continue
                                for d_in, pt_in, r_in in ws1:
                                    nd = d_in * d_out
                                    if nd <= cov_pure[(nt, kt)] or nd > ds_table[nt][kt]:
                                        continue
                                    npt = pt_in if pt_in < d_in * pt_out else d_in * pt_out
                                    if add_cand((nt, kt), nd, npt, "concatenation", [r_in, r_out]):
                                        pending.add((nt, kt))
                                        pending_sums.add((nt, kt))

                # Same-alphabet k_in = 1 concatenation
                inners_k1 = [
                    (n_in, d_in, pt_in, r_in)
                    for n_in in range(2, q_max_n // 2 + 1)
                    for d_in, pt_in, r_in in frontiers[(n_in, 1)]
                    if d_in >= 2 and r_in
                ]
                for key1 in active_keys:
                    n1, k1 = key1
                    if n1 < 2 or k1 < 1:
                        continue
                    ws_out = [(d, pt, r) for d, pt, r in frontiers[key1] if d >= 2 and r]
                    if ws_out:
                        for n_in, d_in, pt_in, r_in in inners_k1:
                            nt = n_in * n1
                            if nt > q_max_n:
                                break
                            for d_out, pt_out, r_out in ws_out:
                                nd = d_in * d_out
                                if nd <= cov_pure[(nt, k1)] or nd > ds_table[nt][k1]:
                                    continue
                                npt = pt_in if pt_in < d_in * pt_out else d_in * pt_out
                                if add_cand((nt, k1), nd, npt, "concatenation", [r_in, r_out]):
                                    pending.add((nt, k1))
                                    pending_sums.add((nt, k1))
                    if k1 == 1 and n1 <= q_max_n // 2:
                        ws1 = [(d, pt, r) for d, pt, r in frontiers[key1] if d >= 2 and r]
                        if ws1:
                            for n_out in range(2, q_max_n // n1 + 1):
                                nt = n1 * n_out
                                for k_out in range(1, n_out + 1):
                                    for d_out, pt_out, r_out in frontiers[(n_out, k_out)]:
                                        if d_out < 2 or not r_out:
                                            continue
                                        for d_in, pt_in, r_in in ws1:
                                            nd = d_in * d_out
                                            if nd <= cov_pure[(nt, k_out)] or nd > ds_table[nt][k_out]:
                                                continue
                                            npt = pt_in if pt_in < d_in * pt_out else d_in * pt_out
                                            if add_cand((nt, k_out), nd, npt, "concatenation", [r_in, r_out]):
                                                pending.add((nt, k_out))
                                                pending_sums.add((nt, k_out))

                # 2-level generalized concatenation (exact parity with verify.py:
                # 2-parent mode needs only q^{r_1} in qs; 3-parent also needs q^{k_1} in qs).
                outer_by_r = {1: q, **outer_by_k}
                gc_inners: list[tuple[int, int, int, int, int | None, str]] = []
                for n_0 in range(2, q_max_n // 2 + 1):
                    for r_1, q_1 in outer_by_r.items():
                        k_1 = n_0 - r_1
                        if k_1 < 1:
                            continue
                        d_1 = best_d[(n_0, k_1)]
                        if d_1 >= 2:
                            r_in_best = ""
                            for dd, _ppt, r_ref in frontiers[(n_0, k_1)]:
                                if dd == d_1 and r_ref:
                                    r_in_best = r_ref
                                    break
                            if r_in_best:
                                gc_inners.append(
                                    (n_0, k_1, r_1, q_1, outer_by_r.get(k_1), r_in_best)
                                )

                if gc_inners:
                    active_set = set(active_keys)
                    for n_0, k_1, r_1, q_1, q_2, r_in_best in gc_inners:
                        d_1 = best_d[(n_0, k_1)]
                        inner_changed = (n_0, k_1) in active_set
                        f1 = frontiers if q_1 == q else frontiers_by_q[q_1]
                        o1_max_n = min(max_n_by_q[q_1], q_max_n // n_0)
                        if inner_changed:
                            n_outs: list[int] | range = range(2, o1_max_n + 1)
                        else:
                            cand_ns: set[int] = set()
                            if q_1 == q or q_2 == q:
                                for an, _ak in active_keys:
                                    if 2 <= an <= o1_max_n:
                                        cand_ns.add(an)
                            n_outs = sorted(cand_ns)
                        f2 = None if q_2 is None else (frontiers if q_2 == q else frontiers_by_q[q_2])
                        o2_max_n = 0 if q_2 is None else min(max_n_by_q[q_2], q_max_n // n_0)
                        for n_out in n_outs:
                            nt = n_0 * n_out
                            o1_list: list[tuple[int, int, int, str]] = []
                            for k_o1 in range(0, n_out + 1):
                                if q_1 == q and best_d[(n_out, k_o1)] < 2:
                                    continue
                                for d_o1, pt_o1, r_o1 in f1[(n_out, k_o1)]:
                                    if d_o1 >= 2 and isinstance(pt_o1, int) and pt_o1 >= 2 and r_o1:
                                        o1_list.append((k_o1, d_o1, pt_o1, r_o1))
                            if not o1_list:
                                continue
                            # 2-parent mode: trivial Register B (O_2 = [[n_out, n_out, 1]])
                            for k_o1, d_o1, pt_o1, r_o1 in o1_list:
                                kt = r_1 * k_o1 + k_1 * n_out
                                nd = min(pt_o1, d_1) if k_o1 == 0 else min(d_o1, pt_o1, d_1)
                                if nd <= cov_pure[(nt, kt)] or nd > ds_table[nt][kt]:
                                    continue
                                if add_cand((nt, kt), nd, pt_o1, "gen_concat", [r_in_best, r_o1]):
                                    pending.add((nt, kt))
                                    pending_sums.add((nt, kt))
                            # 3-parent mode: non-trivial Register B (O_2 with d_o2 >= 2)
                            if f2 is None or n_out > o2_max_n:
                                continue
                            o2_list: list[tuple[int, int, float | int, str]] = []
                            for k_o2 in range(0, n_out + 1):
                                if q_2 == q and best_d[(n_out, k_o2)] < 2:
                                    continue
                                for d_o2, pt_o2, r_o2 in f2[(n_out, k_o2)]:
                                    if d_o2 >= 2 and r_o2:
                                        o2_list.append((k_o2, d_o2, pt_o2, r_o2))
                            if not o2_list:
                                continue
                            for k_o1, d_o1, pt_o1, r_o1 in o1_list:
                                base_k = r_1 * k_o1
                                base_d1 = pt_o1 if k_o1 == 0 else (d_o1 if d_o1 < pt_o1 else pt_o1)
                                for k_o2, d_o2, pt_o2, r_o2 in o2_list:
                                    kt = base_k + k_1 * k_o2
                                    if k_o2 >= 1:
                                        d2_t = d_1 * d_o2
                                        nd = base_d1 if base_d1 < d2_t else d2_t
                                    elif k_o1 == 0:
                                        d2_t = d_1 * pt_o2
                                        nd = base_d1 if base_d1 < d2_t else d2_t
                                    else:
                                        nd = base_d1
                                    if nd <= cov_pure[(nt, kt)] or nd > ds_table[nt][kt]:
                                        continue
                                    npt = pt_o1 if pt_o1 < d_1 * pt_o2 else d_1 * pt_o2
                                    if add_cand((nt, kt), nd, npt, "gen_concat", [r_in_best, r_o1, r_o2]):
                                        pending.add((nt, kt))
                                        pending_sums.add((nt, kt))

        frontiers_by_q[q] = frontiers
        lo_by_q[q] = best_d

        # Upper propagation with DAG tracking.
        uppers: dict[tuple[int, int], tuple[int, str | None]] = {
            (n, k): (ds_table[n][k], None)
            for n in range(1, q_max_n + 1)
            for k in range(0, n + 1)
        }
        u_pend: set[tuple[int, int]] = set()
        for s in u_seeds_q[q]:
            n, k, u_val = s["n"], s["k"], s["d"] - 1
            if u_val < uppers[(n, k)][0]:
                uppers[(n, k)] = (u_val, s["id"])
                u_pend.add((n, k))
        while u_pend:
            snap_u = [(key, uppers[key]) for key in sorted(u_pend)]
            u_pend.clear()
            for (n, k), (u_val, u_ref) in snap_u:
                if u_ref is None:
                    continue
                ucands: list[tuple[tuple[int, int], int, str]] = []
                if k >= 1 and n - 1 >= max(1, k):
                    ucands.append(((n - 1, k), u_val, "lengthening_upper"))
                if k >= 1 and k + 1 <= n:
                    ucands.append(((n, k + 1), u_val, "subcode_upper"))
                if k >= 1 and n + 1 <= q_max_n and is_p:
                    ucands.append(((n + 1, k), u_val + 1, "puncturing_upper"))
                for tgt, nu, rule in ucands:
                    if nu < uppers[tgt][0]:
                        eid = next_eid()
                        dag_edges.append({
                            "id": eid,
                            "dir": "upper",
                            "q": q,
                            "n": tgt[0],
                            "k": tgt[1],
                            "cell": f"q{q}-n{tgt[0]}-k{tgt[1]}",
                            "rule": rule,
                            "value": nu,
                            "pure_to": None,
                            "parents": [u_ref],
                        })
                        uppers[tgt] = (nu, eid)
                        u_pend.add(tgt)
        hi_by_q[q] = {key: val[0] for key, val in uppers.items()}

    # Prune dead DAG edges (keep only ancestors of final winning bounds per cell!)
    # Wait: every cell's best_d is attained by at least one edge (or seed), and every upper by one edge (or seed).
    needed_ids: set[str] = set()
    edge_by_id = {e["id"]: e for e in dag_edges}
    for q in qs:
        q_max_n = max_n_by_q[q]
        # Lower: find one frontier ref achieving best_d[(n, k)]
        for n in range(1, q_max_n + 1):
            for k in range(0, n + 1):
                bd = lo_by_q[q][(n, k)]
                if bd >= 2:
                    for d, _, ref_id in frontiers_by_q[q][(n, k)]:
                        if d == bd and ref_id:
                            needed_ids.add(ref_id)
                            break
    # Upper: pick the last edge setting hi_by_q[q][(n, k)]
    last_u_edge: dict[tuple[int, int, int], str] = {}
    for e in dag_edges:
        if e["dir"] == "upper":
            key = (e["q"], e["n"], e["k"])
            if e["value"] == hi_by_q[e["q"]][(e["n"], e["k"])]:
                last_u_edge[key] = e["id"]
    needed_ids.update(last_u_edge.values())

    # Backward BFS over needed_ids to retain all ancestor edges.
    queue = list(needed_ids)
    while queue:
        cur = queue.pop()
        ed = edge_by_id.get(cur)
        if ed is None:
            continue
        for pref in ed["parents"]:
            if pref not in needed_ids:
                needed_ids.add(pref)
                queue.append(pref)

    pruned_raw = [e for e in dag_edges if e["id"] in needed_ids]
    # Re-number edge IDs sequentially e-00001.. while remapping parents.
    remap: dict[str, str] = {}
    pruned_edges: list[dict[str, Any]] = []
    for idx, e in enumerate(pruned_raw, start=1):
        new_id = f"e-{idx:05d}"
        remap[e["id"]] = new_id
        pruned_edges.append({
            **e,
            "id": new_id,
            "parents": [remap.get(p, p) for p in e["parents"]],
        })

    cells_out: dict[str, list[int]] = {}
    exact_cells = 0
    open_cells = 0
    conflicts = 0
    for q in qs:
        for n in range(1, max_n_by_q[q] + 1):
            for k in range(0, n + 1):
                lo = lo_by_q[q][(n, k)]
                hi = hi_by_q[q][(n, k)]
                if lo > hi:
                    conflicts += 1
                    raise ValueError(f"Conflict at q={q}, n={n}, k={k}: lo={lo} > hi={hi}")
                if lo == hi:
                    exact_cells += 1
                else:
                    open_cells += 1
                cells_out[f"q{q}-n{n}-k{k}"] = [lo, hi]

    summary_out: dict[str, Any] = {
        "qs": qs,
        "max_n": max(max_n_by_q.values()),
        "max_n_by_q": {str(q): max_n_by_q[q] for q in qs},
        "total_cells": len(cells_out),
        "exact_cells": exact_cells,
        "open_cells": open_cells,
        "conflicts": conflicts,
        "lower_witnesses": len(lower_records),
        "upper_certificates": len(upper_records),
        "propagation_edges": len(pruned_edges),
    }
    if algebraic_records is not None:
        summary_out["algebraic_witnesses"] = len(algebraic_records)
    table_out = {
        "summary": summary_out,
        "cells": cells_out,
    }
    return pruned_edges, table_out


def _assert_clean_bundle_tree(bundle_dir: Path) -> list[str]:
    """Validate that bundle_dir contains only regular files and non-empty dirs (no symlinks/__pycache__)."""
    if not bundle_dir.exists() or os.path.islink(bundle_dir) or not bundle_dir.is_dir():
        raise ValueError(f"Bundle directory must be a real directory (not symlink): {bundle_dir}")
    rel_files: list[str] = []
    for root, dirs, files in os.walk(bundle_dir, followlinks=False):
        root_p = Path(root)
        if root_p != bundle_dir and not dirs and not files:
            raise ValueError(f"Empty directory forbidden in bundle: {root_p.relative_to(bundle_dir).as_posix()}")
        for d in dirs:
            dp = root_p / d
            rel_d = dp.relative_to(bundle_dir).as_posix()
            dst = os.lstat(dp)
            if stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                raise ValueError(f"Symlink or non-directory forbidden in bundle: {rel_d}")
            if d == "__pycache__":
                raise ValueError(f"Unexpected Python cache directory in bundle: {rel_d}")
        for fn in files:
            fp = root_p / fn
            rel = fp.relative_to(bundle_dir).as_posix()
            fst = os.lstat(fp)
            if stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                raise ValueError(f"Symlink or non-regular file forbidden in bundle: {rel}")
            if rel.endswith(".pyc") or "/__pycache__/" in f"/{rel}/":
                raise ValueError(f"Unexpected bytecode artifact in bundle: {rel}")
            if rel != "manifest.json":
                rel_files.append(rel)
    return sorted(rel_files)


def _write_manifest(bundle_dir: Path) -> None:
    rel_files = _assert_clean_bundle_tree(bundle_dir)
    files_map: dict[str, str] = {}
    for rel in rel_files:
        fp = bundle_dir / rel
        h = hashlib.sha256()
        with fp.open("rb") as f:
            while True:
                chunk = f.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
        files_map[rel] = h.hexdigest()
    manifest_obj = {"files": {k: files_map[k] for k in sorted(files_map)}}
    manifest_path = bundle_dir / "manifest.json"
    if manifest_path.exists() or manifest_path.is_symlink():
        mst = os.lstat(manifest_path)
        if stat.S_ISLNK(mst.st_mode) or not stat.S_ISREG(mst.st_mode):
            raise ValueError(f"manifest.json must be a regular file: {manifest_path}")
    tmp_manifest = bundle_dir / ".manifest.json.tmp"
    tmp_manifest.write_text(json.dumps(manifest_obj, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp_manifest, manifest_path)


def _resolve_non_symlink_bundle_dir(raw_path: Path) -> Path:
    """Reject a symlink at the supplied bundle root (or non-directory) before resolving."""
    if raw_path.is_symlink():
        raise ValueError(f"Refusing symlink bundle root: {raw_path}")
    # Also verify none of the explicit path components is a symlink via lstat.
    cur = Path(raw_path.anchor) if raw_path.is_absolute() else Path.cwd()
    for part in raw_path.parts:
        if part in ("", raw_path.anchor, "."):
            continue
        cur = cur / part
        if cur.exists() or cur.is_symlink():
            if os.path.islink(cur):
                raise ValueError(f"Refusing symlink component in bundle path: {cur}")
    if not raw_path.exists() or not raw_path.is_dir():
        raise ValueError(f"Bundle directory must be an existing regular directory: {raw_path}")
    return raw_path.resolve()


ALLOWED_PUBLISH_RELPATHS = frozenset({
    "data/lower_witnesses.jsonl",
    "data/algebraic_witnesses.jsonl",
    "data/upper_certificates.jsonl",
    "data/upper_certificates.jsonl.gz",
    "data/propagation_dag.jsonl",
    "data/bounds_table.json",
    "manifest.json",
})


def _fsync_file(path: Path) -> None:
    fd = os.open(path, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _fsync_dir(path: Path) -> None:
    fd = os.open(path, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _assert_owned_regular_dir(path: Path, parent: Path) -> None:
    if path.parent != parent:
        raise ValueError(f"Refusing backup directory outside {parent}: {path}")
    st = os.lstat(path)
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
        raise ValueError(f"Backup path must be a regular directory: {path}")
    if st.st_uid != os.getuid():
        raise ValueError(f"Backup directory uid mismatch: {path}")


def _journal_paths(bundle_dir: Path) -> tuple[Path, Path]:
    lock_path = bundle_dir.parent / f".{bundle_dir.name}.publish.lock"
    journal_path = bundle_dir.parent / f".{bundle_dir.name}.publish.journal"
    return lock_path, journal_path


def _recover_interrupted_publish(bundle_dir: Path) -> bool:
    """If a previous publish crashed mid-replace, verify and restore the backed-up generation."""
    _, journal_path = _journal_paths(bundle_dir)
    if not journal_path.exists() and not journal_path.is_symlink():
        return False
    jst = os.lstat(journal_path)
    if stat.S_ISLNK(jst.st_mode) or not stat.S_ISREG(jst.st_mode) or jst.st_uid != os.getuid():
        raise ValueError(f"Refusing untrusted publish journal: {journal_path}")

    # Validate bundle tree & symlink chain BEFORE touching any file.
    _assert_clean_bundle_tree(bundle_dir)

    journal = json.loads(journal_path.read_text(encoding="utf-8"))
    if not isinstance(journal, dict):
        raise ValueError("Invalid publish journal format")
    relpaths = journal.get("relpaths")
    prev_manifest_sha = journal.get("prev_manifest_sha256")
    backup_name = journal.get("backup_dir")
    if (
        not isinstance(relpaths, list)
        or not relpaths
        or "manifest.json" not in relpaths
        or not all(isinstance(r, str) and r in ALLOWED_PUBLISH_RELPATHS for r in relpaths)
    ):
        raise ValueError(f"Publish journal contains disallowed relpaths: {relpaths!r}")
    if not isinstance(prev_manifest_sha, str) or len(prev_manifest_sha) != 64:
        raise ValueError("Publish journal missing valid prev_manifest_sha256")
    if not isinstance(backup_name, str) or "/" in backup_name or backup_name in ("", ".", ".."):
        raise ValueError(f"Publish journal has invalid backup_dir: {backup_name!r}")
    expected_bak_prefix = f".{bundle_dir.name}.publish.bak-"
    if not backup_name.startswith(expected_bak_prefix):
        raise ValueError(
            f"Publish journal backup_dir must start with {expected_bak_prefix!r}: {backup_name!r}"
        )

    backup_root = bundle_dir.parent / backup_name
    _assert_owned_regular_dir(backup_root, bundle_dir.parent)
    if backup_root.resolve() == bundle_dir.resolve():
        raise ValueError(f"Publish journal backup_dir must not alias live bundle: {backup_root}")

    # Verify backup manifest digest, intermediate subdirs, and every backed-up file digest BEFORE restoring.
    bak_manifest_p = backup_root / "manifest.json"
    if not bak_manifest_p.exists() and not bak_manifest_p.is_symlink():
        raise ValueError("Backup manifest.json is missing")
    bst = os.lstat(bak_manifest_p)
    if stat.S_ISLNK(bst.st_mode) or not stat.S_ISREG(bst.st_mode):
        raise ValueError("Backup manifest.json is not a regular file")
    bak_manifest_bytes = bak_manifest_p.read_bytes()
    if hashlib.sha256(bak_manifest_bytes).hexdigest() != prev_manifest_sha:
        raise ValueError("Backup manifest.json SHA-256 does not match journal prev_manifest_sha256")
    bak_manifest = json.loads(bak_manifest_bytes.decode("utf-8"))
    expected_hashes = bak_manifest.get("files", {})
    for rel in relpaths:
        if rel == "manifest.json":
            continue
        rel_parent = Path(rel).parent
        if str(rel_parent) != ".":
            bak_sub = backup_root / rel_parent
            if bak_sub.exists() or bak_sub.is_symlink():
                _assert_owned_regular_dir(bak_sub, backup_root)
        bak_p = backup_root / rel
        if rel in expected_hashes:
            if not bak_p.exists() and not bak_p.is_symlink():
                raise ValueError(f"Backup file missing for {rel}")
            fst = os.lstat(bak_p)
            if stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                raise ValueError(f"Backup entry is not a regular file: {bak_p}")
            if ext_verify._sha256_file(bak_p) != expected_hashes[rel]:
                raise ValueError(f"Backup file integrity mismatch for {rel}")
        elif bak_p.exists() or bak_p.is_symlink():
            fst = os.lstat(bak_p)
            if stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                raise ValueError(f"Backup entry is not a regular file: {bak_p}")

    # Restore via atomic copy-to-temp + fsync + replace so backup_root stays intact until verified.
    for rel in relpaths:
        bak_p = backup_root / rel
        live_p = bundle_dir / rel
        if bak_p.is_file():
            if live_p.exists() or live_p.is_symlink():
                lst = os.lstat(live_p)
                if stat.S_ISLNK(lst.st_mode) or not stat.S_ISREG(lst.st_mode):
                    raise ValueError(f"Refusing to restore over non-regular target: {live_p}")
            live_p.parent.mkdir(parents=True, exist_ok=True)
            fd, tmp_name = tempfile.mkstemp(dir=live_p.parent, prefix=".restore-")
            tmp_p = Path(tmp_name)
            try:
                with os.fdopen(fd, "wb") as out_f, bak_p.open("rb") as in_f:
                    shutil.copyfileobj(in_f, out_f)
                    out_f.flush()
                    os.fsync(out_f.fileno())
                os.replace(tmp_p, live_p)
                _fsync_dir(live_p.parent)
            except Exception:
                tmp_p.unlink(missing_ok=True)
                raise

    # Confirm restored bundle verifies cleanly BEFORE deleting backup and journal.
    ext_verify.verify_manifest(bundle_dir)
    journal_path.unlink(missing_ok=True)
    _fsync_dir(bundle_dir.parent)
    shutil.rmtree(backup_root, ignore_errors=True)
    return True


def _publish_staged_bundle(
    bundle_dir: Path,
    lowers: list[dict[str, Any]],
    uppers: list[dict[str, Any]],
    dag_edges: list[dict[str, Any]],
    table_out: dict[str, Any],
    *,
    expected_manifest_sha256: str,
    checker_bin: str,
    workers: int = 1,
    _inject_failure_after: int | None = None,
) -> None:
    """Stage, fully verify (including C++ lower checks), and publish with durable rollback journal.

    Caller must already hold the exclusive publish lock on ``bundle_dir``.
    """
    use_gz_upper = (bundle_dir / "data" / "upper_certificates.jsonl.gz").is_file()
    upper_rel = "data/upper_certificates.jsonl.gz" if use_gz_upper else "data/upper_certificates.jsonl"
    data_relpaths = (
        "data/lower_witnesses.jsonl",
        upper_rel,
        "data/propagation_dag.jsonl",
        "data/bounds_table.json",
    )
    all_publish_relpaths = (*data_relpaths, "manifest.json")

    _assert_clean_bundle_tree(bundle_dir)
    # Fail closed if a standalone archive's verifier sources diverge from the checkout verifier
    # being used to validate the staged generation.
    verifier_relpaths = ("verify.py", "algebraic_verifier.py", "distance_checker.cpp")
    has_any_verifier = any((bundle_dir / vrel).exists() for vrel in verifier_relpaths)
    if has_any_verifier:
        for vrel in verifier_relpaths:
            src_v = EXTENDED_DIR / vrel
            dst_v = bundle_dir / vrel
            if not dst_v.is_file():
                raise ValueError(
                    f"Standalone bundle missing required verifier source {vrel} matching checkout"
                )
            if ext_verify._sha256_file(dst_v) != ext_verify._sha256_file(src_v):
                raise ValueError(
                    f"Bundle verifier source {vrel} SHA-256 diverges from checkout verifier; "
                    f"update verifier sources before publishing"
                )
    current_manifest_sha = hashlib.sha256((bundle_dir / "manifest.json").read_bytes()).hexdigest()
    if current_manifest_sha != expected_manifest_sha256:
        raise ValueError(
            f"Bundle generation changed concurrently (expected {expected_manifest_sha256}, got {current_manifest_sha})"
        )

    _, journal_path = _journal_paths(bundle_dir)
    with tempfile.TemporaryDirectory(
        dir=bundle_dir.parent, prefix=f".{bundle_dir.name}-stage-"
    ) as stage_root_s:
        stage_dir = Path(stage_root_s) / "bundle"
        for rel in _assert_clean_bundle_tree(bundle_dir):
            src = bundle_dir / rel
            dst = stage_dir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst, follow_symlinks=False)

        (stage_dir / "data" / "lower_witnesses.jsonl").write_text(
            "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in lowers),
            encoding="utf-8",
        )
        if use_gz_upper:
            import gzip as _gzip

            with (stage_dir / upper_rel).open("wb") as raw_f, _gzip.GzipFile(
                filename="", mode="wb", fileobj=raw_f, compresslevel=6, mtime=0
            ) as gz:
                for r in uppers:
                    gz.write((json.dumps(r, separators=(",", ":")) + "\n").encode("utf-8"))
        else:
            (stage_dir / upper_rel).write_text(
                "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in uppers),
                encoding="utf-8",
            )
        (stage_dir / "data" / "propagation_dag.jsonl").write_text(
            "".join(json.dumps(e, separators=(",", ":")) + "\n" for e in dag_edges),
            encoding="utf-8",
        )
        (stage_dir / "data" / "bounds_table.json").write_text(
            json.dumps(table_out, separators=(",", ":")) + "\n",
            encoding="utf-8",
        )
        _write_manifest(stage_dir)
        for rel in all_publish_relpaths:
            _fsync_file(stage_dir / rel)
        _fsync_dir(stage_dir / "data")
        _fsync_dir(stage_dir)

        # Full end-to-end verification of the complete staged bundle (manifest + all lower
        # algebra/C++ distance/purity checks + all algebraic witnesses + all exact-Q Farkas
        # duals + DAG + fixpoint replay).
        ext_verify.verify_bundle(stage_dir, checker_bin, workers, 120.0, skip_lower=False)

        # Persist durable tx-specific backup + fsynced recovery journal BEFORE touching any live file.
        backup_root = Path(
            tempfile.mkdtemp(dir=bundle_dir.parent, prefix=f".{bundle_dir.name}.publish.bak-")
        )
        journal_published = False
        try:
            for rel in all_publish_relpaths:
                live_p = bundle_dir / rel
                if live_p.exists() or live_p.is_symlink():
                    lst = os.lstat(live_p)
                    if stat.S_ISLNK(lst.st_mode) or not stat.S_ISREG(lst.st_mode):
                        raise ValueError(f"Refusing to overwrite non-regular target: {live_p}")
                    bak_p = backup_root / rel
                    bak_p.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(live_p, bak_p, follow_symlinks=False)
                    _fsync_file(bak_p)
            if (backup_root / "data").is_dir():
                _fsync_dir(backup_root / "data")
            _fsync_dir(backup_root)
            # Barrier: persist backup_root directory entry before journal_path references it.
            _fsync_dir(bundle_dir.parent)

            jfd, tmp_jname = tempfile.mkstemp(
                dir=bundle_dir.parent, prefix=f".{bundle_dir.name}.journal-"
            )
            tmp_journal = Path(tmp_jname)
            try:
                payload = (
                    json.dumps({
                        "relpaths": list(all_publish_relpaths),
                        "prev_manifest_sha256": expected_manifest_sha256,
                        "backup_dir": backup_root.name,
                    })
                    + "\n"
                ).encode("utf-8")
                with os.fdopen(jfd, "wb") as jf:
                    jf.write(payload)
                    jf.flush()
                    os.fsync(jf.fileno())
                os.replace(tmp_journal, journal_path)
                journal_published = True
                _fsync_dir(bundle_dir.parent)
            except Exception:
                tmp_journal.unlink(missing_ok=True)
                raise
        except Exception:
            if not journal_published:
                shutil.rmtree(backup_root, ignore_errors=True)
            raise

        # Atomic per-file replacement; any interruption leaves journal + backup intact for recovery.
        for idx, rel in enumerate(all_publish_relpaths):
            if _inject_failure_after is not None and idx == _inject_failure_after:
                raise RuntimeError("Injected publication crash for recovery testing")
            live_p = bundle_dir / rel
            live_p.parent.mkdir(parents=True, exist_ok=True)
            os.replace(stage_dir / rel, live_p)
            _fsync_dir(live_p.parent)

        # Publication complete: remove recovery journal and backups.
        journal_path.unlink(missing_ok=True)
        _fsync_dir(bundle_dir.parent)
        shutil.rmtree(backup_root, ignore_errors=True)


def main() -> int:
    ap = argparse.ArgumentParser(description="Build Grassl-scale tables/extended/ sidecar archive.")
    ap.add_argument("--bundle-dir", type=Path, default=EXTENDED_DIR)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--lp-timeout", type=float, default=1.0)
    ap.add_argument("--stride-gt-100", type=int, default=4)
    ap.add_argument("--skip-lp-sweep", action="store_true")
    ap.add_argument("--skip-new-lowers", action="store_true")
    ap.add_argument("--merge-upper-certs", type=Path, default=None)
    ap.add_argument("--prune-uppers", action="store_true")
    args = ap.parse_args()

    bundle_dir = _resolve_non_symlink_bundle_dir(args.bundle_dir)
    data_dir = bundle_dir / "data"
    qs = list(DEFAULT_QS)
    max_n_by_q = dict(DEFAULT_MAX_N_BY_Q)

    lock_path, _ = _journal_paths(bundle_dir)
    lock_flags = os.O_CREAT | os.O_RDWR | getattr(os, "O_NOFOLLOW", 0)
    lock_fd = os.open(lock_path, lock_flags, 0o600)
    with os.fdopen(lock_fd, "r+", encoding="utf-8") as lock_f:
        fcntl.flock(lock_f.fileno(), fcntl.LOCK_EX)
        try:
            # 0. Recover any previously interrupted publish before validating inputs.
            if _recover_interrupted_publish(bundle_dir):
                print("Recovered previously interrupted bundle publish from durable journal.", flush=True)

            # 1. Fail-closed validation of existing bundle integrity (no symlinks, valid manifest & schemas).
            _assert_clean_bundle_tree(bundle_dir)
            ext_verify.verify_manifest(bundle_dir)
            initial_manifest_sha = hashlib.sha256((bundle_dir / "manifest.json").read_bytes()).hexdigest()
            lowers: list[dict[str, Any]] = []
            seen_lower_ids: set[str] = set()
            for line in (data_dir / "lower_witnesses.jsonl").read_text(encoding="utf-8").splitlines():
                if not line.strip():
                    continue
                obj = ext_verify._load_strict_json(line)
                ext_verify.validate_lower_record(obj, check_algebra=False)
                seen_lower_ids.add(obj["id"])
                lowers.append(obj)
            alg_path = data_dir / "algebraic_witnesses.jsonl"
            algebraics: list[dict[str, Any]] | None = None
            if alg_path.exists() or alg_path.is_symlink():
                av = ext_verify._load_algebraic_verifier()
                algebraics = av.verify_algebraic_jsonl(alg_path)
                for arec in algebraics:
                    if arec["id"] in seen_lower_ids:
                        raise ValueError(f"Algebraic witness id collides with lower witness id: {arec['id']}")
            uppers: list[dict[str, Any]] = []
            upper_in_path = ext_verify._resolve_upper_path(bundle_dir)
            for line in ext_verify._read_text_or_gzip(upper_in_path).splitlines():
                if not line.strip():
                    continue
                obj = ext_verify._load_strict_json(line)
                ext_verify.verify_farkas_record(obj)
                uppers.append(obj)
            max_wid_num = max((int(r["id"].split("-")[1]) for r in lowers), default=0)
            max_uid_num = max((int(r["id"].split("-")[1]) for r in uppers), default=0)
            existing_lower_keys = {(r["q"], r["n"], r["k"], r["d"], bool(r["pure"])) for r in lowers}
            existing_upper_keys = {(r["q"], r["n"], r["k"], r["d"]) for r in uppers}
            print(
                f"Loaded & validated {len(lowers)} existing lower witnesses (max w-{max_wid_num:04d}), "
                f"{len(algebraics or [])} algebraic witnesses, "
                f"{len(uppers)} upper certs (max u-{max_uid_num:04d})",
                flush=True,
            )

            # Compile trusted checkout distance_checker.cpp once for new witness + staged checks.
            with tempfile.TemporaryDirectory() as td:
                checker_bin = str(Path(td) / "distance_checker")
                subprocess.run(
                    [
                        "c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                        str(EXTENDED_DIR / "distance_checker.cpp"), "-o", checker_bin,
                    ],
                    check=True,
                )

                # 2. Construct and C++-verify new raw-matrix lower witnesses for n = 61..256.
                if not args.skip_new_lowers:
                    cands = generate_new_lower_candidates()
                    to_check: list[tuple[dict[str, Any], dict[str, Any]]] = []
                    for cand in cands:
                        key = (cand["q"], cand["n"], cand["k"], cand["d"], bool(cand["pure"]))
                        if key in existing_lower_keys:
                            continue
                        max_wid_num += 1
                        rec = {"id": f"w-{max_wid_num:04d}", **cand}
                        validated = ext_verify.validate_lower_record(rec, check_algebra=True)
                        to_check.append((rec, validated))
                    if to_check:
                        print(f"Checking {len(to_check)} new raw-matrix witnesses with C++ distance_checker...", flush=True)
                        results = ext_verify._run_cpp_lower_checks(
                            [v for _, v in to_check], checker_bin, args.workers, 120.0
                        )
                        res_by_id = {r["id"]: r for r in results}
                        for rec, _ in to_check:
                            res = res_by_id[rec["id"]]
                            print(
                                f"  VERIFIED {rec['id']}: [[{rec['n']},{rec['k']},{rec['d']}]]_{rec['q']} "
                                f"(pure={rec['pure']}, mode={res['mode']}, {res['sec']:.3f}s)",
                                flush=True,
                            )
                            lowers.append(rec)
                            existing_lower_keys.add((rec["q"], rec["n"], rec["k"], rec["d"], bool(rec["pure"])))

                # 3. Sweep exact-Q Farkas upper bounds for q in {2, 3, 4, 5, 7, 8, 9}.
                if not args.skip_lp_sweep:
                    by_q_u: dict[int, list[dict[str, Any]]] = {q: [] for q in qs}
                    for u in uppers:
                        by_q_u[u["q"]].append(u)
                    sweep_qs = [2, 3, 4, 5, 7, 8, 9]
                    work = [(q, max_n_by_q[q], by_q_u[q], args.lp_timeout, args.stride_gt_100) for q in sweep_qs]
                    print(f"Sweeping exact-Q Farkas frontier across q={sweep_qs} with {args.workers} workers...", flush=True)
                    new_u_all: list[dict[str, Any]] = []
                    with ProcessPoolExecutor(max_workers=min(args.workers, len(work))) as ex:
                        for chunk in ex.map(_sweep_upper_frontier_for_q, work):
                            new_u_all.extend(chunk)
                    added_u = 0
                    for u_cand in sorted(new_u_all, key=lambda x: (x["q"], x["n"], x["k"], x["d"])):
                        ukey = (u_cand["q"], u_cand["n"], u_cand["k"], u_cand["d"])
                        if ukey in existing_upper_keys:
                            continue
                        max_uid_num += 1
                        rec = {"id": f"u-{max_uid_num:04d}", **u_cand}
                        ext_verify.verify_farkas_record(rec)
                        uppers.append(rec)
                        existing_upper_keys.add(ukey)
                        added_u += 1
                    print(f"Accepted & exact-Q verified {added_u} new Farkas upper certificates (total={len(uppers)})", flush=True)

                # 3b. Merge externally generated Farkas upper certs (each verified fail-closed).
                if args.merge_upper_certs is not None:
                    merged_u = 0
                    for line in args.merge_upper_certs.read_text(encoding="utf-8").splitlines():
                        if not line.strip():
                            continue
                        raw_u = ext_verify._load_strict_json(line)
                        if not isinstance(raw_u, dict):
                            raise ValueError("External upper certificate must be a JSON object")
                        cand = {k: v for k, v in raw_u.items() if k != "id"}
                        # Validate fail-closed BEFORE deduplicating so malformed imports are rejected.
                        probe_rec = {"id": f"u-{max_uid_num + 1:04d}", **cand}
                        ext_verify.verify_farkas_record(probe_rec)
                        ukey = (probe_rec["q"], probe_rec["n"], probe_rec["k"], probe_rec["d"])
                        if ukey in existing_upper_keys:
                            continue
                        max_uid_num += 1
                        uppers.append(probe_rec)
                        existing_upper_keys.add(ukey)
                        merged_u += 1
                    print(f"Merged & exact-Q verified {merged_u} external Farkas upper certs (total={len(uppers)})", flush=True)

                # 3c. Lossless Pareto pruning of propagation-dominated upper certificates.
                if args.prune_uppers or args.merge_upper_certs is not None or not args.skip_lp_sweep:
                    uppers, pruned_u = prune_dominated_upper_certificates(qs, max_n_by_q, uppers)
                    if pruned_u:
                        print(f"Losslessly pruned {pruned_u} dominated upper certificates (kept={len(uppers)})", flush=True)

                # 4. Build topological propagation DAG and bounds_table.json.
                t0 = time.monotonic()
                dag_edges, table_out = build_full_dag_and_table(
                    qs, max_n_by_q, lowers, uppers, algebraic_records=algebraics
                )
                s = table_out["summary"]
                print(
                    f"Built DAG ({len(dag_edges)} edges) + table ({s['total_cells']} cells, "
                    f"{s['exact_cells']} exact, {s['open_cells']} open, {s['conflicts']} conflicts) "
                    f"in {time.monotonic()-t0:.2f}s",
                    flush=True,
                )

                # 5. Stage, fully verify (including all lower witnesses), and publish with durable rollback journal.
                _publish_staged_bundle(
                    bundle_dir,
                    lowers,
                    uppers,
                    dag_edges,
                    table_out,
                    expected_manifest_sha256=initial_manifest_sha,
                    checker_bin=checker_bin,
                    workers=args.workers,
                )
                print("Staged, fully verified, and atomically published all bundle files and manifest.json.", flush=True)
        finally:
            fcntl.flock(lock_f.fileno(), fcntl.LOCK_UN)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
