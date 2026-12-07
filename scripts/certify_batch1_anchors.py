#!/usr/bin/env python3
"""Batch 1 lower-bound stabilizer certification and propagation backfill (n <= 30, q in {2, 3, 4}).

Constructs explicit commuting stabilizer generators from:
- Grassl and Roetteler (arXiv:1502.05267, Theorems 5, 7, 12, 13, 14) for q = 3, 4 QMDS and puncture codes;
- Beutelspacher partial spreads of q^3 + 1 skew 2-planes in F_q^5 for pure F_q-linear d = 3 codes;
- Danielsen (arXiv:0801.3773, Section 7) circulant graph states over F_2, F_3, and F_4;
- Yu, Chen, and Oh (arXiv:0901.1968, Sections II-V) and PG(6, 2) line packings for binary d = 3 codes;
- Calderbank, Rains, Shor, and Sloane (arXiv:quant-ph/9608006, Sections 4-8) for binary d >= 2 codes.

Every candidate is validated fail-closed via validate_stabilizer_tableau, encoded with
qecc-dist-cnf-v1.2, solved with cadical (per-cell timeout <= 10s, inline LRAT <= 5,000,000 bytes),
and verified with cake_lpr before writing content-addressed artifacts under certificates/sha256/
and strictly improving certified.d_lower entries in cells/, followed by propagation_backfill to fixpoint.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from typing import Any

import yaml

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from certbounds.cnf import ENCODER_VERSION, generate_distance_cnf
from certbounds.lrat import find_cadical, solve_cnf_with_cadical, verify_unsat_with_cake_lpr
from certbounds.policy import default_venue_hashes_path, lint_record_policy, load_venue_hashes
from certbounds.propagation_backfill import (
    apply_derived_lower_bounds,
    cell_path,
    compute_derived_lower_bounds,
    supersede_lower_entry,
)
from certbounds.schemas import default_schemas_dir, load_schema_bundle, validate_record_schema
from certbounds.semantics import jcs_sha256, validate_certificate_semantics
from certbounds.stabilizer import (
    FiniteField,
    HermitianProjector,
    canonical_modulus_poly,
    default_field_spec,
    rank_gf,
    rref_fp,
    validate_stabilizer_tableau,
)

VERIFIED_AT = "2026-12-07T00:00:00Z"
MAX_INLINE_ARTIFACT_BYTES = 5_000_000  # strictly below 5 MiB (5,242,880 B) direct-git cap

LINEARITY_TO_CODE_FAMILY: dict[str, str] = {
    "fq2_hermitian": "fq2_hermitian",
    "graph_state_fq": "graph_state",
    "css_fq_linear": "css",
    "fq_linear": "fq_linear_stabilizer",
    "fp_additive": "additive_stabilizer",
}

PAULI_F2_MAP: dict[str, tuple[int, int]] = {
    "I": (0, 0),
    "X": (1, 0),
    "Z": (0, 1),
    "Y": (1, 1),
}
GF4_XZ_MAP: dict[str, tuple[int, int]] = {
    "0": (0, 0),
    "1": (1, 1),
    "w": (1, 0),
    "W": (0, 1),
}


@dataclass(frozen=True)
class AnchorSpec:
    q: int
    n: int
    k: int
    d_target: int
    distance_mode: str
    stabilizer: dict[str, Any]
    source_cite: str
    cadical_extra_flags: tuple[str, ...] = ()


# ---------------------------------------------------------------------------
# Algebraic constructors for q = 4 and q = 3
# ---------------------------------------------------------------------------


def build_d2_hermitian(q: int, n: int) -> dict[str, Any]:
    """Construct pure [[n, n-2, 2]]_q for q in {3, 4} via arXiv:1502.05267 Theorem 12."""
    p, m = (2, 2) if q == 4 else (3, 1)
    base = FiniteField(p=p, m=m, modulus_poly=canonical_modulus_poly(p, m))
    proj = HermitianProjector(base)
    ef = proj.ext_field
    norm_preimage: dict[int, int] = {}
    for y in range(1, q * q):
        nx = proj.project_to_fq(ef.pow(y, q + 1))
        norm_preimage.setdefault(nx, y)
    if q == 3:
        xs = ([1, 2] * (n // 2)) if n % 2 == 0 else ([1, 1, 1] + [1, 2] * ((n - 3) // 2))
    elif q == 4:
        xs = ([1] * n) if n % 2 == 0 else ([1, 2, 3] + [1] * (n - 3))
    else:
        raise ValueError(f"Unsupported q={q} for build_d2_hermitian")
    ys = [norm_preimage[x] for x in xs]
    return {"linearity": "fq2_hermitian", "hermitian_fq2_generators": [ys]}


def find_puncture_weights_subset(
    q: int,
    g_ext: list[list[int]],
    target_weights: list[int],
) -> dict[int, dict[str, Any]]:
    """Find exact weight-w F_q puncture-code vectors (arXiv:1502.05267 Theorem 7)."""
    p, m = (2, 2) if q == 4 else (3, 1)
    base = FiniteField(p=p, m=m, modulus_poly=canonical_modulus_poly(p, m))
    proj = HermitianProjector(base)
    ef = proj.ext_field
    n_cols = len(g_ext[0])
    k_h = len(g_ext)

    norm_preimage: dict[int, int] = {}
    for y in range(1, q * q):
        nx = proj.project_to_fq(ef.pow(y, q + 1))
        norm_preimage.setdefault(nx, y)

    eqs_full: list[list[int]] = []
    for a in range(k_h):
        for b in range(a, k_h):
            rows_2m = [[0] * (m * n_cols) for _ in range(2 * m)]
            for i in range(n_cols):
                prod_ab = ef.mul(g_ext[a][i], ef.pow(g_ext[b][i], q))
                for j in range(m):
                    val = ef.mul(proj.subfield_basis[j], prod_ab)
                    dec = ef.decode(val)
                    for t in range(2 * m):
                        rows_2m[t][m * i + j] = dec[t]
            eqs_full.extend(rows_2m)

    rng = random.Random(1000 + q * 37 + k_h * 13 + n_cols)
    found: dict[int, dict[str, Any]] = {}
    for w in target_weights:
        if w > n_cols:
            continue
        subsets: list[list[int]] = [list(range(w))]
        if w < n_cols:
            subsets.append(list(range(n_cols - w, n_cols)))
            for _ in range(400):
                subsets.append(sorted(rng.sample(range(n_cols), w)))
        for sub in subsets:
            col_indices = [m * c + j for c in sub for j in range(m)]
            sub_eqs = [[row[ci] for ci in col_indices] for row in eqs_full]
            rref_e, pivs = rref_fp(sub_eqs, p, num_cols=m * w)
            piv_set = set(pivs)
            free_cols = [c for c in range(m * w) if c not in piv_set]
            if not free_cols:
                continue
            ker_vecs: list[list[int]] = []
            for fc in free_cols:
                v = [0] * (m * w)
                v[fc] = 1
                for r_idx, pc in enumerate(pivs):
                    if rref_e[r_idx][fc]:
                        v[pc] = (-rref_e[r_idx][fc]) % p
                ker_vecs.append([base.encode(v[m * pos : m * (pos + 1)]) for pos in range(w)])
            dim_k = len(ker_vecs)
            trials = [[1] * dim_k] + [[rng.randint(0, p - 1) for _ in range(dim_k)] for _ in range(80)]
            if dim_k <= 6:
                trials = [list(cs) for cs in itertools.product(range(p), repeat=dim_k) if any(cs)]
            hit = None
            for cs in trials:
                x_sub = [0] * w
                for idx_k, c_val in enumerate(cs):
                    if c_val:
                        kv = ker_vecs[idx_k]
                        for pos in range(w):
                            if kv[pos]:
                                x_sub[pos] = base.add(x_sub[pos], base.mul(c_val, kv[pos]))
                if all(xv != 0 for xv in x_sub):
                    ys = [norm_preimage[xv] for xv in x_sub]
                    h_gens = [[ef.mul(ys[pos], g_ext[a][sub[pos]]) for pos in range(w)] for a in range(k_h)]
                    if rank_gf(h_gens, ef) == k_h:
                        hit = {"linearity": "fq2_hermitian", "hermitian_fq2_generators": h_gens}
                        break
            if hit is not None:
                found[w] = hit
                break
    return found


def build_q4_ovoid_18_12_4() -> dict[str, Any]:
    """Construct pure [[18, 12, 4]]_4 via arXiv:1502.05267 Theorem 14 explicit weight-18 word."""
    ef16 = FiniteField(p=2, m=4, modulus_poly=canonical_modulus_poly(2, 4))
    base4 = FiniteField(p=2, m=2, modulus_poly=canonical_modulus_poly(2, 2))
    proj = HermitianProjector(base4)
    omega16 = 2
    pows = [ef16.pow(omega16, i) for i in range(15)]
    pows2 = [ef16.pow(omega16, 2 * i) for i in range(15)]
    g_18 = [[1] * 15 + [1, 0, 0], pows + [0, 1, 0], pows2 + [0, 0, 1]]
    norm_preimage: dict[int, int] = {}
    for y in range(1, 16):
        norm_preimage.setdefault(proj.project_to_fq(ef16.pow(y, 5)), y)
    beta_pows = [proj.project_to_fq(ef16.pow(omega16, (-5 * i) % 15)) for i in range(15)]
    beta2_pows = [proj.project_to_fq(ef16.pow(omega16, (-10 * i) % 15)) for i in range(15)]
    c_vec = [base4.add(2, base4.add(beta_pows[i], beta2_pows[i])) for i in range(15)] + [2, 1, 1]
    ys = [norm_preimage[x] for x in c_vec]
    h_gens = [[ef16.mul(ys[i], g_18[a][i]) for i in range(18)] for a in range(3)]
    return {"linearity": "fq2_hermitian", "hermitian_fq2_generators": h_gens}


def build_q3_cyclic_10_4_4() -> dict[str, Any]:
    """Construct pure [[10, 4, 4]]_3 via arXiv:1502.05267 Theorems 5 and 13."""
    ef9 = FiniteField(p=3, m=2, modulus_poly=canonical_modulus_poly(3, 2))
    ef81 = FiniteField(p=3, m=4, modulus_poly=canonical_modulus_poly(3, 4))
    gamma81 = 3
    alpha10 = ef81.pow(gamma81, 8)
    alpha9_in_81 = ef81.pow(gamma81, 10)
    f81_to_f9: dict[int, int] = {}
    for a0 in range(3):
        for a1 in range(3):
            elem81 = ef81.add(a0, ef81.mul(a1, alpha9_in_81))
            f81_to_f9[elem81] = ef9.encode([a0, a1])
    poly = [1]
    for e in range(-3, 4):
        neg_r = ef81.neg(ef81.pow(alpha10, e))
        new_p = [0] * (len(poly) + 1)
        for idx_c, c_val in enumerate(poly):
            new_p[idx_c] = ef81.add(new_p[idx_c], ef81.mul(c_val, neg_r))
            new_p[idx_c + 1] = ef81.add(new_p[idx_c + 1], c_val)
        poly = new_p
    g_f9 = [f81_to_f9[c] for c in poly]
    g_10_3_8 = [[0] * s + g_f9 + [0] * (2 - s) for s in range(3)]
    res = find_puncture_weights_subset(3, g_10_3_8, [10])
    if 10 not in res:
        raise RuntimeError("Failed to construct [[10, 4, 4]]_3")
    return res[10]


def beutelspacher_partial_spread_d3(q: int, target_ns: list[int]) -> dict[int, dict[str, Any]]:
    """Construct pure fq_linear [[n, n-5, 3]]_q from q^3 + 1 skew 2-planes in F_q^5."""
    p, m = (2, 2) if q == 4 else (3, 1)
    fq = FiniteField(p=p, m=m, modulus_poly=canonical_modulus_poly(p, m))
    fq2 = FiniteField(p=p, m=2 * m, modulus_poly=canonical_modulus_poly(p, 2 * m))
    fq3 = FiniteField(p=p, m=3 * m, modulus_poly=canonical_modulus_poly(p, 3 * m))
    gamma2 = p
    alpha_fq2 = fq2.pow(gamma2, (q * q - 1) // (q - 1)) if m > 1 else 1
    gamma3 = p
    alpha_fq3 = fq3.pow(gamma3, (q * q * q - 1) // (q - 1)) if m > 1 else 1

    def fq_to_fq2(x: int) -> int:
        dec = fq.decode(x)
        out = 0
        for j, c in enumerate(dec):
            if c:
                out = fq2.add(out, fq2.mul(c, fq2.pow(alpha_fq2, j)))
        return out

    def fq_to_fq3(x: int) -> int:
        dec = fq.decode(x)
        out = 0
        for j, c in enumerate(dec):
            if c:
                out = fq3.add(out, fq3.mul(c, fq3.pow(alpha_fq3, j)))
        return out

    b2 = [1, gamma2]
    b3 = [1, gamma3, fq3.mul(gamma3, gamma3)]

    cols2 = [fq2.decode(fq2.mul(fq_to_fq2(fq.basis_powers()[j]), b2[s])) for s in range(2) for j in range(m)]
    aug2 = [
        [cols2[col][row] for col in range(2 * m)] + [1 if row == rr else 0 for rr in range(2 * m)]
        for row in range(2 * m)
    ]
    rref2, _ = rref_fp(aug2, p, num_cols=4 * m)
    inv2 = [rref2[row][2 * m :] for row in range(2 * m)]

    def fq2_to_vec2(u: int) -> tuple[int, int]:
        d = fq2.decode(u)
        fp_coords = [sum(inv2[row][t] * d[t] for t in range(2 * m)) % p for row in range(2 * m)]
        return (fq.encode(fp_coords[:m]), fq.encode(fp_coords[m:]))

    cols3 = [fq3.decode(fq3.mul(fq_to_fq3(fq.basis_powers()[j]), b3[s])) for s in range(3) for j in range(m)]
    aug3 = [
        [cols3[col][row] for col in range(3 * m)] + [1 if row == rr else 0 for rr in range(3 * m)]
        for row in range(3 * m)
    ]
    rref3, _ = rref_fp(aug3, p, num_cols=6 * m)
    inv3 = [rref3[row][3 * m :] for row in range(3 * m)]

    def fq3_to_vec3(w_el: int) -> tuple[int, int, int]:
        d = fq3.decode(w_el)
        fp_coords = [sum(inv3[row][t] * d[t] for t in range(3 * m)) % p for row in range(3 * m)]
        return (
            fq.encode(fp_coords[:m]),
            fq.encode(fp_coords[m : 2 * m]),
            fq.encode(fp_coords[2 * m :]),
        )

    def iota(u: int) -> int:
        c0, c1 = fq2_to_vec2(u)
        return fq3.add(fq_to_fq3(c0), fq3.mul(fq_to_fq3(c1), gamma3))

    planes: list[tuple[tuple[int, ...], tuple[int, ...]]] = [
        (fq3_to_vec3(iota(1)) + (0, 0), fq3_to_vec3(iota(gamma2)) + (0, 0))
    ]
    for a in range(q**3):
        u_vec = fq3_to_vec3(fq3.mul(a, iota(1))) + fq2_to_vec2(1)
        v_vec = fq3_to_vec3(fq3.mul(a, iota(gamma2))) + fq2_to_vec2(gamma2)
        planes.append((u_vec, v_vec))

    num_planes = len(planes)
    pairs = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    basis_pows = fq.basis_powers()
    eqs_full: list[list[int]] = []
    for a, b in pairs:
        rows_m = [[0] * (m * num_planes) for _ in range(m)]
        for i, (u_vec, v_vec) in enumerate(planes):
            w_ab = fq.sub(fq.mul(u_vec[a], v_vec[b]), fq.mul(v_vec[a], u_vec[b]))
            for j, bj in enumerate(basis_pows):
                dec = fq.decode(fq.mul(bj, w_ab))
                for t in range(m):
                    rows_m[t][m * i + j] = dec[t]
        eqs_full.extend(rows_m)

    rng = random.Random(2026 + q * 99)
    found: dict[int, dict[str, Any]] = {}
    for w in target_ns:
        if w > num_planes:
            continue
        subsets = [sorted(rng.sample(range(num_planes), w)) for _ in range(300)]
        for sub in subsets:
            col_indices = [m * c + j for c in sub for j in range(m)]
            sub_eqs = [[row[ci] for ci in col_indices] for row in eqs_full]
            rref_e, pivs = rref_fp(sub_eqs, p, num_cols=m * w)
            piv_set = set(pivs)
            free_cols = [c for c in range(m * w) if c not in piv_set]
            if not free_cols:
                continue
            ker_vecs: list[list[int]] = []
            for fc in free_cols:
                v = [0] * (m * w)
                v[fc] = 1
                for r_idx, pc in enumerate(pivs):
                    if rref_e[r_idx][fc]:
                        v[pc] = (-rref_e[r_idx][fc]) % p
                ker_vecs.append([fq.encode(v[m * pos : m * (pos + 1)]) for pos in range(w)])
            dim_k = len(ker_vecs)
            trials = [[1] * dim_k] + [[rng.randint(0, p - 1) for _ in range(dim_k)] for _ in range(80)]
            if dim_k <= 6:
                trials = [list(cs) for cs in itertools.product(range(p), repeat=dim_k) if any(cs)]
            hit = None
            for cs in trials:
                lam = [0] * w
                for idx_k, c_val in enumerate(cs):
                    if c_val:
                        kv = ker_vecs[idx_k]
                        for pos in range(w):
                            if kv[pos]:
                                lam[pos] = fq.add(lam[pos], fq.mul(c_val, kv[pos]))
                if all(lv != 0 for lv in lam):
                    gens = []
                    mat_fq = []
                    for t in range(5):
                        xr = [planes[sub[pos]][0][t] for pos in range(w)]
                        zr = [fq.mul(lam[pos], planes[sub[pos]][1][t]) for pos in range(w)]
                        gens.append({"x": xr, "z": zr})
                        mat_fq.append(xr + zr)
                    if rank_gf(mat_fq, fq) == 5:
                        hit = {"linearity": "fq_linear", "generators": gens}
                        break
            if hit is not None:
                found[w] = hit
                break
    return found


def make_circulant_graph_state(first_row: list[int]) -> dict[str, Any]:
    n = len(first_row)
    gens = []
    for i in range(n):
        xr = [1 if j == i else 0 for j in range(n)]
        zr = [first_row[(j - i) % n] for j in range(n)]
        gens.append({"x": xr, "z": zr})
    return {"linearity": "graph_state_fq", "generators": gens}


def find_circulant_graph_row(q: int, n: int, d_target: int) -> list[int]:
    """Deterministically find the lexicographically first symmetric circulant graph row of distance >= d_target."""
    p, m = (2, 2) if q == 4 else ((3, 1) if q == 3 else (2, 1))
    fq = FiniteField(p=p, m=m, modulus_poly=canonical_modulus_poly(p, m))
    half = n // 2
    for vals in itertools.product(range(q), repeat=half):
        row = [0] * n
        for idx in range(1, half + 1):
            v = vals[idx - 1]
            row[idx] = v
            row[n - idx] = v
        if sum(1 for v in row if v != 0) < d_target - 1:
            continue
        ok = True
        for t in range(2, d_target):
            if not ok:
                break
            need_outside = d_target - t
            for other_pos in itertools.combinations(range(1, n), t - 1):
                supp = (0,) + other_pos
                supp_set = set(supp)
                outside = [j for j in range(n) if j not in supp_set]
                for coeffs in itertools.product(range(1, q), repeat=t - 1):
                    xs = (1,) + coeffs
                    out_nz = 0
                    for j in outside:
                        acc = 0
                        for pos_s, c_s in zip(supp, xs):
                            g_sj = row[(j - pos_s) % n]
                            if g_sj:
                                acc = fq.add(acc, fq.mul(c_s, g_sj))
                        if acc != 0:
                            out_nz += 1
                            if out_nz >= need_outside:
                                break
                    if out_nz < need_outside:
                        ok = False
                        break
                if not ok:
                    break
        if ok:
            return row
    raise RuntimeError(f"No circulant graph row found for q={q}, n={n}, d={d_target}")


# ---------------------------------------------------------------------------
# Algebraic constructors for q = 2
# ---------------------------------------------------------------------------


def _parse_pauli_rows(rows_str: list[str]) -> list[tuple[list[int], list[int]]]:
    out = []
    for s in rows_str:
        s_clean = s.replace(" ", "")
        out.append(([PAULI_F2_MAP[c][0] for c in s_clean], [PAULI_F2_MAP[c][1] for c in s_clean]))
    return out


def _is_commuting_f2(rows: list[tuple[list[int], list[int]]]) -> bool:
    for i in range(len(rows)):
        x1, z1 = rows[i]
        for j in range(i + 1, len(rows)):
            x2, z2 = rows[j]
            if (sum(a * d + b * c for a, b, c, d in zip(x1, z1, x2, z2)) & 1) != 0:
                return False
    return True


def _paste_2ed(
    b2: list[tuple[list[int], list[int]]],
    b1: list[tuple[list[int], list[int]]],
) -> list[tuple[list[int], list[int]]]:
    n2 = len(b2[0][0])
    n1 = len(b1[0][0])
    s2 = len(b2)
    s1 = len(b1)
    s_tail = max(s2 - 2, s1)
    left_tail = [b2[2 + i] if (2 + i) < s2 else ([0] * n2, [0] * n2) for i in range(s_tail)]
    right_padded = [b1[i] if i < s1 else ([0] * n1, [0] * n1) for i in range(s_tail)]
    head = [
        (b2[0][0] + [0] * n1, b2[0][1] + [0] * n1),
        (b2[1][0] + [0] * n1, b2[1][1] + [0] * n1),
    ]
    for perm in itertools.permutations(range(s_tail)):
        cand = head + [
            (left_tail[i][0] + right_padded[perm[i]][0], left_tail[i][1] + right_padded[perm[i]][1])
            for i in range(s_tail)
        ]
        if _is_commuting_f2(cand):
            return cand
    raise RuntimeError(f"No commuting alignment for paste_2ed(n2={n2}, n1={n1})")


def _build_composite_blocks(
    blocks: list[list[tuple[list[int], list[int]]]],
    row_extra1: str,
    row_extra2: str,
) -> list[tuple[list[int], list[int]]]:
    s_inner = len(blocks[0])
    merged: list[tuple[list[int], list[int]]] = []
    for r_idx in range(s_inner):
        merged.append(([v for b in blocks for v in b[r_idx][0]], [v for b in blocks for v in b[r_idx][1]]))
    for extra in (row_extra1, row_extra2):
        xs_e: list[int] = []
        zs_e: list[int] = []
        for ch, b in zip(extra, blocks):
            nb = len(b[0][0])
            px, pz = PAULI_F2_MAP[ch]
            xs_e.extend([px] * nb)
            zs_e.extend([pz] * nb)
        merged.append((xs_e, zs_e))
    return merged


def build_yu2009_binary_d3() -> dict[int, tuple[int, dict[str, Any], str]]:
    """Construct pure optimal [[n, k_max(n), 3]]_2 codes for n = 10..30 (arXiv:0901.1968, arXiv:quant-ph/9608006)."""
    b_1_1 = _parse_pauli_rows(["X", "Z"])
    b_2_4_2 = _parse_pauli_rows(["XI", "ZI", "IX", "IZ"])
    b_4_4_1 = _parse_pauli_rows(["XXXX", "ZZZZ", "XYZI", "YZXI"])
    code_5 = _parse_pauli_rows(["XXXXI", "ZZZZI", "XYZIX", "YZXIZ"])
    code_8 = _parse_pauli_rows(["XXXXXXXX", "ZZZZZZZZ", "IZIZYXYX", "IZXYIZXY", "IYZXZXIY"])
    code_10 = _parse_pauli_rows([
        "XXXXXXXXXX", "ZZZZZZZZZZ", "IXYZIIIXYZ", "IYZXIIIYZX", "IIIIXYZXZY", "IIIIYZXYXZ",
    ])
    code_16 = _parse_pauli_rows([
        "XXXXXXXXXXXXXXXX", "ZZZZZZZZZZZZZZZZ",
        "IXYZIIIXYZYXZZYX", "IYZXIIIYZXZYXXZY",
        "IIIIXYZXZYXYZXYZ", "IIIIYZXYXZYZXYZX",
    ])
    b_10_6_1 = _parse_pauli_rows([
        "XXXXXXXXXX", "ZZZZZZZZZZ", "IXYZYXZZYX", "IYZXZYXXZY", "IIIIXYZXYZ", "IIIIYZXYZX",
    ])
    b_10_6_2 = _parse_pauli_rows([
        "XXXXXXXXXX", "ZZZZZZZZZZ", "IXYZIIIXYZ", "IYZXIIIYZX", "IIIIXYZXYZ", "IIIIYZXYZX",
    ])
    note_v_gf4 = [
        "0010wWwW11wW0011W", "00w10w0WWW11wWW11", "01001w1wWWW0W1w0W",
        "0w0ww0W1W1wWw1ww1", "100wW001wwW1Ww0W1", "w001WWW0W0W1011wW",
    ]
    code_17 = [([GF4_XZ_MAP[c][0] for c in r_s], [GF4_XZ_MAP[c][1] for c in r_s]) for r_s in note_v_gf4]
    code_24 = _build_composite_blocks([code_8, code_8, code_8], "IXY", "IYZ")

    # Line-packing in PG(6, 2) (arXiv:0901.1968 Section II geometric Blokhuis-Brouwer setting) for r = 7
    rng7 = random.Random(9011968)
    pts7 = [tuple((x >> b) & 1 for b in range(7)) for x in range(1, 128)]
    rng7.shuffle(pts7)
    used7: set[tuple[int, ...]] = set()
    lines7: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    for u in pts7:
        if u in used7:
            continue
        for v in pts7:
            if v in used7 or v == u:
                continue
            uv = tuple(a ^ b for a, b in zip(u, v))
            if uv not in used7:
                lines7.append((u, v))
                used7.update((u, v, uv))
                break
    m7 = len(lines7)
    u_cols = [list(lines7[c][0]) for c in range(m7)]
    v_cols = [list(lines7[c][1]) for c in range(m7)]
    pairs7 = [(a, b) for a in range(7) for b in range(a + 1, 7)]
    eqs21 = [
        [(u_cols[c][a] & v_cols[c][b]) ^ (v_cols[c][a] & u_cols[c][b]) for c in range(m7)]
        for a, b in pairs7
    ]
    rref21, piv21 = rref_fp(eqs21, 2, num_cols=m7)
    piv_set21 = set(piv21)
    ker21 = []
    for fc in range(m7):
        if fc not in piv_set21:
            vec = [0] * m7
            vec[fc] = 1
            for r_i, pc in enumerate(piv21):
                if rref21[r_i][fc]:
                    vec[pc] = 1
            ker21.append(vec)
    r7_codes: dict[int, list[tuple[list[int], list[int]]]] = {}
    needed_r7 = {19, 20, 22, 23, 25, 26, 27, 28, 30}
    for mask in range(1, 1 << len(ker21)):
        if not needed_r7:
            break
        lam = [0] * m7
        for idx_k in range(len(ker21)):
            if (mask >> idx_k) & 1:
                kv = ker21[idx_k]
                for c in range(m7):
                    lam[c] ^= kv[c]
        w_l = sum(lam)
        if w_l in needed_r7:
            supp = [c for c in range(m7) if lam[c]]
            mat_chk = [[u_cols[c][r] for c in supp] + [v_cols[c][r] for c in supp] for r in range(7)]
            rref_chk, _ = rref_fp(mat_chk, 2, num_cols=2 * w_l)
            if len(rref_chk) == 7:
                r7_codes[w_l] = [([u_cols[c][r] for c in supp], [v_cols[c][r] for c in supp]) for r in range(7)]
                needed_r7.remove(w_l)
    if needed_r7:
        raise RuntimeError(f"Missing PG(6,2) weights: {needed_r7}")

    raw_codes: dict[int, tuple[list[tuple[list[int], list[int]]], str]] = {
        10: (code_10, "arXiv:0901.1968 Table VI"),
        11: (_paste_2ed(b_10_6_1, b_1_1), "arXiv:0901.1968 Table III"),
        12: (_paste_2ed(b_10_6_2, b_2_4_2), "arXiv:0901.1968 Table III"),
        13: (_paste_2ed(code_8, code_5), "arXiv:0901.1968 Section II"),
        14: (_paste_2ed(b_10_6_1, b_4_4_1), "arXiv:0901.1968 Table III"),
        15: (_paste_2ed(code_10, code_5), "arXiv:0901.1968 Table III"),
        16: (code_16, "arXiv:0901.1968 Table VI"),
        17: (code_17, "arXiv:quant-ph/9608006 Section 8 Note v"),
        18: (_paste_2ed(code_10, code_8), "arXiv:0901.1968 Table III"),
        19: (r7_codes[19], "arXiv:0901.1968 Theorem 1 (PG(6, 2) disjoint syndrome lines)"),
        20: (r7_codes[20], "arXiv:0901.1968 Theorem 1 (PG(6, 2) disjoint syndrome lines)"),
        21: (_paste_2ed(code_16, code_5), "arXiv:0901.1968 Table III"),
        22: (r7_codes[22], "arXiv:0901.1968 Theorem 1 (PG(6, 2) disjoint syndrome lines)"),
        23: (r7_codes[23], "arXiv:0901.1968 Theorem 1 (PG(6, 2) disjoint syndrome lines)"),
        24: (code_24, "arXiv:0901.1968 Table I"),
        25: (r7_codes[25], "arXiv:0901.1968 Theorem 1 (PG(6, 2) disjoint syndrome lines)"),
        26: (r7_codes[26], "arXiv:0901.1968 Theorem 1 (PG(6, 2) disjoint syndrome lines)"),
        27: (r7_codes[27], "arXiv:0901.1968 Theorem 1 (PG(6, 2) disjoint syndrome lines)"),
        28: (r7_codes[28], "arXiv:0901.1968 Theorem 1 (PG(6, 2) disjoint syndrome lines)"),
        29: (_paste_2ed(code_24, code_5), "arXiv:0901.1968 Table III"),
        30: (r7_codes[30], "arXiv:0901.1968 Theorem 1 (PG(6, 2) disjoint syndrome lines)"),
    }
    out: dict[int, tuple[int, dict[str, Any], str]] = {}
    for n, (rows, cite) in sorted(raw_codes.items()):
        k = n - len(rows)
        stab = {"linearity": "fq_linear", "generators": [{"x": xr, "z": zr} for xr, zr in rows]}
        out[n] = (k, stab, cite)
    return out


def crss_linear_gf4_to_stabilizer(rows_gf4: list[str]) -> dict[str, Any]:
    mul_w = {"0": "0", "1": "w", "w": "W", "W": "1"}
    gens = []
    for r_str in rows_gf4:
        for variant in (r_str, "".join(mul_w[c] for c in r_str)):
            pairs = [GF4_XZ_MAP[c] for c in variant]
            gens.append({"x": [p[0] for p in pairs], "z": [p[1] for p in pairs]})
    return {"linearity": "fq_linear", "generators": gens}


def crss_quasicyclic_gf4(blocks: list[str], cycle_len: int) -> dict[str, Any]:
    mul_w = {"0": "0", "1": "w", "w": "W", "W": "1"}
    n = len(blocks) * cycle_len
    raw_f2: list[list[int]] = []
    for shift in range(cycle_len):
        shifted_blocks = [b[-shift:] + b[:-shift] if shift else b for b in blocks]
        full_str = "".join(shifted_blocks)
        for variant in (full_str, "".join(mul_w[c] for c in full_str)):
            pairs = [GF4_XZ_MAP[c] for c in variant]
            raw_f2.append([p[0] for p in pairs] + [p[1] for p in pairs])
    rref_rows, _ = rref_fp(raw_f2, 2, num_cols=2 * n)
    return {"linearity": "fq_linear", "generators": [{"x": r[:n], "z": r[n:]} for r in rref_rows]}


def build_q2_qr18_0_8() -> dict[str, Any]:
    """Extended quadratic residue [18, 9, 8]_4 Hermitian self-dual code -> pure [[18, 0, 8]]_2 (arXiv:quant-ph/9608006 Section 6)."""
    def mul256(a: int, b: int) -> int:
        res = 0
        for i in range(8):
            if (b >> i) & 1:
                res ^= a << i
        for deg in range(14, 7, -1):
            if (res >> deg) & 1:
                res ^= 0b100011101 << (deg - 8)
        return res

    def pow256(a: int, e: int) -> int:
        r = 1
        for _ in range(e):
            r = mul256(r, a)
        return r

    xi17 = pow256(2, 15)
    w256 = pow256(2, 85)
    f256_to_ch = {0: "0", 1: "1", w256: "w", mul256(w256, w256): "W"}
    roots = [0] + sorted({1, 4, 16, 13} | {3, 12, 14, 5})
    poly = [1]
    for r_exp in roots:
        rt = pow256(xi17, r_exp)
        np = [0] * (len(poly) + 1)
        for idx_c, c_v in enumerate(poly):
            np[idx_c] ^= mul256(c_v, rt)
            np[idx_c + 1] ^= c_v
        poly = np
    g_str = "".join(f256_to_ch[c] for c in poly) + "0" * (17 - len(poly))
    rows18 = [g_str[-sh:] + g_str[:-sh] + "0" for sh in range(8)] + ["1" * 18]
    return crss_linear_gf4_to_stabilizer(rows18)


def build_q2_ovoid_17_9_4() -> dict[str, Any]:
    """PG(3, 4) ovoid cyclic [[17, 9, 4]]_2 code (arXiv:quant-ph/9608006 Section 8 Note j)."""
    h_str = "1w1w1" + "0" * 12
    mul_w = {"0": "0", "1": "w", "w": "W", "W": "1"}
    perp_rows_f2 = []
    for shift in range(17):
        s_str = h_str[-shift:] + h_str[:-shift] if shift else h_str
        for variant in (s_str, "".join(mul_w[c] for c in s_str)):
            pairs = [GF4_XZ_MAP[c] for c in variant]
            perp_rows_f2.append([p[1] for p in pairs] + [p[0] for p in pairs])
    rref_p, piv_p = rref_fp(perp_rows_f2, 2, num_cols=34)
    piv_set_p = set(piv_p)
    c_gens = []
    for fc in range(34):
        if fc not in piv_set_p:
            v = [0] * 34
            v[fc] = 1
            for r_i, pc in enumerate(piv_p):
                if rref_p[r_i][fc]:
                    v[pc] = 1
            c_gens.append({"x": v[:17], "z": v[17:]})
    return {"linearity": "fq_linear", "generators": c_gens}


def build_q2_qc40_shortenings() -> dict[int, dict[str, Any]]:
    """Shorten [[40, 30, 4]]_2 via support-dual codewords (arXiv:quant-ph/9608006 Table II and Theorem 8)."""
    qc40 = crss_quasicyclic_gf4(
        ["001ww", "011w1", "0010W", "001w1", "00101", "1w1wW", "111Ww", "01w1W"], 5
    )
    gens40 = qc40["generators"]
    supp_rows = []
    for bits in range(1, 1024):
        xr = [0] * 40
        zr = [0] * 40
        for b_i in range(10):
            if (bits >> b_i) & 1:
                gx = gens40[b_i]["x"]
                gz = gens40[b_i]["z"]
                for j in range(40):
                    xr[j] ^= gx[j]
                    zr[j] ^= gz[j]
        supp_rows.append([1 if (xr[j] or zr[j]) else 0 for j in range(40)])
    rref_s, piv_s = rref_fp(supp_rows, 2, num_cols=40)
    piv_set_s = set(piv_s)
    ker_s = []
    for fc in range(40):
        if fc not in piv_set_s:
            v = [0] * 40
            v[fc] = 1
            for r_i, pc in enumerate(piv_s):
                if rref_s[r_i][fc]:
                    v[pc] = 1
            ker_s.append(v)
    found: dict[int, dict[str, Any]] = {}
    for mask in range(1, 1 << len(ker_s)):
        s_vec = [0] * 40
        for idx_k in range(len(ker_s)):
            if (mask >> idx_k) & 1:
                kv = ker_s[idx_k]
                for j in range(40):
                    s_vec[j] ^= kv[j]
        keep = [j for j in range(40) if s_vec[j] == 0]
        n_rem = len(keep)
        if 21 <= n_rem <= 28 and n_rem not in found:
            sub_raw = [[g["x"][j] for j in keep] + [g["z"][j] for j in keep] for g in gens40]
            sub_rref, _ = rref_fp(sub_raw, 2, num_cols=2 * n_rem)
            if len(sub_rref) == 10:
                found[n_rem] = {
                    "linearity": "fq_linear",
                    "generators": [{"x": r[:n_rem], "z": r[n_rem:]} for r in sub_rref],
                }
        if len(found) == 8:
            break
    return found


# ---------------------------------------------------------------------------
# Assemble candidate anchor list (filtered to strictly improving bounds)
# ---------------------------------------------------------------------------


def _load_existing_cell(repo_root: Path, q: int, n: int, k: int) -> dict[str, Any] | None:
    p = cell_path(repo_root, q, n, k)
    if not p.exists():
        return None
    return yaml.safe_load(p.read_text(encoding="utf-8"))


def _existing_cert_lower_val(cell_data: dict[str, Any] | None) -> int | None:
    if cell_data is None:
        return None
    d_lo = (cell_data.get("certified") or {}).get("d_lower")
    if isinstance(d_lo, dict) and d_lo.get("trust_level") in {"L2", "L3"}:
        return int(d_lo["value"])
    return None


def _best_known_upper_val(cell_data: dict[str, Any] | None, n: int, k: int) -> int:
    ub = (n - k) // 2 + 1
    if cell_data is not None:
        for section in ("certified", "claimed"):
            d_up = (cell_data.get(section) or {}).get("d_upper")
            if isinstance(d_up, dict) and isinstance(d_up.get("value"), int):
                ub = min(ub, int(d_up["value"]))
    return ub


def collect_needed_anchors(repo_root: Path) -> list[AnchorSpec]:
    """Build all candidate AnchorSpecs that strictly improve certified.d_lower in repo_root."""
    candidates: list[AnchorSpec] = []

    def maybe_add(spec: AnchorSpec) -> None:
        cell_data = _load_existing_cell(repo_root, spec.q, spec.n, spec.k)
        cur_lo = _existing_cert_lower_val(cell_data)
        best_up = _best_known_upper_val(cell_data, spec.n, spec.k)
        if spec.d_target > best_up:
            raise RuntimeError(
                f"Anchor q{spec.q}-n{spec.n}-k{spec.k} d_target={spec.d_target} exceeds best_upper={best_up}"
            )
        if cur_lo is not None and spec.d_target <= cur_lo:
            return
        candidates.append(spec)

    # ---------------- q = 4 ----------------
    for n in range(4, 31):
        maybe_add(AnchorSpec(4, n, n - 2, 2, "pure", build_d2_hermitian(4, n), "arXiv:1502.05267 Theorem 12"))

    g_pg1_16 = [[1] * 16 + [0], list(range(16)) + [1]]
    q4_d3_17 = find_puncture_weights_subset(4, g_pg1_16, list(range(5, 18)))
    for n in range(5, 18):
        maybe_add(AnchorSpec(4, n, n - 4, 3, "pure", q4_d3_17[n], "arXiv:1502.05267 Theorem 13"))

    q4_ps = beutelspacher_partial_spread_d3(4, list(range(18, 31)))
    for n in range(18, 31):
        maybe_add(AnchorSpec(4, n, n - 5, 3, "pure", q4_ps[n], "skew 2-plane partial spread in F_4^5"))

    ef16 = FiniteField(p=2, m=4, modulus_poly=canonical_modulus_poly(2, 4))
    g_pg2_16 = [[1] * 16 + [0], list(range(16)) + [0], [ef16.mul(x, x) for x in range(16)] + [1]]
    q4_d4_14 = find_puncture_weights_subset(4, g_pg2_16, [14])
    maybe_add(AnchorSpec(4, 14, 8, 4, "pure", q4_d4_14[14], "arXiv:1502.05267 Theorem 13"))
    maybe_add(
        AnchorSpec(
            4, 18, 12, 4, "pure", build_q4_ovoid_18_12_4(),
            "arXiv:1502.05267 Theorem 14",
            cadical_extra_flags=("--seed=7", "--chrono=0"),
        )
    )

    maybe_add(AnchorSpec(4, 6, 0, 4, "pure", make_circulant_graph_state([0, 0, 1, 1, 1, 0]), "arXiv:0801.3773 Section 7"))
    maybe_add(AnchorSpec(4, 7, 0, 4, "pure", make_circulant_graph_state([0, 1, 1, 2, 2, 1, 1]), "arXiv:0801.3773 Section 7"))
    maybe_add(AnchorSpec(4, 11, 0, 6, "pure", make_circulant_graph_state([0, 0, 0, 2, 1, 1, 1, 1, 2, 0, 0]), "arXiv:0801.3773 Section 7"))
    maybe_add(AnchorSpec(4, 12, 0, 6, "pure", make_circulant_graph_state(find_circulant_graph_row(4, 12, 6)), "arXiv:0801.3773 Section 7"))

    # ---------------- q = 3 ----------------
    for n in range(5, 31):
        maybe_add(AnchorSpec(3, n, n - 2, 2, "pure", build_d2_hermitian(3, n), "arXiv:1502.05267 Theorem 12"))

    g_pg1_9 = [[1] * 9 + [0], list(range(9)) + [1]]
    q3_d3_10 = find_puncture_weights_subset(3, g_pg1_9, list(range(5, 11)))
    for n in range(5, 11):
        maybe_add(AnchorSpec(3, n, n - 4, 3, "pure", q3_d3_10[n], "arXiv:1502.05267 Theorem 13"))

    q3_ps = beutelspacher_partial_spread_d3(3, list(range(11, 28)))
    for n in range(11, 28):
        maybe_add(AnchorSpec(3, n, n - 5, 3, "pure", q3_ps[n], "skew 2-plane partial spread in F_3^5"))

    ef9 = FiniteField(p=3, m=2, modulus_poly=canonical_modulus_poly(3, 2))
    pts_pg2_9: list[tuple[int, int, int]] = []
    for c0 in range(9):
        for c1 in range(9):
            for c2 in range(9):
                if c0 == 0 and c1 == 0 and c2 == 0:
                    continue
                v = (c0, c1, c2)
                for x in v:
                    if x != 0:
                        inv = ef9.inv(x)
                        v = (ef9.mul(v[0], inv), ef9.mul(v[1], inv), ef9.mul(v[2], inv))
                        break
                if v not in pts_pg2_9:
                    pts_pg2_9.append(v)
    g_pg2_9 = [[pt[r_idx] for pt in pts_pg2_9] for r_idx in range(3)]
    q3_pg2 = find_puncture_weights_subset(3, g_pg2_9, [28, 29, 30])
    for n in (28, 29, 30):
        maybe_add(AnchorSpec(3, n, n - 6, 3, "pure", q3_pg2[n], "PG(2, 9) Hermitian puncture code (arXiv:1502.05267 Theorem 7)"))

    maybe_add(AnchorSpec(3, 10, 4, 4, "pure", build_q3_cyclic_10_4_4(), "arXiv:1502.05267 Theorems 5 and 13"))
    maybe_add(AnchorSpec(3, 12, 0, 6, "pure", make_circulant_graph_state(find_circulant_graph_row(3, 12, 6)), "arXiv:0801.3773 Section 7"))
    maybe_add(AnchorSpec(3, 13, 0, 6, "pure", make_circulant_graph_state(find_circulant_graph_row(3, 13, 6)), "arXiv:0801.3773 Section 7"))

    # ---------------- q = 2 ----------------
    # Trivial d = 1 witnesses for odd n, k = n - 2 where certified.d_lower is missing (optimal d = 1 by arXiv:quant-ph/9704043 Theorem 2)
    for n in range(3, 30, 2):
        k = n - 2
        triv_stab = {
            "linearity": "fq_linear",
            "generators": [
                {"x": [0] * n, "z": [1, 0] + [0] * (n - 2)},
                {"x": [0] * n, "z": [0, 1] + [0] * (n - 2)},
            ],
        }
        maybe_add(AnchorSpec(2, n, k, 1, "degenerate", triv_stab, "trivial 2-ancilla Z-stabilizer code"))

    # d = 2 seeds: [[3, 0, 2]]_2 + [[2m, 2m-2, 2]]_2 for 2m = 6..30
    maybe_add(AnchorSpec(2, 3, 0, 2, "pure", make_circulant_graph_state([0, 1, 1]), "arXiv:quant-ph/9608006 Section 6"))
    for n in range(6, 31, 2):
        d2_stab = {
            "linearity": "fq_linear",
            "generators": [
                {"x": [1] * n, "z": [0] * n},
                {"x": [0] * n, "z": [1] * n},
            ],
        }
        maybe_add(AnchorSpec(2, n, n - 2, 2, "pure", d2_stab, "arXiv:quant-ph/9608006 Theorem 6"))

    # d = 3 optimal binary anchors for n = 10..30
    yu_d3 = build_yu2009_binary_d3()
    for n, (k, stab, cite) in yu_d3.items():
        maybe_add(AnchorSpec(2, n, k, 3, "pure", stab, cite))

    # k = 0 circulant + extended QR anchors
    for n_c, d_c in ((8, 4), (9, 4), (12, 6), (14, 6), (15, 6), (20, 8)):
        maybe_add(
            AnchorSpec(
                2, n_c, 0, d_c, "pure",
                make_circulant_graph_state(find_circulant_graph_row(2, n_c, d_c)),
                "arXiv:0801.3773 Section 7",
            )
        )
    maybe_add(AnchorSpec(2, 18, 0, 8, "pure", build_q2_qr18_0_8(), "arXiv:quant-ph/9608006 Section 6"))

    # CRSS d = 4, 5, 9 anchors
    maybe_add(AnchorSpec(2, 12, 4, 4, "pure", crss_linear_gf4_to_stabilizer([
        "000000111111", "0011110011ww", "0101wW010w1w", "1001Ww01w0w1",
    ]), "arXiv:quant-ph/9608006 Section 8 Note i"))
    maybe_add(AnchorSpec(2, 14, 6, 4, "pure", crss_linear_gf4_to_stabilizer([
        "00000011111111", "00111100001111", "0101wW01wW01wW", "1001Ww01Ww10wW",
    ]), "arXiv:quant-ph/9608006 Section 8 Note i"))
    maybe_add(AnchorSpec(2, 15, 5, 4, "pure", crss_quasicyclic_gf4(["10000", "11W00", "11ww0"], 5), "arXiv:quant-ph/9608006 Table II"))
    maybe_add(AnchorSpec(2, 17, 9, 4, "pure", build_q2_ovoid_17_9_4(), "arXiv:quant-ph/9608006 Section 8 Note j"))
    maybe_add(AnchorSpec(2, 18, 6, 5, "pure", crss_quasicyclic_gf4(["110000", "101W00", "11w1w0"], 6), "arXiv:quant-ph/9608006 Table II"))
    maybe_add(
        AnchorSpec(
            2, 28, 14, 5, "pure",
            crss_quasicyclic_gf4(["wwW1000", "W0W1000", "1WW1wW0", "WwWww00"], 7),
            "arXiv:quant-ph/9608006 Table II",
            cadical_extra_flags=("--seed=1", "--chrono=0"),
        )
    )
    maybe_add(AnchorSpec(2, 20, 10, 4, "pure", crss_quasicyclic_gf4(["10000", "1W100", "1111w", "11WwW"], 5), "arXiv:quant-ph/9608006 Table II"))
    qc40_short = build_q2_qc40_shortenings()
    for n_rem in range(21, 29):
        maybe_add(AnchorSpec(2, n_rem, n_rem - 10, 4, "pure", qc40_short[n_rem], "arXiv:quant-ph/9608006 Table II and Theorem 8"))
    maybe_add(AnchorSpec(2, 30, 20, 4, "pure", crss_quasicyclic_gf4(["11100", "10w00", "11Ww0", "1w1wW", "10w10", "1w100"], 5), "arXiv:quant-ph/9608006 Table II"))
    maybe_add(AnchorSpec(2, 25, 1, 9, "degenerate", crss_linear_gf4_to_stabilizer([
        "0000000000000000000001111", "00000000000000000000101wW",
        "0000000000000000111100000", "000000000000000101wW00000",
        "0000000000011110000000000", "0000000000101wW0000000000",
        "0000001111000000000000000", "00000101wW000000000000000",
        "0111100000000000000000000", "101wW00000000000000000000",
        "00000001Ww001Ww001Ww001Ww", "001Ww00000001Ww00w1W00Ww1",
    ]), "arXiv:quant-ph/9608006 Figure 1"))

    # Deduplicate by (q, n, k), keeping highest d_target
    by_cell: dict[tuple[int, int, int], AnchorSpec] = {}
    for spec in candidates:
        key = (spec.q, spec.n, spec.k)
        prev = by_cell.get(key)
        if prev is None or spec.d_target > prev.d_target:
            by_cell[key] = spec
    return [by_cell[k] for k in sorted(by_cell)]


# ---------------------------------------------------------------------------
# Artifact & Cell YAML Writing
# ---------------------------------------------------------------------------


def _write_content_addressed_artifact(cert_root: Path, sha256_prefixed: str, suffix: str, content: bytes) -> Path:
    if len(content) > MAX_INLINE_ARTIFACT_BYTES:
        raise RuntimeError(
            f"Refusing to write artifact {sha256_prefixed}{suffix} of size {len(content)} B > {MAX_INLINE_ARTIFACT_BYTES} B"
        )
    hex_part = sha256_prefixed.split(":", 1)[1]
    target = cert_root / "sha256" / hex_part[:2] / f"{hex_part}{suffix}"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(content)
    return target


def _solve_lrat_bytes(cnf_bytes: bytes, extra_flags: tuple[str, ...], repo_root: Path) -> tuple[bytes, str]:
    if not extra_flags:
        res = solve_cnf_with_cadical(
            cnf_bytes,
            proof_format="lrat_binary",
            repo_root=repo_root,
            timeout_seconds=10,
        )
        if res.status != "unsat" or res.lrat_bytes is None or res.lrat_sha256 is None:
            raise RuntimeError(f"cadical failed ({res.status}): {res.error}")
        return res.lrat_bytes, res.lrat_sha256

    cadical_bin = find_cadical()
    if cadical_bin is None:
        raise RuntimeError("cadical binary not found on PATH")
    scratch_dir = repo_root / "scratch"
    scratch_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="certbounds-b1-", dir=scratch_dir) as td:
        td_p = Path(td)
        cf = td_p / "formula.cnf"
        lf = td_p / "proof.lrat"
        cf.write_bytes(cnf_bytes)
        proc = subprocess.run(
            [str(cadical_bin), "--lrat", "--binary", *extra_flags, str(cf), str(lf)],
            capture_output=True,
            text=True,
            check=False,
            timeout=10,
        )
        if proc.returncode != 20 or not lf.is_file():
            raise RuntimeError(f"cadical {extra_flags} failed rc={proc.returncode}")
        lrat_bytes = lf.read_bytes()
        lrat_sha = "sha256:" + hashlib.sha256(lrat_bytes).hexdigest()
        return lrat_bytes, lrat_sha


def _build_cell_lower_entry(
    spec: AnchorSpec,
    artifact_id: str,
    lrat_sha256: str,
) -> dict[str, Any]:
    linearity = spec.stabilizer["linearity"]
    code_family = LINEARITY_TO_CODE_FAMILY[linearity]
    if spec.d_target == 1:
        proves = (
            f"Trivial [[{spec.n}, {spec.k}, 1]]_{spec.q} stabilizer code ({spec.source_cite}): "
            f"checked by stabilizer tableau validation and a cake_lpr-verified binary LRAT proof "
            f"of the { ENCODER_VERSION } distance-1 UNSAT instance."
        )
    else:
        wt_clause = (
            f"no nonzero operator in N(S) has weight <= {spec.d_target - 1}"
            if spec.distance_mode == "pure"
            else f"no operator in N(S) \\ S has weight <= {spec.d_target - 1}"
        )
        proves = (
            f"Explicit {spec.distance_mode} {code_family} [[{spec.n}, {spec.k}, >={spec.d_target}]]_{spec.q} "
            f"stabilizer witness ({spec.source_cite}) checked by stabilizer tableau validation and "
            f"a cake_lpr-verified binary LRAT UNSAT refutation ({ENCODER_VERSION}) proving {wt_clause}."
        )
    return {
        "value": spec.d_target,
        "trust_level": "L2",
        "verification_id": artifact_id,
        "scope": {
            "code_family": code_family,
            "distance_mode": spec.distance_mode,
            "assumptions": [],
            "proves": proves,
        },
        "certificate": {
            "certificate_kind": "stabilizer_and_lrat",
            "artifact_id": artifact_id,
            "lrat_sha256": lrat_sha256,
        },
        "credits": {
            "verification": [
                {"name": "CertBounds M3 Checker", "role": "system"},
            ]
        },
        "verified_at": VERIFIED_AT,
    }


def _write_or_supersede_cell_lower(repo_root: Path, spec: AnchorSpec, entry: dict[str, Any]) -> None:
    path = cell_path(repo_root, spec.q, spec.n, spec.k)
    dump_fn = lambda d: yaml.safe_dump(d, sort_keys=False, allow_unicode=True, width=100)
    if not path.exists():
        data = {
            "schema_version": "1.2",
            "record_type": "cell",
            "cell_id": f"q{spec.q}-n{spec.n}-k{spec.k}",
            "parameters": {"q": spec.q, "n": spec.n, "k": spec.k},
            "default_family": "additive_stabilizer",
            "certified": {"d_lower": entry},
            "history": [],
            "disputes": [],
        }
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(dump_fn(data), encoding="utf-8")
        return

    text = path.read_text(encoding="utf-8")
    data = yaml.safe_load(text)
    old_lower = (data.get("certified") or {}).get("d_lower")
    if old_lower is not None:
        if int(old_lower["value"]) >= int(entry["value"]):
            raise RuntimeError(
                f"{path}: refusing to overwrite existing certified.d_lower={old_lower['value']} with {entry['value']}"
            )
        supersede_lower_entry(path, entry, VERIFIED_AT)
        return

    block = dump_fn({"d_lower": entry})
    indented = "".join(("  " + line if line.strip() else line) for line in block.splitlines(keepends=True))
    lines = text.splitlines(keepends=True)
    idx = next((i for i, line in enumerate(lines) if line.rstrip("\n") == "certified:"), None)
    if idx is None:
        pos = next(
            (i for i, line in enumerate(lines) if line.startswith("history:") or line.startswith("disputes:")),
            len(lines),
        )
        if pos > 0 and not lines[pos - 1].endswith("\n"):
            lines[pos - 1] += "\n"
        if not any(line.startswith("history:") for line in lines):
            indented_tail = "history: []\ndisputes: []\n" if not any(line.startswith("disputes:") for line in lines) else "history: []\n"
            lines.insert(pos, "certified:\n" + indented + indented_tail)
        else:
            lines.insert(pos, "certified:\n" + indented)
    else:
        lines.insert(idx + 1, indented)
    path.write_text("".join(lines), encoding="utf-8")


def dump_cnfs_only(repo_root: Path, out_dir: Path) -> int:
    out_dir.mkdir(parents=True, exist_ok=True)
    anchors = collect_needed_anchors(repo_root)
    for idx, spec in enumerate(anchors):
        fspec = default_field_spec(spec.q)
        params = {
            "q": spec.q, "n": spec.n, "k": spec.k,
            "distance_mode": spec.distance_mode, "d_target": spec.d_target,
        }
        val, diags = validate_stabilizer_tableau(fspec, params, spec.stabilizer, display_path=f"q{spec.q}-n{spec.n}-k{spec.k}")
        if diags or val is None:
            raise RuntimeError(f"Tableau error on {params}: {[d.format() for d in diags]}")
        cnf = generate_distance_cnf(val, spec.distance_mode, spec.d_target)
        (out_dir / f"anchor_{idx:04d}_q{spec.q}_n{spec.n}_k{spec.k}_d{spec.d_target}.cnf").write_bytes(cnf.cnf_bytes)
    print(f"Wrote {len(anchors)} CNFs to {out_dir}")
    return 0


def run_certification(repo_root: Path) -> int:
    bundle = load_schema_bundle(repo_root / "schemas" if (repo_root / "schemas").is_dir() else default_schemas_dir())
    venue_hashes = load_venue_hashes(default_venue_hashes_path())
    cert_root = repo_root / "certificates"

    anchors = collect_needed_anchors(repo_root)
    print(f"Certifying {len(anchors)} strictly improving stabilizer_and_lrat anchor seeds...")
    per_q_counts = {2: 0, 3: 0, 4: 0}

    for idx, spec in enumerate(anchors, 1):
        cid = f"q{spec.q}-n{spec.n}-k{spec.k}"
        fspec = default_field_spec(spec.q)
        params = {
            "q": spec.q,
            "n": spec.n,
            "k": spec.k,
            "distance_mode": spec.distance_mode,
            "d_target": spec.d_target,
        }
        validated, diags = validate_stabilizer_tableau(fspec, params, spec.stabilizer, display_path=cid)
        if diags or validated is None:
            raise RuntimeError(f"{cid}: stabilizer validation failed: {[d.format() for d in diags]}")

        cnf = generate_distance_cnf(validated, spec.distance_mode, spec.d_target)
        lrat_bytes, lrat_sha256 = _solve_lrat_bytes(cnf.cnf_bytes, spec.cadical_extra_flags, repo_root)
        cake_res = verify_unsat_with_cake_lpr(cnf.cnf_bytes, lrat_bytes=lrat_bytes, repo_root=repo_root)
        if not cake_res.verified:
            raise RuntimeError(f"{cid}: cake_lpr failed: {cake_res.error}")

        cert_obj: dict[str, Any] = {
            "cert_schema_version": "1.2",
            "certificate_kind": "stabilizer_and_lrat",
            "field_spec": {
                "p": validated.field.p,
                "m": validated.field.m,
                "modulus_poly": list(validated.field.modulus_poly),
                "element_encoding": "base_p_le",
            },
            "parameters": params,
            "stabilizer": spec.stabilizer,
            "distance_unsat": {
                "encoder_version": ENCODER_VERSION,
                "proof_format": "lrat_binary",
                "expected_cnf_sha256": cnf.sha256,
                "expected_num_vars": cnf.num_vars,
                "expected_num_clauses": cnf.num_clauses,
                "lrat_sha256": lrat_sha256,
            },
        }
        schema_diags = validate_record_schema(cert_obj, "certificate", f"{cid}.cert.json", bundle)
        if schema_diags:
            raise RuntimeError(f"{cid}: cert schema failed: {[d.format() for d in schema_diags]}")

        artifact_id = jcs_sha256(cert_obj)
        cert_bytes = (json.dumps(cert_obj, indent=2, sort_keys=False) + "\n").encode("utf-8")
        _write_content_addressed_artifact(cert_root, lrat_sha256, ".lrat", lrat_bytes)
        cert_path = _write_content_addressed_artifact(cert_root, artifact_id, ".cert.json", cert_bytes)

        sem_diags = validate_certificate_semantics(
            cert_obj,
            display_path=str(cert_path),
            cert_path=cert_path,
            expected_artifact_id=artifact_id,
            cert_roots=[cert_root],
            repo_root=repo_root,
            require_certificates=True,
        )
        if sem_diags:
            raise RuntimeError(f"{cid}: cert semantics failed: {[d.format() for d in sem_diags]}")

        entry = _build_cell_lower_entry(spec, artifact_id, lrat_sha256)
        pol_diags = lint_record_policy(entry, display_path=cid, venue_hashes=venue_hashes)
        if pol_diags:
            raise RuntimeError(f"{cid}: policy lint failed: {[d.format() for d in pol_diags]}")

        _write_or_supersede_cell_lower(repo_root, spec, entry)
        per_q_counts[spec.q] += 1
        if idx % 20 == 0 or idx == len(anchors):
            print(f"  [{idx}/{len(anchors)}] certified {cid} d_lower={spec.d_target} (lrat={len(lrat_bytes)} B)")

    print(f"Direct anchor seeds certified per q: {per_q_counts} (total={sum(per_q_counts.values())})")
    print("Running propagation_backfill to fixpoint...")
    derived = compute_derived_lower_bounds(repo_root, n_max=30)
    written = apply_derived_lower_bounds(repo_root, derived, verified_at=VERIFIED_AT)
    print(f"Applied {len(written)} derived propagation_step lower bounds.")
    second_pass = compute_derived_lower_bounds(repo_root, n_max=30)
    if second_pass:
        raise RuntimeError(f"Fixpoint check failed: {len(second_pass)} proposals remaining on second pass")
    print("Propagation backfill fixpoint verified (0 remaining proposals).")
    if (repo_root / "evidence" / "literature" / "papers.yaml").is_file():
        import importlib.util

        sync_spec = importlib.util.spec_from_file_location(
            "sync_literature_claims", REPO_ROOT / "scripts" / "sync_literature_claims.py"
        )
        if sync_spec is not None and sync_spec.loader is not None:
            sync_mod = importlib.util.module_from_spec(sync_spec)
            sync_spec.loader.exec_module(sync_mod)
            sync_res = sync_mod.sync_literature_claims(repo_root, write=True)
            print(f"Synced literature claims: {len(sync_res['certified_claims'])} certified.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Certify Batch 1 lower-bound anchors and backfill propagation.")
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="Repository root path")
    parser.add_argument("--dump-cnfs", type=Path, default=None, help="Only write anchor CNFs to directory and exit")
    args = parser.parse_args()
    root = args.root.resolve()
    if args.dump_cnfs is not None:
        return dump_cnfs_only(root, args.dump_cnfs.resolve())
    return run_certification(root)


if __name__ == "__main__":
    raise SystemExit(main())
