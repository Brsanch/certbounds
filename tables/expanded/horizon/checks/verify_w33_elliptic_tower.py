"""Exact lower certificate verification for w33 elliptic tower."""
from __future__ import annotations

import functools
import math
import re
from typing import Any
TARGET_HORIZON_BY_Q: dict[int, int] = {
    2: 256,
    3: 160,
    4: 160,
    5: 160,
    7: 130,
    8: 130,
    9: 130,
    11: 130,
    13: 180,
    16: 100,
    17: 100,
    19: 100,
    23: 100,
    25: 100,
    27: 100,
    29: 100,
    31: 100,
    32: 100,
}
CANONICAL_FIELD_FACTORIZATION: dict[int, tuple[int, int]] = {
    2: (2, 1),
    3: (3, 1),
    4: (2, 2),
    5: (5, 1),
    7: (7, 1),
    8: (2, 3),
    9: (3, 2),
    11: (11, 1),
    13: (13, 1),
    16: (2, 4),
    17: (17, 1),
    19: (19, 1),
    23: (23, 1),
    25: (5, 2),
    27: (3, 3),
    29: (29, 1),
    31: (31, 1),
    32: (2, 5),
}
VALID_CERTIFIED_AUX_TRUSTS: frozenset[str] = frozenset({
    "local-verified",
    "local-propagated",
    "theorem-cited",
    "public-L0",
    "public-L1",
    "public-L2",
    "public-L3",
})
VALID_STABILIZER_FAMILIES: frozenset[str] = frozenset({
    "fq2_hermitian",
    "css",
    "graph_state",
    "fq_linear_stabilizer",
    "additive_stabilizer",
})
FQ_LINEAR_FAMILIES: frozenset[str] = frozenset({
    "fq2_hermitian",
    "css",
    "graph_state",
    "fq_linear_stabilizer",
})
MAX_FIELD_SIZE = 4096
MAX_COVER_DEG = 16
MAX_WEIGHTED_KUMMER_A = 31
MAX_WEIGHTED_KUMMER_FACTORS = 12
MAX_POLY_DEG = 32
MAX_CURVE_GENUS = 64
MAX_FENG_RAO_T = 512
MAX_DROP_PTS = 64
HYP_KUMMER_SPEC_KEYS: frozenset[str] = frozenset({
    "g0",
    "h_coeffs",
    "g_coeffs",
    "a",
    "A_coeffs",
    "B_coeffs",
    "inf_count",
})
HYP_AS_SPEC_KEYS: frozenset[str] = frozenset({
    "g0",
    "h_coeffs",
    "g_coeffs",
    "q0",
    "A_coeffs",
    "B_coeffs",
    "inf_count",
})
WEIGHTED_KUMMER_SPEC_KEYS: frozenset[str] = frozenset({
    "a",
    "c",
    "factors",
})
WEIGHTED_KUMMER_FACTOR_KEYS: frozenset[str] = frozenset({
    "poly",
    "e",
})
TOWER_DIRECT_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "q",
    "p",
    "m",
    "mod_poly",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "curve_spec",
    "pts",
    "div1",
    "div2",
    "w",
})
TOWER_CX_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "q",
    "p",
    "m",
    "mod_poly",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "curve_spec",
    "pts",
    "n_base",
    "c",
    "div0_x",
    "div1_x",
    "div0_z",
    "div1_z",
    "w",
    "aux_cell_id",
})
AFF_DIV_KEYS: frozenset[str] = frozenset({
    "M",
    "drop_inf",
    "drop_pts",
})
PROJ_DIV_KEYS: frozenset[str] = frozenset({
    "m_deg",
    "P_x",
    "drop_pts",
})
FROB_GRS_CX_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "q_out",
    "q",
    "p",
    "m",
    "mod_poly",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "n_base",
    "x_pts",
    "r0",
    "r1",
    "e_p",
    "weights",
    "aux_cell_id",
})
WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")


def _is_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _require_int(v: Any, name: str) -> int:
    if not _is_int(v):
        raise ValueError(f"{name}: expected strict int, got {type(v).__name__}")
    return int(v)


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def _prime_factors(n: int) -> list[int]:
    out: list[int] = []
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            out.append(d)
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        out.append(rem)
    return out


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _fp_poly_strip(a: list[int], p: int) -> list[int]:
    out = [c % p for c in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def _fp_poly_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return _fp_poly_strip(out, p)


def _fp_poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                if cb:
                    out[i + j] = (out[i + j] + ca * cb) % p
    return _fp_poly_strip(out, p)


def _fp_poly_rem(a: list[int], mod: list[int], p: int) -> list[int]:
    r = _fp_poly_strip(list(a), p)
    m = _fp_poly_strip(list(mod), p)
    if not m:
        raise ZeroDivisionError("Zero polynomial modulus")
    dm = len(m) - 1
    inv_lc = pow(m[-1], p - 2, p)
    while len(r) - 1 >= dm:
        shift = len(r) - 1 - dm
        fac = (r[-1] * inv_lc) % p
        for i in range(dm + 1):
            r[shift + i] = (r[shift + i] - fac * m[i]) % p
        while r and r[-1] == 0:
            r.pop()
    return r


def _fp_poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    x = _fp_poly_strip(list(a), p)
    y = _fp_poly_strip(list(b), p)
    while y:
        x, y = y, _fp_poly_rem(x, y, p)
    if x:
        inv_lc = pow(x[-1], p - 2, p)
        x = [(c * inv_lc) % p for c in x]
    return x


def _fp_poly_powmod(base: list[int], exp: int, mod: list[int], p: int) -> list[int]:
    res = [1]
    b = _fp_poly_rem(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _fp_poly_rem(_fp_poly_mul(res, b, p), mod, p)
        b = _fp_poly_rem(_fp_poly_mul(b, b, p), mod, p)
        e >>= 1
    return res


@functools.lru_cache(maxsize=256)
def _is_irreducible_fp(mod_poly: tuple[int, ...], p: int) -> bool:
    """Exact Rabin irreducibility test over F_p for monic polynomial mod_poly."""
    if not _is_prime(p):
        return False
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] != 1:
        return False
    if any(not (0 <= c < p) for c in mod_poly):
        return False
    if deg == 1:
        return True
    mod = list(mod_poly)
    x_poly = [0, 1]
    if _fp_poly_powmod(x_poly, p ** deg, mod, p) != x_poly:
        return False
    for pf in _prime_factors(deg):
        sub_exp = p ** (deg // pf)
        h = _fp_poly_sub(_fp_poly_powmod(x_poly, sub_exp, mod, p), x_poly, p)
        if _fp_poly_gcd(h, mod, p) != [1]:
            return False
    return True


def _validate_mod_poly(raw: Any, p: int, deg: int, ctx: str) -> tuple[int, ...] | None:
    if deg == 1:
        if raw is not None:
            raise ValueError(f"{ctx}: prime field F_{p} requires mod_poly=null")
        return None
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{ctx}: mod_poly must be list of length {deg + 1}")
    coeffs = tuple(_require_int(c, f"{ctx}.mod_poly[{i}]") for i, c in enumerate(raw))
    if not _is_irreducible_fp(coeffs, p):
        raise ValueError(f"{ctx}: mod_poly {coeffs} is NOT monic irreducible of deg {deg} over F_{p}")
    return coeffs


class ExactFiniteField:
    """Exact finite field F_q = F_p[t]/(mod_poly) with integer element encoding."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None) -> None:
        if not _is_prime(p):
            raise ValueError(f"Characteristic p={p} is not prime")
        self.p = p
        if mod_poly is None:
            self.deg = 1
            self.mod_poly: tuple[int, ...] = (0, 1)
            self.size = p
        else:
            if not _is_irreducible_fp(mod_poly, p):
                raise ValueError(f"Non-irreducible mod_poly {mod_poly} over F_{p}")
            self.deg = len(mod_poly) - 1
            self.mod_poly = mod_poly
            self.size = p ** self.deg
        if self.size > MAX_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}")

        self._pows = [p ** i for i in range(self.deg)]
        self.add_tbl: list[list[int]] | None = None
        self.sub_tbl: list[list[int]] | None = None
        self.mul_tbl: list[list[int]] | None = None
        self.inv_tbl: list[int] = [0] * self.size

        if self.deg == 1:
            self.neg_tbl = [(p - a) % p for a in range(p)]
            for a in range(1, p):
                self.inv_tbl[a] = pow(a, p - 2, p)
            if p <= 256:
                self.add_tbl = [[(a + b) % p for b in range(p)] for a in range(p)]
                self.sub_tbl = [[(a - b) % p for b in range(p)] for a in range(p)]
                self.mul_tbl = [[(a * b) % p for b in range(p)] for a in range(p)]
        else:
            q = self.size
            self._vecs = [self._decode_raw(a) for a in range(q)]
            self.neg_tbl = [
                self._encode_raw([(p - c) % p for c in self._vecs[a]]) for a in range(q)
            ]
            if q <= 256:
                self.add_tbl = [[0] * q for _ in range(q)]
                self.sub_tbl = [[0] * q for _ in range(q)]
                self.mul_tbl = [[0] * q for _ in range(q)]
                for a in range(q):
                    va = self._vecs[a]
                    for b in range(q):
                        vb = self._vecs[b]
                        self.add_tbl[a][b] = self._encode_raw(
                            [(va[i] + vb[i]) % p for i in range(self.deg)]
                        )
                        self.sub_tbl[a][b] = self._encode_raw(
                            [(va[i] - vb[i]) % p for i in range(self.deg)]
                        )
                        self.mul_tbl[a][b] = self._mul_poly_int(a, b)
            for a in range(1, q):
                self.inv_tbl[a] = self._inv_raw(a)

        # Primitive element + log/exp tables for exact power/root checks
        q_minus_1 = self.size - 1
        pfs = _prime_factors(q_minus_1)
        prim = 1
        if q_minus_1 >= 1:
            for g_cand in range(1, self.size):
                if all(self.pow(g_cand, q_minus_1 // pf) != 1 for pf in pfs):
                    prim = g_cand
                    break
        self.prim = prim
        self.exp_tbl: list[int] = [1] * q_minus_1 if q_minus_1 > 0 else [1]
        self.log_tbl: list[int] = [-1] * self.size
        cur = 1
        for e in range(q_minus_1):
            self.exp_tbl[e] = cur
            self.log_tbl[cur] = e
            cur = self.mul(cur, prim)

    def _decode_raw(self, a: int) -> list[int]:
        out = [0] * self.deg
        x = a
        for i in range(self.deg):
            out[i] = x % self.p
            x //= self.p
        return out

    def _encode_raw(self, coeffs: list[int]) -> int:
        acc = 0
        for i, c in enumerate(coeffs):
            if c:
                acc += (c % self.p) * self._pows[i]
        return acc

    def _mul_poly_int(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        va = self._vecs[a]
        vb = self._vecs[b]
        prod = [0] * (2 * self.deg - 1)
        p = self.p
        for i, ca in enumerate(va):
            if ca:
                for j, cb in enumerate(vb):
                    if cb:
                        prod[i + j] = (prod[i + j] + ca * cb) % p
        mp = self.mod_poly
        d = self.deg
        for deg_idx in range(len(prod) - 1, d - 1, -1):
            fac = prod[deg_idx]
            if fac:
                shift = deg_idx - d
                for k in range(d):
                    if mp[k]:
                        prod[shift + k] = (prod[shift + k] - fac * mp[k]) % p
                prod[deg_idx] = 0
        return self._encode_raw(prod[:d])

    def _inv_raw(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Zero inversion in finite field")
        if self.deg == 1:
            return pow(a, self.p - 2, self.p)
        p = self.p
        r0 = list(self.mod_poly)
        r1 = _fp_poly_strip(self._vecs[a], p)
        t0: list[int] = []
        t1: list[int] = [1]
        while r1:
            # Polynomial division r0 = q_poly * r1 + rem
            rem = list(r0)
            dr1 = len(r1) - 1
            inv_lc = pow(r1[-1], p - 2, p)
            q_poly = [0] * max(0, len(rem) - dr1)
            while len(rem) - 1 >= dr1:
                sh = len(rem) - 1 - dr1
                fac = (rem[-1] * inv_lc) % p
                q_poly[sh] = fac
                for i in range(dr1 + 1):
                    rem[sh + i] = (rem[sh + i] - fac * r1[i]) % p
                while rem and rem[-1] == 0:
                    rem.pop()
            q_poly = _fp_poly_strip(q_poly, p)
            r0, r1 = r1, rem
            t0, t1 = t1, _fp_poly_sub(t0, _fp_poly_mul(q_poly, t1, p), p)
        if len(r0) != 1:
            raise RuntimeError("Non-invertible element in field")
        inv_c = pow(r0[0], p - 2, p)
        inv_poly = [(c * inv_c) % p for c in t0]
        return self._encode_raw(inv_poly + [0] * (self.deg - len(inv_poly)))

    def add(self, a: int, b: int) -> int:
        if self.add_tbl is not None:
            return self.add_tbl[a][b]
        if self.deg == 1:
            return (a + b) % self.p
        va = self._vecs[a]
        vb = self._vecs[b]
        return self._encode_raw([(va[i] + vb[i]) % self.p for i in range(self.deg)])

    def sub(self, a: int, b: int) -> int:
        if self.sub_tbl is not None:
            return self.sub_tbl[a][b]
        if self.deg == 1:
            return (a - b) % self.p
        va = self._vecs[a]
        vb = self._vecs[b]
        return self._encode_raw([(va[i] - vb[i]) % self.p for i in range(self.deg)])

    def neg(self, a: int) -> int:
        return self.neg_tbl[a]

    def mul(self, a: int, b: int) -> int:
        if self.mul_tbl is not None:
            return self.mul_tbl[a][b]
        if self.deg == 1:
            return (a * b) % self.p
        return self._mul_poly_int(a, b)

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Zero inversion in F_q")
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        if e < 0:
            a = self.inv(a)
            e = -e
        res = 1
        b = a
        while e > 0:
            if e & 1:
                res = self.mul(res, b)
            b = self.mul(b, b)
            e >>= 1
        return res

    def eval_poly(self, coeffs: list[int], x: int) -> int:
        acc = 0
        for c in reversed(coeffs):
            acc = self.add(self.mul(acc, x), c)
        return acc

    def rank(self, mat: list[list[int]]) -> int:
        if not mat:
            return 0
        n_cols = len(mat[0])
        work = [list(row) for row in mat]
        r = 0
        for col in range(n_cols):
            piv = -1
            for i in range(r, len(work)):
                if work[i][col] != 0:
                    piv = i
                    break
            if piv < 0:
                continue
            if piv != r:
                work[r], work[piv] = work[piv], work[r]
            inv_p = self.inv(work[r][col])
            prow = work[r]
            if inv_p != 1:
                for j in range(col, n_cols):
                    if prow[j]:
                        prow[j] = self.mul(prow[j], inv_p)
            for i in range(r + 1, len(work)):
                fac = work[i][col]
                if fac:
                    wrow = work[i]
                    for j in range(col, n_cols):
                        if prow[j]:
                            wrow[j] = self.sub(wrow[j], self.mul(fac, prow[j]))
            r += 1
            if r == len(work):
                break
        return r


@functools.lru_cache(maxsize=64)
def _get_field(p: int, mod_poly: tuple[int, ...] | None) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


def _fq_rref(F: ExactFiniteField, mat: list[list[int]], n_cols: int) -> tuple[list[list[int]], list[int]]:
    work = [list(row) for row in mat]
    pivots: list[int] = []
    r = 0
    for col in range(n_cols):
        piv = -1
        for i in range(r, len(work)):
            if work[i][col] != 0:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            work[r], work[piv] = work[piv], work[r]
        inv_p = F.inv(work[r][col])
        prow = work[r]
        if inv_p != 1:
            for j in range(col, n_cols):
                if prow[j]:
                    prow[j] = F.mul(prow[j], inv_p)
        for i in range(len(work)):
            if i != r and work[i][col] != 0:
                fac = work[i][col]
                wrow = work[i]
                for j in range(col, n_cols):
                    if prow[j]:
                        wrow[j] = F.sub(wrow[j], F.mul(fac, prow[j]))
        pivots.append(col)
        r += 1
        if r == len(work):
            break
    return work[:r], pivots


def _fq_nullspace(F: ExactFiniteField, mat: list[list[int]], n_cols: int) -> list[list[int]]:
    rref_rows, pivots = _fq_rref(F, mat, n_cols)
    piv_set = set(pivots)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    basis: list[list[int]] = []
    for fc in free_cols:
        vec = [0] * n_cols
        vec[fc] = 1
        for r_idx, pc in enumerate(pivots):
            val = rref_rows[r_idx][fc]
            if val:
                vec[pc] = F.neg(val)
        basis.append(vec)
    return basis


def _fp_matrix_rank(mat: list[list[int]], p: int) -> int:
    if not mat:
        return 0
    n_cols = len(mat[0])
    work = [[v % p for v in row] for row in mat]
    r = 0
    for col in range(n_cols):
        piv = -1
        for i in range(r, len(work)):
            if work[i][col] != 0:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            work[r], work[piv] = work[piv], work[r]
        inv_p = pow(work[r][col], p - 2, p)
        prow = work[r]
        if inv_p != 1:
            for j in range(col, n_cols):
                if prow[j]:
                    prow[j] = (prow[j] * inv_p) % p
        for i in range(r + 1, len(work)):
            fac = work[i][col]
            if fac:
                wrow = work[i]
                for j in range(col, n_cols):
                    if prow[j]:
                        wrow[j] = (wrow[j] - fac * prow[j]) % p
        r += 1
        if r == len(work):
            break
    return r


def _extract_complement_rows(
    F: ExactFiniteField,
    H0: list[list[int]],
    H1: list[list[int]],
    t0: int,
    t1: int,
    ctx: str,
) -> list[list[int]]:
    """Verify rank(H0)==t0, rank(H1)==t1, rowspace(H0) subset rowspace(H1), and return c=t1-t0 complement rows."""
    if len(H0) != t0 or len(H1) != t1 or t1 <= t0:
        raise ValueError(f"{ctx}: invalid nested row counts t0={t0}, t1={t1}")
    n = len(H0[0])
    rref0, pivs0 = _fq_rref(F, H0, n)
    if len(rref0) != t0:
        raise ValueError(f"{ctx}: rank(H0)={len(rref0)} != {t0}")
    rref1, pivs1 = _fq_rref(F, H1, n)
    if len(rref1) != t1:
        raise ValueError(f"{ctx}: rank(H1)={len(rref1)} != {t1}")
    # Verify every row of H0 reduces to zero modulo rref1
    for r_idx, row in enumerate(H0):
        v = list(row)
        for brow, pc in zip(rref1, pivs1):
            fac = v[pc]
            if fac:
                for j in range(pc, n):
                    if brow[j]:
                        v[j] = F.sub(v[j], F.mul(fac, brow[j]))
        if any(x != 0 for x in v):
            raise ValueError(f"{ctx}: H0 row {r_idx} is NOT in rowspace(H1)")

    # Extract c = t1 - t0 rows of H1 extending H0 to H1
    cur_basis = [list(row) for row in rref0]
    cur_pivs = list(pivs0)
    comp: list[list[int]] = []
    for row in H1:
        v = list(row)
        for brow, pc in zip(cur_basis, cur_pivs):
            fac = v[pc]
            if fac:
                for j in range(pc, n):
                    if brow[j]:
                        v[j] = F.sub(v[j], F.mul(fac, brow[j]))
        first_nz = -1
        for j in range(n):
            if v[j] != 0:
                first_nz = j
                break
        if first_nz >= 0:
            comp.append(row)
            inv_nz = F.inv(v[first_nz])
            if inv_nz != 1:
                v[first_nz:] = [F.mul(x, inv_nz) for x in v[first_nz:]]
            cur_basis.append(v)
            cur_pivs.append(first_nz)
    if len(comp) != t1 - t0:
        raise ValueError(f"{ctx}: complement dimension {len(comp)} != {t1 - t0}")
    return comp


def _fq_poly_strip(a: list[int]) -> list[int]:
    out = list(a)
    while out and out[-1] == 0:
        out.pop()
    return out


def _fq_poly_add(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    out = [F.add(a[i] if i < len(a) else 0, b[i] if i < len(b) else 0) for i in range(n)]
    return _fq_poly_strip(out)


def _fq_poly_sub(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    out = [F.sub(a[i] if i < len(a) else 0, b[i] if i < len(b) else 0) for i in range(n)]
    return _fq_poly_strip(out)


def _fq_poly_mul(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                if cb:
                    out[i + j] = F.add(out[i + j], F.mul(ca, cb))
    return _fq_poly_strip(out)


def _fq_poly_rem(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    r = _fq_poly_strip(a)
    m = _fq_poly_strip(b)
    if not m:
        raise ZeroDivisionError("Zero polynomial divisor in F_q[x]")
    dm = len(m) - 1
    inv_lc = F.inv(m[-1])
    while len(r) - 1 >= dm:
        sh = len(r) - 1 - dm
        fac = F.mul(r[-1], inv_lc)
        for i in range(dm + 1):
            if m[i]:
                r[sh + i] = F.sub(r[sh + i], F.mul(fac, m[i]))
        while r and r[-1] == 0:
            r.pop()
    return r


def _fq_poly_gcd(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    x = _fq_poly_strip(a)
    y = _fq_poly_strip(b)
    while y:
        x, y = y, _fq_poly_rem(F, x, y)
    if x:
        inv_lc = F.inv(x[-1])
        x = [F.mul(c, inv_lc) for c in x]
    return x


def _fq_poly_deriv(F: ExactFiniteField, a: list[int]) -> list[int]:
    p = F.p
    out = [0] * max(0, len(a) - 1)
    for i in range(1, len(a)):
        k_mod = i % p
        if k_mod and a[i]:
            # Multiply a[i] by k_mod in F_q (repeated addition in prime subfield)
            acc = 0
            for _ in range(k_mod):
                acc = F.add(acc, a[i])
            out[i - 1] = acc
    return _fq_poly_strip(out)


def _fq_is_squarefree(F: ExactFiniteField, poly: list[int]) -> bool:
    p_s = _fq_poly_strip(poly)
    if len(p_s) <= 1:
        return False
    dp = _fq_poly_deriv(F, p_s)
    if not dp:
        return False
    return len(_fq_poly_gcd(F, p_s, dp)) == 1


def _validate_fq_poly_exact_deg(raw: Any, F: ExactFiniteField, exact_deg: int, ctx: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != exact_deg + 1:
        raise ValueError(f"{ctx}: expected polynomial of exact degree {exact_deg}")
    coeffs = [_require_int(c, f"{ctx}[{i}]") for i, c in enumerate(raw)]
    if any(not (0 <= c < F.size) for c in coeffs):
        raise ValueError(f"{ctx}: coefficient outside [0, {F.size - 1}]")
    if coeffs[-1] == 0:
        raise ValueError(f"{ctx}: leading coefficient is zero")
    return coeffs


def _validate_fq_poly_bounded(raw: Any, F: ExactFiniteField, max_deg: int, ctx: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) > max_deg + 1:
        raise ValueError(f"{ctx}: polynomial must be list of length <= {max_deg + 1}")
    coeffs = [_require_int(c, f"{ctx}[{i}]") for i, c in enumerate(raw)]
    if any(not (0 <= c < F.size) for c in coeffs):
        raise ValueError(f"{ctx}: coefficient outside [0, {F.size - 1}]")
    if coeffs and coeffs[-1] == 0:
        raise ValueError(f"{ctx}: polynomial must be canonical (no trailing zeros)")
    return coeffs


def _verify_semigroup_genus(generators: tuple[int, ...], expected_g: int, ctx: str) -> None:
    if expected_g < 0 or expected_g > MAX_CURVE_GENUS:
        raise ValueError(f"{ctx}: expected genus {expected_g} outside [0, {MAX_CURVE_GENUS}]")
    if not generators or any(not _is_int(v) or v < 1 for v in generators):
        raise ValueError(f"{ctx}: invalid semigroup generators {generators!r}")
    g_all = generators[0]
    for v in generators[1:]:
        g_all = math.gcd(g_all, v)
    if g_all != 1:
        raise ValueError(f"{ctx}: semigroup generators {generators} have gcd={g_all} != 1")
    m_min = min(generators)
    if m_min - 1 > expected_g:
        raise ValueError(f"{ctx}: semigroup {generators} has >= {m_min - 1} gaps > genus {expected_g}")
    limit = 2 * expected_g + m_min + 2
    in_h = [False] * (limit + 1)
    in_h[0] = True
    for s in range(limit + 1):
        if in_h[s]:
            for gv in generators:
                if s + gv <= limit:
                    in_h[s + gv] = True
    gaps = 0
    for s in range(1, limit + 1):
        if not in_h[s]:
            if s >= 2 * expected_g:
                raise ValueError(f"{ctx}: semigroup {generators} has gap {s} >= 2g={2 * expected_g}")
            gaps += 1
    if gaps != expected_g:
        raise ValueError(f"{ctx}: semigroup {generators} has {gaps} gaps != expected genus {expected_g}")


@functools.lru_cache(maxsize=256)
def _semigroup_elements(generators: tuple[int, ...], g: int, count: int) -> tuple[int, ...]:
    _verify_semigroup_genus(generators, g, "feng_rao")
    upper = max(2 * g + count + 4, 4 * g + 4)
    in_h = [False] * (upper + 1)
    in_h[0] = True
    for s in range(upper + 1):
        if in_h[s]:
            for gv in generators:
                if s + gv <= upper:
                    in_h[s + gv] = True
    elems = [s for s in range(upper + 1) if in_h[s]]
    if len(elems) < count:
        raise ValueError("Semigroup table underflow")
    return tuple(elems[:count])


def compute_feng_rao_order_bound(generators: tuple[int, ...], g: int, t: int) -> tuple[int, int]:
    """Exact Feng-Rao order bound d_ORD(t) and last pole rho(t) for C_Omega(D, rho(t) P_inf)."""
    if t < 1 or t > MAX_FENG_RAO_T:
        raise ValueError(f"Feng-Rao t={t} outside [1, {MAX_FENG_RAO_T}]")
    need = max(t + 2 * g + 2, 4 * g + 4)
    elems = _semigroup_elements(generators, g, need)
    rho_t = elems[t - 1]
    elem_set = set(elems)
    c_limit = max(rho_t + 2 * g + 2, 4 * g)
    # Build extended membership up to c_limit + 2
    ext_elems = _semigroup_elements(generators, g, c_limit + 4)
    ext_set = set(ext_elems)

    best_d = rho_t - (2 * g - 2) if rho_t >= 2 * g - 1 else 1
    d_min: int | None = None
    for ell in range(rho_t, c_limit + 1):
        target = ell + 1
        if target not in ext_set:
            continue
        nu = 0
        for a_val in ext_elems:
            if a_val > target:
                break
            if (target - a_val) in ext_set:
                nu += 1
        if d_min is None or nu < d_min:
            d_min = nu
    if d_min is None:
        d_min = max(1, best_d)
    return max(1, d_min, best_d), rho_t


def _validate_hyperelliptic_base(
    F: ExactFiniteField,
    spec: dict[str, Any],
    ctx: str,
) -> tuple[int, list[int], list[int]]:
    """Validate smooth odd-degree monic hyperelliptic base curve y^2 + h(x)*y = g(x), g0 in {1, 2}."""
    g0 = _require_int(spec["g0"], f"{ctx}.g0")
    if g0 not in (1, 2):
        raise ValueError(f"{ctx}.g0: expected 1 or 2, got {g0}")
    deg_g = 2 * g0 + 1
    g_coeffs = _validate_fq_poly_exact_deg(spec["g_coeffs"], F, deg_g, f"{ctx}.g_coeffs")
    if g_coeffs[-1] != 1:
        raise ValueError(f"{ctx}.g_coeffs: base curve polynomial g(x) must be monic")

    if F.p != 2:
        h_coeffs = _validate_fq_poly_bounded(spec["h_coeffs"], F, 0, f"{ctx}.h_coeffs")
        if h_coeffs:
            raise ValueError(f"{ctx}.h_coeffs: odd characteristic p={F.p} requires h_coeffs=[]")
        if not _fq_is_squarefree(F, g_coeffs):
            raise ValueError(f"{ctx}: base curve g(x) is NOT squarefree (singular)")
    else:
        h_coeffs = _validate_fq_poly_bounded(spec["h_coeffs"], F, g0, f"{ctx}.h_coeffs")
        if not h_coeffs:
            raise ValueError(f"{ctx}.h_coeffs: characteristic 2 requires non-empty h(x)")
        hp = _fq_poly_deriv(F, h_coeffs)
        gp = _fq_poly_deriv(F, g_coeffs)
        # Smoothness over bar{F}_q: gcd(h, h'^2 * g + g'^2) == 1
        disc = _fq_poly_add(
            F,
            _fq_poly_mul(F, _fq_poly_mul(F, hp, hp), g_coeffs),
            _fq_poly_mul(F, gp, gp),
        )
        if len(_fq_poly_gcd(F, h_coeffs, disc)) != 1:
            raise ValueError(f"{ctx}: char-2 hyperelliptic base curve is SINGULAR")
    return g0, h_coeffs, g_coeffs


def _norm_on_hyperelliptic(
    F: ExactFiniteField,
    A: list[int],
    B: list[int],
    h: list[int],
    g: list[int],
) -> list[int]:
    """Exact norm N_{H/P^1}(A(x) + B(x) y) = A^2 - A B h - B^2 g on y^2 + h(x) y = g(x)."""
    A2 = _fq_poly_mul(F, A, A)
    B2g = _fq_poly_mul(F, _fq_poly_mul(F, B, B), g)
    res = _fq_poly_sub(F, A2, B2g)
    if h:
        ABh = _fq_poly_mul(F, _fq_poly_mul(F, A, B), h)
        res = _fq_poly_sub(F, res, ABh)
    return res


def _apply_drop_pts_nullspace(
    F: ExactFiniteField,
    eval_rows: list[list[int]],
    drop_rows: list[list[int]],
    ctx: str,
) -> list[list[int]]:
    """Restrict basis span(eval_rows) to subspace vanishing at every drop_pt."""
    m_rows = len(eval_rows)
    n_dp = len(drop_rows[0]) if drop_rows else 0
    if n_dp == 0:
        return eval_rows
    # Solve sum_i c_i * drop_rows[i][j] == 0 for j = 0..n_dp-1
    cond_mat = [[drop_rows[i][j] for i in range(m_rows)] for j in range(n_dp)]
    if F.rank(cond_mat) != n_dp:
        raise ValueError(f"{ctx}: drop_pts evaluation matrix has rank < {n_dp} (dependent drop_pts)")
    ns = _fq_nullspace(F, cond_mat, m_rows)
    if len(ns) != m_rows - n_dp:
        raise ValueError(f"{ctx}: unexpected drop_pts nullspace dim {len(ns)} != {m_rows - n_dp}")
    n_pts = len(eval_rows[0])
    out: list[list[int]] = []
    for comb in ns:
        vec = [0] * n_pts
        for ci, erow in zip(comb, eval_rows):
            if ci:
                for j in range(n_pts):
                    if erow[j]:
                        vec[j] = F.add(vec[j], F.mul(ci, erow[j]))
        out.append(vec)
    return out


def _eval_tower_monomial(
    F: ExactFiniteField,
    pts: list[tuple[int, int, int]],
    i_x: int,
    e_y: int,
    j_z: int,
) -> list[int]:
    out: list[int] = []
    for x, y, z in pts:
        v = F.pow(x, i_x) if i_x else 1
        if e_y:
            v = F.mul(v, y)
        if j_z:
            v = F.mul(v, F.pow(z, j_z))
        out.append(v)
    return out


def _validate_hyp_kummer_spec_and_pts(
    F: ExactFiniteField,
    spec_raw: Any,
    pts_raw: Any,
    n_eval: int,
    ctx: str,
) -> dict[str, Any]:
    if not isinstance(spec_raw, dict) or set(spec_raw.keys()) != HYP_KUMMER_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid hyperelliptic_kummer keys")
    g0, h_coeffs, g_coeffs = _validate_hyperelliptic_base(F, spec_raw, f"{ctx}.curve_spec")
    a = _require_int(spec_raw["a"], f"{ctx}.curve_spec.a")
    if not (2 <= a <= MAX_COVER_DEG) or a % F.p == 0 or (F.size - 1) % a != 0:
        raise ValueError(f"{ctx}: invalid Kummer degree a={a} for F_{F.size}")

    A_coeffs = _validate_fq_poly_bounded(spec_raw["A_coeffs"], F, MAX_POLY_DEG // 2, f"{ctx}.A_coeffs")
    B_coeffs = _validate_fq_poly_bounded(spec_raw["B_coeffs"], F, MAX_POLY_DEG // 2, f"{ctx}.B_coeffs")
    if not B_coeffs:
        raise ValueError(f"{ctx}: B_coeffs must be non-empty for squarefree norm on hyperelliptic base")

    po_A = 2 * (len(A_coeffs) - 1) if A_coeffs else -1
    po_B = 2 * (len(B_coeffs) - 1) + (2 * g0 + 1)
    m_pole = max(po_A, po_B)
    if not (2 <= m_pole <= MAX_POLY_DEG):
        raise ValueError(f"{ctx}: pole order m_pole={m_pole} outside [2, {MAX_POLY_DEG}]")
    c_lead = A_coeffs[-1] if po_A > po_B else B_coeffs[-1]

    # Exact squarefree norm check: guarantees all m_pole finite zeros are simple -> smooth & geom. irreducible!
    N_poly = _norm_on_hyperelliptic(F, A_coeffs, B_coeffs, h_coeffs, g_coeffs)
    if len(N_poly) - 1 != m_pole:
        raise ValueError(f"{ctx}: norm degree {len(N_poly) - 1} != m_pole={m_pole}")
    if not _fq_is_squarefree(F, N_poly):
        raise ValueError(f"{ctx}: norm N_{{H/P^1}}(A + B y) is NOT squarefree")

    r_inf = math.gcd(a, m_pole)
    e_inf = a // r_inf
    c_step = m_pole // r_inf
    num_g = a * (2 * g0 - 2) + m_pole * (a - 1) + (a - r_inf)
    if num_g % 2 != 0:
        raise RuntimeError(f"{ctx}: Riemann-Hurwitz parity failure")
    g = 1 + num_g // 2
    if not (1 <= g <= MAX_CURVE_GENUS):
        raise ValueError(f"{ctx}: genus g={g} outside [1, {MAX_CURVE_GENUS}]")

    inf_rational = (F.pow(c_lead, (F.size - 1) // r_inf) == 1)
    z_roots = sorted([u for u in range(1, F.size) if F.pow(u, r_inf) == c_lead]) if inf_rational else []
    if inf_rational and len(z_roots) != r_inf:
        raise RuntimeError(f"{ctx}: expected {r_inf} infinite roots, got {len(z_roots)}")

    inf_count = _require_int(spec_raw["inf_count"], f"{ctx}.curve_spec.inf_count")
    if inf_count < 0 or inf_count > r_inf:
        raise ValueError(f"{ctx}: inf_count={inf_count} outside [0, r_inf={r_inf}]")
    if inf_count > 0 and not inf_rational:
        raise ValueError(f"{ctx}: inf_count={inf_count} > 0 requires rational infinite places")

    n_aff = n_eval - inf_count
    if n_aff < 1:
        raise ValueError(f"{ctx}: require at least 1 affine evaluation point")
    if not isinstance(pts_raw, list) or len(pts_raw) != n_aff:
        raise ValueError(f"{ctx}: pts must have length n_aff={n_aff}")

    pts: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 3:
            raise ValueError(f"{ctx}.pts[{idx}]: expected [x, y, z]")
        xv = _require_int(pt[0], f"{ctx}.pts[{idx}][0]")
        yv = _require_int(pt[1], f"{ctx}.pts[{idx}][1]")
        zv = _require_int(pt[2], f"{ctx}.pts[{idx}][2]")
        if not (0 <= xv < F.size and 0 <= yv < F.size and 0 <= zv < F.size):
            raise ValueError(f"{ctx}.pts[{idx}]: coordinate outside F_{F.size}")
        lhs_h = F.add(F.mul(yv, yv), F.mul(F.eval_poly(h_coeffs, xv), yv)) if h_coeffs else F.mul(yv, yv)
        if lhs_h != F.eval_poly(g_coeffs, xv):
            raise ValueError(f"{ctx}.pts[{idx}]: ({xv},{yv}) does not lie on base hyperelliptic curve")
        rhs_z = F.add(F.eval_poly(A_coeffs, xv), F.mul(F.eval_poly(B_coeffs, xv), yv))
        if F.pow(zv, a) != rhs_z:
            raise ValueError(f"{ctx}.pts[{idx}]: ({xv},{yv},{zv}) does not satisfy z^a = A(x) + B(x)*y")
        tpt = (xv, yv, zv)
        if tpt in seen:
            raise ValueError(f"{ctx}.pts[{idx}]: duplicate affine point {tpt}")
        seen.add(tpt)
        pts.append(tpt)

    return {
        "g0": g0,
        "h_coeffs": h_coeffs,
        "g_coeffs": g_coeffs,
        "a": a,
        "A_coeffs": A_coeffs,
        "B_coeffs": B_coeffs,
        "m_pole": m_pole,
        "r_inf": r_inf,
        "e_inf": e_inf,
        "c_step": c_step,
        "g": g,
        "inf_rational": inf_rational,
        "z_roots": z_roots,
        "inf_count": inf_count,
        "pts": pts,
        "pts_set": seen,
    }


def _validate_tower_drop_pts(
    F: ExactFiniteField,
    info: dict[str, Any],
    raw: Any,
    is_as: bool,
    ctx: str,
) -> list[tuple[int, int, int]]:
    if not isinstance(raw, list) or len(raw) > MAX_DROP_PTS:
        raise ValueError(f"{ctx}.drop_pts: must be list of length <= {MAX_DROP_PTS}")
    h_coeffs = info["h_coeffs"]
    g_coeffs = info["g_coeffs"]
    A_coeffs = info["A_coeffs"]
    B_coeffs = info["B_coeffs"]
    pts_set: set[tuple[int, int, int]] = info["pts_set"]
    out: list[tuple[int, int, int]] = []
    seen_dp: set[tuple[int, int, int]] = set()
    for idx, pt in enumerate(raw):
        if not isinstance(pt, list) or len(pt) != 3:
            raise ValueError(f"{ctx}.drop_pts[{idx}]: expected [x, y, z]")
        xv = _require_int(pt[0], f"{ctx}.drop_pts[{idx}][0]")
        yv = _require_int(pt[1], f"{ctx}.drop_pts[{idx}][1]")
        zv = _require_int(pt[2], f"{ctx}.drop_pts[{idx}][2]")
        if not (0 <= xv < F.size and 0 <= yv < F.size and 0 <= zv < F.size):
            raise ValueError(f"{ctx}.drop_pts[{idx}]: coordinate outside F_{F.size}")
        lhs_h = F.add(F.mul(yv, yv), F.mul(F.eval_poly(h_coeffs, xv), yv)) if h_coeffs else F.mul(yv, yv)
        if lhs_h != F.eval_poly(g_coeffs, xv):
            raise ValueError(f"{ctx}.drop_pts[{idx}]: not on base hyperelliptic curve")
        rhs_f = F.add(F.eval_poly(A_coeffs, xv), F.mul(F.eval_poly(B_coeffs, xv), yv))
        if is_as:
            q0 = info["q0"]
            if F.sub(F.pow(zv, q0), zv) != rhs_f:
                raise ValueError(f"{ctx}.drop_pts[{idx}]: not on Artin-Schreier cover")
        else:
            a = info["a"]
            if F.pow(zv, a) != rhs_f:
                raise ValueError(f"{ctx}.drop_pts[{idx}]: not on Kummer cover")
        tpt = (xv, yv, zv)
        if tpt in pts_set or tpt in seen_dp:
            raise ValueError(f"{ctx}.drop_pts[{idx}]: point {tpt} collides with evaluation or earlier drop_pt")
        seen_dp.add(tpt)
        out.append(tpt)
    return out


def _enumerate_tower_monomials(
    g0: int,
    deg_z: int,
    e_inf: int,
    c_step: int,
    M: int,
) -> list[tuple[int, int, int, int]]:
    """Enumerate all (pole_order, i_x, e_y, j_z) in L(M D_inf) with e_y in {0,1}, 0 <= j_z < deg_z."""
    y_w = (2 * g0 + 1) * e_inf
    x_w = 2 * e_inf
    out: list[tuple[int, int, int, int]] = []
    for j_z in range(deg_z):
        bp = j_z * c_step
        if bp > M:
            continue
        for e_y in (0, 1):
            base = bp + e_y * y_w
            if base > M:
                continue
            max_i = (M - base) // x_w
            for i_x in range(max_i + 1):
                out.append((base + i_x * x_w, i_x, e_y, j_z))
    out.sort()
    return out


def _build_hyp_kummer_rows(
    F: ExactFiniteField,
    info: dict[str, Any],
    div_spec: Any,
    ctx: str,
) -> tuple[list[list[int]], int, int]:
    """Build exact evaluation matrix for L(G) on a smooth hyperelliptic-base Kummer cover."""
    g0, a = info["g0"], info["a"]
    r_inf, e_inf, c_step, g = info["r_inf"], info["e_inf"], info["c_step"], info["g"]
    inf_count = info["inf_count"]
    z_roots: list[int] = info["z_roots"]
    pts: list[tuple[int, int, int]] = info["pts"]
    n_aff = len(pts)

    if inf_count == 0:
        if not isinstance(div_spec, dict) or set(div_spec.keys()) != AFF_DIV_KEYS:
            raise ValueError(f"{ctx}: affine divisor requires keys {sorted(AFF_DIV_KEYS)}")
        M = _require_int(div_spec["M"], f"{ctx}.M")
        r_drop = _require_int(div_spec["drop_inf"], f"{ctx}.drop_inf")
        drop_pts = _validate_tower_drop_pts(F, info, div_spec["drop_pts"], False, ctx)
        n_dp = len(drop_pts)

        if M < 0 or M > MAX_FENG_RAO_T + 2 * MAX_CURVE_GENUS or not (0 <= r_drop < r_inf):
            raise ValueError(f"{ctx}: invalid M={M}, drop_inf={r_drop} for r_inf={r_inf}")
        if M == 0 and not (r_inf == 1 and r_drop == 0 and n_dp == 0):
            raise ValueError(f"{ctx}: M=0 only allowed when r_inf==1, drop_inf==0, drop_pts==[]")
        if r_drop > 0 and not info["inf_rational"]:
            raise ValueError(f"{ctx}: drop_inf={r_drop} > 0 requires rational infinite places")

        deg_G = r_inf * M - r_drop - n_dp
        if deg_G > n_aff + g - 2:
            raise ValueError(f"{ctx}: deg(G)={deg_G} exceeds n_aff + g - 2 = {n_aff + g - 2}")

        if r_inf == 1 and r_drop == 0 and n_dp == 0:
            gens_raw = tuple(sorted({2 * e_inf, (2 * g0 + 1) * e_inf, c_step}))
            _verify_semigroup_genus(gens_raw, g, f"{ctx}.semigroup")
            mons = _enumerate_tower_monomials(g0, a, e_inf, c_step, M)
            t_dim = len(mons)
            if t_dim < 1:
                raise ValueError(f"{ctx}: empty L(M P_inf) for M={M}")
            if M >= 2 * g - 1 and t_dim != M + 1 - g:
                raise ValueError(f"{ctx}: basis dim {t_dim} != M+1-g={M + 1 - g}")
            d_ord, rho_last = compute_feng_rao_order_bound(gens_raw, g, t_dim)
            if mons[-1][0] != rho_last:
                raise ValueError(f"{ctx}: top pole {mons[-1][0]} != rho(t)={rho_last}")
            rows = [_eval_tower_monomial(F, pts, ix, ey, jz) for _, ix, ey, jz in mons]
            return rows, t_dim, max(d_ord, rho_last - (2 * g - 2))

        if deg_G < 2 * g - 1:
            raise ValueError(f"{ctx}: Goppa bound requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")

        all_mons = _enumerate_tower_monomials(g0, a, e_inf, c_step, M)
        exp_e_dim = r_inf * M + 1 - g
        if len(all_mons) != exp_e_dim:
            raise ValueError(f"{ctx}: L(M D_inf) dim {len(all_mons)} != {exp_e_dim}")

        all_eval_pts = pts + drop_pts
        if r_drop == 0:
            combined_rows = [_eval_tower_monomial(F, all_eval_pts, ix, ey, jz) for _, ix, ey, jz in all_mons]
        else:
            lower_mons = [m for m in all_mons if m[0] < M]
            top_mons = [m for m in all_mons if m[0] == M]
            n_top = len(top_mons)
            if n_top < r_drop:
                raise ValueError(f"{ctx}: drop_inf={r_drop} exceeds top-pole monomials ({n_top}) at M={M}")
            j_rem = top_mons[0][3] % e_inf
            k_list: list[int] = []
            for _, _, _, jz in top_mons:
                if jz % e_inf != j_rem:
                    raise RuntimeError(f"{ctx}: top-pole congruence mismatch")
                k_list.append(jz // e_inf)
            cond_mat = [[F.pow(zr, kz) for kz in k_list] for zr in z_roots[:r_drop]]
            if F.rank(cond_mat) != r_drop:
                raise ValueError(f"{ctx}: leading-value Vandermonde rank < {r_drop}")
            ns_top = _fq_nullspace(F, cond_mat, n_top)
            if len(ns_top) != n_top - r_drop:
                raise ValueError(f"{ctx}: unexpected top nullspace dim {len(ns_top)} != {n_top - r_drop}")
            combined_rows = [_eval_tower_monomial(F, all_eval_pts, ix, ey, jz) for _, ix, ey, jz in lower_mons]
            top_evals = [_eval_tower_monomial(F, all_eval_pts, ix, ey, jz) for _, ix, ey, jz in top_mons]
            n_all = len(all_eval_pts)
            for comb in ns_top:
                vec = [0] * n_all
                for ci, te in zip(comb, top_evals):
                    if ci:
                        for idx in range(n_all):
                            if te[idx]:
                                vec[idx] = F.add(vec[idx], F.mul(ci, te[idx]))
                combined_rows.append(vec)

        if n_dp > 0:
            pts_rows = [row[:n_aff] for row in combined_rows]
            drop_rows = [row[n_aff:] for row in combined_rows]
            final_rows = _apply_drop_pts_nullspace(F, pts_rows, drop_rows, ctx)
        else:
            final_rows = combined_rows

        expected_t = deg_G + 1 - g
        if len(final_rows) != expected_t:
            raise ValueError(f"{ctx}: final basis dim {len(final_rows)} != deg(G)+1-g={expected_t}")
        return final_rows, expected_t, deg_G - (2 * g - 2)

    # Projective Kummer over hyperelliptic (inf_count >= 1) via root-free monic P_x + optional drop_pts
    if not isinstance(div_spec, dict) or set(div_spec.keys()) != PROJ_DIV_KEYS:
        raise ValueError(f"{ctx}: projective divisor requires keys {sorted(PROJ_DIV_KEYS)}")
    m_deg = _require_int(div_spec["m_deg"], f"{ctx}.m_deg")
    if m_deg < 1 or m_deg > MAX_FENG_RAO_T:
        raise ValueError(f"{ctx}: invalid m_deg={m_deg}")
    drop_pts = _validate_tower_drop_pts(F, info, div_spec["drop_pts"], False, ctx)
    n_dp = len(drop_pts)

    M = 2 * m_deg * e_inf
    deg_G = 2 * m_deg * a - n_dp
    if deg_G < 2 * g - 1:
        raise ValueError(f"{ctx}: projective Goppa requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")
    if deg_G > n_aff + inf_count + g - 2:
        raise ValueError(f"{ctx}: projective deg(G)={deg_G} exceeds n_tot + g - 2 = {n_aff + inf_count + g - 2}")

    P_x = _validate_fq_poly_exact_deg(div_spec["P_x"], F, m_deg, f"{ctx}.P_x")
    if P_x[-1] != 1:
        raise ValueError(f"{ctx}.P_x: must be monic over F_{F.size}")
    for x_val in range(F.size):
        if F.eval_poly(P_x, x_val) == 0:
            raise ValueError(f"{ctx}.P_x: divisor polynomial has root x={x_val} in F_{F.size}")

    mons_p = _enumerate_tower_monomials(g0, a, e_inf, c_step, M)
    exp_base_t = 2 * m_deg * a + 1 - g
    if len(mons_p) != exp_base_t:
        raise ValueError(f"{ctx}: projective base dim {len(mons_p)} != {exp_base_t}")

    px_inv_pts = [F.inv(F.eval_poly(P_x, x)) for (x, _, _) in pts]
    px_inv_dp = [F.inv(F.eval_poly(P_x, x)) for (x, _, _) in drop_pts]
    z_slice = z_roots[:inf_count]

    base_rows_p: list[list[int]] = []
    drop_rows_p: list[list[int]] = []
    for po, ix, ey, jz in mons_p:
        aff_vals = _eval_tower_monomial(F, pts, ix, ey, jz)
        row = [F.mul(aff_vals[idx], px_inv_pts[idx]) for idx in range(n_aff)]
        if po < M:
            row.extend([0] * inf_count)
        else:
            if jz % e_inf != 0:
                raise RuntimeError(f"{ctx}: projective top-pole congruence failure")
            kz = jz // e_inf
            for zr in z_slice:
                row.append(F.pow(zr, kz))
        base_rows_p.append(row)
        if n_dp > 0:
            dp_vals = _eval_tower_monomial(F, drop_pts, ix, ey, jz)
            drop_rows_p.append([F.mul(dp_vals[idx], px_inv_dp[idx]) for idx in range(n_dp)])

    final_rows_p = _apply_drop_pts_nullspace(F, base_rows_p, drop_rows_p, ctx) if n_dp > 0 else base_rows_p
    expected_t = deg_G + 1 - g
    if len(final_rows_p) != expected_t:
        raise ValueError(f"{ctx}: projective final dim {len(final_rows_p)} != deg(G)+1-g={expected_t}")
    return final_rows_p, expected_t, deg_G - (2 * g - 2)


def _validate_hyp_as_spec_and_pts(
    F: ExactFiniteField,
    spec_raw: Any,
    pts_raw: Any,
    n_eval: int,
    ctx: str,
) -> dict[str, Any]:
    if not isinstance(spec_raw, dict) or set(spec_raw.keys()) != HYP_AS_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid hyperelliptic_as keys")
    if F.deg < 2:
        raise ValueError(f"{ctx}: hyperelliptic Artin-Schreier requires composite field F_{F.size}")
    g0, h_coeffs, g_coeffs = _validate_hyperelliptic_base(F, spec_raw, f"{ctx}.curve_spec")

    q0 = _require_int(spec_raw["q0"], f"{ctx}.curve_spec.q0")
    if not (2 <= q0 <= MAX_COVER_DEG):
        raise ValueError(f"{ctx}: q0={q0} outside [2, {MAX_COVER_DEG}]")
    # Verify q0 = p^s with 1 <= s < F.deg and s | F.deg (so F_{q0} is a proper subfield of F_q)
    s_exp = 0
    tmp = q0
    while tmp % F.p == 0:
        tmp //= F.p
        s_exp += 1
    if tmp != 1 or s_exp < 1 or s_exp >= F.deg or F.deg % s_exp != 0:
        raise ValueError(f"{ctx}: q0={q0} is not a proper subfield power p^s (s | {F.deg}) of F_{F.size}")

    A_coeffs = _validate_fq_poly_bounded(spec_raw["A_coeffs"], F, MAX_POLY_DEG // 2, f"{ctx}.A_coeffs")
    B_coeffs = _validate_fq_poly_bounded(spec_raw["B_coeffs"], F, MAX_POLY_DEG // 2, f"{ctx}.B_coeffs")
    if not A_coeffs and not B_coeffs:
        raise ValueError(f"{ctx}: f(x, y) cannot be identically zero")

    po_A = 2 * (len(A_coeffs) - 1) if A_coeffs else -1
    po_B = (2 * (len(B_coeffs) - 1) + (2 * g0 + 1)) if B_coeffs else -1
    m_pole = max(po_A, po_B)
    if not (1 <= m_pole <= MAX_POLY_DEG) or m_pole % F.p == 0:
        raise ValueError(f"{ctx}: AS pole order m_pole={m_pole} must be in [1, {MAX_POLY_DEG}] and coprime to p={F.p}")

    num_g = q0 * (2 * g0 - 2) + (q0 - 1) * (m_pole + 1)
    if num_g % 2 != 0:
        raise RuntimeError(f"{ctx}: Artin-Schreier Riemann-Hurwitz parity failure")
    g = 1 + num_g // 2
    if not (1 <= g <= MAX_CURVE_GENUS):
        raise ValueError(f"{ctx}: genus g={g} outside [1, {MAX_CURVE_GENUS}]")

    inf_count = _require_int(spec_raw["inf_count"], f"{ctx}.curve_spec.inf_count")
    if inf_count not in (0, 1):
        raise ValueError(f"{ctx}: hyperelliptic_as has unique infinite place; inf_count must be 0 or 1")

    n_aff = n_eval - inf_count
    if n_aff < 1:
        raise ValueError(f"{ctx}: require at least 1 affine evaluation point")
    if not isinstance(pts_raw, list) or len(pts_raw) != n_aff:
        raise ValueError(f"{ctx}: pts must have length n_aff={n_aff}")

    pts: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 3:
            raise ValueError(f"{ctx}.pts[{idx}]: expected [x, y, z]")
        xv = _require_int(pt[0], f"{ctx}.pts[{idx}][0]")
        yv = _require_int(pt[1], f"{ctx}.pts[{idx}][1]")
        zv = _require_int(pt[2], f"{ctx}.pts[{idx}][2]")
        if not (0 <= xv < F.size and 0 <= yv < F.size and 0 <= zv < F.size):
            raise ValueError(f"{ctx}.pts[{idx}]: coordinate outside F_{F.size}")
        lhs_h = F.add(F.mul(yv, yv), F.mul(F.eval_poly(h_coeffs, xv), yv)) if h_coeffs else F.mul(yv, yv)
        if lhs_h != F.eval_poly(g_coeffs, xv):
            raise ValueError(f"{ctx}.pts[{idx}]: ({xv},{yv}) not on base hyperelliptic curve")
        rhs_f = F.add(F.eval_poly(A_coeffs, xv), F.mul(F.eval_poly(B_coeffs, xv), yv))
        if F.sub(F.pow(zv, q0), zv) != rhs_f:
            raise ValueError(f"{ctx}.pts[{idx}]: ({xv},{yv},{zv}) does not satisfy z^q0 - z = A(x) + B(x)*y")
        tpt = (xv, yv, zv)
        if tpt in seen:
            raise ValueError(f"{ctx}.pts[{idx}]: duplicate affine point {tpt}")
        seen.add(tpt)
        pts.append(tpt)

    return {
        "g0": g0,
        "h_coeffs": h_coeffs,
        "g_coeffs": g_coeffs,
        "q0": q0,
        "A_coeffs": A_coeffs,
        "B_coeffs": B_coeffs,
        "m_pole": m_pole,
        "g": g,
        "inf_count": inf_count,
        "pts": pts,
        "pts_set": seen,
    }


def _build_hyp_as_rows(
    F: ExactFiniteField,
    info: dict[str, Any],
    div_spec: Any,
    ctx: str,
) -> tuple[list[list[int]], int, int]:
    """Build exact evaluation matrix for L(G) on a smooth hyperelliptic-base Artin-Schreier cover."""
    g0, q0, m_pole, g = info["g0"], info["q0"], info["m_pole"], info["g"]
    inf_count = info["inf_count"]
    pts: list[tuple[int, int, int]] = info["pts"]
    n_aff = len(pts)

    if inf_count == 0:
        if not isinstance(div_spec, dict) or set(div_spec.keys()) != AFF_DIV_KEYS:
            raise ValueError(f"{ctx}: affine divisor requires keys {sorted(AFF_DIV_KEYS)}")
        M = _require_int(div_spec["M"], f"{ctx}.M")
        r_drop = _require_int(div_spec["drop_inf"], f"{ctx}.drop_inf")
        if r_drop != 0:
            raise ValueError(f"{ctx}: hyperelliptic_as has r_inf==1, so drop_inf must be 0")
        drop_pts = _validate_tower_drop_pts(F, info, div_spec["drop_pts"], True, ctx)
        n_dp = len(drop_pts)

        if M < 0 or M > MAX_FENG_RAO_T + 2 * MAX_CURVE_GENUS:
            raise ValueError(f"{ctx}: invalid M={M}")
        if M == 0 and n_dp != 0:
            raise ValueError(f"{ctx}: M=0 requires drop_pts=[]")
        deg_G = M - n_dp
        if deg_G > n_aff + g - 2:
            raise ValueError(f"{ctx}: deg(G)={deg_G} exceeds n_aff + g - 2 = {n_aff + g - 2}")

        gens_raw = tuple(sorted({2 * q0, (2 * g0 + 1) * q0, m_pole}))
        _verify_semigroup_genus(gens_raw, g, f"{ctx}.semigroup")
        mons = _enumerate_tower_monomials(g0, q0, q0, m_pole, M)

        if n_dp == 0:
            t_dim = len(mons)
            if t_dim < 1:
                raise ValueError(f"{ctx}: empty L(M P_inf) for M={M}")
            if M >= 2 * g - 1 and t_dim != M + 1 - g:
                raise ValueError(f"{ctx}: basis dim {t_dim} != M+1-g={M + 1 - g}")
            d_ord, rho_last = compute_feng_rao_order_bound(gens_raw, g, t_dim)
            if mons[-1][0] != rho_last:
                raise ValueError(f"{ctx}: top pole {mons[-1][0]} != rho(t)={rho_last}")
            rows = [_eval_tower_monomial(F, pts, ix, ey, jz) for _, ix, ey, jz in mons]
            return rows, t_dim, max(d_ord, rho_last - (2 * g - 2))

        if deg_G < 2 * g - 1:
            raise ValueError(f"{ctx}: Goppa bound requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")
        if len(mons) != M + 1 - g:
            raise ValueError(f"{ctx}: L(M P_inf) dim {len(mons)} != M+1-g={M + 1 - g}")
        all_eval_pts = pts + drop_pts
        comb_rows = [_eval_tower_monomial(F, all_eval_pts, ix, ey, jz) for _, ix, ey, jz in mons]
        pts_rows = [row[:n_aff] for row in comb_rows]
        drop_rows = [row[n_aff:] for row in comb_rows]
        final_rows = _apply_drop_pts_nullspace(F, pts_rows, drop_rows, ctx)
        expected_t = deg_G + 1 - g
        if len(final_rows) != expected_t:
            raise ValueError(f"{ctx}: final basis dim {len(final_rows)} != {expected_t}")
        return final_rows, expected_t, deg_G - (2 * g - 2)

    # Projective hyperelliptic_as (inf_count == 1) via root-free monic P_x + optional drop_pts
    if not isinstance(div_spec, dict) or set(div_spec.keys()) != PROJ_DIV_KEYS:
        raise ValueError(f"{ctx}: projective divisor requires keys {sorted(PROJ_DIV_KEYS)}")
    m_deg = _require_int(div_spec["m_deg"], f"{ctx}.m_deg")
    if m_deg < 1 or m_deg > MAX_FENG_RAO_T:
        raise ValueError(f"{ctx}: invalid m_deg={m_deg}")
    drop_pts = _validate_tower_drop_pts(F, info, div_spec["drop_pts"], True, ctx)
    n_dp = len(drop_pts)

    M = 2 * m_deg * q0
    deg_G = M - n_dp
    if deg_G < 2 * g - 1:
        raise ValueError(f"{ctx}: projective Goppa requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")
    if deg_G > n_aff + 1 + g - 2:
        raise ValueError(f"{ctx}: projective deg(G)={deg_G} exceeds n_tot + g - 2 = {n_aff + 1 + g - 2}")

    P_x = _validate_fq_poly_exact_deg(div_spec["P_x"], F, m_deg, f"{ctx}.P_x")
    if P_x[-1] != 1:
        raise ValueError(f"{ctx}.P_x: must be monic over F_{F.size}")
    for x_val in range(F.size):
        if F.eval_poly(P_x, x_val) == 0:
            raise ValueError(f"{ctx}.P_x: divisor polynomial has root x={x_val} in F_{F.size}")

    gens_raw = tuple(sorted({2 * q0, (2 * g0 + 1) * q0, m_pole}))
    _verify_semigroup_genus(gens_raw, g, f"{ctx}.semigroup")
    mons_p = _enumerate_tower_monomials(g0, q0, q0, m_pole, M)
    if len(mons_p) != M + 1 - g:
        raise ValueError(f"{ctx}: projective base dim {len(mons_p)} != {M + 1 - g}")

    px_inv_pts = [F.inv(F.eval_poly(P_x, x)) for (x, _, _) in pts]
    px_inv_dp = [F.inv(F.eval_poly(P_x, x)) for (x, _, _) in drop_pts]

    base_rows_p: list[list[int]] = []
    drop_rows_p: list[list[int]] = []
    top_count = 0
    for po, ix, ey, jz in mons_p:
        aff_vals = _eval_tower_monomial(F, pts, ix, ey, jz)
        row = [F.mul(aff_vals[idx], px_inv_pts[idx]) for idx in range(n_aff)]
        if po < M:
            row.append(0)
        else:
            if ix != m_deg or ey != 0 or jz != 0:
                raise RuntimeError(f"{ctx}: unexpected top-pole monomial ({ix},{ey},{jz}) at M={M}")
            top_count += 1
            row.append(1)
        base_rows_p.append(row)
        if n_dp > 0:
            dp_vals = _eval_tower_monomial(F, drop_pts, ix, ey, jz)
            drop_rows_p.append([F.mul(dp_vals[idx], px_inv_dp[idx]) for idx in range(n_dp)])
    if top_count != 1:
        raise RuntimeError(f"{ctx}: expected unique top-pole monomial x^{m_deg}, got {top_count}")

    final_rows_p = _apply_drop_pts_nullspace(F, base_rows_p, drop_rows_p, ctx) if n_dp > 0 else base_rows_p
    expected_t = deg_G + 1 - g
    if len(final_rows_p) != expected_t:
        raise ValueError(f"{ctx}: projective final dim {len(final_rows_p)} != {expected_t}")
    return final_rows_p, expected_t, deg_G - (2 * g - 2)


def _validate_weighted_kummer_point(
    F: ExactFiniteField,
    raw_pt: Any,
    polys: list[list[int]],
    exps: list[int],
    g_ks: list[int],
    a: int,
    c: int,
    r_inf: int,
    *,
    allow_inf: bool,
    ctx: str,
) -> tuple[int, ...]:
    """Validate one F_q-rational place on y^a = c * prod f_k(x)^{e_k}:
      - [0, x, y]          unramified finite point (all f_k(x) != 0, y^a == c * prod f_k(x)^{e_k})
      - [1, x, k0, zeta]   ramified finite point above f_{k0}(x)==0 (zeta^{g_{k0}} == c * prod_{l!=k0} f_l(x)^{e_l})
      - [2, eta]           infinite place above P_inf (allow_inf only, eta^{r_inf} == c)
    """
    if not isinstance(raw_pt, list) or not raw_pt:
        raise ValueError(f"{ctx}: point must be a non-empty list")
    tag = _require_int(raw_pt[0], f"{ctx}[0]")
    r_fac = len(polys)
    if tag == 0:
        if len(raw_pt) != 3:
            raise ValueError(f"{ctx}: unramified point requires [0, x, y]")
        xv = _require_int(raw_pt[1], f"{ctx}[1]")
        yv = _require_int(raw_pt[2], f"{ctx}[2]")
        if not (0 <= xv < F.size and 1 <= yv < F.size):
            raise ValueError(f"{ctx}: coordinates out of range")
        rhs = c
        for k in range(r_fac):
            fv = F.eval_poly(polys[k], xv)
            if fv == 0:
                raise ValueError(f"{ctx}: tag-0 point at x={xv} vanishes on factor {k}")
            rhs = F.mul(rhs, F.pow(fv, exps[k]))
        if F.pow(yv, a) != rhs:
            raise ValueError(f"{ctx}: ({xv}, {yv}) does not satisfy y^{a} = c * prod f_k(x)^e_k")
        return (0, xv, yv)
    if tag == 1:
        if len(raw_pt) != 4:
            raise ValueError(f"{ctx}: ramified point requires [1, x, k0, zeta]")
        xv = _require_int(raw_pt[1], f"{ctx}[1]")
        k0 = _require_int(raw_pt[2], f"{ctx}[2]")
        zeta = _require_int(raw_pt[3], f"{ctx}[3]")
        if not (0 <= xv < F.size and 0 <= k0 < r_fac and 1 <= zeta < F.size):
            raise ValueError(f"{ctx}: ramified point coordinates out of range")
        if F.eval_poly(polys[k0], xv) != 0:
            raise ValueError(f"{ctx}: tag-1 point x={xv} is NOT a root of factor {k0}")
        rhs = c
        for l_idx in range(r_fac):
            if l_idx == k0:
                continue
            fv = F.eval_poly(polys[l_idx], xv)
            if fv == 0:
                raise ValueError(f"{ctx}: x={xv} vanishes on multiple factors ({k0}, {l_idx})")
            rhs = F.mul(rhs, F.pow(fv, exps[l_idx]))
        if F.pow(zeta, g_ks[k0]) != rhs:
            raise ValueError(f"{ctx}: zeta={zeta} fails zeta^{g_ks[k0]} == c * prod_{{l!=k0}} f_l(x)^e_l")
        return (1, xv, k0, zeta)
    if tag == 2:
        if not allow_inf:
            raise ValueError(f"{ctx}: infinity point [2, eta] not allowed here")
        if len(raw_pt) != 2:
            raise ValueError(f"{ctx}: infinity point requires [2, eta]")
        eta = _require_int(raw_pt[1], f"{ctx}[1]")
        if not (1 <= eta < F.size):
            raise ValueError(f"{ctx}: eta={eta} outside [1, {F.size - 1}]")
        if F.pow(eta, r_inf) != c:
            raise ValueError(f"{ctx}: eta={eta} fails eta^{r_inf} == c={c}")
        return (2, eta)
    raise ValueError(f"{ctx}: unknown point tag {tag}")


def _validate_weighted_kummer_spec_and_pts(
    F: ExactFiniteField,
    spec_raw: Any,
    pts_raw: Any,
    n_eval: int,
    ctx: str,
) -> dict[str, Any]:
    if not isinstance(spec_raw, dict) or set(spec_raw.keys()) != WEIGHTED_KUMMER_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid weighted_kummer keys")
    a = _require_int(spec_raw["a"], f"{ctx}.curve_spec.a")
    if not (2 <= a <= min(MAX_WEIGHTED_KUMMER_A, F.size - 1)) or (F.size - 1) % a != 0:
        raise ValueError(f"{ctx}: Kummer exponent a={a} must divide q-1={F.size - 1} in [2, {MAX_WEIGHTED_KUMMER_A}]")
    c = _require_int(spec_raw["c"], f"{ctx}.curve_spec.c")
    if not (1 <= c < F.size):
        raise ValueError(f"{ctx}: c={c} must be nonzero in F_{F.size}")

    raw_factors = spec_raw["factors"]
    if not isinstance(raw_factors, list) or not (1 <= len(raw_factors) <= MAX_WEIGHTED_KUMMER_FACTORS):
        raise ValueError(f"{ctx}: factors must be list of 1..{MAX_WEIGHTED_KUMMER_FACTORS} items")

    polys: list[list[int]] = []
    degs: list[int] = []
    exps: list[int] = []
    g_ks: list[int] = []
    for k_idx, item in enumerate(raw_factors):
        if not isinstance(item, dict) or set(item.keys()) != WEIGHTED_KUMMER_FACTOR_KEYS:
            raise ValueError(f"{ctx}.factors[{k_idx}]: invalid factor keys")
        poly = _validate_fq_poly_bounded(item["poly"], F, MAX_POLY_DEG, f"{ctx}.factors[{k_idx}].poly")
        if len(poly) < 2 or poly[-1] != 1:
            raise ValueError(f"{ctx}.factors[{k_idx}].poly: must be monic of degree >= 1")
        if not _fq_is_squarefree(F, poly):
            raise ValueError(f"{ctx}.factors[{k_idx}].poly: must be squarefree over F_{F.size}")
        ek = _require_int(item["e"], f"{ctx}.factors[{k_idx}].e")
        if not (1 <= ek < a):
            raise ValueError(f"{ctx}.factors[{k_idx}].e: exponent {ek} outside [1, {a - 1}]")
        polys.append(poly)
        degs.append(len(poly) - 1)
        exps.append(ek)
        g_ks.append(math.gcd(a, ek))

    # Pairwise coprimality of factors
    r_fac = len(polys)
    for i_idx in range(r_fac):
        for j_idx in range(i_idx + 1, r_fac):
            if len(_fq_poly_gcd(F, polys[i_idx], polys[j_idx])) != 1:
                raise ValueError(f"{ctx}: factors[{i_idx}] and factors[{j_idx}] are NOT coprime")

    # Absolute irreducibility: gcd(a, e_1, ..., e_r) == 1 (Stichtenoth Prop. 3.7.3)
    g_irred = a
    for ek in exps:
        g_irred = math.gcd(g_irred, ek)
    if g_irred != 1:
        raise ValueError(f"{ctx}: gcd(a, e_1, ..., e_r) = {g_irred} != 1 (reducible)")

    D_tot = sum(dk * ek for dk, ek in zip(degs, exps))
    r_inf = math.gcd(a, D_tot)
    a_prime = a // r_inf
    D_prime = D_tot // r_inf
    two_g_m2 = -2 * a + sum(dk * (a - gk) for dk, gk in zip(degs, g_ks)) + (a - r_inf)
    if two_g_m2 % 2 != 0:
        raise RuntimeError(f"{ctx}: weighted Kummer Hurwitz parity failure")
    g = two_g_m2 // 2 + 1
    if not (1 <= g <= MAX_CURVE_GENUS):
        raise ValueError(f"{ctx}: genus g={g} outside [1, {MAX_CURVE_GENUS}]")

    inf_roots = [eta for eta in range(1, F.size) if F.pow(eta, r_inf) == c]
    if len(inf_roots) not in (0, r_inf):
        raise RuntimeError(f"{ctx}: unexpected infinity root count {len(inf_roots)} vs r_inf={r_inf}")
    inf_rational = (len(inf_roots) == r_inf)

    if not isinstance(pts_raw, list) or len(pts_raw) != n_eval:
        raise ValueError(f"{ctx}: pts must have length n={n_eval}")
    pts: list[tuple[int, ...]] = []
    seen: set[tuple[int, ...]] = set()
    inf_count = 0
    for idx, raw_pt in enumerate(pts_raw):
        pt = _validate_weighted_kummer_point(
            F, raw_pt, polys, exps, g_ks, a, c, r_inf, allow_inf=True, ctx=f"{ctx}.pts[{idx}]"
        )
        if pt in seen:
            raise ValueError(f"{ctx}.pts[{idx}]: duplicate point {pt}")
        seen.add(pt)
        if pt[0] == 2:
            inf_count += 1
        pts.append(pt)
    if inf_count == n_eval:
        raise ValueError(f"{ctx}: require at least 1 finite evaluation point")

    p_js: list[int] = []
    for j in range(a):
        num = sum(dk * ((j * ek) % a) for dk, ek in zip(degs, exps))
        if num % r_inf != 0:
            raise RuntimeError(f"{ctx}: p_j integrality failure at j={j}")
        p_js.append(num // r_inf)

    return {
        "a": a,
        "c": c,
        "polys": polys,
        "degs": degs,
        "exps": exps,
        "g_ks": g_ks,
        "D": D_tot,
        "r_inf": r_inf,
        "a_prime": a_prime,
        "D_prime": D_prime,
        "g": g,
        "p_js": p_js,
        "inf_roots": inf_roots,
        "inf_rational": inf_rational,
        "inf_count": inf_count,
        "pts": pts,
        "pts_set": seen,
    }


def _enumerate_weighted_kummer_basis(
    a: int, a_prime: int, p_js: list[int], M: int
) -> list[tuple[int, int, int]]:
    """Exact Maharaj-Stichtenoth basis of L(M * D_inf): sorted (pole_order, i, j)."""
    out: list[tuple[int, int, int]] = []
    for j in range(a):
        pj = p_js[j]
        if pj <= M:
            max_i = (M - pj) // a_prime
            for i in range(max_i + 1):
                out.append((i * a_prime + pj, i, j))
    out.sort()
    return out


def _eval_weighted_kummer_affine(
    F: ExactFiniteField,
    info: dict[str, Any],
    pts: list[tuple[int, ...]],
    pairs: list[tuple[int, int, int]],
) -> list[list[int]]:
    """Evaluate x^i * u_j at finite points (tag 0 unramified, tag 1 ramified)."""
    a: int = info["a"]
    polys: list[list[int]] = info["polys"]
    exps: list[int] = info["exps"]
    g_ks: list[int] = info["g_ks"]
    r_fac = len(polys)
    n_pts = len(pts)
    max_i = max((i for _, i, _ in pairs), default=0)

    b_tbl = [[(j * exps[k]) // a for k in range(r_fac)] for j in range(a)]
    a_div_gk = [a // gk for gk in g_ks]

    xp = [[1] * (max_i + 1) for _ in range(n_pts)]
    uj = [[0] * a for _ in range(n_pts)]
    for pi, pt in enumerate(pts):
        xv = pt[1]
        for i in range(1, max_i + 1):
            xp[pi][i] = F.mul(xp[pi][i - 1], xv)
        if pt[0] == 0:
            yv = pt[2]
            yp = [1] * a
            for j in range(1, a):
                yp[j] = F.mul(yp[j - 1], yv)
            finv = [F.inv(F.eval_poly(polys[k], xv)) for k in range(r_fac)]
            for j in range(a):
                val = yp[j]
                b_row = b_tbl[j]
                for k in range(r_fac):
                    bk = b_row[k]
                    if bk:
                        val = F.mul(val, F.pow(finv[k], bk))
                uj[pi][j] = val
        elif pt[0] == 1:
            k0 = pt[2]
            zeta = pt[3]
            step_j = a_div_gk[k0]
            finv = [F.inv(F.eval_poly(polys[l_idx], xv)) if l_idx != k0 else 0 for l_idx in range(r_fac)]
            zpow = 1
            for s in range(g_ks[k0]):
                j = s * step_j
                val = zpow
                b_row = b_tbl[j]
                for l_idx in range(r_fac):
                    if l_idx != k0:
                        bl = b_row[l_idx]
                        if bl:
                            val = F.mul(val, F.pow(finv[l_idx], bl))
                uj[pi][j] = val
                zpow = F.mul(zpow, zeta)
        else:
            raise RuntimeError("Infinity point passed to affine weighted-Kummer evaluator")

    return [[F.mul(xp[pi][i], uj[pi][j]) for pi in range(n_pts)] for _, i, j in pairs]


def _eval_weighted_kummer_projective(
    F: ExactFiniteField,
    info: dict[str, Any],
    pts: list[tuple[int, ...]],
    pairs: list[tuple[int, int, int]],
    P_x: list[int],
    M: int,
    ctx: str,
) -> list[list[int]]:
    """Evaluate (x^i * u_j) / P_x(x) at mixed finite (tag 0, 1) and infinite (tag 2) points."""
    a_prime: int = info["a_prime"]
    fin_indices = [idx for idx, pt in enumerate(pts) if pt[0] != 2]
    fin_pts = [pts[idx] for idx in fin_indices]
    fin_evals = _eval_weighted_kummer_affine(F, info, fin_pts, pairs) if fin_pts else [[] for _ in pairs]
    px_inv_fin = [F.inv(F.eval_poly(P_x, pt[1])) for pt in fin_pts]
    n_pts = len(pts)

    rows: list[list[int]] = []
    for row_idx, (po, _i, j) in enumerate(pairs):
        row = [0] * n_pts
        fe = fin_evals[row_idx]
        for fi, orig_idx in enumerate(fin_indices):
            if fe[fi]:
                row[orig_idx] = F.mul(fe[fi], px_inv_fin[fi])
        if po == M:
            if j % a_prime != 0:
                raise RuntimeError(f"{ctx}: projective top-pole basis j={j} not divisible by a'={a_prime}")
            s_exp = j // a_prime
            for idx, pt in enumerate(pts):
                if pt[0] == 2:
                    row[idx] = F.pow(pt[1], s_exp)
        rows.append(row)
    return rows


def _validate_weighted_kummer_drop_pts(
    F: ExactFiniteField,
    info: dict[str, Any],
    raw_dp: Any,
    *,
    allow_inf: bool,
    ctx: str,
) -> list[tuple[int, ...]]:
    if not isinstance(raw_dp, list) or len(raw_dp) > MAX_DROP_PTS:
        raise ValueError(f"{ctx}.drop_pts: must be list of length <= {MAX_DROP_PTS}")
    seen_eval: set[tuple[int, ...]] = info["pts_set"]
    seen_dp: set[tuple[int, ...]] = set()
    out: list[tuple[int, ...]] = []
    for idx, raw_pt in enumerate(raw_dp):
        pt = _validate_weighted_kummer_point(
            F,
            raw_pt,
            info["polys"],
            info["exps"],
            info["g_ks"],
            info["a"],
            info["c"],
            info["r_inf"],
            allow_inf=allow_inf,
            ctx=f"{ctx}.drop_pts[{idx}]",
        )
        if pt in seen_eval:
            raise ValueError(f"{ctx}.drop_pts[{idx}]: overlaps evaluation points")
        if pt in seen_dp:
            raise ValueError(f"{ctx}.drop_pts[{idx}]: duplicate drop point")
        seen_dp.add(pt)
        out.append(pt)
    return out


def _build_weighted_kummer_rows(
    F: ExactFiniteField,
    info: dict[str, Any],
    div_spec: Any,
    ctx: str,
) -> tuple[list[list[int]], int, int]:
    """Build exact evaluation matrix for L(G) on a smooth weighted-exponent Kummer curve."""
    a, r_inf, a_prime, g = info["a"], info["r_inf"], info["a_prime"], info["g"]
    p_js: list[int] = info["p_js"]
    inf_roots: list[int] = info["inf_roots"]
    inf_count: int = info["inf_count"]
    pts: list[tuple[int, ...]] = info["pts"]
    n_eval = len(pts)

    if inf_count == 0:
        if not isinstance(div_spec, dict) or set(div_spec.keys()) != AFF_DIV_KEYS:
            raise ValueError(f"{ctx}: affine divisor requires keys {sorted(AFF_DIV_KEYS)}")
        M = _require_int(div_spec["M"], f"{ctx}.M")
        r_drop = _require_int(div_spec["drop_inf"], f"{ctx}.drop_inf")
        drop_pts = _validate_weighted_kummer_drop_pts(F, info, div_spec["drop_pts"], allow_inf=False, ctx=ctx)
        n_dp = len(drop_pts)

        if M < 0 or M > MAX_FENG_RAO_T + 2 * MAX_CURVE_GENUS or not (0 <= r_drop < r_inf):
            raise ValueError(f"{ctx}: invalid M={M}, drop_inf={r_drop} for r_inf={r_inf}")
        if M == 0 and not (r_inf == 1 and r_drop == 0 and n_dp == 0):
            raise ValueError(f"{ctx}: M=0 only allowed when r_inf==1, drop_inf==0, drop_pts==[]")
        if r_drop > 0 and not info["inf_rational"]:
            raise ValueError(f"{ctx}: drop_inf={r_drop} > 0 requires rational infinite places")

        deg_G = r_inf * M - r_drop - n_dp
        if deg_G > n_eval + g - 2:
            raise ValueError(f"{ctx}: deg(G)={deg_G} exceeds n_eval + g - 2 = {n_eval + g - 2}")

        if r_inf == 1 and r_drop == 0 and n_dp == 0:
            gens_raw = tuple(sorted({a} | {pj for pj in p_js if pj > 0}))
            _verify_semigroup_genus(gens_raw, g, f"{ctx}.semigroup")
            pairs = _enumerate_weighted_kummer_basis(a, a_prime, p_js, M)
            t_dim = len(pairs)
            if t_dim < 1:
                raise ValueError(f"{ctx}: empty L(M P_inf) for M={M}")
            if M >= 2 * g - 1 and t_dim != M + 1 - g:
                raise ValueError(f"{ctx}: basis dim {t_dim} != M+1-g={M + 1 - g}")
            d_ord, rho_last = compute_feng_rao_order_bound(gens_raw, g, t_dim)
            if pairs[-1][0] != rho_last:
                raise ValueError(f"{ctx}: top pole {pairs[-1][0]} != rho(t)={rho_last}")
            rows = _eval_weighted_kummer_affine(F, info, pts, pairs)
            return rows, t_dim, max(d_ord, rho_last - (2 * g - 2))

        if deg_G < 2 * g - 1:
            raise ValueError(f"{ctx}: Goppa bound requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")
        pairs = _enumerate_weighted_kummer_basis(a, a_prime, p_js, M)
        exp_e_dim = r_inf * M + 1 - g
        if len(pairs) != exp_e_dim:
            raise ValueError(f"{ctx}: L(M D_inf) dim {len(pairs)} != {exp_e_dim}")

        all_eval_pts = pts + drop_pts
        if r_drop == 0:
            combined_rows = _eval_weighted_kummer_affine(F, info, all_eval_pts, pairs)
        else:
            lower_pairs = [p for p in pairs if p[0] < M]
            top_pairs = [p for p in pairs if p[0] == M]
            n_top = len(top_pairs)
            if n_top < r_drop:
                raise ValueError(f"{ctx}: drop_inf={r_drop} exceeds top-pole basis ({n_top}) at M={M}")
            j_rem = top_pairs[0][2] % a_prime
            s_list: list[int] = []
            for _, _, jz in top_pairs:
                if jz % a_prime != j_rem:
                    raise RuntimeError(f"{ctx}: weighted Kummer top-pole congruence mismatch")
                s_list.append(jz // a_prime)
            if len(set(s_list)) != n_top:
                raise RuntimeError(f"{ctx}: duplicate top-pole quotient indices")
            cond_mat = [[F.pow(eta, sv) for sv in s_list] for eta in inf_roots[:r_drop]]
            if F.rank(cond_mat) != r_drop:
                raise ValueError(f"{ctx}: leading-value Vandermonde rank < {r_drop}")
            ns_top = _fq_nullspace(F, cond_mat, n_top)
            if len(ns_top) != n_top - r_drop:
                raise ValueError(f"{ctx}: unexpected top nullspace dim {len(ns_top)} != {n_top - r_drop}")
            combined_rows = _eval_weighted_kummer_affine(F, info, all_eval_pts, lower_pairs)
            top_evals = _eval_weighted_kummer_affine(F, info, all_eval_pts, top_pairs)
            n_all = len(all_eval_pts)
            for comb in ns_top:
                vec = [0] * n_all
                for ci, te in zip(comb, top_evals):
                    if ci:
                        for idx in range(n_all):
                            if te[idx]:
                                vec[idx] = F.add(vec[idx], F.mul(ci, te[idx]))
                combined_rows.append(vec)

        if n_dp > 0:
            pts_rows = [row[:n_eval] for row in combined_rows]
            drop_rows = [row[n_eval:] for row in combined_rows]
            final_rows = _apply_drop_pts_nullspace(F, pts_rows, drop_rows, ctx)
        else:
            final_rows = combined_rows

        expected_t = deg_G + 1 - g
        if len(final_rows) != expected_t:
            raise ValueError(f"{ctx}: final basis dim {len(final_rows)} != deg(G)+1-g={expected_t}")
        return final_rows, expected_t, deg_G - (2 * g - 2)

    # Projective weighted Kummer (inf_count >= 1) via monic P_x disjoint from pts U drop_pts
    if not isinstance(div_spec, dict) or set(div_spec.keys()) != PROJ_DIV_KEYS:
        raise ValueError(f"{ctx}: projective divisor requires keys {sorted(PROJ_DIV_KEYS)}")
    m_deg = _require_int(div_spec["m_deg"], f"{ctx}.m_deg")
    if m_deg < 1 or m_deg > MAX_FENG_RAO_T:
        raise ValueError(f"{ctx}: invalid m_deg={m_deg}")
    drop_pts = _validate_weighted_kummer_drop_pts(F, info, div_spec["drop_pts"], allow_inf=True, ctx=ctx)
    n_dp = len(drop_pts)

    M = m_deg * a_prime
    deg_G0 = m_deg * a
    deg_G = deg_G0 - n_dp
    if deg_G < 2 * g - 1:
        raise ValueError(f"{ctx}: projective Goppa requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")
    if deg_G > n_eval + g - 2:
        raise ValueError(f"{ctx}: projective deg(G)={deg_G} exceeds n_eval + g - 2 = {n_eval + g - 2}")

    P_x = _validate_fq_poly_exact_deg(div_spec["P_x"], F, m_deg, f"{ctx}.P_x")
    if P_x[-1] != 1:
        raise ValueError(f"{ctx}.P_x: must be monic over F_{F.size}")
    for pt in pts:
        if pt[0] != 2 and F.eval_poly(P_x, pt[1]) == 0:
            raise ValueError(f"{ctx}.P_x: vanishes at evaluation point x={pt[1]}")
    for pt in drop_pts:
        if pt[0] != 2 and F.eval_poly(P_x, pt[1]) == 0:
            raise ValueError(f"{ctx}.P_x: vanishes at drop point x={pt[1]}")

    pairs_p = _enumerate_weighted_kummer_basis(a, a_prime, p_js, M)
    if len(pairs_p) != deg_G0 + 1 - g:
        raise ValueError(f"{ctx}: projective base dim {len(pairs_p)} != {deg_G0 + 1 - g}")

    base_rows_p = _eval_weighted_kummer_projective(F, info, pts, pairs_p, P_x, M, ctx)
    if n_dp > 0:
        drop_rows_p = _eval_weighted_kummer_projective(F, info, drop_pts, pairs_p, P_x, M, ctx)
        final_rows_p = _apply_drop_pts_nullspace(F, base_rows_p, drop_rows_p, ctx)
    else:
        final_rows_p = base_rows_p

    expected_t = deg_G + 1 - g
    if len(final_rows_p) != expected_t:
        raise ValueError(f"{ctx}: projective final dim {len(final_rows_p)} != {expected_t}")
    return final_rows_p, expected_t, deg_G - (2 * g - 2)


def _validate_weights_fq(raw: Any, F: ExactFiniteField, n: int, ctx: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != n:
        raise ValueError(f"{ctx}: expected weight list of length {n}")
    out: list[int] = []
    for i, wv in enumerate(raw):
        wi = _require_int(wv, f"{ctx}[{i}]")
        if not (1 <= wi < F.size):
            raise ValueError(f"{ctx}[{i}]: weight {wi} must be nonzero in F_{F.size}")
        out.append(wi)
    return out


def _check_weighted_orthogonality(
    F: ExactFiniteField,
    H1: list[list[int]],
    H2: list[list[int]],
    w: list[int],
    n: int,
    ctx: str,
) -> None:
    for i, r1 in enumerate(H1):
        wr1 = [F.mul(w[j], r1[j]) if r1[j] else 0 for j in range(n)]
        for k_idx, r2 in enumerate(H2):
            acc = 0
            for j in range(n):
                if wr1[j] and r2[j]:
                    acc = F.add(acc, F.mul(wr1[j], r2[j]))
            if acc != 0:
                raise ValueError(f"{ctx}: orthogonality failed at ({i}, {k_idx}): inner={acc}")


def _validate_fq_header(wit: dict[str, Any], wid: str) -> tuple[int, int, int, ExactFiniteField]:
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    if q not in TARGET_HORIZON_BY_Q:
        raise ValueError(f"{wid}: unsupported alphabet q={q}")
    exp_p, exp_m = CANONICAL_FIELD_FACTORIZATION[q]
    if (p, m) != (exp_p, exp_m):
        raise ValueError(f"{wid}: (p,m)=({p},{m}) != canonical ({exp_p},{exp_m}) for q={q}")
    mp = _validate_mod_poly(wit["mod_poly"], p, m, wid)
    return q, p, m, _get_field(p, mp)


def _validate_live_aux_cell(
    aux_cid: Any,
    q_out: int,
    c_req: int,
    available_cells: dict[str, dict[str, Any]] | None,
    wid: str,
) -> tuple[int, int, str, list[str]]:
    if not isinstance(aux_cid, str) or not aux_cid:
        raise ValueError(f"{wid}: aux_cell_id must be non-empty string")
    if aux_cid == "identity":
        return c_req, 1, "css", []
    if available_cells is None:
        raise ValueError(f"{wid}: live auxiliary {aux_cid!r} requires loaded live horizon (cannot use --skip-store)")
    if aux_cid not in available_cells:
        raise ValueError(f"{wid}: auxiliary cell {aux_cid!r} not found in live horizon")
    cell = available_cells[aux_cid]
    if not isinstance(cell, dict):
        raise ValueError(f"{wid}: malformed live auxiliary metadata for {aux_cid!r}")
    aq = _require_int(cell.get("q"), f"{wid}.aux.q")
    an = _require_int(cell.get("n"), f"{wid}.aux.n")
    ak = _require_int(cell.get("k"), f"{wid}.aux.k")
    ad = _require_int(cell.get("d_lo"), f"{wid}.aux.d_lo")
    ad_hi = _require_int(cell.get("d_hi"), f"{wid}.aux.d_hi")
    afam = cell.get("lo_fam")
    atrust = cell.get("lo_trust")
    if aq != q_out:
        raise ValueError(f"{wid}: auxiliary q={aq} != q_out={q_out}")
    if an < 1 or not (0 <= ak <= an):
        raise ValueError(f"{wid}: invalid auxiliary (n_a, k_a)=({an}, {ak})")
    canon_cid = f"q{aq}-n{an}-k{ak}"
    if aux_cid != canon_cid:
        raise ValueError(f"{wid}: auxiliary key {aux_cid!r} != canonical {canon_cid!r}")
    if "cell_id" in cell and cell["cell_id"] != canon_cid:
        raise ValueError(f"{wid}: auxiliary cell_id {cell['cell_id']!r} != canonical {canon_cid!r}")
    if ak < c_req:
        raise ValueError(f"{wid}: auxiliary k_a={ak} < required c_req={c_req}")
    if an <= c_req:
        raise ValueError(f"{wid}: non-identity live auxiliary requires n_a={an} > c_req={c_req}")
    d_s_aux = _quantum_singleton(an, ak)
    if not (1 <= ad <= ad_hi <= d_s_aux):
        raise ValueError(
            f"{wid}: invalid or contradictory auxiliary bounds d_lo={ad}, d_hi={ad_hi}, d_S={d_s_aux}"
        )
    if afam not in VALID_STABILIZER_FAMILIES:
        raise ValueError(f"{wid}: auxiliary family {afam!r} is not a valid stabilizer family")
    if atrust not in VALID_CERTIFIED_AUX_TRUSTS:
        raise ValueError(f"{wid}: auxiliary trust {atrust!r} is not certified")
    return an, ad, str(afam), [aux_cid]


@functools.lru_cache(maxsize=32)
def _frob_r1_context(
    p: int, m: int, mod_poly: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[tuple[int, ...], ...], tuple[int, ...], tuple[int, ...]]:
    """Precompute Frobenius x->x^p, basis pairings b_u * b_v^p, and F_p-trace on F_{p^{2m}}."""
    F2 = _get_field(p, mod_poly)
    q2 = F2.size
    deg2 = 2 * m
    frob_p = tuple(F2.pow(x, p) for x in range(q2))
    # F_p-trace Tr_{F_{q^2}/F_p}(x) = sum_{i=0}^{2m-1} x^{p^i} in F_p subset F_{q^2}
    traces: list[int] = []
    for x in range(q2):
        acc = 0
        cur = x
        for _ in range(deg2):
            acc = F2.add(acc, cur)
            cur = frob_p[cur]
        if not (0 <= acc < p):
            raise RuntimeError("Trace failed to land in prime subfield F_p")
        traces.append(acc)
    basis_elems = tuple(p ** u for u in range(deg2))
    b_uv = tuple(
        tuple(F2.mul(basis_elems[u], frob_p[basis_elems[v]]) for v in range(deg2))
        for u in range(deg2)
    )
    return frob_p, b_uv, basis_elems, tuple(traces)


@functools.lru_cache(maxsize=8192)
def _frob_r1_rank(p: int, m: int, mod_poly: tuple[int, ...], c: int) -> int:
    """Exact F_p-rank of alternating form B_c(u, v) = Tr_{F_{q^2}/F_p}(c * (u v^p - u^p v))."""
    if c == 0:
        return 0
    F2 = _get_field(p, mod_poly)
    _, b_uv, _, traces = _frob_r1_context(p, m, mod_poly)
    deg2 = 2 * m
    mat = [[0] * deg2 for _ in range(deg2)]
    for u in range(deg2):
        for v in range(u + 1, deg2):
            t1 = traces[F2.mul(c, b_uv[u][v])]
            t2 = traces[F2.mul(c, b_uv[v][u])]
            val = (t1 - t2) % p
            mat[u][v] = val
            mat[v][u] = (p - val) % p
    return _fp_matrix_rank(mat, p)


def _verify_tower_direct(wit: dict[str, Any], curve_family: str) -> dict[str, Any]:
    wid = str(wit.get("id", "<unknown>"))
    kind_map = {
        "hyp_kummer": "hyperelliptic_kummer_css_ag_direct",
        "hyp_as": "hyperelliptic_as_css_ag_direct",
        "weighted_kummer": "weighted_kummer_css_ag_direct",
    }
    kind_exp = kind_map[curve_family]
    if set(wit.keys()) != TOWER_DIRECT_KEYS:
        raise ValueError(f"{wid}: {kind_exp} keys mismatch: {sorted(wit.keys())}")
    q, _p, _m, F = _validate_fq_header(wit, wid)
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    if wit["mode"] != "pure" or pt != d:
        raise ValueError(f"{wid}: direct CSS-AG requires mode='pure' and pure_to == d")
    if not (1 <= n <= TARGET_HORIZON_BY_Q[q]) or not (0 <= k <= n):
        raise ValueError(f"{wid}: (n,k)=({n},{k}) outside horizon for q={q}")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [1, d_S={d_s}]")

    if curve_family == "hyp_as":
        info = _validate_hyp_as_spec_and_pts(F, wit["curve_spec"], wit["pts"], n, wid)
        H1, t1, d1 = _build_hyp_as_rows(F, info, wit["div1"], f"{wid}.div1")
        H2, t2, d2 = _build_hyp_as_rows(F, info, wit["div2"], f"{wid}.div2")
        ckind = f"hyp_g{info['g0']}_as_q{info['q0']}"
    elif curve_family == "hyp_kummer":
        info = _validate_hyp_kummer_spec_and_pts(F, wit["curve_spec"], wit["pts"], n, wid)
        H1, t1, d1 = _build_hyp_kummer_rows(F, info, wit["div1"], f"{wid}.div1")
        H2, t2, d2 = _build_hyp_kummer_rows(F, info, wit["div2"], f"{wid}.div2")
        ckind = f"hyp_g{info['g0']}_kum_a{info['a']}"
    elif curve_family == "weighted_kummer":
        info = _validate_weighted_kummer_spec_and_pts(F, wit["curve_spec"], wit["pts"], n, wid)
        H1, t1, d1 = _build_weighted_kummer_rows(F, info, wit["div1"], f"{wid}.div1")
        H2, t2, d2 = _build_weighted_kummer_rows(F, info, wit["div2"], f"{wid}.div2")
        ckind = f"wkum_a{info['a']}_g{info['g']}"
    else:
        raise RuntimeError(f"Unknown curve_family {curve_family!r}")

    if t1 + t2 != n - k:
        raise ValueError(f"{wid}: t1+t2={t1 + t2} != n-k={n - k}")
    d_cert = min(d1, d2, d_s)
    if d > d_cert:
        raise ValueError(f"{wid}: claimed d={d} > certified bound {d_cert} (d1={d1}, d2={d2})")
    if F.rank(H1) != t1:
        raise ValueError(f"{wid}: rank(H1) != t1={t1}")
    if F.rank(H2) != t2:
        raise ValueError(f"{wid}: rank(H2) != t2={t2}")
    w = _validate_weights_fq(wit["w"], F, n, f"{wid}.w")
    _check_weighted_orthogonality(F, H1, H2, w, n, wid)

    return {
        "id": wid,
        "kind": kind_exp,
        "curve_kind": ckind,
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": d,
        "mode": "pure",
        "family": "css",
        "parents": [],
    }


def _verify_tower_cx(
    wit: dict[str, Any],
    curve_family: str,
    *,
    available_cells: dict[str, dict[str, Any]] | None,
) -> dict[str, Any]:
    wid = str(wit.get("id", "<unknown>"))
    kind_map = {
        "hyp_kummer": "hyperelliptic_kummer_css_ag_cx",
        "hyp_as": "hyperelliptic_as_css_ag_cx",
        "weighted_kummer": "weighted_kummer_css_ag_cx",
    }
    kind_exp = kind_map[curve_family]
    if set(wit.keys()) != TOWER_CX_KEYS:
        raise ValueError(f"{wid}: {kind_exp} keys mismatch: {sorted(wit.keys())}")
    q, _p, _m, F = _validate_fq_header(wit, wid)
    n_tot = _require_int(wit["n"], f"{wid}.n")
    k_out = _require_int(wit["k"], f"{wid}.k")
    d_tot = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    n_base = _require_int(wit["n_base"], f"{wid}.n_base")
    c = _require_int(wit["c"], f"{wid}.c")

    if not (1 <= n_tot <= TARGET_HORIZON_BY_Q[q]) or not (0 <= k_out <= n_tot):
        raise ValueError(f"{wid}: (n,k)=({n_tot},{k_out}) outside horizon for q={q}")
    d_s = _quantum_singleton(n_tot, k_out)
    if not (1 <= d_tot <= d_s):
        raise ValueError(f"{wid}: d={d_tot} outside [1, d_S={d_s}]")
    if c < 1 or n_base < 3 or n_base >= n_tot:
        raise ValueError(f"{wid}: invalid n_base={n_base}, c={c}, n={n_tot}")

    na, da, afam, parents = _validate_live_aux_cell(wit["aux_cell_id"], q, c, available_cells, wid)
    is_identity = (wit["aux_cell_id"] == "identity")
    if n_base + na != n_tot:
        raise ValueError(f"{wid}: n_base + n_a = {n_base + na} != n={n_tot}")
    if (not is_identity) and k_out < 1:
        raise ValueError(f"{wid}: non-identity live auxiliary strictly requires k >= 1 (got k={k_out})")

    exp_pt = d_tot if is_identity else 1
    exp_mode = "pure" if is_identity else ("pure" if d_tot == 1 else "degenerate")
    if pt != exp_pt or mode != exp_mode:
        raise ValueError(f"{wid}: expected pure_to={exp_pt}, mode={exp_mode!r}; got {pt}, {mode!r}")

    if curve_family == "hyp_as":
        info = _validate_hyp_as_spec_and_pts(F, wit["curve_spec"], wit["pts"], n_base, wid)
        H0_x, t0_x, d0_x = _build_hyp_as_rows(F, info, wit["div0_x"], f"{wid}.div0_x")
        H1_x, t1_x, d1_x = _build_hyp_as_rows(F, info, wit["div1_x"], f"{wid}.div1_x")
        H0_z, t0_z, d0_z = _build_hyp_as_rows(F, info, wit["div0_z"], f"{wid}.div0_z")
        H1_z, t1_z, d1_z = _build_hyp_as_rows(F, info, wit["div1_z"], f"{wid}.div1_z")
        ckind = f"hyp_g{info['g0']}_as_q{info['q0']}"
    elif curve_family == "hyp_kummer":
        info = _validate_hyp_kummer_spec_and_pts(F, wit["curve_spec"], wit["pts"], n_base, wid)
        H0_x, t0_x, d0_x = _build_hyp_kummer_rows(F, info, wit["div0_x"], f"{wid}.div0_x")
        H1_x, t1_x, d1_x = _build_hyp_kummer_rows(F, info, wit["div1_x"], f"{wid}.div1_x")
        H0_z, t0_z, d0_z = _build_hyp_kummer_rows(F, info, wit["div0_z"], f"{wid}.div0_z")
        H1_z, t1_z, d1_z = _build_hyp_kummer_rows(F, info, wit["div1_z"], f"{wid}.div1_z")
        ckind = f"hyp_g{info['g0']}_kum_a{info['a']}"
    elif curve_family == "weighted_kummer":
        info = _validate_weighted_kummer_spec_and_pts(F, wit["curve_spec"], wit["pts"], n_base, wid)
        H0_x, t0_x, d0_x = _build_weighted_kummer_rows(F, info, wit["div0_x"], f"{wid}.div0_x")
        H1_x, t1_x, d1_x = _build_weighted_kummer_rows(F, info, wit["div1_x"], f"{wid}.div1_x")
        H0_z, t0_z, d0_z = _build_weighted_kummer_rows(F, info, wit["div0_z"], f"{wid}.div0_z")
        H1_z, t1_z, d1_z = _build_weighted_kummer_rows(F, info, wit["div1_z"], f"{wid}.div1_z")
        ckind = f"wkum_a{info['a']}_g{info['g']}"
    else:
        raise RuntimeError(f"Unknown curve_family {curve_family!r}")

    if t1_x - t0_x != c or t1_z - t0_z != c:
        raise ValueError(f"{wid}: complement dims ({t1_x - t0_x}, {t1_z - t0_z}) != c={c}")
    exp_k = n_base - t0_x - t1_z
    if k_out != exp_k:
        raise ValueError(f"{wid}: k={k_out} != n_base - t0_x - t1_z = {exp_k}")

    d_cert = min(d1_x, d1_z, d0_x + da, d0_z + da, d_s)
    if d_tot > d_cert:
        raise ValueError(
            f"{wid}: claimed d={d_tot} > certified {d_cert} (d1x={d1_x}, d1z={d1_z}, d0x={d0_x}, d0z={d0_z}, da={da})"
        )

    B_x = _extract_complement_rows(F, H0_x, H1_x, t0_x, t1_x, f"{wid}.X")
    B_z = _extract_complement_rows(F, H0_z, H1_z, t0_z, t1_z, f"{wid}.Z")
    w = _validate_weights_fq(wit["w"], F, n_base, f"{wid}.w")
    _check_weighted_orthogonality(F, H0_x, H1_z, w, n_base, f"{wid}.0x_1z")
    _check_weighted_orthogonality(F, H1_x, H0_z, w, n_base, f"{wid}.1x_0z")

    # Verify exact full-rank c x c bilinear Gram matrix B_x * diag(w) * B_z^T
    M_gram: list[list[int]] = []
    for bx in B_x:
        wbx = [F.mul(w[j], bx[j]) if bx[j] else 0 for j in range(n_base)]
        row: list[int] = []
        for bz in B_z:
            acc = 0
            for j in range(n_base):
                if wbx[j] and bz[j]:
                    acc = F.add(acc, F.mul(wbx[j], bz[j]))
            row.append(acc)
        M_gram.append(row)
    if F.rank(M_gram) != c:
        raise ValueError(f"{wid}: bilinear Gram matrix rank != c={c}")

    if afam == "css":
        out_fam = "css"
    elif _is_prime(q) or afam in FQ_LINEAR_FAMILIES:
        out_fam = "fq_linear_stabilizer"
    else:
        out_fam = "additive_stabilizer"

    return {
        "id": wid,
        "kind": kind_exp,
        "curve_kind": ckind,
        "q": q,
        "n": n_tot,
        "k": k_out,
        "d": d_tot,
        "pure_to": exp_pt,
        "mode": exp_mode,
        "family": out_fam,
        "parents": parents,
    }


def _verify_frob_grs_cx(
    wit: dict[str, Any],
    *,
    available_cells: dict[str, dict[str, Any]] | None,
) -> dict[str, Any]:
    """Verify affine Frobenius-Pfaffian GRS Construction X (Mode 1 q_out=q or Mode 2 q_out=p)."""
    wid = str(wit.get("id", "<unknown>"))
    if set(wit.keys()) != FROB_GRS_CX_KEYS:
        raise ValueError(f"{wid}: frob_pfaffian_grs_cx keys mismatch: {sorted(wit.keys())}")
    q_out = _require_int(wit["q_out"], f"{wid}.q_out")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    if q not in TARGET_HORIZON_BY_Q or q_out not in TARGET_HORIZON_BY_Q:
        raise ValueError(f"{wid}: unsupported alphabet q={q}, q_out={q_out}")
    exp_p, exp_m = CANONICAL_FIELD_FACTORIZATION[q]
    if (p, m) != (exp_p, exp_m) or m < 2:
        raise ValueError(f"{wid}: requires composite q=p^m (m>=2); got q={q}, p={p}, m={m}")
    if q_out not in (q, p):
        raise ValueError(f"{wid}: q_out={q_out} must be q={q} (Mode 1) or p={p} (Mode 2)")
    mp = _validate_mod_poly(wit["mod_poly"], p, 2 * m, wid)
    if not (mp is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mp)

    n_tot = _require_int(wit["n"], f"{wid}.n")
    k_tot = _require_int(wit["k"], f"{wid}.k")
    d_tot = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    n_base = _require_int(wit["n_base"], f"{wid}.n_base")
    r0 = _require_int(wit["r0"], f"{wid}.r0")
    r1 = _require_int(wit["r1"], f"{wid}.r1")
    e_p_claim = _require_int(wit["e_p"], f"{wid}.e_p")

    if not (1 <= n_tot <= TARGET_HORIZON_BY_Q[q_out]) or not (1 <= k_tot <= n_tot):
        raise ValueError(f"{wid}: (n,k)=({n_tot},{k_tot}) invalid/outside horizon for q_out={q_out} (k>=1 required)")
    d_s = _quantum_singleton(n_tot, k_tot)
    if not (1 <= d_tot <= d_s):
        raise ValueError(f"{wid}: d={d_tot} outside [1, d_S={d_s}]")
    exp_mode = "pure" if d_tot == 1 else "degenerate"
    if pt != 1 or mode != exp_mode:
        raise ValueError(f"{wid}: frob_pfaffian_grs_cx requires pure_to==1 and mode=={exp_mode!r}")
    if not (1 <= r0 < r1 < n_base) or n_base > F2.size or e_p_claim < 1:
        raise ValueError(f"{wid}: invalid r0={r0}, r1={r1}, n_base={n_base}, e_p={e_p_claim}")
    if e_p_claim > m * (r1 - r0):
        raise ValueError(f"{wid}: e_p={e_p_claim} exceeds max alternating rank m*(r1-r0)={m * (r1 - r0)}")

    # Fail-fast base-length & auxiliary bounds BEFORE dense Vandermonde/Gram construction
    is_mode1 = (q_out == q)
    if is_mode1:
        if n_base >= n_tot:
            raise ValueError(f"{wid}: Mode 1 requires n_base={n_base} < n={n_tot}")
    else:
        if m * n_base >= n_tot:
            raise ValueError(f"{wid}: Mode 2 requires m*n_base={m * n_base} < n={n_tot}")
    c_req = (e_p_claim + m - 1) // m if is_mode1 else e_p_claim
    na, da, afam, parents = _validate_live_aux_cell(wit["aux_cell_id"], q_out, c_req, available_cells, wid)
    if is_mode1:
        exp_n = n_base + na
        exp_k = n_base - 2 * r1 + (e_p_claim // m)
        out_fam = "additive_stabilizer"
    else:
        exp_n = m * n_base + na
        exp_k = m * (n_base - 2 * r1) + e_p_claim
        out_fam = "fq_linear_stabilizer" if (_is_prime(q_out) or afam in FQ_LINEAR_FAMILIES) else "additive_stabilizer"
    if n_tot != exp_n or k_tot != exp_k:
        raise ValueError(f"{wid}: (n,k)=({n_tot},{k_tot}) != expected ({exp_n},{exp_k})")
    # Affine Vandermonde MDS dual distances: d(H0^perp) = r0 + 1, d(H1^perp) = r1 + 1
    d0 = r0 + 1
    d1 = r1 + 1
    d_cert = min(d1, d0 + da, d_s)
    if d_tot > d_cert:
        raise ValueError(f"{wid}: claimed d={d_tot} > certified {d_cert} (d0={d0}, d1={d1}, da={da})")

    raw_x = wit["x_pts"]
    if not isinstance(raw_x, list) or len(raw_x) != n_base:
        raise ValueError(f"{wid}: x_pts must be list of length n_base={n_base}")
    x_pts: list[int] = []
    prev_x = -1
    for i, xv in enumerate(raw_x):
        xi = _require_int(xv, f"{wid}.x_pts[{i}]")
        if not (0 <= xi < F2.size) or xi <= prev_x:
            raise ValueError(f"{wid}: x_pts must be strictly increasing in [0, {F2.size - 1}]")
        prev_x = xi
        x_pts.append(xi)

    raw_w = wit["weights"]
    if not isinstance(raw_w, list) or len(raw_w) != n_base:
        raise ValueError(f"{wid}: weights must have length n_base={n_base}")
    weights: list[int] = []
    for i, wv in enumerate(raw_w):
        wi = _require_int(wv, f"{wid}.weights[{i}]")
        if not (1 <= wi < F2.size):
            raise ValueError(f"{wid}: weight {wi} outside [1, {F2.size - 1}]")
        if _frob_r1_rank(p, m, mp, wi) != 2 * m:
            raise ValueError(f"{wid}: weights[{i}]={wi} does not have full F_{p}-symplectic rank {2 * m}")
        weights.append(wi)

    # Exact Vandermonde evaluation matrices H1 (r1 x n_base), H0 = H1[:r0]
    H1 = [[F2.pow(x, u) for x in x_pts] for u in range(r1)]
    H0 = H1[:r0]
    if F2.rank(H1) != r1:
        raise ValueError(f"{wid}: rank(H1) != r1={r1}")

    frob_p, b_uv, _, traces = _frob_r1_context(p, m, mp)
    # First-principles isotropy check: sum_j w_j f_u f_v^p == 0 and sum_j w_j f_u^p f_v == 0
    H0_p = [[frob_p[v] for v in row] for row in H0]
    H1_p = [[frob_p[v] for v in row] for row in H1]
    for u in range(r0):
        wu = [F2.mul(weights[j], H0[u][j]) if H0[u][j] else 0 for j in range(n_base)]
        wup = [F2.mul(weights[j], H0_p[u][j]) if H0_p[u][j] else 0 for j in range(n_base)]
        for v in range(r1):
            s1 = 0
            s2 = 0
            for j in range(n_base):
                if wu[j] and H1_p[v][j]:
                    s1 = F2.add(s1, F2.mul(wu[j], H1_p[v][j]))
                if wup[j] and H1[v][j]:
                    s2 = F2.add(s2, F2.mul(wup[j], H1[v][j]))
            if s1 != 0 or s2 != 0:
                raise ValueError(f"{wid}: isotropy violation at (u={u}, v={v}): ({s1}, {s2})")

    # Exact alternating F_p Gram matrix on B = H1[r0:r1] (dimension 2*m*(r1 - r0))
    B = H1[r0:r1]
    B_p = H1_p[r0:r1]
    r_bad = len(B)
    deg2 = 2 * m
    c_B = [[F2.mul(weights[j], row[j]) if row[j] else 0 for j in range(n_base)] for row in B]
    S_bad = [[0] * r_bad for _ in range(r_bad)]
    for ia in range(r_bad):
        cba = c_B[ia]
        for ib in range(r_bad):
            bpb = B_p[ib]
            acc = 0
            for j in range(n_base):
                if cba[j] and bpb[j]:
                    acc = F2.add(acc, F2.mul(cba[j], bpb[j]))
            S_bad[ia][ib] = acc

    dim_g = deg2 * r_bad
    G_fp = [[0] * dim_g for _ in range(dim_g)]
    for ia in range(r_bad):
        for ib in range(ia, r_bad):
            sab = S_bad[ia][ib]
            sba = S_bad[ib][ia]
            if sab == 0 and sba == 0:
                continue
            rbase = ia * deg2
            cbase = ib * deg2
            for u in range(deg2):
                ru = rbase + u
                bu = b_uv[u]
                for v in range(deg2):
                    cv = cbase + v
                    t1 = traces[F2.mul(bu[v], sab)] if sab else 0
                    t2 = traces[F2.mul(b_uv[v][u], sba)] if sba else 0
                    val = (t1 - t2) % p
                    if val:
                        G_fp[ru][cv] = val
                        if ia != ib:
                            G_fp[cv][ru] = (p - val) % p

    for idx_g in range(dim_g):
        if G_fp[idx_g][idx_g] != 0:
            raise RuntimeError(f"{wid}: Gram diagonal nonzero at {idx_g}")
        for col_g in range(idx_g + 1, dim_g):
            if (G_fp[idx_g][col_g] + G_fp[col_g][idx_g]) % p != 0:
                raise RuntimeError(f"{wid}: Gram matrix not skew-symmetric")

    rk_g = _fp_matrix_rank(G_fp, p)
    if rk_g % 2 != 0 or rk_g // 2 != e_p_claim:
        raise ValueError(f"{wid}: exact F_{p}-Gram rank {rk_g} != 2*e_p={2 * e_p_claim}")

    return {
        "id": wid,
        "kind": "frob_pfaffian_grs_cx",
        "curve_kind": f"affine_grs_F{F2.size}",
        "q": q_out,
        "n": n_tot,
        "k": k_tot,
        "d": d_tot,
        "pure_to": 1,
        "mode": exp_mode,
        "family": out_fam,
        "parents": parents,
    }


def verify_witness_record(
    wit: dict[str, Any],
    *,
    available_cells: dict[str, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid witness id {wid!r}")
    stage = _require_int(wit.get("stage"), f"{wid}.stage")
    if stage != 1:
        raise ValueError(f"{wid}: expected stage=1, got {stage}")
    kind = wit.get("kind")
    if kind == "hyperelliptic_kummer_css_ag_direct":
        return _verify_tower_direct(wit, "hyp_kummer")
    if kind == "hyperelliptic_kummer_css_ag_cx":
        return _verify_tower_cx(wit, "hyp_kummer", available_cells=available_cells)
    if kind == "hyperelliptic_as_css_ag_direct":
        return _verify_tower_direct(wit, "hyp_as")
    if kind == "hyperelliptic_as_css_ag_cx":
        return _verify_tower_cx(wit, "hyp_as", available_cells=available_cells)
    if kind == "weighted_kummer_css_ag_direct":
        return _verify_tower_direct(wit, "weighted_kummer")
    if kind == "weighted_kummer_css_ag_cx":
        return _verify_tower_cx(wit, "weighted_kummer", available_cells=available_cells)
    if kind == "frob_pfaffian_grs_cx":
        return _verify_frob_grs_cx(wit, available_cells=available_cells)
    raise ValueError(f"{wid}: unsupported witness kind {kind!r}")
