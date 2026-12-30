"""Exact lower certificate verification for w31 ag tower."""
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
CAB_EQ_TYPES: frozenset[str] = frozenset({
    "kummer",
    "additive",
    "char2_hyperelliptic",
})
FROB_CURVE_KINDS: frozenset[str] = frozenset({
    "cab_affine",
    "cab_projective",
    "multi_as_fiber",
    "char2_herm_as",
})
MAX_FIELD_SIZE = 4096
MAX_CAB_DEGREE = 64
MAX_BIKUMMER_DEG = 32
MAX_CURVE_GENUS = 64
MAX_MULTI_AS_POLY_DEG = 32
MAX_FENG_RAO_T = 512
CHAR2_HERM_AS_GENS: tuple[int, ...] = (8, 10, 12, 14, 19, 21, 23)
BI_KUMMER_SPEC_KEYS: frozenset[str] = frozenset({
    "a1",
    "b1",
    "f1_coeffs",
    "a2",
    "b2",
    "f2_coeffs",
    "inf_count",
})
BI_KUMMER_DIRECT_KEYS: frozenset[str] = frozenset({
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
BI_KUMMER_CX_KEYS: frozenset[str] = frozenset({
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
FROB_PROJ_DIRECT_KEYS: frozenset[str] = frozenset({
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
    "curve_kind",
    "curve_spec",
    "pts",
    "div",
    "weights",
})
FROB_PROJ_CX_KEYS: frozenset[str] = frozenset({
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
    "curve_kind",
    "curve_spec",
    "pts",
    "n_base",
    "div0",
    "div1",
    "e_p",
    "weights",
    "aux_cell_id",
})
CAB_SPEC_KEYS: frozenset[str] = frozenset({
    "eq_type",
    "a",
    "b",
    "f_coeffs",
    "y_terms",
    "h_coeffs",
})
MULTI_AS_SPEC_KEYS: frozenset[str] = frozenset({
    "r",
    "f_polys",
    "gen_polys",
    "include_inf",
})
CHAR2_HERM_AS_SPEC_KEYS: frozenset[str] = frozenset({
    "d3",
    "d0",
    "include_inf",
})
WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name}: expected strict int, got {type(val).__name__}")
    return int(val)


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name}: expected strict bool, got {type(val).__name__}")
    return val


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def _prime_factors(n: int) -> list[int]:
    factors: list[int] = []
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            factors.append(d)
            while rem % d == 0:
                rem //= d
        d += 1 if d == 2 else 2
    if rem > 1:
        factors.append(rem)
    return factors


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _fp_poly_strip(a: list[int], p: int) -> list[int]:
    out = [x % p for x in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def _fp_poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return _fp_poly_strip(res, p)


def _fp_poly_mod(a: list[int], m: list[int], p: int) -> list[int]:
    r = _fp_poly_strip(a, p)
    m = _fp_poly_strip(m, p)
    if not m:
        raise ValueError("Division by zero polynomial over F_p")
    dm = len(m) - 1
    inv_lc = pow(m[-1], p - 2, p)
    while len(r) - 1 >= dm and r:
        coef = (r[-1] * inv_lc) % p
        shift = len(r) - 1 - dm
        for i in range(dm + 1):
            if m[i]:
                r[shift + i] = (r[shift + i] - coef * m[i]) % p
        while r and r[-1] == 0:
            r.pop()
    return r


def _fp_poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = _fp_poly_strip(a, p)
    b = _fp_poly_strip(b, p)
    while b:
        a, b = b, _fp_poly_mod(a, b, p)
    if a:
        inv_lc = pow(a[-1], p - 2, p)
        a = [(x * inv_lc) % p for x in a]
    return a


def _fp_poly_powmod(base: list[int], exp: int, mod: list[int], p: int) -> list[int]:
    res = [1]
    b = _fp_poly_mod(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _fp_poly_mod(_fp_poly_mul(res, b, p), mod, p)
        b = _fp_poly_mod(_fp_poly_mul(b, b, p), mod, p)
        e >>= 1
    return res


@functools.lru_cache(maxsize=256)
def _is_irreducible_fp(mod_poly: tuple[int, ...], p: int) -> bool:
    if not _is_prime(p):
        return False
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] % p != 1:
        return False
    if deg == 1:
        return True
    if mod_poly[0] % p == 0:
        return False
    m_list = list(mod_poly)
    x_poly = [0, 1]
    if _fp_poly_powmod(x_poly, p ** deg, m_list, p) != x_poly:
        return False
    for pf in _prime_factors(deg):
        xp = _fp_poly_powmod(x_poly, p ** (deg // pf), m_list, p)
        diff = list(xp)
        while len(diff) < 2:
            diff.append(0)
        diff[1] = (diff[1] - 1) % p
        if len(_fp_poly_gcd(_fp_poly_strip(diff, p), m_list, p)) != 1:
            return False
    return True


def _validate_mod_poly(raw: Any, p: int, deg: int, ctx: str) -> tuple[int, ...] | None:
    if deg == 1:
        if raw is not None:
            raise ValueError(f"{ctx}: prime field (m=1) requires mod_poly=null")
        return None
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{ctx}: expected monic polynomial list of length {deg + 1}")
    coeffs = [_require_int(c, f"{ctx}[{i}]") for i, c in enumerate(raw)]
    if any(not (0 <= c < p) for c in coeffs) or coeffs[-1] != 1:
        raise ValueError(f"{ctx}: invalid monic polynomial over F_{p}")
    mp = tuple(coeffs)
    if not _is_irreducible_fp(mp, p):
        raise ValueError(f"{ctx}: polynomial {list(mp)} is REDUCIBLE over F_{p}")
    return mp


class ExactFiniteField:
    """Exact finite field F_{p^d} represented as integers 0..p^d - 1 (base-p poly repr)."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None) -> None:
        if not _is_prime(p):
            raise ValueError(f"Characteristic p={p} is not prime")
        self.p = p
        self.mod_poly = mod_poly
        self.deg = 1 if mod_poly is None else len(mod_poly) - 1
        self.size = p ** self.deg
        if self.size > MAX_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}")
        self._pows_p = [p ** i for i in range(self.deg)]

        if self.deg == 1:
            self._to_vec: list[tuple[int, ...]] = [(x,) for x in range(p)]
        else:
            if not (mod_poly is not None):
                raise ValueError("invalid certificate invariant")
            if not _is_irreducible_fp(mod_poly, p):
                raise ValueError(f"mod_poly {mod_poly} is not monic irreducible over F_{p}")
            to_vec: list[tuple[int, ...]] = []
            for idx in range(self.size):
                rem = idx
                v = [0] * self.deg
                for i in range(self.deg):
                    v[i] = rem % p
                    rem //= p
                to_vec.append(tuple(v))
            self._to_vec = to_vec

        self.add_tbl: list[list[int]] | None = None
        self.sub_tbl: list[list[int]] | None = None
        self.mul_tbl: list[list[int]] | None = None
        self.neg_tbl: list[int] = [0] * self.size
        self.inv_tbl: list[int] = [0] * self.size
        self.log_tbl: list[int] = [-1] * self.size
        self.exp_tbl: list[int] = [0] * (2 * self.size)
        self.prim: int = 1

        # Compute neg_tbl
        if self.deg == 1:
            self.neg_tbl = [(-a) % p for a in range(p)]
        else:
            pows = self._pows_p
            for a in range(self.size):
                va = self._to_vec[a]
                s = 0
                for i in range(self.deg):
                    s += ((-va[i]) % p) * pows[i]
                self.neg_tbl[a] = s

        if self.size <= 256:
            self._build_dense_tables()
            self._build_log_exp()
        else:
            self._build_log_exp()

        # Precompute Frobenius x -> x^p and trace Tr_{F/F_p}(x)
        self.frob_p: list[int] = [self.pow(x, p) for x in range(self.size)]
        self.trace_tbl: list[int] = [0] * self.size
        for x in range(self.size):
            cur = x
            acc = 0
            for _ in range(self.deg):
                acc = self.add(acc, cur)
                cur = self.frob_p[cur]
            if acc >= p:
                raise RuntimeError(f"Internal trace failure: Tr({x})={acc} not in F_{p}")
            self.trace_tbl[x] = acc

    def _from_vec(self, v: list[int]) -> int:
        s = 0
        p = self.p
        pows = self._pows_p
        for i in range(self.deg):
            s += (v[i] % p) * pows[i]
        return s

    def _poly_mul_elem(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        if self.deg == 1:
            return (a * b) % self.p
        if not (self.mod_poly is not None):
            raise ValueError("invalid certificate invariant")
        p = self.p
        deg = self.deg
        va = self._to_vec[a]
        vb = self._to_vec[b]
        prod = [0] * (2 * deg - 1)
        for i in range(deg):
            ai = va[i]
            if ai:
                for j in range(deg):
                    bj = vb[j]
                    if bj:
                        prod[i + j] = (prod[i + j] + ai * bj) % p
        mp = self.mod_poly
        for k_idx in range(2 * deg - 2, deg - 1, -1):
            c = prod[k_idx]
            if c:
                sh = k_idx - deg
                for j in range(deg + 1):
                    mj = mp[j]
                    if mj:
                        prod[sh + j] = (prod[sh + j] - c * mj) % p
        return self._from_vec(prod[:deg])

    def _build_dense_tables(self) -> None:
        q = self.size
        p = self.p
        if self.deg == 1:
            self.add_tbl = [[(a + b) % p for b in range(p)] for a in range(p)]
            self.sub_tbl = [[(a - b) % p for b in range(p)] for a in range(p)]
            self.mul_tbl = [[(a * b) % p for b in range(p)] for a in range(p)]
        else:
            deg = self.deg
            add_t = [[0] * q for _ in range(q)]
            sub_t = [[0] * q for _ in range(q)]
            mul_t = [[0] * q for _ in range(q)]
            for a in range(q):
                va = self._to_vec[a]
                for b in range(q):
                    vb = self._to_vec[b]
                    add_t[a][b] = self._from_vec([(va[i] + vb[i]) % p for i in range(deg)])
                    sub_t[a][b] = self._from_vec([(va[i] - vb[i]) % p for i in range(deg)])
                    mul_t[a][b] = self._poly_mul_elem(a, b)
            self.add_tbl = add_t
            self.sub_tbl = sub_t
            self.mul_tbl = mul_t

    def _pow_direct(self, a: int, e: int) -> int:
        res = 1
        base = a
        rem = e
        while rem > 0:
            if rem & 1:
                res = self._poly_mul_elem(res, base)
            base = self._poly_mul_elem(base, base)
            rem >>= 1
        return res

    def _build_log_exp(self) -> None:
        q = self.size
        ord_m = q - 1
        if ord_m == 1:
            self.prim = 1
            self.log_tbl[1] = 0
            self.exp_tbl[0] = 1
            self.exp_tbl[1] = 1
            self.inv_tbl[1] = 1
            return
        pfs = _prime_factors(ord_m)
        prim = -1
        for cand in range(2, q):
            if all(self._pow_direct(cand, ord_m // pf) != 1 for pf in pfs):
                prim = cand
                break
        if prim < 0:
            raise ValueError(f"Failed to locate primitive element of F_{q}")
        self.prim = prim
        cur = 1
        for i in range(ord_m):
            self.exp_tbl[i] = cur
            self.exp_tbl[i + ord_m] = cur
            self.log_tbl[cur] = i
            cur = self._poly_mul_elem(cur, prim)
        if cur != 1:
            raise ValueError(f"Primitive element verification failed in F_{q}")
        self.inv_tbl[1] = 1
        for a in range(2, q):
            la = self.log_tbl[a]
            if la < 0:
                raise ValueError(f"Non-field element {a} missing from multiplicative group of F_{q}")
            self.inv_tbl[a] = self.exp_tbl[ord_m - la]

    def add(self, a: int, b: int) -> int:
        if self.add_tbl is not None:
            return self.add_tbl[a][b]
        if self.p == 2:
            return a ^ b
        p = self.p
        va = self._to_vec[a]
        vb = self._to_vec[b]
        pows = self._pows_p
        s = 0
        for i in range(self.deg):
            s += ((va[i] + vb[i]) % p) * pows[i]
        return s

    def sub(self, a: int, b: int) -> int:
        if self.sub_tbl is not None:
            return self.sub_tbl[a][b]
        if self.p == 2:
            return a ^ b
        p = self.p
        va = self._to_vec[a]
        vb = self._to_vec[b]
        pows = self._pows_p
        s = 0
        for i in range(self.deg):
            s += ((va[i] - vb[i]) % p) * pows[i]
        return s

    def neg(self, a: int) -> int:
        return self.neg_tbl[a]

    def mul(self, a: int, b: int) -> int:
        if self.mul_tbl is not None:
            return self.mul_tbl[a][b]
        if a == 0 or b == 0:
            return 0
        return self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Zero inversion in finite field")
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        if e < 0:
            return self.pow(self.inv(a), -e)
        if e == 0:
            return 1
        if a == 0:
            return 0
        ord_m = self.size - 1
        return self.exp_tbl[(self.log_tbl[a] * (e % ord_m)) % ord_m]

    def eval_poly(self, coeffs: list[int], x: int) -> int:
        acc = 0
        for c in reversed(coeffs):
            acc = self.add(self.mul(acc, x), c)
        return acc

    def rank(self, rows: list[list[int]]) -> int:
        if not rows:
            return 0
        ncols = len(rows[0])
        mat = [list(r) for r in rows]
        nrows = len(mat)
        rk = 0
        for col in range(ncols):
            piv = -1
            for r in range(rk, nrows):
                if mat[r][col] != 0:
                    piv = r
                    break
            if piv < 0:
                continue
            if piv != rk:
                mat[rk], mat[piv] = mat[piv], mat[rk]
            piv_row = mat[rk]
            pv = piv_row[col]
            if pv != 1:
                iv = self.inv(pv)
                piv_row[col:] = [self.mul(v, iv) for v in piv_row[col:]]
            for r in range(rk + 1, nrows):
                fac = mat[r][col]
                if fac:
                    row_r = mat[r]
                    for j in range(col, ncols):
                        pj = piv_row[j]
                        if pj:
                            row_r[j] = self.sub(row_r[j], self.mul(fac, pj))
            rk += 1
            if rk == nrows:
                break
        return rk


@functools.lru_cache(maxsize=64)
def _get_field(p: int, mod_poly: tuple[int, ...] | None) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


def _fp_matrix_rank(mat: list[list[int]], p: int) -> int:
    if not mat:
        return 0
    nrows = len(mat)
    ncols = len(mat[0])
    A = [[x % p for x in row] for row in mat]
    inv = [0] + [pow(i, p - 2, p) for i in range(1, p)]
    rk = 0
    for col in range(ncols):
        piv = -1
        for r in range(rk, nrows):
            if A[r][col] != 0:
                piv = r
                break
        if piv < 0:
            continue
        if piv != rk:
            A[rk], A[piv] = A[piv], A[rk]
        prow = A[rk]
        pv = prow[col]
        if pv != 1:
            iv = inv[pv]
            prow[col:] = [(x * iv) % p for x in prow[col:]]
        for r in range(rk + 1, nrows):
            fac = A[r][col]
            if fac:
                rr = A[r]
                for j in range(col, ncols):
                    pj = prow[j]
                    if pj:
                        rr[j] = (rr[j] - fac * pj) % p
        rk += 1
        if rk == nrows:
            break
    return rk


def _fq_nullspace(F: ExactFiniteField, rows: list[list[int]], ncols: int) -> list[list[int]]:
    if not rows:
        return [[1 if j == i else 0 for j in range(ncols)] for i in range(ncols)]
    mat = [list(r) for r in rows]
    nrows = len(mat)
    pcols: list[int] = []
    rk = 0
    for col in range(ncols):
        piv = -1
        for r in range(rk, nrows):
            if mat[r][col] != 0:
                piv = r
                break
        if piv < 0:
            continue
        if piv != rk:
            mat[rk], mat[piv] = mat[piv], mat[rk]
        iv = F.inv(mat[rk][col])
        if iv != 1:
            mat[rk] = [F.mul(v, iv) for v in mat[rk]]
        for r in range(nrows):
            if r != rk and mat[r][col] != 0:
                fac = mat[r][col]
                for j in range(col, ncols):
                    if mat[rk][j]:
                        mat[r][j] = F.sub(mat[r][j], F.mul(fac, mat[rk][j]))
        pcols.append(col)
        rk += 1
        if rk == nrows:
            break
    pset = set(pcols)
    basis: list[list[int]] = []
    for fc in range(ncols):
        if fc in pset:
            continue
        vec = [0] * ncols
        vec[fc] = 1
        for r_idx, pc in enumerate(pcols):
            if mat[r_idx][fc] != 0:
                vec[pc] = F.neg(mat[r_idx][fc])
        basis.append(vec)
    return basis


def _extract_complement_rows(
    F: ExactFiniteField,
    H0: list[list[int]],
    H1: list[list[int]],
    t0: int,
    t1: int,
    ctx: str,
) -> list[list[int]]:
    """Verify full ranks t0, t1 and explicit rowspace containment H0 subset H1; return c=t1-t0 complement rows."""
    if len(H0) != t0 or len(H1) != t1 or t0 < 1 or t1 <= t0:
        raise ValueError(f"{ctx}: invalid nested row counts t0={t0}, t1={t1}")
    ncols = len(H1[0])
    if F.rank(H0) != t0:
        raise ValueError(f"{ctx}: rank(H0) != t0={t0}")
    if F.rank(H1) != t1:
        raise ValueError(f"{ctx}: rank(H1) != t1={t1}")
    if F.rank(H0 + H1) != t1:
        raise ValueError(f"{ctx}: rowspace(H0) is NOT contained in rowspace(H1)")

    basis: list[list[int]] = []
    pcols: list[int] = []

    def try_insert(row: list[int]) -> bool:
        v = list(row)
        for brow, pc in zip(basis, pcols):
            fac = v[pc]
            if fac:
                for j in range(pc, ncols):
                    if brow[j]:
                        v[j] = F.sub(v[j], F.mul(fac, brow[j]))
        for j in range(ncols):
            if v[j] != 0:
                iv = F.inv(v[j])
                if iv != 1:
                    v[j:] = [F.mul(x, iv) for x in v[j:]]
                basis.append(v)
                pcols.append(j)
                return True
        return False

    for r0 in H0:
        if not try_insert(r0):
            raise ValueError(f"{ctx}: unexpected rank drop in H0")
    comp: list[list[int]] = []
    for r1 in H1:
        if try_insert(r1):
            comp.append(r1)
    if len(comp) != t1 - t0:
        raise ValueError(f"{ctx}: complement row count {len(comp)} != t1 - t0 = {t1 - t0}")
    return comp


def _fq_poly_strip(a: list[int]) -> list[int]:
    out = list(a)
    while out and out[-1] == 0:
        out.pop()
    return out


def _fq_poly_add(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    res = [F.add(a[i] if i < len(a) else 0, b[i] if i < len(b) else 0) for i in range(n)]
    return _fq_poly_strip(res)


def _fq_poly_mul(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = F.add(res[i + j], F.mul(ai, bj))
    return _fq_poly_strip(res)


def _fq_poly_mod(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    r = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    if not b:
        raise ValueError("Division by zero polynomial over F_q")
    db = len(b) - 1
    inv_lc = F.inv(b[-1])
    while len(r) - 1 >= db and r:
        coef = F.mul(r[-1], inv_lc)
        shift = len(r) - 1 - db
        for i in range(db + 1):
            if b[i]:
                r[shift + i] = F.sub(r[shift + i], F.mul(coef, b[i]))
        while r and r[-1] == 0:
            r.pop()
    return r


def _fq_poly_gcd(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    a = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    while b:
        a, b = b, _fq_poly_mod(F, a, b)
    if a:
        inv_lc = F.inv(a[-1])
        a = [F.mul(c, inv_lc) for c in a]
    return a


def _fq_poly_deriv(F: ExactFiniteField, a: list[int]) -> list[int]:
    p = F.p
    if len(a) <= 1:
        return []
    out = [0] * (len(a) - 1)
    for i in range(1, len(a)):
        mult = i % p
        if mult != 0 and a[i] != 0:
            acc = 0
            for _ in range(mult):
                acc = F.add(acc, a[i])
            out[i - 1] = acc
    return _fq_poly_strip(out)


def _fq_is_squarefree(F: ExactFiniteField, a: list[int]) -> bool:
    a = _fq_poly_strip(a)
    if len(a) <= 1:
        return False
    da = _fq_poly_deriv(F, a)
    if not da:
        return False
    return len(_fq_poly_gcd(F, a, da)) == 1


def _validate_fq_poly(raw: Any, F: ExactFiniteField, exact_deg: int, ctx: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != exact_deg + 1:
        raise ValueError(f"{ctx}: expected polynomial list of length {exact_deg + 1}")
    out = [_require_int(c, f"{ctx}[{i}]") for i, c in enumerate(raw)]
    if any(not (0 <= c < F.size) for c in out) or out[-1] == 0:
        raise ValueError(f"{ctx}: invalid polynomial or zero leading coeff (exact deg {exact_deg})")
    return out


@functools.lru_cache(maxsize=512)
def _semigroup_seq(generators: tuple[int, ...], max_val: int) -> tuple[tuple[int, ...], tuple[bool, ...]]:
    in_s = [False] * (max_val + 1)
    in_s[0] = True
    for v in range(max_val + 1):
        if in_s[v]:
            for g_el in generators:
                if v + g_el <= max_val:
                    in_s[v + g_el] = True
    seq = tuple(v for v in range(max_val + 1) if in_s[v])
    return seq, tuple(in_s)


def _verify_semigroup_genus(generators: tuple[int, ...], expected_g: int, ctx: str) -> None:
    if not (0 <= expected_g <= MAX_CURVE_GENUS):
        raise ValueError(f"{ctx}: expected genus {expected_g} outside [0, {MAX_CURVE_GENUS}]")
    if not generators or any(x < 1 for x in generators):
        raise ValueError(f"{ctx}: invalid semigroup generators {generators}")
    g_cd = generators[0]
    for x in generators[1:]:
        g_cd = math.gcd(g_cd, x)
    if g_cd != 1:
        raise ValueError(f"{ctx}: semigroup generators {generators} have gcd={g_cd} != 1")
    m_min = min(generators)
    if m_min - 1 > expected_g:
        raise ValueError(
            f"{ctx}: semigroup {generators} has at least {m_min - 1} gaps > expected genus {expected_g}"
        )
    bound = 2 * expected_g + m_min
    _, in_s = _semigroup_seq(generators, bound)
    if not all(in_s[v] for v in range(2 * expected_g, bound)):
        raise ValueError(
            f"{ctx}: semigroup {generators} has gap >= 2g={2 * expected_g} (genus > {expected_g})"
        )
    gaps = sum(1 for v in range(1, 2 * expected_g) if not in_s[v])
    if gaps != expected_g:
        raise ValueError(
            f"{ctx}: semigroup {generators} has {gaps} gaps != expected genus {expected_g}"
        )


@functools.lru_cache(maxsize=512)
def compute_feng_rao_order_bound(generators: tuple[int, ...], g: int, t: int) -> tuple[int, int]:
    """Compute exact Feng-Rao order bound d_ORD(t) and t-th pole order rho_{t-1} for <generators>."""
    if not (1 <= t <= MAX_FENG_RAO_T) or not (0 <= g <= MAX_CURVE_GENUS):
        raise ValueError(f"Invalid Feng-Rao arguments generators={generators}, g={g}, t={t}")
    _verify_semigroup_genus(generators, g, "feng_rao")
    m_min = min(generators)
    max_val = max(t + 4 * g + 8, 2 * g + m_min + 4, 64)
    seq, in_s = _semigroup_seq(generators, max_val)
    if len(seq) < t + 2 * g + 3:
        raise ValueError(f"Internal Feng-Rao sequence length mismatch for {generators}, g={g}, t={t}")
    rho_tm1 = seq[t - 1]
    limit = max(rho_tm1 + 2 * g + 2, 4 * g)
    if max_val < limit:
        seq, in_s = _semigroup_seq(generators, limit + m_min + 2)

    min_nu = 10 ** 9
    for ell_idx in range(t, len(seq)):
        m_val = seq[ell_idx]
        if m_val > limit:
            break
        nu = 0
        for s_val in seq:
            if s_val > m_val:
                break
            if in_s[m_val - s_val]:
                nu += 1
        if nu < min_nu:
            min_nu = nu
    return min_nu, rho_tm1


def _validate_bi_kummer_spec_and_pts(
    F: ExactFiniteField,
    spec: Any,
    pts_raw: Any,
    n_tot: int,
    ctx: str,
) -> dict[str, Any]:
    """Validate smooth Bi-Kummer fiber product and all affine points from first principles."""
    if not isinstance(spec, dict) or set(spec.keys()) != BI_KUMMER_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid Bi-Kummer keys")
    a1 = _require_int(spec["a1"], f"{ctx}.a1")
    b1 = _require_int(spec["b1"], f"{ctx}.b1")
    a2 = _require_int(spec["a2"], f"{ctx}.a2")
    b2 = _require_int(spec["b2"], f"{ctx}.b2")
    inf_count = _require_int(spec["inf_count"], f"{ctx}.inf_count")

    if a1 < 2 or a2 < 2 or a1 * a2 > MAX_BIKUMMER_DEG or math.gcd(a1, a2) != 1:
        raise ValueError(
            f"{ctx}: Bi-Kummer requires a1,a2>=2, gcd(a1,a2)==1, a1*a2<={MAX_BIKUMMER_DEG}; got ({a1},{a2})"
        )
    if a1 % F.p == 0 or a2 % F.p == 0 or (F.size - 1) % a1 != 0 or (F.size - 1) % a2 != 0:
        raise ValueError(f"{ctx}: Bi-Kummer degrees ({a1},{a2}) invalid for F_{F.size}")
    if not (1 <= b1 <= MAX_CAB_DEGREE and 1 <= b2 <= MAX_CAB_DEGREE):
        raise ValueError(f"{ctx}: Bi-Kummer poly degrees ({b1},{b2}) outside [1, {MAX_CAB_DEGREE}]")

    f1 = _validate_fq_poly(spec["f1_coeffs"], F, b1, f"{ctx}.f1_coeffs")
    f2 = _validate_fq_poly(spec["f2_coeffs"], F, b2, f"{ctx}.f2_coeffs")
    if not _fq_is_squarefree(F, f1):
        raise ValueError(f"{ctx}: f1(x) is NOT squarefree over F_{F.size}")
    if not _fq_is_squarefree(F, f2):
        raise ValueError(f"{ctx}: f2(x) is NOT squarefree over F_{F.size}")
    if len(_fq_poly_gcd(F, f1, f2)) != 1:
        raise ValueError(f"{ctx}: f1(x) and f2(x) are NOT coprime over F_{F.size}")

    g1 = math.gcd(a1, b1)
    g2 = math.gcd(a2, b2)
    r_inf = g1 * g2
    e1 = a1 // g1
    e2 = a2 // g2
    e_inf = e1 * e2
    c1 = b1 // g1
    c2 = b2 // g2

    num = b1 * a2 * (a1 - 1) + b2 * a1 * (a2 - 1) - a1 * a2 - r_inf
    if num % 2 != 0:
        raise ValueError(f"{ctx}: internal Hurwitz parity failure")
    g = 1 + num // 2
    if not (0 <= g <= MAX_CURVE_GENUS):
        raise ValueError(f"{ctx}: Bi-Kummer genus g={g} outside [0, {MAX_CURVE_GENUS}]")
    if not (0 <= inf_count <= r_inf):
        raise ValueError(f"{ctx}: inf_count={inf_count} outside [0, r_inf={r_inf}]")

    z1_roots = [z for z in range(1, F.size) if F.pow(z, g1) == f1[-1]]
    z2_roots = [z for z in range(1, F.size) if F.pow(z, g2) == f2[-1]]
    inf_rational = (len(z1_roots) == g1 and len(z2_roots) == g2)
    if inf_count > 0 and not inf_rational:
        raise ValueError(
            f"{ctx}: inf_count={inf_count} > 0 requires all r_inf={r_inf} infinite places F_{F.size}-rational"
        )
    inf_pairs: list[tuple[int, int]] = [(z1, z2) for z1 in z1_roots for z2 in z2_roots] if inf_rational else []

    n_aff = n_tot - inf_count
    if n_aff < 1:
        raise ValueError(f"{ctx}: need at least 1 affine point (n_tot={n_tot}, inf_count={inf_count})")
    if not isinstance(pts_raw, list) or len(pts_raw) != n_aff:
        raise ValueError(f"{ctx}: pts must have length {n_aff}")
    pts: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 3:
            raise ValueError(f"{ctx}.pts[{idx}]: expected [x, y1, y2]")
        x = _require_int(pt[0], f"{ctx}.pts[{idx}][0]")
        y1 = _require_int(pt[1], f"{ctx}.pts[{idx}][1]")
        y2 = _require_int(pt[2], f"{ctx}.pts[{idx}][2]")
        if not (0 <= x < F.size and 0 <= y1 < F.size and 0 <= y2 < F.size):
            raise ValueError(f"{ctx}.pts[{idx}]: coordinate outside F_{F.size}")
        tup = (x, y1, y2)
        if tup in seen:
            raise ValueError(f"{ctx}.pts[{idx}]: duplicate point {tup}")
        seen.add(tup)
        if F.pow(y1, a1) != F.eval_poly(f1, x) or F.pow(y2, a2) != F.eval_poly(f2, x):
            raise ValueError(f"{ctx}.pts[{idx}]={tup} NOT on Bi-Kummer curve")
        pts.append(tup)

    return {
        "a1": a1, "b1": b1, "a2": a2, "b2": b2,
        "g1": g1, "g2": g2, "r_inf": r_inf,
        "e1": e1, "e2": e2, "e_inf": e_inf,
        "c1": c1, "c2": c2, "g": g,
        "inf_count": inf_count, "inf_rational": inf_rational, "inf_pairs": inf_pairs,
        "pts": pts,
    }


def _eval_bi_kummer_monomial(
    F: ExactFiniteField,
    pts: list[tuple[int, int, int]],
    i: int,
    j1: int,
    j2: int,
) -> list[int]:
    return [F.mul(F.pow(x, i), F.mul(F.pow(y1, j1), F.pow(y2, j2))) for (x, y1, y2) in pts]


def _build_bi_kummer_rows(
    F: ExactFiniteField,
    info: dict[str, Any],
    div_spec: Any,
    ctx: str,
) -> tuple[list[list[int]], int, int]:
    """Build exact evaluation matrix for L(G) on a smooth Bi-Kummer fiber product curve."""
    a1, a2 = info["a1"], info["a2"]
    g1, g2, r_inf = info["g1"], info["g2"], info["r_inf"]
    e1, e2, e_inf = info["e1"], info["e2"], info["e_inf"]
    c1, c2, g = info["c1"], info["c2"], info["g"]
    inf_count = info["inf_count"]
    inf_pairs: list[tuple[int, int]] = info["inf_pairs"]
    pts: list[tuple[int, int, int]] = info["pts"]
    n_aff = len(pts)

    w1_pole = c1 * e2
    w2_pole = c2 * e1

    if inf_count == 0:
        if not isinstance(div_spec, dict) or set(div_spec.keys()) != {"M", "drop_inf"}:
            raise ValueError(f"{ctx}: affine Bi-Kummer divisor requires keys {{'M', 'drop_inf'}}")
        M = _require_int(div_spec["M"], f"{ctx}.M")
        r_drop = _require_int(div_spec["drop_inf"], f"{ctx}.drop_inf")
        if M < 0 or not (0 <= r_drop < r_inf):
            raise ValueError(f"{ctx}: invalid M={M}, drop_inf={r_drop} for r_inf={r_inf}")
        if M == 0 and not (r_inf == 1 and r_drop == 0):
            raise ValueError(f"{ctx}: M=0 is only permitted when r_inf==1 and drop_inf==0")
        if r_drop > 0 and not info["inf_rational"]:
            raise ValueError(f"{ctx}: drop_inf={r_drop} > 0 requires rational infinite places")
        deg_G = r_inf * M - r_drop
        if deg_G > n_aff + g - 2:
            raise ValueError(
                f"{ctx}: divisor degree deg(G)={deg_G} exceeds n_aff + g - 2 = {n_aff + g - 2}"
            )
        if r_inf == 1 and r_drop == 0:
            # Single place at infinity: allow M >= 0 with exact Feng-Rao bound!
            gens_raw = tuple(sorted({e_inf, w1_pole, w2_pole}))
            _verify_semigroup_genus(gens_raw, g, f"{ctx}.semigroup")
            mons: list[tuple[int, int, int, int]] = []
            for j1 in range(a1):
                for j2 in range(a2):
                    base_p = j1 * w1_pole + j2 * w2_pole
                    if base_p <= M:
                        for i in range((M - base_p) // e_inf + 1):
                            mons.append((i * e_inf + base_p, i, j1, j2))
            mons.sort()
            t_dim = len(mons)
            if t_dim < 1:
                raise ValueError(f"{ctx}: empty L(M P_inf) for M={M}")
            if M >= 2 * g - 1 and t_dim != M + 1 - g:
                raise ValueError(f"{ctx}: Bi-Kummer dim {t_dim} != M+1-g={M + 1 - g}")
            d_ord, rho_last = compute_feng_rao_order_bound(gens_raw, g, t_dim)
            if mons[-1][0] != rho_last:
                raise ValueError(f"{ctx}: pole mismatch {mons[-1][0]} != {rho_last}")
            rows = [_eval_bi_kummer_monomial(F, pts, i, j1, j2) for _, i, j1, j2 in mons]
            d_bound = max(d_ord, rho_last - (2 * g - 2))
            return rows, t_dim, d_bound

        if deg_G < 2 * g - 1:
            raise ValueError(f"{ctx}: Goppa bound requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")
        lower_mons: list[tuple[int, int, int, int]] = []
        top_mons: list[tuple[int, int, int, int]] = []
        for j1 in range(a1):
            for j2 in range(a2):
                base_p = j1 * w1_pole + j2 * w2_pole
                if base_p <= M:
                    max_i = (M - base_p) // e_inf
                    for i in range(max_i + 1):
                        po = i * e_inf + base_p
                        if po < M:
                            lower_mons.append((po, i, j1, j2))
                        else:
                            top_mons.append((po, i, j1, j2))
        lower_mons.sort()
        top_mons.sort()
        if r_drop == 0:
            all_mons = lower_mons + top_mons
            expected_t = deg_G + 1 - g
            if len(all_mons) != expected_t:
                raise ValueError(f"{ctx}: Bi-Kummer basis dim {len(all_mons)} != deg(G)+1-g={expected_t}")
            rows = [_eval_bi_kummer_monomial(F, pts, i, j1, j2) for _, i, j1, j2 in all_mons]
            return rows, expected_t, deg_G - (2 * g - 2)

        # r_drop > 0: impose vanishing at first r_drop rational infinite places via exact leading-term ratio!
        n_top = len(top_mons)
        if n_top < r_drop:
            raise ValueError(
                f"{ctx}: drop_inf={r_drop} exceeds available top-pole monomials ({n_top}) at M={M}"
            )
        # All top_mons share unique (j1 % e1, j2 % e2); leading ratio at (z1, z2) is z1^{k1} * z2^{k2}.
        j1_rem = top_mons[0][2] % e1
        j2_rem = top_mons[0][3] % e2
        k_pairs: list[tuple[int, int]] = []
        for _, _, j1, j2 in top_mons:
            if j1 % e1 != j1_rem or j2 % e2 != j2_rem:
                raise RuntimeError(f"{ctx}: internal top-pole congruence error")
            k_pairs.append((j1 // e1, j2 // e2))
        cond_mat = [
            [F.mul(F.pow(z1, k1), F.pow(z2, k2)) for (k1, k2) in k_pairs]
            for (z1, z2) in inf_pairs[:r_drop]
        ]
        if F.rank(cond_mat) != r_drop:
            raise ValueError(f"{ctx}: leading-value condition matrix rank < {r_drop}")
        ns_top = _fq_nullspace(F, cond_mat, n_top)
        if len(ns_top) != n_top - r_drop:
            raise ValueError(f"{ctx}: unexpected top nullspace dim {len(ns_top)} != {n_top - r_drop}")

        rows = [_eval_bi_kummer_monomial(F, pts, i, j1, j2) for _, i, j1, j2 in lower_mons]
        top_evals = [_eval_bi_kummer_monomial(F, pts, i, j1, j2) for _, i, j1, j2 in top_mons]
        for comb in ns_top:
            vec = [0] * n_aff
            for ci, te in zip(comb, top_evals):
                if ci:
                    for idx in range(n_aff):
                        if te[idx]:
                            vec[idx] = F.add(vec[idx], F.mul(ci, te[idx]))
            rows.append(vec)
        expected_t = deg_G + 1 - g
        if len(rows) != expected_t:
            raise ValueError(f"{ctx}: Bi-Kummer basis dim {len(rows)} != deg(G)+1-g={expected_t}")
        return rows, expected_t, deg_G - (2 * g - 2)

    # Projective Bi-Kummer (inf_count >= 1) via root-free monic P_x of exact degree m_deg!
    if not isinstance(div_spec, dict) or set(div_spec.keys()) != {"m_deg", "P_x"}:
        raise ValueError(f"{ctx}: projective Bi-Kummer divisor requires keys {{'m_deg', 'P_x'}}")
    m_deg = _require_int(div_spec["m_deg"], f"{ctx}.m_deg")
    if m_deg < 1 or m_deg > MAX_FENG_RAO_T:
        raise ValueError(f"{ctx}: invalid m_deg={m_deg}")
    M = m_deg * e_inf
    deg_G = m_deg * a1 * a2
    if deg_G < 2 * g - 1:
        raise ValueError(f"{ctx}: projective Goppa bound requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")
    if deg_G > n_aff + inf_count + g - 2:
        raise ValueError(
            f"{ctx}: projective divisor degree deg(G)={deg_G} exceeds n_tot + g - 2 = {n_aff + inf_count + g - 2}"
        )
    P_x = _validate_fq_poly(div_spec["P_x"], F, m_deg, f"{ctx}.P_x")
    if P_x[-1] != 1:
        raise ValueError(f"{ctx}.P_x: must be monic over F_{F.size}")
    for x_val in range(F.size):
        if F.eval_poly(P_x, x_val) == 0:
            raise ValueError(f"{ctx}.P_x: divisor polynomial has root x={x_val} in F_{F.size}")

    mons_p: list[tuple[int, int, int, int]] = []
    for j1 in range(a1):
        for j2 in range(a2):
            base_p = j1 * w1_pole + j2 * w2_pole
            if base_p <= M:
                for i in range((M - base_p) // e_inf + 1):
                    mons_p.append((i * e_inf + base_p, i, j1, j2))
    mons_p.sort()
    expected_t = deg_G + 1 - g
    if len(mons_p) != expected_t:
        raise ValueError(f"{ctx}: projective Bi-Kummer dim {len(mons_p)} != deg(G)+1-g={expected_t}")

    px_inv = [F.inv(F.eval_poly(P_x, x)) for (x, _, _) in pts]
    inf_slice = inf_pairs[:inf_count]
    rows_p: list[list[int]] = []
    for po, i, j1, j2 in mons_p:
        aff_vals = _eval_bi_kummer_monomial(F, pts, i, j1, j2)
        row = [F.mul(aff_vals[idx], px_inv[idx]) for idx in range(n_aff)]
        if po < M:
            row.extend([0] * inf_count)
        else:
            if j1 % e1 != 0 or j2 % e2 != 0:
                raise RuntimeError(f"{ctx}: top projective monomial congruence failure")
            k1 = j1 // e1
            k2 = j2 // e2
            for z1, z2 in inf_slice:
                row.append(F.mul(F.pow(z1, k1), F.pow(z2, k2)))
        rows_p.append(row)
    return rows_p, expected_t, deg_G - (2 * g - 2)


def _validate_additive_y_terms(raw: Any, F: ExactFiniteField, a: int, ctx: str) -> list[tuple[int, int]]:
    p = F.p
    if a < p:
        raise ValueError(f"{ctx}: a={a} must be >= p={p}")
    rem = a
    s = 0
    while rem % p == 0:
        rem //= p
        s += 1
    if rem != 1 or s < 1:
        raise ValueError(f"{ctx}: a={a} must be a positive power of p={p}")
    if not isinstance(raw, list) or len(raw) < 2:
        raise ValueError(f"{ctx}: y_terms must be a list of >= 2 [deg, coeff] pairs")
    seen_degs: set[int] = set()
    terms: list[tuple[int, int]] = []
    allowed = {p ** j for j in range(s + 1)}
    for idx, pair in enumerate(raw):
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError(f"{ctx}[{idx}]: expected [deg, coeff]")
        deg_i = _require_int(pair[0], f"{ctx}[{idx}][0]")
        coef_i = _require_int(pair[1], f"{ctx}[{idx}][1]")
        if deg_i not in allowed or deg_i in seen_degs:
            raise ValueError(f"{ctx}[{idx}]: invalid/duplicate additive degree {deg_i}")
        if not (1 <= coef_i < F.size):
            raise ValueError(f"{ctx}[{idx}]: coeff {coef_i} outside [1, {F.size})")
        seen_degs.add(deg_i)
        terms.append((deg_i, coef_i))
    if 1 not in seen_degs or a not in seen_degs:
        raise ValueError(f"{ctx}: additive y_terms must include deg 1 and deg {a}")
    return terms


def _eval_additive(F: ExactFiniteField, terms: list[tuple[int, int]], y: int) -> int:
    acc = 0
    for deg_i, coef_i in terms:
        acc = F.add(acc, F.mul(coef_i, F.pow(y, deg_i)))
    return acc


def _cab_monomials(a: int, b: int, max_pole: int) -> list[tuple[int, int, int]]:
    mons: list[tuple[int, int, int]] = []
    for j in range(a):
        bj = b * j
        if bj > max_pole:
            break
        max_i = (max_pole - bj) // a
        for i in range(max_i + 1):
            mons.append((a * i + bj, i, j))
    mons.sort()
    return mons


def _validate_cab_spec_and_pts(
    F: ExactFiniteField,
    spec: Any,
    pts_raw: Any,
    expected_aff_len: int,
    ctx: str,
) -> tuple[int, int, int, list[tuple[int, int]]]:
    if not isinstance(spec, dict) or set(spec.keys()) != CAB_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid C_{{a,b}} keys")
    eq_type = spec["eq_type"]
    if eq_type not in CAB_EQ_TYPES:
        raise ValueError(f"{ctx}: unsupported eq_type {eq_type!r}")
    a = _require_int(spec["a"], f"{ctx}.a")
    b = _require_int(spec["b"], f"{ctx}.b")
    if a < 2 or b < 2 or a > MAX_CAB_DEGREE or b > MAX_CAB_DEGREE or math.gcd(a, b) != 1:
        raise ValueError(f"{ctx}: C_{{a,b}} requires 2<=a,b<={MAX_CAB_DEGREE}, gcd(a,b)==1; got ({a},{b})")
    g = (a - 1) * (b - 1) // 2
    if g > MAX_CURVE_GENUS:
        raise ValueError(f"{ctx}: C_{{a,b}} genus g={g} exceeds MAX_CURVE_GENUS={MAX_CURVE_GENUS}")
    f_coeffs = _validate_fq_poly(spec["f_coeffs"], F, b, f"{ctx}.f_coeffs")
    y_terms: list[tuple[int, int]] = []
    h_coeffs: list[int] = []

    if eq_type == "kummer":
        if spec["y_terms"] is not None or spec["h_coeffs"] is not None:
            raise ValueError(f"{ctx}: kummer requires y_terms=null and h_coeffs=null")
        if a % F.p == 0:
            raise ValueError(f"{ctx}: kummer requires p={F.p} not dividing a={a}")
        if not _fq_is_squarefree(F, f_coeffs):
            raise ValueError(f"{ctx}: kummer f(x) is NOT squarefree over F_{F.size}")
    elif eq_type == "additive":
        if spec["h_coeffs"] is not None:
            raise ValueError(f"{ctx}: additive requires h_coeffs=null")
        if b % F.p == 0:
            raise ValueError(f"{ctx}: additive requires p={F.p} not dividing b={b}")
        y_terms = _validate_additive_y_terms(spec["y_terms"], F, a, f"{ctx}.y_terms")
    else:
        if spec["y_terms"] is not None:
            raise ValueError(f"{ctx}: char2_hyperelliptic requires y_terms=null")
        if F.p != 2 or a != 2 or b % 2 != 1 or b < 3:
            raise ValueError(f"{ctx}: char2_hyperelliptic requires p=2, a=2, odd b>=3")
        raw_h = spec["h_coeffs"]
        if not isinstance(raw_h, list) or not (1 <= len(raw_h) <= g + 1):
            raise ValueError(f"{ctx}: h_coeffs must be non-empty list of length <= g+1={g + 1}")
        h_coeffs = [_require_int(c, f"{ctx}.h_coeffs[{i}]") for i, c in enumerate(raw_h)]
        if any(not (0 <= c < F.size) for c in h_coeffs):
            raise ValueError(f"{ctx}: h_coeffs entry out of range")
        h_coeffs = _fq_poly_strip(h_coeffs)
        if not h_coeffs:
            raise ValueError(f"{ctx}: char2_hyperelliptic h(x) must be nonzero")
        hp = _fq_poly_deriv(F, h_coeffs)
        fp = _fq_poly_deriv(F, f_coeffs)
        disc_poly = _fq_poly_add(
            F,
            _fq_poly_mul(F, _fq_poly_mul(F, hp, hp), f_coeffs),
            _fq_poly_mul(F, fp, fp),
        )
        if len(_fq_poly_gcd(F, h_coeffs, disc_poly)) != 1:
            raise ValueError(f"{ctx}: char2_hyperelliptic curve is SINGULAR")

    if not isinstance(pts_raw, list) or len(pts_raw) != expected_aff_len:
        raise ValueError(f"{ctx}: pts must have length {expected_aff_len}")
    pts: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 2:
            raise ValueError(f"{ctx}.pts[{idx}]: expected [x, y]")
        x = _require_int(pt[0], f"{ctx}.pts[{idx}][0]")
        y = _require_int(pt[1], f"{ctx}.pts[{idx}][1]")
        if not (0 <= x < F.size and 0 <= y < F.size) or (x, y) in seen:
            raise ValueError(f"{ctx}.pts[{idx}]: invalid/duplicate point {(x, y)}")
        seen.add((x, y))
        rhs = F.eval_poly(f_coeffs, x)
        if eq_type == "kummer":
            lhs = F.pow(y, a)
        elif eq_type == "additive":
            lhs = _eval_additive(F, y_terms, y)
        else:
            lhs = F.add(F.mul(y, y), F.mul(F.eval_poly(h_coeffs, x), y))
        if lhs != rhs:
            raise ValueError(f"{ctx}.pts[{idx}]={(x, y)} NOT on curve")
        pts.append((x, y))
    return a, b, g, pts


def _eval_cab_monomial_rows(
    F: ExactFiniteField, a: int, b: int, max_pole: int, pts: list[tuple[int, int]]
) -> tuple[list[tuple[int, int, int]], list[list[int]]]:
    mons = _cab_monomials(a, b, max_pole)
    n_aff = len(pts)
    if not mons:
        return [], []
    max_i = max(mi for _, mi, _ in mons)
    x_pows = [[1] * n_aff for _ in range(max_i + 1)]
    for i in range(1, max_i + 1):
        prev = x_pows[i - 1]
        x_pows[i] = [F.mul(prev[j], pts[j][0]) for j in range(n_aff)]
    y_pows = [[1] * n_aff for _ in range(a)]
    for j_exp in range(1, a):
        prev = y_pows[j_exp - 1]
        y_pows[j_exp] = [F.mul(prev[j], pts[j][1]) for j in range(n_aff)]
    rows = [
        [F.mul(x_pows[i][idx], y_pows[j_exp][idx]) for idx in range(n_aff)]
        for (_, i, j_exp) in mons
    ]
    return mons, rows


def _build_projective_rows_from_basis(
    F: ExactFiniteField,
    base_rows: list[list[int]],
    poles: list[int],
    div_spec: Any,
    g: int,
    ctx: str,
) -> tuple[list[list[int]], int, int]:
    """Evaluate C_L(D_aff U {P_inf}, E_M) via explicit root-free divisor polynomial P(x, y)."""
    if not isinstance(div_spec, dict) or set(div_spec.keys()) != {"M", "P_coeffs"}:
        raise ValueError(f"{ctx}: projective divisor requires keys {{'M', 'P_coeffs'}}")
    M = _require_int(div_spec["M"], f"{ctx}.M")
    if M < 2 * g - 1:
        raise ValueError(f"{ctx}: projective Goppa bound requires M={M} >= 2g-1={2 * g - 1}")
    sel = [idx for idx, po in enumerate(poles) if po <= M]
    if not sel or poles[sel[-1]] != M:
        raise ValueError(f"{ctx}: pole order M={M} not realized in H(P_infty)")
    t_dim = len(sel)
    expected_dim = M + 1 - g
    if t_dim != expected_dim:
        raise ValueError(f"{ctx}: basis dim {t_dim} != Riemann-Roch M+1-g={expected_dim}")
    raw_p = div_spec["P_coeffs"]
    if not isinstance(raw_p, list) or len(raw_p) != t_dim:
        raise ValueError(f"{ctx}.P_coeffs: expected length {t_dim}")
    p_coeffs = [_require_int(c, f"{ctx}.P_coeffs[{i}]") for i, c in enumerate(raw_p)]
    if any(not (0 <= c < F.size) for c in p_coeffs) or p_coeffs[-1] == 0:
        raise ValueError(f"{ctx}.P_coeffs: entries must be in F_{F.size} with nonzero top coeff")

    n_aff = len(base_rows[0])
    p_eval = [0] * n_aff
    for c_i, b_idx in zip(p_coeffs, sel):
        if c_i:
            brow = base_rows[b_idx]
            for j in range(n_aff):
                if brow[j]:
                    p_eval[j] = F.add(p_eval[j], F.mul(c_i, brow[j]))
    for j, pv in enumerate(p_eval):
        if pv == 0:
            raise ValueError(f"{ctx}: root-free divisor polynomial P vanishes at affine point {j}")
    p_inv = [F.inv(pv) for pv in p_eval]
    inv_top = F.inv(p_coeffs[-1])

    H_rows: list[list[int]] = []
    for r_i, b_idx in enumerate(sel):
        brow = base_rows[b_idx]
        row = [F.mul(brow[j], p_inv[j]) for j in range(n_aff)]
        row.append(inv_top if r_i == t_dim - 1 else 0)
        H_rows.append(row)
    return H_rows, t_dim, M - (2 * g - 2)


def _as_reduced_deg(F: ExactFiniteField, poly: list[int]) -> int:
    """Exact Artin-Schreier minimal pole degree m_AS(f) after reducing y -> y + c*x^k."""
    p = F.p
    cur = _fq_poly_strip(poly)
    while cur:
        d = len(cur) - 1
        if d == 0:
            return 0
        if d % p != 0:
            return d
        lead = cur[d]
        c = F.pow(lead, F.size // p)
        if F.pow(c, p) != lead:
            raise ValueError("Internal Frobenius root error")
        k_deg = d // p
        cur[d] = 0
        cur[k_deg] = F.add(cur[k_deg], c)
        cur = _fq_poly_strip(cur)
    return 0


def _as_elem_mul(
    F: ExactFiniteField,
    f_polys: list[list[int]],
    a: list[list[int]],
    b: list[list[int]],
) -> list[list[int]]:
    p = F.p
    r = len(f_polys)
    dim = len(a)
    if p == 2:
        out: list[list[int]] = [[] for _ in range(dim)]
        for m1 in range(dim):
            pa = a[m1]
            if not pa:
                continue
            for m2 in range(dim):
                pb = b[m2]
                if not pb:
                    continue
                prod = _fq_poly_mul(F, pa, pb)
                shared = m1 & m2
                base = m1 ^ m2
                if shared == 0:
                    out[base] = _fq_poly_add(F, out[base], prod)
                else:
                    terms: list[tuple[int, list[int]]] = [(base, prod)]
                    for bit in range(r):
                        if shared & (1 << bit):
                            fp = f_polys[bit]
                            nxt: list[tuple[int, list[int]]] = []
                            for msk, pr in terms:
                                nxt.append((msk | (1 << bit), pr))
                                nxt.append((msk, _fq_poly_mul(F, pr, fp)))
                            terms = nxt
                    for msk, pr in terms:
                        out[msk] = _fq_poly_add(F, out[msk], pr)
        return out

    # p == 3, r == 2: basis index = e1 + 3*e2
    f0, f1 = f_polys[0], f_polys[1]

    def reduce_pow(e_tot: int, fp: list[int]) -> list[tuple[int, list[int]]]:
        if e_tot < 3:
            return [(e_tot, [1])]
        if e_tot == 3:
            return [(1, [1]), (0, fp)]
        return [(2, [1]), (1, fp)]

    out3: list[list[int]] = [[] for _ in range(9)]
    for i1 in range(9):
        pa = a[i1]
        if not pa:
            continue
        e1a, e2a = i1 % 3, i1 // 3
        for i2 in range(9):
            pb = b[i2]
            if not pb:
                continue
            e1b, e2b = i2 % 3, i2 // 3
            prod = _fq_poly_mul(F, pa, pb)
            r1 = reduce_pow(e1a + e1b, f0)
            r2 = reduce_pow(e2a + e2b, f1)
            for k1, p1 in r1:
                pr1 = _fq_poly_mul(F, prod, p1)
                for k2, p2 in r2:
                    idx = k1 + 3 * k2
                    out3[idx] = _fq_poly_add(F, out3[idx], _fq_poly_mul(F, pr1, p2))
    return out3


def _as_galois_shift(F: ExactFiniteField, elem: list[list[int]], shifts: tuple[int, ...]) -> list[list[int]]:
    p = F.p
    r = len(shifts)
    dim = len(elem)
    if p == 2:
        out: list[list[int]] = [[] for _ in range(dim)]
        for msk in range(dim):
            pa = elem[msk]
            if not pa:
                continue
            terms: list[int] = [0]
            for bit in range(r):
                if msk & (1 << bit):
                    if shifts[bit]:
                        terms = [t | (1 << bit) for t in terms] + list(terms)
                    else:
                        terms = [t | (1 << bit) for t in terms]
            for t in terms:
                out[t] = _fq_poly_add(F, out[t], pa)
        return out

    # p == 3, r == 2
    s0, s1 = shifts[0], shifts[1]

    def expand_y(e: int, s: int) -> list[tuple[int, int]]:
        if e == 0 or s == 0:
            return [(e, 1)]
        if e == 1:
            return [(1, 1), (0, s)]
        return [(2, 1), (1, (2 * s) % 3), (0, (s * s) % 3)]

    out3: list[list[int]] = [[] for _ in range(9)]
    for idx in range(9):
        pa = elem[idx]
        if not pa:
            continue
        e0, e1 = idx % 3, idx // 3
        for k0, c0 in expand_y(e0, s0):
            for k1, c1 in expand_y(e1, s1):
                c = (c0 * c1) % 3
                if c:
                    scaled = [F.mul(coef, c) for coef in pa]
                    out3[k0 + 3 * k1] = _fq_poly_add(F, out3[k0 + 3 * k1], scaled)
    return out3


def _as_galois_norm_deg(F: ExactFiniteField, f_polys: list[list[int]], elem: list[list[int]]) -> int:
    p = F.p
    r = len(f_polys)
    dim = len(elem)
    acc: list[list[int]] = [[1]] + [[] for _ in range(dim - 1)]
    if p == 2:
        for mask in range(1 << r):
            shifts = tuple((mask >> b) & 1 for b in range(r))
            acc = _as_elem_mul(F, f_polys, acc, _as_galois_shift(F, elem, shifts))
    else:
        for s0 in range(3):
            for s1 in range(3):
                acc = _as_elem_mul(F, f_polys, acc, _as_galois_shift(F, elem, (s0, s1)))
    if any(acc[k] for k in range(1, dim)):
        raise ValueError("Galois norm is not invariant in F_q[x]")
    if not acc[0]:
        raise ValueError("Generator has identically zero Galois norm")
    return len(acc[0]) - 1


def _validate_multi_as_spec_and_pts(
    F: ExactFiniteField,
    spec: Any,
    pts_raw: Any,
    n_tot: int,
    ctx: str,
) -> tuple[int, int, bool, tuple[int, ...], list[list[list[int]]], list[tuple[int, ...]]]:
    if not isinstance(spec, dict) or set(spec.keys()) != MULTI_AS_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid multi_as_fiber keys")
    r = _require_int(spec["r"], f"{ctx}.r")
    include_inf = _require_bool(spec["include_inf"], f"{ctx}.include_inf")
    p = F.p
    if p == 2:
        if r not in (2, 3, 4):
            raise ValueError(f"{ctx}: p=2 multi_as_fiber supports r in {{2,3,4}}, got {r}")
        dim = 1 << r
    elif p == 3:
        if r != 2:
            raise ValueError(f"{ctx}: p=3 multi_as_fiber supports r == 2, got {r}")
        dim = 9
    else:
        raise ValueError(f"{ctx}: multi_as_fiber requires p in {{2, 3}}, got p={p}")

    raw_fp = spec["f_polys"]
    if not isinstance(raw_fp, list) or len(raw_fp) != r:
        raise ValueError(f"{ctx}.f_polys: expected list of {r} polynomials")
    f_polys: list[list[int]] = []
    for idx, fp in enumerate(raw_fp):
        if not isinstance(fp, list) or not (2 <= len(fp) <= MAX_MULTI_AS_POLY_DEG + 1):
            raise ValueError(f"{ctx}.f_polys[{idx}]: invalid length")
        coeffs = [_require_int(c, f"{ctx}.f_polys[{idx}][{j}]") for j, c in enumerate(fp)]
        if any(not (0 <= c < F.size) for c in coeffs) or coeffs[-1] == 0:
            raise ValueError(f"{ctx}.f_polys[{idx}]: coeff out of range or zero leading coeff")
        if (len(coeffs) - 1) % p == 0:
            raise ValueError(f"{ctx}.f_polys[{idx}]: degree {len(coeffs) - 1} must not be divisible by p={p}")
        f_polys.append(coeffs)

    # Exact Kani-Rosen genus over all (p^r - 1)/(p - 1) cyclic subcovers!
    g_total = 0
    if p == 2:
        for mask in range(1, 1 << r):
            comb: list[int] = []
            for bit in range(r):
                if mask & (1 << bit):
                    comb = _fq_poly_add(F, comb, f_polys[bit])
            m_red = _as_reduced_deg(F, comb)
            if m_red < 1:
                raise ValueError(f"{ctx}: f_polys are Artin-Schreier dependent (mask={mask})")
            g_total += (m_red - 1) // 2
    else:
        for c0, c1 in ((1, 0), (0, 1), (1, 1), (1, 2)):
            comb = _fq_poly_add(
                F,
                [F.mul(c, c0) for c in f_polys[0]],
                [F.mul(c, c1) for c in f_polys[1]],
            )
            m_red = _as_reduced_deg(F, comb)
            if m_red < 1:
                raise ValueError(f"{ctx}: p=3 f_polys are Artin-Schreier dependent ({c0},{c1})")
            g_total += m_red - 1

    if not (1 <= g_total <= MAX_CURVE_GENUS):
        raise ValueError(f"{ctx}: Kani-Rosen genus g={g_total} outside [1, {MAX_CURVE_GENUS}]")

    raw_gens = spec["gen_polys"]
    if not isinstance(raw_gens, list) or not (1 <= len(raw_gens) <= 12):
        raise ValueError(f"{ctx}.gen_polys: expected 1..12 generator specs")
    gen_elems: list[list[list[int]]] = []
    gen_poles: list[int] = []
    for g_idx, gspec in enumerate(raw_gens):
        if not isinstance(gspec, list) or not gspec:
            raise ValueError(f"{ctx}.gen_polys[{g_idx}]: expected non-empty [[b_idx, x_poly], ...]")
        elem: list[list[int]] = [[] for _ in range(dim)]
        seen_b: set[int] = set()
        for t_idx, term in enumerate(gspec):
            if not isinstance(term, list) or len(term) != 2:
                raise ValueError(f"{ctx}.gen_polys[{g_idx}][{t_idx}]: expected [b_idx, x_poly]")
            b_idx = _require_int(term[0], f"{ctx}.gen_polys[{g_idx}][{t_idx}][0]")
            if not (0 <= b_idx < dim) or b_idx in seen_b:
                raise ValueError(f"{ctx}.gen_polys[{g_idx}][{t_idx}]: bad/duplicate basis idx {b_idx}")
            seen_b.add(b_idx)
            xp_raw = term[1]
            if not isinstance(xp_raw, list) or not (1 <= len(xp_raw) <= MAX_MULTI_AS_POLY_DEG + 1):
                raise ValueError(f"{ctx}.gen_polys[{g_idx}][{t_idx}]: invalid x_poly length")
            xp = [_require_int(c, f"{ctx}.gen_polys[{g_idx}][{t_idx}].x[{k}]") for k, c in enumerate(xp_raw)]
            if any(not (0 <= c < F.size) for c in xp):
                raise ValueError(f"{ctx}.gen_polys[{g_idx}][{t_idx}]: coeff outside F_{F.size}")
            xp = _fq_poly_strip(xp)
            if not xp:
                raise ValueError(f"{ctx}.gen_polys[{g_idx}][{t_idx}]: zero x_poly forbidden")
            elem[b_idx] = xp
        pole_ord = _as_galois_norm_deg(F, f_polys, elem)
        if pole_ord < 1:
            raise ValueError(f"{ctx}.gen_polys[{g_idx}]: constant generator pole=0")
        gen_elems.append(elem)
        gen_poles.append(pole_ord)

    if len(set(gen_poles)) != len(gen_poles):
        raise ValueError(f"{ctx}: duplicate generator pole orders {gen_poles}")
    gens_tuple = tuple(sorted(gen_poles))
    order_idx = sorted(range(len(gen_poles)), key=lambda i: gen_poles[i])
    gen_elems = [gen_elems[i] for i in order_idx]
    _verify_semigroup_genus(gens_tuple, g_total, f"{ctx}.multi_as_semigroup")

    n_aff = n_tot - (1 if include_inf else 0)
    if n_aff < 1 or not isinstance(pts_raw, list) or len(pts_raw) != n_aff:
        raise ValueError(f"{ctx}: pts must have length {n_aff}")
    pts: list[tuple[int, ...]] = []
    seen_pts: set[tuple[int, ...]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != r + 1:
            raise ValueError(f"{ctx}.pts[{idx}]: expected [x, y_1, ..., y_{r}]")
        coords = tuple(_require_int(c, f"{ctx}.pts[{idx}][{j}]") for j, c in enumerate(pt))
        if any(not (0 <= c < F.size) for c in coords) or coords in seen_pts:
            raise ValueError(f"{ctx}.pts[{idx}]: invalid/duplicate point {coords}")
        seen_pts.add(coords)
        x = coords[0]
        for j in range(r):
            yj = coords[1 + j]
            if F.sub(F.pow(yj, p), yj) != F.eval_poly(f_polys[j], x):
                raise ValueError(f"{ctx}.pts[{idx}]={coords} fails AS equation {j}")
        pts.append(coords)
    return r, g_total, include_inf, gens_tuple, gen_elems, pts


def _eval_multi_as_basis(
    F: ExactFiniteField,
    r: int,
    gens: tuple[int, ...],
    gen_elems: list[list[list[int]]],
    pts: list[tuple[int, ...]],
    max_pole: int,
) -> tuple[list[int], list[list[int]]]:
    p = F.p
    dim = (1 << r) if p == 2 else 9
    n_aff = len(pts)

    g_vals: list[list[int]] = []
    for elem in gen_elems:
        row = [0] * n_aff
        for pt_i, coords in enumerate(pts):
            x = coords[0]
            ys = coords[1:]
            acc = 0
            for b_idx in range(dim):
                xp = elem[b_idx]
                if not xp:
                    continue
                xv = F.eval_poly(xp, x)
                if xv == 0:
                    continue
                if p == 2:
                    ym = 1
                    for bit in range(r):
                        if b_idx & (1 << bit):
                            ym = F.mul(ym, ys[bit])
                else:
                    ym = F.mul(F.pow(ys[0], b_idx % 3), F.pow(ys[1], b_idx // 3))
                acc = F.add(acc, F.mul(xv, ym))
            row[pt_i] = acc
        g_vals.append(row)

    by_pole: dict[int, list[int]] = {0: [1] * n_aff}
    for v in range(1, max_pole + 1):
        for g_pole, gv in zip(gens, g_vals):
            prev = v - g_pole
            if prev >= 0 and prev in by_pole:
                pr = by_pole[prev]
                by_pole[v] = [F.mul(pr[j], gv[j]) for j in range(n_aff)]
                break
    poles = sorted(by_pole.keys())
    return poles, [by_pole[po] for po in poles]


def _validate_char2_herm_as_spec_and_pts(
    F: ExactFiniteField,
    spec: Any,
    pts_raw: Any,
    n_tot: int,
    ctx: str,
) -> tuple[int, int, bool, list[tuple[int, int, int]]]:
    if F.p != 2:
        raise ValueError(f"{ctx}: char2_herm_as requires characteristic p=2, got p={F.p}")
    if not isinstance(spec, dict) or set(spec.keys()) != CHAR2_HERM_AS_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid char2_herm_as keys")
    d3 = _require_int(spec["d3"], f"{ctx}.d3")
    d0 = _require_int(spec["d0"], f"{ctx}.d0")
    include_inf = _require_bool(spec["include_inf"], f"{ctx}.include_inf")
    if not (1 <= d3 < F.size and 0 <= d0 < F.size):
        raise ValueError(f"{ctx}: invalid (d3={d3}, d0={d0}) for F_{F.size}")
    n_aff = n_tot - (1 if include_inf else 0)
    if n_aff < 1 or not isinstance(pts_raw, list) or len(pts_raw) != n_aff:
        raise ValueError(f"{ctx}: pts must have length {n_aff}")
    pts: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 3:
            raise ValueError(f"{ctx}.pts[{idx}]: expected [x, y, z]")
        x = _require_int(pt[0], f"{ctx}.pts[{idx}][0]")
        y = _require_int(pt[1], f"{ctx}.pts[{idx}][1]")
        z = _require_int(pt[2], f"{ctx}.pts[{idx}][2]")
        if not (0 <= x < F.size and 0 <= y < F.size and 0 <= z < F.size) or (x, y, z) in seen:
            raise ValueError(f"{ctx}.pts[{idx}]: invalid/duplicate point {(x, y, z)}")
        seen.add((x, y, z))
        if F.add(F.pow(y, 4), y) != F.pow(x, 5):
            raise ValueError(f"{ctx}.pts[{idx}]={(x, y, z)} fails y^4 + y = x^5")
        if F.add(F.mul(z, z), z) != F.add(F.mul(d3, F.pow(x, 3)), d0):
            raise ValueError(f"{ctx}.pts[{idx}]={(x, y, z)} fails z^2 + z = d3*x^3 + d0")
        pts.append((x, y, z))
    return d3, d0, include_inf, pts


def _eval_char2_herm_as_basis(
    F: ExactFiniteField,
    pts: list[tuple[int, int, int]],
    d3: int,
    max_pole: int,
) -> tuple[list[int], list[list[int]]]:
    n_aff = len(pts)
    sqrt_e = 1 << (F.deg - 1)
    d3_1_2 = F.pow(d3, sqrt_e)
    d3_1_4 = F.pow(d3_1_2, sqrt_e)
    d3_3_4 = F.mul(d3_1_2, d3_1_4)
    if F.mul(d3_1_2, d3_1_2) != d3 or F.mul(d3_1_4, d3_1_4) != d3_1_2:
        raise ValueError("Internal char-2 root check failed for char2_herm_as")
    xs = [pt[0] for pt in pts]
    ys = [pt[1] for pt in pts]
    zs = [pt[2] for pt in pts]
    ws = [F.add(F.mul(xs[i], zs[i]), F.mul(d3_1_2, F.mul(ys[i], ys[i]))) for i in range(n_aff)]
    e19 = [F.add(F.mul(d3_1_4, F.mul(ys[i], zs[i])), F.mul(d3_1_2, F.mul(xs[i], ws[i]))) for i in range(n_aff)]
    e21 = [F.add(F.mul(ys[i], ws[i]), F.mul(d3_1_4, F.pow(xs[i], 3))) for i in range(n_aff)]
    e23 = [F.add(F.mul(ws[i], zs[i]), F.mul(d3_3_4, F.mul(F.mul(xs[i], xs[i]), ys[i]))) for i in range(n_aff)]
    gen_rows = [xs, ys, zs, ws, e19, e21, e23]
    by_pole: dict[int, list[int]] = {0: [1] * n_aff}
    for v in range(1, max_pole + 1):
        for g_pole, gv in zip(CHAR2_HERM_AS_GENS, gen_rows):
            prev = v - g_pole
            if prev >= 0 and prev in by_pole:
                pr = by_pole[prev]
                by_pole[v] = [F.mul(pr[j], gv[j]) for j in range(n_aff)]
                break
    poles = sorted(by_pole.keys())
    return poles, [by_pole[po] for po in poles]


def _evaluate_frob_curve_divisors(
    F: ExactFiniteField,
    curve_kind: str,
    curve_spec: Any,
    pts_raw: Any,
    n_eval: int,
    div_specs: list[tuple[str, Any]],
    ctx: str,
) -> list[tuple[list[list[int]], int, int]]:
    """Evaluate one or more divisors on cab_affine / cab_projective / multi_as_fiber / char2_herm_as."""
    if curve_kind not in FROB_CURVE_KINDS:
        raise ValueError(f"{ctx}: unsupported curve_kind {curve_kind!r}")

    if curve_kind == "cab_affine":
        a, b, g, pts = _validate_cab_spec_and_pts(F, curve_spec, pts_raw, n_eval, ctx)
        gens = (a, b)
        parsed_t: list[tuple[int, int, int]] = []
        max_rho = 0
        for dlabel, dspec in div_specs:
            if not isinstance(dspec, dict) or set(dspec.keys()) != {"t"}:
                raise ValueError(f"{ctx}.{dlabel}: cab_affine divisor requires {{'t': int}}")
            tv = _require_int(dspec["t"], f"{ctx}.{dlabel}.t")
            if not (1 <= tv < n_eval):
                raise ValueError(f"{ctx}.{dlabel}.t={tv} outside [1, {n_eval - 1}]")
            d_ord, rho = compute_feng_rao_order_bound(gens, g, tv)
            parsed_t.append((tv, d_ord, rho))
            if rho > max_rho:
                max_rho = rho
        mons, all_rows = _eval_cab_monomial_rows(F, a, b, max_rho, pts)
        out: list[tuple[list[list[int]], int, int]] = []
        for (tv, d_ord, rho), (dlabel, _) in zip(parsed_t, div_specs):
            if len(all_rows) < tv or mons[tv - 1][0] != rho:
                raise ValueError(f"{ctx}.{dlabel}: monomial basis mismatch")
            out.append((all_rows[:tv], tv, d_ord))
        return out

    if curve_kind == "cab_projective":
        if n_eval < 2:
            raise ValueError(f"{ctx}: cab_projective requires n_eval >= 2")
        a, b, g, pts = _validate_cab_spec_and_pts(F, curve_spec, pts_raw, n_eval - 1, ctx)
        max_M = max(
            _require_int(ds["M"], f"{ctx}.{dl}.M")
            if isinstance(ds, dict) and "M" in ds else -1
            for dl, ds in div_specs
        )
        if max_M < 2 * g - 1 or max_M > MAX_FENG_RAO_T + 2 * MAX_CURVE_GENUS:
            raise ValueError(f"{ctx}: invalid projective M={max_M}")
        mons, base_rows = _eval_cab_monomial_rows(F, a, b, max_M, pts)
        poles = [po for po, _, _ in mons]
        return [
            _build_projective_rows_from_basis(F, base_rows, poles, ds, g, f"{ctx}.{dl}")
            for dl, ds in div_specs
        ]

    if curve_kind == "multi_as_fiber":
        r, g, include_inf, gens, gen_elems, pts = _validate_multi_as_spec_and_pts(
            F, curve_spec, pts_raw, n_eval, ctx
        )
        if not include_inf:
            parsed_m: list[tuple[int, int, int]] = []
            max_rho = 0
            for dlabel, dspec in div_specs:
                if not isinstance(dspec, dict) or set(dspec.keys()) != {"t"}:
                    raise ValueError(f"{ctx}.{dlabel}: affine multi_as_fiber requires {{'t': int}}")
                tv = _require_int(dspec["t"], f"{ctx}.{dlabel}.t")
                if not (1 <= tv < n_eval):
                    raise ValueError(f"{ctx}.{dlabel}.t={tv} outside [1, {n_eval - 1}]")
                d_ord, rho = compute_feng_rao_order_bound(gens, g, tv)
                parsed_m.append((tv, d_ord, rho))
                if rho > max_rho:
                    max_rho = rho
            poles, all_rows = _eval_multi_as_basis(F, r, gens, gen_elems, pts, max_rho)
            out_m: list[tuple[list[list[int]], int, int]] = []
            for (tv, d_ord, rho), (dlabel, _) in zip(parsed_m, div_specs):
                if len(all_rows) < tv or poles[tv - 1] != rho:
                    raise ValueError(f"{ctx}.{dlabel}: multi_as basis mismatch")
                out_m.append((all_rows[:tv], tv, d_ord))
            return out_m
        max_M = max(
            _require_int(ds["M"], f"{ctx}.{dl}.M")
            if isinstance(ds, dict) and "M" in ds else -1
            for dl, ds in div_specs
        )
        if max_M < 2 * g - 1 or max_M > MAX_FENG_RAO_T + 2 * MAX_CURVE_GENUS:
            raise ValueError(f"{ctx}: invalid projective multi_as M={max_M}")
        poles, base_rows = _eval_multi_as_basis(F, r, gens, gen_elems, pts, max_M)
        return [
            _build_projective_rows_from_basis(F, base_rows, poles, ds, g, f"{ctx}.{dl}")
            for dl, ds in div_specs
        ]

    # char2_herm_as
    d3, _d0, include_inf, pts_ha = _validate_char2_herm_as_spec_and_pts(
        F, curve_spec, pts_raw, n_eval, ctx
    )
    g = 13
    if not include_inf:
        parsed_ha: list[tuple[int, int, int]] = []
        max_rho = 0
        for dlabel, dspec in div_specs:
            if not isinstance(dspec, dict) or set(dspec.keys()) != {"t"}:
                raise ValueError(f"{ctx}.{dlabel}: affine char2_herm_as requires {{'t': int}}")
            tv = _require_int(dspec["t"], f"{ctx}.{dlabel}.t")
            if not (1 <= tv < n_eval):
                raise ValueError(f"{ctx}.{dlabel}.t={tv} outside [1, {n_eval - 1}]")
            d_ord, rho = compute_feng_rao_order_bound(CHAR2_HERM_AS_GENS, g, tv)
            parsed_ha.append((tv, d_ord, rho))
            if rho > max_rho:
                max_rho = rho
        poles, all_rows = _eval_char2_herm_as_basis(F, pts_ha, d3, max_rho)
        out_ha: list[tuple[list[list[int]], int, int]] = []
        for (tv, d_ord, rho), (dlabel, _) in zip(parsed_ha, div_specs):
            if len(all_rows) < tv or poles[tv - 1] != rho:
                raise ValueError(f"{ctx}.{dlabel}: char2_herm_as basis mismatch")
            out_ha.append((all_rows[:tv], tv, d_ord))
        return out_ha
    max_M = max(
        _require_int(ds["M"], f"{ctx}.{dl}.M")
        if isinstance(ds, dict) and "M" in ds else -1
        for dl, ds in div_specs
    )
    if max_M < 2 * g - 1 or max_M > MAX_FENG_RAO_T + 2 * MAX_CURVE_GENUS:
        raise ValueError(f"{ctx}: invalid projective char2_herm_as M={max_M}")
    poles, base_rows = _eval_char2_herm_as_basis(F, pts_ha, d3, max_M)
    return [
        _build_projective_rows_from_basis(F, base_rows, poles, ds, g, f"{ctx}.{dl}")
        for dl, ds in div_specs
    ]


@functools.lru_cache(maxsize=64)
def _frob_r1_context(
    p: int, m: int, mod_poly: tuple[int, ...]
) -> tuple[list[int], list[list[int]], list[list[int]], list[int]]:
    F2 = _get_field(p, mod_poly)
    deg2 = 2 * m
    basis = [p ** i for i in range(deg2)]
    frob_p = F2.frob_p
    b_uv = [[F2.mul(basis[u], frob_p[basis[v]]) for v in range(deg2)] for u in range(deg2)]
    pair_diff = [[F2.sub(b_uv[u][v], b_uv[v][u]) for v in range(deg2)] for u in range(deg2)]
    return frob_p, b_uv, pair_diff, F2.trace_tbl


@functools.lru_cache(maxsize=8192)
def _frob_r1_rank(p: int, m: int, mod_poly: tuple[int, ...], c: int) -> int:
    F2 = _get_field(p, mod_poly)
    _, _, pair_diff, traces = _frob_r1_context(p, m, mod_poly)
    deg2 = 2 * m
    mat = [[traces[F2.mul(c, pair_diff[u][v])] for v in range(deg2)] for u in range(deg2)]
    return _fp_matrix_rank(mat, p)


def _validate_weights_fq(raw: Any, F: ExactFiniteField, n: int, ctx: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != n:
        raise ValueError(f"{ctx}: expected weight list of length {n}")
    out = [_require_int(v, f"{ctx}[{i}]") for i, v in enumerate(raw)]
    for i, v in enumerate(out):
        if not (1 <= v < F.size):
            raise ValueError(f"{ctx}[{i}]: weight {v} must be nonzero in F_{F.size}^*")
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
        for k_i, r2 in enumerate(H2):
            acc = 0
            for j in range(n):
                if wr1[j] and r2[j]:
                    acc = F.add(acc, F.mul(wr1[j], r2[j]))
            if acc != 0:
                raise ValueError(f"{ctx}: orthogonality violation at ({i}, {k_i}): sum={acc} != 0")


def _validate_live_aux_cell(
    aux_cid: Any,
    *,
    q_out: int,
    c_req: int,
    available_cells: dict[str, dict[str, Any]] | None,
    ctx: str,
) -> tuple[int, int, str, list[str]]:
    """Verify a live auxiliary stabilizer cell (or 'identity' [[c_req, c_req, 1]]_{q_out})."""
    if not isinstance(aux_cid, str) or not aux_cid:
        raise ValueError(f"{ctx}: invalid aux_cell_id {aux_cid!r}")
    if aux_cid == "identity":
        return c_req, 1, "css", []
    if available_cells is None:
        raise ValueError(f"{ctx}: cannot verify non-identity aux {aux_cid!r} with --skip-store")
    aux_cell = available_cells.get(aux_cid)
    if aux_cell is None or not isinstance(aux_cell, dict):
        raise ValueError(f"{ctx}: auxiliary cell {aux_cid!r} not found in horizon")
    aux_trust = aux_cell.get("lo_trust")
    if not isinstance(aux_trust, str) or aux_trust not in VALID_CERTIFIED_AUX_TRUSTS:
        raise ValueError(f"{ctx}: auxiliary cell {aux_cid!r} has uncertified lo_trust {aux_trust!r}")
    aux_fam = aux_cell.get("lo_fam")
    if not isinstance(aux_fam, str) or aux_fam not in VALID_STABILIZER_FAMILIES:
        raise ValueError(f"{ctx}: auxiliary cell {aux_cid!r} has non-stabilizer lo_fam {aux_fam!r}")
    q_a = _require_int(aux_cell["q"], f"{ctx}.q")
    n_a = _require_int(aux_cell["n"], f"{ctx}.n")
    k_a = _require_int(aux_cell["k"], f"{ctx}.k")
    d_a = _require_int(aux_cell["d_lo"], f"{ctx}.d_lo")
    d_hi_a = _require_int(aux_cell["d_hi"], f"{ctx}.d_hi")
    if aux_cid != f"q{q_a}-n{n_a}-k{k_a}" or n_a < 1 or not (0 <= k_a <= n_a):
        raise ValueError(f"{ctx}: malformed auxiliary cell {aux_cid!r}")
    if n_a <= c_req:
        raise ValueError(
            f"{ctx}: non-identity aux {aux_cid!r} requires n_a > c_req={c_req} (got n_a={n_a}); use 'identity'"
        )
    d_s_a = _quantum_singleton(n_a, k_a)
    if q_a != q_out or k_a < c_req or not (1 <= d_a <= d_hi_a <= d_s_a):
        raise ValueError(
            f"{ctx}: invalid aux {aux_cid!r} for q_out={q_out}, c_req={c_req} "
            f"(q={q_a}, k={k_a}, d_lo={d_a}, d_hi={d_hi_a})"
        )
    return n_a, d_a, aux_fam, [aux_cid]


def _validate_fq_header(wit: dict[str, Any], wid: str) -> tuple[int, int, int, ExactFiniteField]:
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    if q not in CANONICAL_FIELD_FACTORIZATION or (p, m) != CANONICAL_FIELD_FACTORIZATION[q]:
        raise ValueError(f"{wid}: invalid alphabet q={q}, p={p}, m={m}")
    mp = _validate_mod_poly(wit["mod_poly"], p, m, f"{wid}.mod_poly")
    F = _get_field(p, mp)
    if F.size != q:
        raise ValueError(f"{wid}: field size mismatch")
    return q, p, m, F


def _verify_bi_kummer_direct(wit: dict[str, Any]) -> dict[str, Any]:
    wid = str(wit.get("id", "<unknown>"))
    if set(wit.keys()) != BI_KUMMER_DIRECT_KEYS:
        raise ValueError(f"{wid}: bi_kummer_css_ag_direct keys mismatch: {sorted(wit.keys())}")
    q, _p, _m, F = _validate_fq_header(wit, wid)
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    if not (1 <= n <= TARGET_HORIZON_BY_Q[q]) or not (0 <= k <= n):
        raise ValueError(f"{wid}: out-of-range (q={q}, n={n}, k={k})")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s) or pt != d or mode != "pure":
        raise ValueError(f"{wid}: bi_kummer_css_ag_direct requires pure_to==d in [1,{d_s}] and mode=='pure'")

    info = _validate_bi_kummer_spec_and_pts(F, wit["curve_spec"], wit["pts"], n, wid)
    H1, t1, d1_b = _build_bi_kummer_rows(F, info, wit["div1"], f"{wid}.div1")
    H2, t2, d2_b = _build_bi_kummer_rows(F, info, wit["div2"], f"{wid}.div2")
    if t1 < 1 or t2 < 1 or t1 + t2 > n or k != n - t1 - t2:
        raise ValueError(f"{wid}: invalid CSS dims t1={t1}, t2={t2}, n={n}, k={k}")
    d_bound = min(d1_b, d2_b)
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > certified Bi-Kummer CSS-AG bound {d_bound}")
    if F.rank(H1) != t1:
        raise ValueError(f"{wid}: rank(H1) != t1={t1}")
    if F.rank(H2) != t2:
        raise ValueError(f"{wid}: rank(H2) != t2={t2}")
    w_vec = _validate_weights_fq(wit["w"], F, n, f"{wid}.w")
    _check_weighted_orthogonality(F, H1, H2, w_vec, n, wid)

    return {
        "id": wid,
        "kind": "bi_kummer_css_ag_direct",
        "curve_kind": "bi_kummer_fiber",
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": d,
        "mode": "pure",
        "family": "css",
        "parents": [],
    }


def _verify_bi_kummer_cx(
    wit: dict[str, Any],
    *,
    available_cells: dict[str, dict[str, Any]] | None,
) -> dict[str, Any]:
    wid = str(wit.get("id", "<unknown>"))
    if set(wit.keys()) != BI_KUMMER_CX_KEYS:
        raise ValueError(f"{wid}: bi_kummer_css_ag_cx keys mismatch: {sorted(wit.keys())}")
    q, _p, _m, F = _validate_fq_header(wit, wid)
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    n_base = _require_int(wit["n_base"], f"{wid}.n_base")
    c = _require_int(wit["c"], f"{wid}.c")

    if not (1 <= n <= TARGET_HORIZON_BY_Q[q]) or not (0 <= k <= n):
        raise ValueError(f"{wid}: out-of-range (q={q}, n={n}, k={k})")
    if n_base < 2 or c < 1 or n_base + c > n:
        raise ValueError(f"{wid}: invalid n_base={n_base}, c={c} for n={n}")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [1, d_S={d_s}]")

    info = _validate_bi_kummer_spec_and_pts(F, wit["curve_spec"], wit["pts"], n_base, wid)
    H0_x, t0_x, d0_x = _build_bi_kummer_rows(F, info, wit["div0_x"], f"{wid}.div0_x")
    H1_x, t1_x, d1_x = _build_bi_kummer_rows(F, info, wit["div1_x"], f"{wid}.div1_x")
    H0_z, t0_z, d0_z = _build_bi_kummer_rows(F, info, wit["div0_z"], f"{wid}.div0_z")
    H1_z, t1_z, d1_z = _build_bi_kummer_rows(F, info, wit["div1_z"], f"{wid}.div1_z")

    if t0_x < 1 or t0_z < 1 or t1_x - t0_x != c or t1_z - t0_z != c:
        raise ValueError(f"{wid}: expected t0_x,t0_z >= 1 and t1_x-t0_x == t1_z-t0_z == c={c}")
    if t0_x + t1_z > n_base or t1_x + t0_z != t0_x + t1_z:
        raise ValueError(f"{wid}: invalid CSS-CX dims ({t0_x},{t1_x},{t0_z},{t1_z}) for n_base={n_base}")
    if k != n_base - t0_x - t1_z:
        raise ValueError(f"{wid}: k={k} != n_base - t0_x - t1_z = {n_base - t0_x - t1_z}")

    B_x = _extract_complement_rows(F, H0_x, H1_x, t0_x, t1_x, f"{wid}.X")
    B_z = _extract_complement_rows(F, H0_z, H1_z, t0_z, t1_z, f"{wid}.Z")

    w_vec = _validate_weights_fq(wit["w"], F, n_base, f"{wid}.w")
    _check_weighted_orthogonality(F, H0_x, H1_z, w_vec, n_base, f"{wid}.H0x_H1z")
    _check_weighted_orthogonality(F, H1_x, H0_z, w_vec, n_base, f"{wid}.H1x_H0z")

    M_gram: list[list[int]] = []
    for bx in B_x:
        wbx = [F.mul(w_vec[j], bx[j]) if bx[j] else 0 for j in range(n_base)]
        row_m: list[int] = []
        for bz in B_z:
            acc = 0
            for j in range(n_base):
                if wbx[j] and bz[j]:
                    acc = F.add(acc, F.mul(wbx[j], bz[j]))
            row_m.append(acc)
        M_gram.append(row_m)
    rk_m = F.rank(M_gram)
    if rk_m != c:
        raise ValueError(f"{wid}: bilinear Gram rank {rk_m} != c={c}")

    aux_cid = wit["aux_cell_id"]
    if aux_cid == "identity":
        if n != n_base + c:
            raise ValueError(f"{wid}: identity CX expects n={n_base + c}, got {n}")
        d_bound = min(d1_x, d1_z, d0_x + 1, d0_z + 1)
        if d > d_bound:
            raise ValueError(f"{wid}: claimed d={d} > identity CX bound {d_bound}")
        if pt != d or mode != "pure":
            raise ValueError(f"{wid}: identity CX requires pure_to==d and mode=='pure'")
        return {
            "id": wid,
            "kind": "bi_kummer_css_ag_cx",
            "curve_kind": "bi_kummer_fiber",
            "q": q,
            "n": n,
            "k": k,
            "d": d,
            "pure_to": d,
            "mode": "pure",
            "family": "css",
            "parents": [],
        }

    if k < 1:
        raise ValueError(f"{wid}: non-identity auxiliary CX requires k >= 1 (got k={k})")
    n_a, d_a, aux_fam, parents = _validate_live_aux_cell(
        aux_cid, q_out=q, c_req=c, available_cells=available_cells, ctx=f"{wid}.aux"
    )
    if n != n_base + n_a:
        raise ValueError(f"{wid}: CX expects n={n_base + n_a}, got {n}")
    d_bound = min(d1_x, d1_z, d0_x + d_a, d0_z + d_a)
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > CX bound {d_bound}")
    expected_mode = "pure" if d == 1 else "degenerate"
    if pt != 1 or mode != expected_mode:
        raise ValueError(f"{wid}: non-identity CX with d={d} requires pure_to==1 and mode=={expected_mode!r}")

    if aux_fam == "css":
        cert_fam = "css"
    elif _is_prime(q) or aux_fam in FQ_LINEAR_FAMILIES:
        cert_fam = "fq_linear_stabilizer"
    else:
        cert_fam = "additive_stabilizer"
    return {
        "id": wid,
        "kind": "bi_kummer_css_ag_cx",
        "curve_kind": "bi_kummer_fiber",
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": 1,
        "mode": expected_mode,
        "family": cert_fam,
        "parents": parents,
    }


def _validate_frob_field_header(
    wit: dict[str, Any], wid: str
) -> tuple[int, int, int, int, tuple[int, ...], ExactFiniteField]:
    q_out = _require_int(wit["q_out"], f"{wid}.q_out")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    if m < 2 or m > 12 or p < 2 or p * p * p * p > MAX_FIELD_SIZE or not _is_prime(p):
        raise ValueError(
            f"{wid}: Frobenius-Pfaffian requires composite q=p^m (p prime, 2<=m<=12, p^4<={MAX_FIELD_SIZE}); "
            f"got q={q}, p={p}, m={m}"
        )
    if p ** (2 * m) > MAX_FIELD_SIZE or q != p ** m:
        raise ValueError(
            f"{wid}: invalid q={q} != p^m={p}^{m} or q^2 exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}"
        )
    if q_out not in (q, p) or q_out not in TARGET_HORIZON_BY_Q:
        raise ValueError(f"{wid}: q_out={q_out} must be q={q} (Mode 1) or p={p} (Mode 2) within horizon alphabets")
    mp = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mp is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mp)
    if F2.size != q * q:
        raise ValueError(f"{wid}: F_{{q^2}} size mismatch")
    return q_out, q, p, m, mp, F2


def _validate_frob_weights(
    raw: Any, F2: ExactFiniteField, p: int, m: int, mp: tuple[int, ...], n_eval: int, ctx: str
) -> list[int]:
    if not isinstance(raw, list) or len(raw) != n_eval:
        raise ValueError(f"{ctx}: weights must have length {n_eval}")
    deg2 = 2 * m
    Q = F2.size
    out: list[int] = []
    for j, w_raw in enumerate(raw):
        cj = _require_int(w_raw, f"{ctx}[{j}]")
        if not (1 <= cj < Q):
            raise ValueError(f"{ctx}[{j}]={cj} out of [1, {Q})")
        rk_cj = _frob_r1_rank(p, m, mp, cj)
        if rk_cj != deg2:
            raise ValueError(f"{ctx}[{j}]={cj} fails full F_{p}-rank {deg2} (got {rk_cj})")
        out.append(cj)
    return out


def _check_frob_isotropy(
    F2: ExactFiniteField,
    H_left: list[list[int]],
    H_right: list[list[int]],
    weights: list[int],
    n_eval: int,
    ctx: str,
) -> None:
    """First-principles isotropy: sum_j c_j H_left[u][j] H_right[v][j]^p == 0 AND swapped == 0."""
    frob_p = F2.frob_p
    c_left = [[F2.mul(weights[j], row[j]) if row[j] else 0 for j in range(n_eval)] for row in H_left]
    left_p = [[frob_p[v] for v in row] for row in H_left]
    c_right = [[F2.mul(weights[j], row[j]) if row[j] else 0 for j in range(n_eval)] for row in H_right]
    right_p = [[frob_p[v] for v in row] for row in H_right]

    for u in range(len(H_left)):
        clu = c_left[u]
        lpu = left_p[u]
        for v in range(len(H_right)):
            rpv = right_p[v]
            acc1 = 0
            for j in range(n_eval):
                if clu[j] and rpv[j]:
                    acc1 = F2.add(acc1, F2.mul(clu[j], rpv[j]))
            if acc1 != 0:
                raise ValueError(f"{ctx}: isotropy violation sum c_j f_{u} f_{v}^p = {acc1} != 0")
            crv = c_right[v]
            acc2 = 0
            for j in range(n_eval):
                if crv[j] and lpu[j]:
                    acc2 = F2.add(acc2, F2.mul(crv[j], lpu[j]))
            if acc2 != 0:
                raise ValueError(f"{ctx}: isotropy violation sum c_j f_{u}^p f_{v} = {acc2} != 0")


def _verify_frob_proj_direct(wit: dict[str, Any]) -> dict[str, Any]:
    wid = str(wit.get("id", "<unknown>"))
    if set(wit.keys()) != FROB_PROJ_DIRECT_KEYS:
        raise ValueError(f"{wid}: frob_pfaffian_ag_proj keys mismatch: {sorted(wit.keys())}")
    q_out, q, p, m, mp, F2 = _validate_frob_field_header(wit, wid)
    n_tot = _require_int(wit["n"], f"{wid}.n")
    k_tot = _require_int(wit["k"], f"{wid}.k")
    d_tot = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]

    if not (1 <= n_tot <= TARGET_HORIZON_BY_Q[q_out]) or not (0 <= k_tot <= n_tot):
        raise ValueError(f"{wid}: (n,k)=({n_tot},{k_tot}) outside horizon for q_out={q_out}")
    d_s = _quantum_singleton(n_tot, k_tot)
    if not (1 <= d_tot <= d_s) or pt != d_tot or mode != "pure":
        raise ValueError(f"{wid}: frob_pfaffian_ag_proj requires pure_to==d in [1,{d_s}] and mode=='pure'")

    is_mode1 = (q_out == q)
    if is_mode1:
        n_eval = n_tot
    else:
        if n_tot % m != 0:
            raise ValueError(f"{wid}: Mode 2 requires m={m} | n={n_tot}")
        n_eval = n_tot // m

    curve_kind = wit["curve_kind"]
    [(H, r_dim, d_bound)] = _evaluate_frob_curve_divisors(
        F2, curve_kind, wit["curve_spec"], wit["pts"], n_eval, [("div", wit["div"])], wid
    )
    if r_dim < 1 or 2 * r_dim > n_eval:
        raise ValueError(f"{wid}: invalid r={r_dim} for n_eval={n_eval}")
    exp_k = (n_eval - 2 * r_dim) if is_mode1 else m * (n_eval - 2 * r_dim)
    if k_tot != exp_k:
        raise ValueError(f"{wid}: k={k_tot} != expected {exp_k} (n_eval={n_eval}, r={r_dim})")
    if d_tot > d_bound:
        raise ValueError(f"{wid}: claimed d={d_tot} > certified bound {d_bound}")

    if F2.rank(H) != r_dim:
        raise ValueError(f"{wid}: rank(H) != r={r_dim}")
    weights = _validate_frob_weights(wit["weights"], F2, p, m, mp, n_eval, f"{wid}.weights")
    _check_frob_isotropy(F2, H, H, weights, n_eval, wid)

    return {
        "id": wid,
        "kind": "frob_pfaffian_ag_proj",
        "curve_kind": curve_kind,
        "q": q_out,
        "n": n_tot,
        "k": k_tot,
        "d": d_tot,
        "pure_to": d_tot,
        "mode": "pure",
        "family": "additive_stabilizer" if is_mode1 else "fq_linear_stabilizer",
        "parents": [],
    }


def _verify_frob_proj_cx(
    wit: dict[str, Any],
    *,
    available_cells: dict[str, dict[str, Any]] | None,
) -> dict[str, Any]:
    wid = str(wit.get("id", "<unknown>"))
    if set(wit.keys()) != FROB_PROJ_CX_KEYS:
        raise ValueError(f"{wid}: frob_pfaffian_ag_proj_cx keys mismatch: {sorted(wit.keys())}")
    q_out, q, p, m, mp, F2 = _validate_frob_field_header(wit, wid)
    n_tot = _require_int(wit["n"], f"{wid}.n")
    k_tot = _require_int(wit["k"], f"{wid}.k")
    d_tot = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    n_base = _require_int(wit["n_base"], f"{wid}.n_base")
    e_p_claim = _require_int(wit["e_p"], f"{wid}.e_p")

    if not (1 <= n_tot <= TARGET_HORIZON_BY_Q[q_out]) or not (1 <= k_tot <= n_tot):
        raise ValueError(f"{wid}: (n,k)=({n_tot},{k_tot}) invalid/outside horizon for q_out={q_out} (k>=1 required)")
    d_s = _quantum_singleton(n_tot, k_tot)
    if not (1 <= d_tot <= d_s):
        raise ValueError(f"{wid}: d={d_tot} outside [1, d_S={d_s}]")
    expected_mode = "pure" if d_tot == 1 else "degenerate"
    if pt != 1 or mode != expected_mode:
        raise ValueError(f"{wid}: frob_pfaffian_ag_proj_cx requires pure_to==1 and mode=={expected_mode!r}")
    if e_p_claim < 1 or n_base < 3:
        raise ValueError(f"{wid}: invalid n_base={n_base}, e_p={e_p_claim}")

    is_mode1 = (q_out == q)
    if is_mode1 and n_base >= n_tot:
        raise ValueError(f"{wid}: Mode 1 requires n_base={n_base} < n={n_tot}")
    if (not is_mode1) and m * n_base >= n_tot:
        raise ValueError(f"{wid}: Mode 2 requires m*n_base={m * n_base} < n={n_tot}")

    curve_kind = wit["curve_kind"]
    [(H0, r0, d0_b), (H1, r1, d1_b)] = _evaluate_frob_curve_divisors(
        F2, curve_kind, wit["curve_spec"], wit["pts"], n_base,
        [("div0", wit["div0"]), ("div1", wit["div1"])], wid,
    )
    if not (1 <= r0 < r1 < n_base):
        raise ValueError(f"{wid}: require 1 <= r0 < r1 < n_base (got {r0}, {r1}, {n_base})")
    B_comp = _extract_complement_rows(F2, H0, H1, r0, r1, f"{wid}.H0_H1")
    weights = _validate_frob_weights(wit["weights"], F2, p, m, mp, n_base, f"{wid}.weights")
    _check_frob_isotropy(F2, H0, H1, weights, n_base, f"{wid}.iso")

    # Exact alternating F_p Gram matrix on B_comp (size 2*m*(r1 - r0))
    frob_p, b_uv, _, traces = _frob_r1_context(p, m, mp)
    deg2 = 2 * m
    r_bad = len(B_comp)
    c_B = [[F2.mul(weights[j], row[j]) if row[j] else 0 for j in range(n_base)] for row in B_comp]
    B_p = [[frob_p[v] for v in row] for row in B_comp]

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
                raise RuntimeError(f"{wid}: Gram skew-symmetry failure at ({idx_g}, {col_g})")

    rk_g = _fp_matrix_rank(G_fp, p)
    if rk_g % 2 != 0 or rk_g < 2:
        raise ValueError(f"{wid}: invalid F_{p} symplectic Gram rank {rk_g}")
    e_p_exact = rk_g // 2
    if e_p_claim != e_p_exact:
        raise ValueError(f"{wid}: claimed e_p={e_p_claim} != exact Gram half-rank {e_p_exact}")

    if is_mode1:
        c_req = (e_p_exact + m - 1) // m
        n_a, d_a, _aux_fam, parents = _validate_live_aux_cell(
            wit["aux_cell_id"], q_out=q, c_req=c_req, available_cells=available_cells, ctx=f"{wid}.aux"
        )
        exp_n = n_base + n_a
        exp_k = n_base - 2 * r1 + (e_p_exact // m)
        out_fam = "additive_stabilizer"
    else:
        c_req = e_p_exact
        n_a, d_a, _aux_fam, parents = _validate_live_aux_cell(
            wit["aux_cell_id"], q_out=p, c_req=c_req, available_cells=available_cells, ctx=f"{wid}.aux"
        )
        exp_n = m * n_base + n_a
        exp_k = m * (n_base - 2 * r1) + e_p_exact
        # Over prime output field F_p, every additive stabilizer is F_p-linear!
        out_fam = "fq_linear_stabilizer"

    if n_tot != exp_n:
        raise ValueError(f"{wid}: n={n_tot} != expected {exp_n}")
    if exp_k < 1 or k_tot != exp_k:
        raise ValueError(f"{wid}: k={k_tot} != expected {exp_k}")
    d_bound = min(d1_b, d0_b + d_a)
    if d_tot > d_bound:
        raise ValueError(f"{wid}: claimed d={d_tot} > min(d1={d1_b}, d0+d_a={d0_b + d_a}) = {d_bound}")

    return {
        "id": wid,
        "kind": "frob_pfaffian_ag_proj_cx",
        "curve_kind": curve_kind,
        "q": q_out,
        "n": n_tot,
        "k": k_tot,
        "d": d_tot,
        "pure_to": 1,
        "mode": expected_mode,
        "family": out_fam,
        "parents": parents,
    }


def verify_witness_record(
    wit: Any,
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
    if kind == "bi_kummer_css_ag_direct":
        return _verify_bi_kummer_direct(wit)
    if kind == "bi_kummer_css_ag_cx":
        return _verify_bi_kummer_cx(wit, available_cells=available_cells)
    if kind == "frob_pfaffian_ag_proj":
        return _verify_frob_proj_direct(wit)
    if kind == "frob_pfaffian_ag_proj_cx":
        return _verify_frob_proj_cx(wit, available_cells=available_cells)
    raise ValueError(f"{wid}: unsupported witness kind {kind!r}")
