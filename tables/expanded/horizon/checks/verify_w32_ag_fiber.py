"""Exact lower certificate verification for w32 ag fiber."""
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
MAX_ABKUMMER_DEG = 64
MAX_KUMMER_AS_DEG = 64
MAX_POLY_DEG = 32
MAX_CURVE_GENUS = 64
MAX_FENG_RAO_T = 512
MAX_DROP_PTS = 64
AB_KUMMER_SPEC_KEYS: frozenset[str] = frozenset({
    "a_list",
    "b_list",
    "f_polys",
    "inf_count",
})
KUMMER_AS_SPEC_KEYS: frozenset[str] = frozenset({
    "a",
    "b1",
    "f1_coeffs",
    "m2",
    "f2_coeffs",
    "inf_count",
})
FIBER_DIRECT_KEYS: frozenset[str] = frozenset({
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
FIBER_CX_KEYS: frozenset[str] = frozenset({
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
WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name}: expected strict int, got {type(val).__name__}")
    return int(val)


def _lcm2(a: int, b: int) -> int:
    return (a // math.gcd(a, b)) * b


def _lcm_all(vals: list[int]) -> int:
    acc = 1
    for v in vals:
        acc = _lcm2(acc, v)
    return acc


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
    """Exact finite field F_{p^d} represented as integers 0..p^d - 1."""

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

        self.frob_p: list[int] = [self.pow(x, p) for x in range(self.size)]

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


def _fq_poly_div_exact(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    r = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    if not b:
        raise ValueError("Exact division by zero polynomial over F_q")
    db = len(b) - 1
    if len(r) - 1 < db:
        raise ValueError("Exact polynomial division failed: deg(a) < deg(b)")
    inv_lc = F.inv(b[-1])
    q_poly = [0] * (len(r) - db)
    while len(r) - 1 >= db and r:
        coef = F.mul(r[-1], inv_lc)
        shift = len(r) - 1 - db
        q_poly[shift] = coef
        for i in range(db + 1):
            if b[i]:
                r[shift + i] = F.sub(r[shift + i], F.mul(coef, b[i]))
        while r and r[-1] == 0:
            r.pop()
    if r:
        raise ValueError("Exact polynomial division failed: nonzero remainder")
    return _fq_poly_strip(q_poly)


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


def _fq_poly_monic(F: ExactFiniteField, a: list[int]) -> list[int]:
    a = _fq_poly_strip(a)
    if not a:
        raise ValueError("Cannot make zero polynomial monic")
    iv = F.inv(a[-1])
    return [F.mul(c, iv) for c in a]


def _fq_coprime_basis(
    F: ExactFiniteField, polys: list[list[int]]
) -> tuple[list[list[int]], list[list[int]]]:
    """Exact coprime-basis decomposition of squarefree non-constant polynomials over F_q[x].

    Returns (h_basis, vmat) where:
      - h_basis: pairwise coprime monic squarefree polynomials of degree >= 1
      - vmat[t][i] in {0, 1} such that prod_{vmat[t][i]==1} h_basis[t] == monic(polys[i])
    """
    basis: list[list[int]] = []
    for fp in polys:
        cur = _fq_poly_monic(F, fp)
        new_basis: list[list[int]] = []
        for h in basis:
            g = _fq_poly_gcd(F, cur, h)
            if len(g) == 1:
                new_basis.append(h)
            else:
                h_rem = _fq_poly_div_exact(F, h, g)
                cur = _fq_poly_div_exact(F, cur, g)
                new_basis.append(_fq_poly_monic(F, g))
                if len(h_rem) > 1:
                    new_basis.append(_fq_poly_monic(F, h_rem))
        if len(cur) > 1:
            new_basis.append(_fq_poly_monic(F, cur))
        basis = new_basis

    vmat: list[list[int]] = []
    for h in basis:
        row: list[int] = []
        for fp in polys:
            g = _fq_poly_gcd(F, fp, h)
            row.append(1 if len(g) == len(h) else 0)
        vmat.append(row)

    # Independent cross-check: exact reconstruction of every monic(f_i) and pairwise coprimality
    for i, fp in enumerate(polys):
        prod_poly = [1]
        for h, row in zip(basis, vmat):
            if row[i]:
                prod_poly = _fq_poly_mul(F, prod_poly, h)
        if prod_poly != _fq_poly_monic(F, fp):
            raise RuntimeError("Internal coprime-basis reconstruction failure")
    for a_idx in range(len(basis)):
        for b_idx in range(a_idx + 1, len(basis)):
            if len(_fq_poly_gcd(F, basis[a_idx], basis[b_idx])) != 1:
                raise RuntimeError("Internal coprime-basis pairwise-coprimality failure")
    return basis, vmat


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
    if not (1 <= expected_g <= MAX_CURVE_GENUS):
        raise ValueError(f"{ctx}: expected genus {expected_g} outside [1, {MAX_CURVE_GENUS}]")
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
    if not (1 <= t <= MAX_FENG_RAO_T) or not (1 <= g <= MAX_CURVE_GENUS):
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


def _cartesian_ranges(limits: tuple[int, ...]) -> list[tuple[int, ...]]:
    """Deterministic lexicographic Cartesian product of range(lim) for lim in limits."""
    res: list[tuple[int, ...]] = [()]
    for lim in limits:
        res = [prefix + (v,) for prefix in res for v in range(lim)]
    return res


def _apply_drop_pts_nullspace(
    F: ExactFiniteField,
    base_rows: list[list[int]],
    drop_eval_rows: list[list[int]],
    ctx: str,
) -> list[list[int]]:
    """Given basis rows (dim_b x n_tot) and evaluations at s drop_pts (dim_b x s),
    verify rank(drop_eval^T) == s and return exact basis of vanishing subspace (dim_b - s) x n_tot."""
    dim_b = len(base_rows)
    if not drop_eval_rows:
        return base_rows
    s = len(drop_eval_rows[0])
    if s == 0:
        return base_rows
    if len(drop_eval_rows) != dim_b or s >= dim_b:
        raise ValueError(f"{ctx}: invalid drop_pts count s={s} for basis dim={dim_b}")
    # cond_mat[u][b] = value of basis function b at drop_pts[u]
    cond_mat = [[drop_eval_rows[b][u] for b in range(dim_b)] for u in range(s)]
    if F.rank(cond_mat) != s:
        raise ValueError(f"{ctx}: evaluation matrix at {s} drop_pts does not have full rank {s}")
    ns = _fq_nullspace(F, cond_mat, dim_b)
    if len(ns) != dim_b - s:
        raise ValueError(f"{ctx}: drop_pts nullspace dim {len(ns)} != {dim_b - s}")
    n_tot = len(base_rows[0])
    out: list[list[int]] = []
    for comb in ns:
        vec = [0] * n_tot
        for ci, brow in zip(comb, base_rows):
            if ci:
                for j in range(n_tot):
                    if brow[j]:
                        vec[j] = F.add(vec[j], F.mul(ci, brow[j]))
        out.append(vec)
    return out


def _validate_ab_kummer_point(
    F: ExactFiniteField,
    pt_raw: Any,
    r: int,
    a_list: tuple[int, ...],
    f_polys: list[list[int]],
    shared_factors: list[list[int]],
    ctx: str,
) -> tuple[int, ...]:
    if not isinstance(pt_raw, list) or len(pt_raw) != r + 1:
        raise ValueError(f"{ctx}: expected [x, y_0, ..., y_{r - 1}]")
    coords = tuple(_require_int(c, f"{ctx}[{j}]") for j, c in enumerate(pt_raw))
    if any(not (0 <= c < F.size) for c in coords):
        raise ValueError(f"{ctx}: coordinate outside F_{F.size}")
    x = coords[0]
    for sh in shared_factors:
        if F.eval_poly(sh, x) == 0:
            raise ValueError(f"{ctx}: x={x} is a shared root of multiple f_i (denominator zero forbidden)")
    for i in range(r):
        if F.pow(coords[1 + i], a_list[i]) != F.eval_poly(f_polys[i], x):
            raise ValueError(f"{ctx}: point {coords} fails equation y_{i}^{a_list[i]} = f_{i}(x)")
    return coords


def _validate_ab_kummer_spec_and_pts(
    F: ExactFiniteField,
    spec: Any,
    pts_raw: Any,
    n_tot: int,
    ctx: str,
) -> dict[str, Any]:
    if not isinstance(spec, dict) or set(spec.keys()) != AB_KUMMER_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid abelian_kummer_fiber keys")
    raw_a = spec["a_list"]
    raw_b = spec["b_list"]
    raw_f = spec["f_polys"]
    inf_count = _require_int(spec["inf_count"], f"{ctx}.inf_count")

    if not isinstance(raw_a, list) or len(raw_a) not in (2, 3, 4):
        raise ValueError(f"{ctx}.a_list: expected list of length 2, 3, or 4")
    r = len(raw_a)
    if not isinstance(raw_b, list) or len(raw_b) != r:
        raise ValueError(f"{ctx}.b_list: expected list of length {r}")
    if not isinstance(raw_f, list) or len(raw_f) != r:
        raise ValueError(f"{ctx}.f_polys: expected list of length {r}")

    a_list = tuple(_require_int(v, f"{ctx}.a_list[{i}]") for i, v in enumerate(raw_a))
    b_list = tuple(_require_int(v, f"{ctx}.b_list[{i}]") for i, v in enumerate(raw_b))

    D = 1
    for i in range(r):
        ai = a_list[i]
        bi = b_list[i]
        if ai < 2 or ai % F.p == 0 or (F.size - 1) % ai != 0:
            raise ValueError(f"{ctx}: invalid Kummer degree a_{i}={ai} for F_{F.size}")
        if not (1 <= bi <= MAX_POLY_DEG):
            raise ValueError(f"{ctx}: polynomial degree b_{i}={bi} outside [1, {MAX_POLY_DEG}]")
        D *= ai
    if D > MAX_ABKUMMER_DEG:
        raise ValueError(f"{ctx}: total cover degree D={D} exceeds MAX_ABKUMMER_DEG={MAX_ABKUMMER_DEG}")
    L = _lcm_all(list(a_list))

    f_polys: list[list[int]] = []
    for i in range(r):
        fp = _validate_fq_poly(raw_f[i], F, b_list[i], f"{ctx}.f_polys[{i}]")
        if not _fq_is_squarefree(F, fp):
            raise ValueError(f"{ctx}: f_polys[{i}] is NOT squarefree over F_{F.size}")
        f_polys.append(fp)

    h_basis, vmat = _fq_coprime_basis(F, f_polys)
    all_tuples = _cartesian_ranges(a_list)

    # Exact geometric irreducibility over bar{F}_q(x):
    # Every nonzero c in prod Z/a_i must have non-L-divisible valuation at some finite factor h_t.
    for c_tup in all_tuples:
        if all(x == 0 for x in c_tup):
            continue
        non_triv = False
        for row in vmat:
            acc = 0
            for i in range(r):
                if c_tup[i] and row[i]:
                    acc += c_tup[i] * (L // a_list[i])
            if acc % L != 0:
                non_triv = True
                break
        if not non_triv:
            raise ValueError(
                f"{ctx}: Kummer fiber product is REDUCIBLE over bar{{F}}_{F.size}(x) (dependency c={c_tup})"
            )

    # Exact tame Riemann-Hurwitz genus
    num = -2 * D
    shared_factors: list[list[int]] = []
    for h_poly, row in zip(h_basis, vmat):
        active_as = [a_list[i] for i in range(r) if row[i]]
        if not active_as:
            raise RuntimeError("Internal coprime-basis empty incidence row")
        if len(active_as) >= 2:
            shared_factors.append(h_poly)
        et = _lcm_all(active_as)
        num += (len(h_poly) - 1) * (D - D // et)

    e_inf = _lcm_all([a_list[i] // math.gcd(a_list[i], b_list[i]) for i in range(r)])
    r_inf = D // e_inf
    num += D - r_inf
    if num % 2 != 0:
        raise ValueError(f"{ctx}: internal Riemann-Hurwitz parity failure")
    g = 1 + num // 2
    if not (1 <= g <= MAX_CURVE_GENUS):
        raise ValueError(f"{ctx}: abelian Multi-Kummer genus g={g} outside [1, {MAX_CURVE_GENUS}]")
    if not (0 <= inf_count <= r_inf):
        raise ValueError(f"{ctx}: inf_count={inf_count} outside [0, r_inf={r_inf}]")

    # Infinite-place rationality & exact discrete-log orbit reps
    lead_logs = tuple(F.log_tbl[fp[-1]] for fp in f_polys)
    L_inf_j: list[tuple[int, ...]] = []
    for j_tup in all_tuples:
        s_b = sum(j_tup[i] * (L // a_list[i]) * b_list[i] for i in range(r))
        if s_b % L == 0:
            L_inf_j.append(j_tup)
    if len(L_inf_j) != r_inf:
        raise RuntimeError(f"{ctx}: internal L_inf size mismatch {len(L_inf_j)} != {r_inf}")

    inf_rational = True
    for j_tup in L_inf_j:
        s_l = sum(j_tup[i] * (L // a_list[i]) * lead_logs[i] for i in range(r))
        if s_l % L != 0:
            inf_rational = False
            break
    if inf_count > 0 and not inf_rational:
        raise ValueError(
            f"{ctx}: inf_count={inf_count} > 0 requires all r_inf={r_inf} infinite places F_{F.size}-rational"
        )

    inf_reps: list[tuple[int, ...]] = []
    if inf_rational:
        ord_m = F.size - 1
        seen_sig: set[tuple[int, ...]] = set()
        sig_to_k: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
        for k_tup in all_tuples:
            sig = tuple(
                F.exp_tbl[
                    (
                        sum(j_tup[i] * (L // a_list[i]) * lead_logs[i] for i in range(r)) // L
                        + sum(j_tup[i] * k_tup[i] * (ord_m // a_list[i]) for i in range(r))
                    )
                    % ord_m
                ]
                for j_tup in L_inf_j
            )
            if sig not in seen_sig:
                seen_sig.add(sig)
                sig_to_k.append((sig, k_tup))
        sig_to_k.sort()
        inf_reps = [k_tup for _, k_tup in sig_to_k]
        if len(inf_reps) != r_inf:
            raise RuntimeError(f"{ctx}: internal inf_reps count {len(inf_reps)} != r_inf={r_inf}")

    # Precompute exact G-eigenspace denominators D_j(x) and base pole orders at infinity
    eig_info: list[tuple[tuple[int, ...], list[int], int]] = []
    for j_tup in all_tuples:
        d_poly = [1]
        for h_poly, row in zip(h_basis, vmat):
            num_v = sum(j_tup[i] * (L // a_list[i]) * row[i] for i in range(r))
            exp_t = num_v // L
            for _ in range(exp_t):
                d_poly = _fq_poly_mul(F, d_poly, h_poly)
        deg_d = len(d_poly) - 1
        bp = sum(j_tup[i] * ((e_inf * b_list[i]) // a_list[i]) for i in range(r)) - e_inf * deg_d
        if any(x != 0 for x in j_tup) and bp <= 0:
            raise RuntimeError(f"{ctx}: internal non-positive pole order bp={bp} for nonzero j={j_tup}")
        eig_info.append((j_tup, d_poly, bp))

    n_aff = n_tot - inf_count
    if n_aff < 1:
        raise ValueError(f"{ctx}: need at least 1 affine point (n_tot={n_tot}, inf_count={inf_count})")
    if not isinstance(pts_raw, list) or len(pts_raw) != n_aff:
        raise ValueError(f"{ctx}: pts must have length {n_aff}")
    pts: list[tuple[int, ...]] = []
    seen_pts: set[tuple[int, ...]] = set()
    for idx, pt_raw in enumerate(pts_raw):
        tup = _validate_ab_kummer_point(F, pt_raw, r, a_list, f_polys, shared_factors, f"{ctx}.pts[{idx}]")
        if tup in seen_pts:
            raise ValueError(f"{ctx}.pts[{idx}]: duplicate point {tup}")
        seen_pts.add(tup)
        pts.append(tup)

    return {
        "r": r,
        "a_list": a_list,
        "b_list": b_list,
        "f_polys": f_polys,
        "shared_factors": shared_factors,
        "D": D,
        "L": L,
        "e_inf": e_inf,
        "r_inf": r_inf,
        "g": g,
        "inf_count": inf_count,
        "inf_rational": inf_rational,
        "lead_logs": lead_logs,
        "inf_reps": inf_reps,
        "eig_info": eig_info,
        "pts": pts,
        "pts_set": seen_pts,
    }


def _ab_kummer_inf_ratio(
    F: ExactFiniteField,
    a_list: tuple[int, ...],
    L: int,
    lead_logs: tuple[int, ...],
    dj_tup: tuple[int, ...],
    k_rep: tuple[int, ...],
    ctx: str,
) -> int:
    """Exact leading-coefficient value prod_i eta_i(k_rep)^{dj_i} in F_q^*."""
    r = len(a_list)
    num_l = sum(dj_tup[i] * (L // a_list[i]) * lead_logs[i] for i in range(r))
    if num_l % L != 0:
        raise RuntimeError(f"{ctx}: non-integer infinite ratio log numerator {num_l} mod {L}")
    ord_m = F.size - 1
    exp_val = (num_l // L + sum(dj_tup[i] * k_rep[i] * (ord_m // a_list[i]) for i in range(r))) % ord_m
    return F.exp_tbl[exp_val]


def _eval_ab_kummer_monomial(
    F: ExactFiniteField,
    pts: list[tuple[int, ...]],
    k_x: int,
    j_tup: tuple[int, ...],
    d_poly: list[int],
) -> list[int]:
    r = len(j_tup)
    out: list[int] = []
    for coords in pts:
        x = coords[0]
        den = F.eval_poly(d_poly, x)
        if den == 0:
            raise ValueError(f"Denominator D_j(x) vanished at x={x}")
        val = F.pow(x, k_x)
        for i in range(r):
            ji = j_tup[i]
            if ji:
                val = F.mul(val, F.pow(coords[1 + i], ji))
        out.append(F.mul(val, F.inv(den)))
    return out


def _validate_ab_drop_pts(
    F: ExactFiniteField,
    info: dict[str, Any],
    raw_dp: Any,
    ctx: str,
) -> list[tuple[int, ...]]:
    if not isinstance(raw_dp, list) or len(raw_dp) > MAX_DROP_PTS:
        raise ValueError(f"{ctx}.drop_pts: expected list of length <= {MAX_DROP_PTS}")
    pts_set: set[tuple[int, ...]] = info["pts_set"]
    r = info["r"]
    a_list = info["a_list"]
    f_polys = info["f_polys"]
    shared_factors = info["shared_factors"]
    out: list[tuple[int, ...]] = []
    seen: set[tuple[int, ...]] = set()
    for idx, pt_raw in enumerate(raw_dp):
        tup = _validate_ab_kummer_point(
            F, pt_raw, r, a_list, f_polys, shared_factors, f"{ctx}.drop_pts[{idx}]"
        )
        if tup in pts_set:
            raise ValueError(f"{ctx}.drop_pts[{idx}]: drop point {tup} overlaps evaluation pts")
        if tup in seen:
            raise ValueError(f"{ctx}.drop_pts[{idx}]: duplicate drop point {tup}")
        seen.add(tup)
        out.append(tup)
    return out


def _build_ab_kummer_rows(
    F: ExactFiniteField,
    info: dict[str, Any],
    div_spec: Any,
    ctx: str,
) -> tuple[list[list[int]], int, int]:
    """Build exact evaluation matrix for L(G) on a smooth abelian Multi-Kummer fiber product."""
    a_list: tuple[int, ...] = info["a_list"]
    D: int = info["D"]
    L: int = info["L"]
    e_inf: int = info["e_inf"]
    r_inf: int = info["r_inf"]
    g: int = info["g"]
    inf_count: int = info["inf_count"]
    lead_logs: tuple[int, ...] = info["lead_logs"]
    inf_reps: list[tuple[int, ...]] = info["inf_reps"]
    eig_info: list[tuple[tuple[int, ...], list[int], int]] = info["eig_info"]
    pts: list[tuple[int, ...]] = info["pts"]
    n_aff = len(pts)

    if inf_count == 0:
        if not isinstance(div_spec, dict) or set(div_spec.keys()) != AFF_DIV_KEYS:
            raise ValueError(f"{ctx}: affine divisor requires keys {sorted(AFF_DIV_KEYS)}")
        M = _require_int(div_spec["M"], f"{ctx}.M")
        r_drop = _require_int(div_spec["drop_inf"], f"{ctx}.drop_inf")
        drop_pts = _validate_ab_drop_pts(F, info, div_spec["drop_pts"], ctx)
        n_dp = len(drop_pts)

        if M < 0 or M > MAX_FENG_RAO_T + 2 * MAX_CURVE_GENUS or not (0 <= r_drop < r_inf):
            raise ValueError(f"{ctx}: invalid M={M}, drop_inf={r_drop} for r_inf={r_inf}")
        if M == 0 and not (r_inf == 1 and r_drop == 0 and n_dp == 0):
            raise ValueError(f"{ctx}: M=0 is only permitted when r_inf==1, drop_inf==0, drop_pts==[]")
        if r_drop > 0 and not info["inf_rational"]:
            raise ValueError(f"{ctx}: drop_inf={r_drop} > 0 requires rational infinite places")

        deg_G = r_inf * M - r_drop - n_dp
        if deg_G > n_aff + g - 2:
            raise ValueError(
                f"{ctx}: divisor degree deg(G)={deg_G} exceeds n_aff + g - 2 = {n_aff + g - 2}"
            )

        # Single place at infinity with no drops: exact Feng-Rao order bound!
        if r_inf == 1 and r_drop == 0 and n_dp == 0:
            # Verify Apéry set {bp} has distinct residues mod e_inf and forms a valid semigroup of genus g
            apery: list[int] = []
            seen_res: set[int] = set()
            for j_tup, _, bp in eig_info:
                if all(x == 0 for x in j_tup):
                    if bp != 0:
                        raise RuntimeError(f"{ctx}: trivial eigenspace pole {bp} != 0")
                elif bp <= 0:
                    raise ValueError(f"{ctx}: non-positive base pole {bp} at r_inf=1 for j={j_tup}")
                res = bp % e_inf
                if res in seen_res:
                    raise RuntimeError(f"{ctx}: duplicate Apéry residue {res} mod {e_inf}")
                seen_res.add(res)
                apery.append(bp)
            max_ap = max(apery)
            # Extract minimal generators of S = U (bp + e_inf * Z>=0)
            cands = sorted({e_inf} | {bp for bp in apery if bp > 0})
            gens_list: list[int] = []
            reach_lim = max_ap + e_inf
            in_gen = [False] * (reach_lim + 1)
            in_gen[0] = True
            for val in cands:
                if val <= reach_lim and in_gen[val]:
                    continue
                gens_list.append(val)
                for u in range(reach_lim + 1 - val):
                    if in_gen[u]:
                        in_gen[u + val] = True
            gens_tup = tuple(gens_list)
            _verify_semigroup_genus(gens_tup, g, f"{ctx}.semigroup")
            # Cross-check exact equality between Apéry set and <gens_tup> up to reach_lim
            ap_set = {bp + k * e_inf for bp in apery for k in range((reach_lim - bp) // e_inf + 1)}
            for v in range(reach_lim + 1):
                if (v in ap_set) != in_gen[v]:
                    raise ValueError(f"{ctx}: Apéry pole set != semigroup <{gens_tup}> at {v}")

            mons: list[tuple[int, int, tuple[int, ...], list[int]]] = []
            for j_tup, d_poly, bp in eig_info:
                if bp <= M:
                    for k_x in range((M - bp) // e_inf + 1):
                        mons.append((k_x * e_inf + bp, k_x, j_tup, d_poly))
            mons.sort(key=lambda item: (item[0], item[1], item[2]))
            t_dim = len(mons)
            if t_dim < 1:
                raise ValueError(f"{ctx}: empty L(M P_inf) for M={M}")
            if M >= 2 * g - 1 and t_dim != M + 1 - g:
                raise ValueError(f"{ctx}: dim {t_dim} != M+1-g={M + 1 - g}")
            d_ord, rho_last = compute_feng_rao_order_bound(gens_tup, g, t_dim)
            if mons[-1][0] != rho_last:
                raise ValueError(f"{ctx}: pole mismatch {mons[-1][0]} != {rho_last}")
            rows = [_eval_ab_kummer_monomial(F, pts, k_x, j_tup, d_poly) for _, k_x, j_tup, d_poly in mons]
            d_bound = max(d_ord, rho_last - (2 * g - 2))
            return rows, t_dim, d_bound

        if deg_G < 2 * g - 1:
            raise ValueError(f"{ctx}: Goppa bound requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")

        lower_mons: list[tuple[int, int, tuple[int, ...], list[int]]] = []
        top_mons: list[tuple[int, int, tuple[int, ...], list[int]]] = []
        for j_tup, d_poly, bp in eig_info:
            if bp <= M:
                max_k = (M - bp) // e_inf
                for k_x in range(max_k + 1):
                    po = k_x * e_inf + bp
                    if po < M:
                        lower_mons.append((po, k_x, j_tup, d_poly))
                    else:
                        top_mons.append((po, k_x, j_tup, d_poly))
        lower_mons.sort(key=lambda item: (item[0], item[1], item[2]))
        top_mons.sort(key=lambda item: (item[0], item[1], item[2]))
        exp_e_dim = r_inf * M + 1 - g
        if len(lower_mons) + len(top_mons) != exp_e_dim:
            raise ValueError(
                f"{ctx}: L(E) basis dim {len(lower_mons) + len(top_mons)} != r_inf*M+1-g={exp_e_dim}"
            )

        all_eval_pts = pts + drop_pts
        if r_drop == 0:
            all_mons = lower_mons + top_mons
            combined_rows = [
                _eval_ab_kummer_monomial(F, all_eval_pts, k_x, j_tup, d_poly)
                for _, k_x, j_tup, d_poly in all_mons
            ]
        else:
            n_top = len(top_mons)
            if n_top < r_drop:
                raise ValueError(f"{ctx}: drop_inf={r_drop} exceeds top-pole monomials ({n_top}) at M={M}")
            j0 = top_mons[0][2]
            dj_list = [tuple(tm[2][i] - j0[i] for i in range(len(a_list))) for tm in top_mons]
            cond_inf = [
                [_ab_kummer_inf_ratio(F, a_list, L, lead_logs, dj, k_rep, ctx) for dj in dj_list]
                for k_rep in inf_reps[:r_drop]
            ]
            if F.rank(cond_inf) != r_drop:
                raise ValueError(f"{ctx}: infinite leading-value condition matrix rank < {r_drop}")
            ns_top = _fq_nullspace(F, cond_inf, n_top)
            if len(ns_top) != n_top - r_drop:
                raise ValueError(f"{ctx}: top nullspace dim {len(ns_top)} != {n_top - r_drop}")

            combined_rows = [
                _eval_ab_kummer_monomial(F, all_eval_pts, k_x, j_tup, d_poly)
                for _, k_x, j_tup, d_poly in lower_mons
            ]
            top_evals = [
                _eval_ab_kummer_monomial(F, all_eval_pts, k_x, j_tup, d_poly)
                for _, k_x, j_tup, d_poly in top_mons
            ]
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

    # Projective mode (inf_count >= 1) via root-free monic P_x of exact degree m_deg + optional drop_pts
    if not isinstance(div_spec, dict) or set(div_spec.keys()) != PROJ_DIV_KEYS:
        raise ValueError(f"{ctx}: projective divisor requires keys {sorted(PROJ_DIV_KEYS)}")
    m_deg = _require_int(div_spec["m_deg"], f"{ctx}.m_deg")
    if m_deg < 1 or m_deg > MAX_FENG_RAO_T:
        raise ValueError(f"{ctx}: invalid m_deg={m_deg}")
    drop_pts = _validate_ab_drop_pts(F, info, div_spec["drop_pts"], ctx)
    n_dp = len(drop_pts)

    M = m_deg * e_inf
    deg_G = m_deg * D - n_dp
    if deg_G < 2 * g - 1:
        raise ValueError(f"{ctx}: projective Goppa bound requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")
    if deg_G > n_aff + inf_count + g - 2:
        raise ValueError(
            f"{ctx}: projective deg(G)={deg_G} exceeds n_tot + g - 2 = {n_aff + inf_count + g - 2}"
        )
    P_x = _validate_fq_poly(div_spec["P_x"], F, m_deg, f"{ctx}.P_x")
    if P_x[-1] != 1:
        raise ValueError(f"{ctx}.P_x: must be monic over F_{F.size}")
    for x_val in range(F.size):
        if F.eval_poly(P_x, x_val) == 0:
            raise ValueError(f"{ctx}.P_x: divisor polynomial has root x={x_val} in F_{F.size}")

    mons_p: list[tuple[int, int, tuple[int, ...], list[int]]] = []
    for j_tup, d_poly, bp in eig_info:
        if bp <= M:
            for k_x in range((M - bp) // e_inf + 1):
                mons_p.append((k_x * e_inf + bp, k_x, j_tup, d_poly))
    mons_p.sort(key=lambda item: (item[0], item[1], item[2]))
    exp_base_t = m_deg * D + 1 - g
    if len(mons_p) != exp_base_t:
        raise ValueError(f"{ctx}: projective L(div(P_x)_0) dim {len(mons_p)} != {exp_base_t}")

    px_inv_pts = [F.inv(F.eval_poly(P_x, coords[0])) for coords in pts]
    px_inv_dp = [F.inv(F.eval_poly(P_x, coords[0])) for coords in drop_pts]
    inf_slice = inf_reps[:inf_count]

    base_rows_p: list[list[int]] = []
    drop_rows_p: list[list[int]] = []
    for po, k_x, j_tup, d_poly in mons_p:
        aff_vals = _eval_ab_kummer_monomial(F, pts, k_x, j_tup, d_poly)
        row = [F.mul(aff_vals[idx], px_inv_pts[idx]) for idx in range(n_aff)]
        if po < M:
            row.extend([0] * inf_count)
        else:
            for k_rep in inf_slice:
                row.append(_ab_kummer_inf_ratio(F, a_list, L, lead_logs, j_tup, k_rep, ctx))
        base_rows_p.append(row)
        if n_dp > 0:
            dp_vals = _eval_ab_kummer_monomial(F, drop_pts, k_x, j_tup, d_poly)
            drop_rows_p.append([F.mul(dp_vals[idx], px_inv_dp[idx]) for idx in range(n_dp)])

    final_rows_p = _apply_drop_pts_nullspace(F, base_rows_p, drop_rows_p, ctx) if n_dp > 0 else base_rows_p
    expected_t = deg_G + 1 - g
    if len(final_rows_p) != expected_t:
        raise ValueError(f"{ctx}: projective final dim {len(final_rows_p)} != deg(G)+1-g={expected_t}")
    return final_rows_p, expected_t, deg_G - (2 * g - 2)


def _validate_kummer_as_point(
    F: ExactFiniteField,
    pt_raw: Any,
    a: int,
    f1: list[int],
    f2: list[int],
    ctx: str,
) -> tuple[int, int, int]:
    if not isinstance(pt_raw, list) or len(pt_raw) != 3:
        raise ValueError(f"{ctx}: expected [x, y1, y2]")
    x = _require_int(pt_raw[0], f"{ctx}[0]")
    y1 = _require_int(pt_raw[1], f"{ctx}[1]")
    y2 = _require_int(pt_raw[2], f"{ctx}[2]")
    if not (0 <= x < F.size and 0 <= y1 < F.size and 0 <= y2 < F.size):
        raise ValueError(f"{ctx}: coordinate outside F_{F.size}")
    if F.pow(y1, a) != F.eval_poly(f1, x):
        raise ValueError(f"{ctx}: point {(x, y1, y2)} fails Kummer equation y1^{a} = f1(x)")
    if F.sub(F.pow(y2, F.p), y2) != F.eval_poly(f2, x):
        raise ValueError(f"{ctx}: point {(x, y1, y2)} fails AS equation y2^{F.p} - y2 = f2(x)")
    return (x, y1, y2)


def _validate_kummer_as_spec_and_pts(
    F: ExactFiniteField,
    spec: Any,
    pts_raw: Any,
    n_tot: int,
    ctx: str,
) -> dict[str, Any]:
    if not isinstance(spec, dict) or set(spec.keys()) != KUMMER_AS_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid kummer_as_fiber keys")
    a = _require_int(spec["a"], f"{ctx}.a")
    b1 = _require_int(spec["b1"], f"{ctx}.b1")
    m2 = _require_int(spec["m2"], f"{ctx}.m2")
    inf_count = _require_int(spec["inf_count"], f"{ctx}.inf_count")
    p = F.p

    if a < 2 or a % p == 0 or (F.size - 1) % a != 0 or a * p > MAX_KUMMER_AS_DEG:
        raise ValueError(f"{ctx}: invalid Kummer x AS degree a={a}, p={p} for F_{F.size}")
    if not (1 <= b1 <= MAX_POLY_DEG) or not (1 <= m2 <= MAX_POLY_DEG) or m2 % p == 0:
        raise ValueError(f"{ctx}: invalid poly degrees b1={b1}, m2={m2} (need p not| m2)")

    f1 = _validate_fq_poly(spec["f1_coeffs"], F, b1, f"{ctx}.f1_coeffs")
    f2 = _validate_fq_poly(spec["f2_coeffs"], F, m2, f"{ctx}.f2_coeffs")
    if not _fq_is_squarefree(F, f1):
        raise ValueError(f"{ctx}: f1(x) is NOT squarefree over F_{F.size}")

    g1 = math.gcd(a, b1)
    e1 = a // g1
    c1 = b1 // g1
    e_inf = p * e1
    r_inf = g1

    num = p * b1 * (a - 1) + a * m2 * (p - 1) - a * p - g1
    if num % 2 != 0:
        raise ValueError(f"{ctx}: internal Kummer x AS Hurwitz parity failure")
    g = 1 + num // 2
    if not (1 <= g <= MAX_CURVE_GENUS):
        raise ValueError(f"{ctx}: Kummer x AS genus g={g} outside [1, {MAX_CURVE_GENUS}]")
    if not (0 <= inf_count <= r_inf):
        raise ValueError(f"{ctx}: inf_count={inf_count} outside [0, r_inf={r_inf}]")

    z1_roots = [z for z in range(1, F.size) if F.pow(z, g1) == f1[-1]]
    inf_rational = len(z1_roots) == g1
    if inf_count > 0 and not inf_rational:
        raise ValueError(
            f"{ctx}: inf_count={inf_count} > 0 requires all r_inf={r_inf} infinite places F_{F.size}-rational"
        )

    n_aff = n_tot - inf_count
    if n_aff < 1:
        raise ValueError(f"{ctx}: need at least 1 affine point (n_tot={n_tot}, inf_count={inf_count})")
    if not isinstance(pts_raw, list) or len(pts_raw) != n_aff:
        raise ValueError(f"{ctx}: pts must have length {n_aff}")
    pts: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int, int]] = set()
    for idx, pt_raw in enumerate(pts_raw):
        tup = _validate_kummer_as_point(F, pt_raw, a, f1, f2, f"{ctx}.pts[{idx}]")
        if tup in seen:
            raise ValueError(f"{ctx}.pts[{idx}]: duplicate point {tup}")
        seen.add(tup)
        pts.append(tup)

    return {
        "a": a,
        "b1": b1,
        "m2": m2,
        "f1": f1,
        "f2": f2,
        "g1": g1,
        "e1": e1,
        "c1": c1,
        "e_inf": e_inf,
        "r_inf": r_inf,
        "g": g,
        "inf_count": inf_count,
        "inf_rational": inf_rational,
        "z1_roots": z1_roots,
        "pts": pts,
        "pts_set": seen,
    }


def _eval_kummer_as_monomial(
    F: ExactFiniteField,
    pts: list[tuple[int, int, int]],
    i: int,
    j1: int,
    j2: int,
) -> list[int]:
    return [F.mul(F.pow(x, i), F.mul(F.pow(y1, j1), F.pow(y2, j2))) for (x, y1, y2) in pts]


def _validate_kas_drop_pts(
    F: ExactFiniteField,
    info: dict[str, Any],
    raw_dp: Any,
    ctx: str,
) -> list[tuple[int, int, int]]:
    if not isinstance(raw_dp, list) or len(raw_dp) > MAX_DROP_PTS:
        raise ValueError(f"{ctx}.drop_pts: expected list of length <= {MAX_DROP_PTS}")
    pts_set: set[tuple[int, int, int]] = info["pts_set"]
    a, f1, f2 = info["a"], info["f1"], info["f2"]
    out: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int, int]] = set()
    for idx, pt_raw in enumerate(raw_dp):
        tup = _validate_kummer_as_point(F, pt_raw, a, f1, f2, f"{ctx}.drop_pts[{idx}]")
        if tup in pts_set:
            raise ValueError(f"{ctx}.drop_pts[{idx}]: drop point {tup} overlaps evaluation pts")
        if tup in seen:
            raise ValueError(f"{ctx}.drop_pts[{idx}]: duplicate drop point {tup}")
        seen.add(tup)
        out.append(tup)
    return out


def _build_kummer_as_rows(
    F: ExactFiniteField,
    info: dict[str, Any],
    div_spec: Any,
    ctx: str,
) -> tuple[list[list[int]], int, int]:
    """Build exact evaluation matrix for L(G) on a smooth Kummer x Artin-Schreier curve."""
    a, m2 = info["a"], info["m2"]
    p = F.p
    e1, c1, e_inf, r_inf, g = info["e1"], info["c1"], info["e_inf"], info["r_inf"], info["g"]
    inf_count = info["inf_count"]
    z1_roots: list[int] = info["z1_roots"]
    pts: list[tuple[int, int, int]] = info["pts"]
    n_aff = len(pts)

    w1_pole = p * c1
    w2_pole = e1 * m2

    if inf_count == 0:
        if not isinstance(div_spec, dict) or set(div_spec.keys()) != AFF_DIV_KEYS:
            raise ValueError(f"{ctx}: affine divisor requires keys {sorted(AFF_DIV_KEYS)}")
        M = _require_int(div_spec["M"], f"{ctx}.M")
        r_drop = _require_int(div_spec["drop_inf"], f"{ctx}.drop_inf")
        drop_pts = _validate_kas_drop_pts(F, info, div_spec["drop_pts"], ctx)
        n_dp = len(drop_pts)

        if M < 0 or M > MAX_FENG_RAO_T + 2 * MAX_CURVE_GENUS or not (0 <= r_drop < r_inf):
            raise ValueError(f"{ctx}: invalid M={M}, drop_inf={r_drop} for r_inf={r_inf}")
        if M == 0 and not (r_inf == 1 and r_drop == 0 and n_dp == 0):
            raise ValueError(f"{ctx}: M=0 is only permitted when r_inf==1, drop_inf==0, drop_pts==[]")
        if r_drop > 0 and not info["inf_rational"]:
            raise ValueError(f"{ctx}: drop_inf={r_drop} > 0 requires rational infinite places")

        deg_G = r_inf * M - r_drop - n_dp
        if deg_G > n_aff + g - 2:
            raise ValueError(
                f"{ctx}: divisor degree deg(G)={deg_G} exceeds n_aff + g - 2 = {n_aff + g - 2}"
            )

        if r_inf == 1 and r_drop == 0 and n_dp == 0:
            gens_raw = tuple(sorted({e_inf, w1_pole, w2_pole}))
            _verify_semigroup_genus(gens_raw, g, f"{ctx}.semigroup")
            mons: list[tuple[int, int, int, int]] = []
            for j1 in range(a):
                for j2 in range(p):
                    bp = j1 * w1_pole + j2 * w2_pole
                    if bp <= M:
                        for i in range((M - bp) // e_inf + 1):
                            mons.append((i * e_inf + bp, i, j1, j2))
            mons.sort()
            t_dim = len(mons)
            if t_dim < 1:
                raise ValueError(f"{ctx}: empty L(M P_inf) for M={M}")
            if M >= 2 * g - 1 and t_dim != M + 1 - g:
                raise ValueError(f"{ctx}: Kummer x AS dim {t_dim} != M+1-g={M + 1 - g}")
            d_ord, rho_last = compute_feng_rao_order_bound(gens_raw, g, t_dim)
            if mons[-1][0] != rho_last:
                raise ValueError(f"{ctx}: pole mismatch {mons[-1][0]} != {rho_last}")
            rows = [_eval_kummer_as_monomial(F, pts, i, j1, j2) for _, i, j1, j2 in mons]
            return rows, t_dim, max(d_ord, rho_last - (2 * g - 2))

        if deg_G < 2 * g - 1:
            raise ValueError(f"{ctx}: Goppa bound requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")

        lower_mons: list[tuple[int, int, int, int]] = []
        top_mons: list[tuple[int, int, int, int]] = []
        for j1 in range(a):
            for j2 in range(p):
                bp = j1 * w1_pole + j2 * w2_pole
                if bp <= M:
                    for i in range((M - bp) // e_inf + 1):
                        po = i * e_inf + bp
                        if po < M:
                            lower_mons.append((po, i, j1, j2))
                        else:
                            top_mons.append((po, i, j1, j2))
        lower_mons.sort()
        top_mons.sort()
        exp_e_dim = r_inf * M + 1 - g
        if len(lower_mons) + len(top_mons) != exp_e_dim:
            raise ValueError(f"{ctx}: L(E) dim {len(lower_mons) + len(top_mons)} != {exp_e_dim}")

        all_eval_pts = pts + drop_pts
        if r_drop == 0:
            all_mons = lower_mons + top_mons
            combined_rows = [_eval_kummer_as_monomial(F, all_eval_pts, i, j1, j2) for _, i, j1, j2 in all_mons]
        else:
            n_top = len(top_mons)
            if n_top < r_drop:
                raise ValueError(f"{ctx}: drop_inf={r_drop} exceeds top-pole monomials ({n_top}) at M={M}")
            j1_rem = top_mons[0][2] % e1
            j2_fix = top_mons[0][3]
            k1_list: list[int] = []
            for _, _, j1, j2 in top_mons:
                if j1 % e1 != j1_rem or j2 != j2_fix:
                    raise RuntimeError(f"{ctx}: internal Kummer x AS top-pole congruence error")
                k1_list.append(j1 // e1)
            cond_mat = [[F.pow(z1, k1) for k1 in k1_list] for z1 in z1_roots[:r_drop]]
            if F.rank(cond_mat) != r_drop:
                raise ValueError(f"{ctx}: leading-value condition matrix rank < {r_drop}")
            ns_top = _fq_nullspace(F, cond_mat, n_top)
            if len(ns_top) != n_top - r_drop:
                raise ValueError(f"{ctx}: unexpected top nullspace dim {len(ns_top)} != {n_top - r_drop}")

            combined_rows = [_eval_kummer_as_monomial(F, all_eval_pts, i, j1, j2) for _, i, j1, j2 in lower_mons]
            top_evals = [_eval_kummer_as_monomial(F, all_eval_pts, i, j1, j2) for _, i, j1, j2 in top_mons]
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

    # Projective Kummer x AS (inf_count >= 1) via root-free monic P_x + optional drop_pts
    if not isinstance(div_spec, dict) or set(div_spec.keys()) != PROJ_DIV_KEYS:
        raise ValueError(f"{ctx}: projective divisor requires keys {sorted(PROJ_DIV_KEYS)}")
    m_deg = _require_int(div_spec["m_deg"], f"{ctx}.m_deg")
    if m_deg < 1 or m_deg > MAX_FENG_RAO_T:
        raise ValueError(f"{ctx}: invalid m_deg={m_deg}")
    drop_pts = _validate_kas_drop_pts(F, info, div_spec["drop_pts"], ctx)
    n_dp = len(drop_pts)

    M = m_deg * e_inf
    deg_G = m_deg * a * p - n_dp
    if deg_G < 2 * g - 1:
        raise ValueError(f"{ctx}: projective Goppa bound requires deg(G)={deg_G} >= 2g-1={2 * g - 1}")
    if deg_G > n_aff + inf_count + g - 2:
        raise ValueError(
            f"{ctx}: projective deg(G)={deg_G} exceeds n_tot + g - 2 = {n_aff + inf_count + g - 2}"
        )
    P_x = _validate_fq_poly(div_spec["P_x"], F, m_deg, f"{ctx}.P_x")
    if P_x[-1] != 1:
        raise ValueError(f"{ctx}.P_x: must be monic over F_{F.size}")
    for x_val in range(F.size):
        if F.eval_poly(P_x, x_val) == 0:
            raise ValueError(f"{ctx}.P_x: divisor polynomial has root x={x_val} in F_{F.size}")

    mons_p: list[tuple[int, int, int, int]] = []
    for j1 in range(a):
        for j2 in range(p):
            bp = j1 * w1_pole + j2 * w2_pole
            if bp <= M:
                for i in range((M - bp) // e_inf + 1):
                    mons_p.append((i * e_inf + bp, i, j1, j2))
    mons_p.sort()
    exp_base_t = m_deg * a * p + 1 - g
    if len(mons_p) != exp_base_t:
        raise ValueError(f"{ctx}: projective Kummer x AS base dim {len(mons_p)} != {exp_base_t}")

    px_inv_pts = [F.inv(F.eval_poly(P_x, x)) for (x, _, _) in pts]
    px_inv_dp = [F.inv(F.eval_poly(P_x, x)) for (x, _, _) in drop_pts]
    z_slice = z1_roots[:inf_count]

    base_rows_p: list[list[int]] = []
    drop_rows_p: list[list[int]] = []
    for po, i, j1, j2 in mons_p:
        aff_vals = _eval_kummer_as_monomial(F, pts, i, j1, j2)
        row = [F.mul(aff_vals[idx], px_inv_pts[idx]) for idx in range(n_aff)]
        if po < M:
            row.extend([0] * inf_count)
        else:
            if j1 % e1 != 0 or j2 != 0:
                raise RuntimeError(f"{ctx}: projective Kummer x AS top-pole congruence failure")
            k1 = j1 // e1
            for z1 in z_slice:
                row.append(F.pow(z1, k1))
        base_rows_p.append(row)
        if n_dp > 0:
            dp_vals = _eval_kummer_as_monomial(F, drop_pts, i, j1, j2)
            drop_rows_p.append([F.mul(dp_vals[idx], px_inv_dp[idx]) for idx in range(n_dp)])

    final_rows_p = _apply_drop_pts_nullspace(F, base_rows_p, drop_rows_p, ctx) if n_dp > 0 else base_rows_p
    expected_t = deg_G + 1 - g
    if len(final_rows_p) != expected_t:
        raise ValueError(f"{ctx}: projective final dim {len(final_rows_p)} != deg(G)+1-g={expected_t}")
    return final_rows_p, expected_t, deg_G - (2 * g - 2)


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


def _verify_fiber_direct(wit: dict[str, Any], *, family_tag: str) -> dict[str, Any]:
    wid = str(wit.get("id", "<unknown>"))
    if set(wit.keys()) != FIBER_DIRECT_KEYS:
        raise ValueError(f"{wid}: {wit.get('kind')} keys mismatch: {sorted(wit.keys())}")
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
        raise ValueError(f"{wid}: direct CSS-AG requires pure_to==d in [1,{d_s}] and mode=='pure'")

    if family_tag == "abelian_kummer_fiber":
        info = _validate_ab_kummer_spec_and_pts(F, wit["curve_spec"], wit["pts"], n, wid)
        H1, t1, d1_b = _build_ab_kummer_rows(F, info, wit["div1"], f"{wid}.div1")
        H2, t2, d2_b = _build_ab_kummer_rows(F, info, wit["div2"], f"{wid}.div2")
    else:
        info = _validate_kummer_as_spec_and_pts(F, wit["curve_spec"], wit["pts"], n, wid)
        H1, t1, d1_b = _build_kummer_as_rows(F, info, wit["div1"], f"{wid}.div1")
        H2, t2, d2_b = _build_kummer_as_rows(F, info, wit["div2"], f"{wid}.div2")

    if t1 < 1 or t2 < 1 or t1 + t2 > n or k != n - t1 - t2:
        raise ValueError(f"{wid}: invalid CSS dims t1={t1}, t2={t2}, n={n}, k={k}")
    d_bound = min(d1_b, d2_b)
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > certified CSS-AG bound {d_bound}")
    if F.rank(H1) != t1:
        raise ValueError(f"{wid}: rank(H1) != t1={t1}")
    if F.rank(H2) != t2:
        raise ValueError(f"{wid}: rank(H2) != t2={t2}")
    w_vec = _validate_weights_fq(wit["w"], F, n, f"{wid}.w")
    _check_weighted_orthogonality(F, H1, H2, w_vec, n, wid)

    return {
        "id": wid,
        "kind": str(wit["kind"]),
        "curve_kind": family_tag,
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": d,
        "mode": "pure",
        "family": "css",
        "parents": [],
    }


def _verify_fiber_cx(
    wit: dict[str, Any],
    *,
    family_tag: str,
    available_cells: dict[str, dict[str, Any]] | None,
) -> dict[str, Any]:
    wid = str(wit.get("id", "<unknown>"))
    if set(wit.keys()) != FIBER_CX_KEYS:
        raise ValueError(f"{wid}: {wit.get('kind')} keys mismatch: {sorted(wit.keys())}")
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

    if family_tag == "abelian_kummer_fiber":
        info = _validate_ab_kummer_spec_and_pts(F, wit["curve_spec"], wit["pts"], n_base, wid)
        H0_x, t0_x, d0_x = _build_ab_kummer_rows(F, info, wit["div0_x"], f"{wid}.div0_x")
        H1_x, t1_x, d1_x = _build_ab_kummer_rows(F, info, wit["div1_x"], f"{wid}.div1_x")
        H0_z, t0_z, d0_z = _build_ab_kummer_rows(F, info, wit["div0_z"], f"{wid}.div0_z")
        H1_z, t1_z, d1_z = _build_ab_kummer_rows(F, info, wit["div1_z"], f"{wid}.div1_z")
    else:
        info = _validate_kummer_as_spec_and_pts(F, wit["curve_spec"], wit["pts"], n_base, wid)
        H0_x, t0_x, d0_x = _build_kummer_as_rows(F, info, wit["div0_x"], f"{wid}.div0_x")
        H1_x, t1_x, d1_x = _build_kummer_as_rows(F, info, wit["div1_x"], f"{wid}.div1_x")
        H0_z, t0_z, d0_z = _build_kummer_as_rows(F, info, wit["div0_z"], f"{wid}.div0_z")
        H1_z, t1_z, d1_z = _build_kummer_as_rows(F, info, wit["div1_z"], f"{wid}.div1_z")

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
            "kind": str(wit["kind"]),
            "curve_kind": family_tag,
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
        raise ValueError(f"{wid}: non-identity CX strictly requires k >= 1 (got k={k})")
    n_a, d_a, aux_fam, parents = _validate_live_aux_cell(
        aux_cid, q_out=q, c_req=c, available_cells=available_cells, ctx=f"{wid}.aux"
    )
    if n != n_base + n_a:
        raise ValueError(f"{wid}: n={n} != n_base + n_a = {n_base + n_a}")
    d_bound = min(d1_x, d1_z, d0_x + d_a, d0_z + d_a)
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > CX bound {d_bound}")
    expected_mode = "pure" if d == 1 else "degenerate"
    if pt != 1 or mode != expected_mode:
        raise ValueError(f"{wid}: non-identity CX requires pure_to==1 and mode=={expected_mode!r}")
    if aux_fam == "css":
        out_fam = "css"
    elif _is_prime(q) or aux_fam in FQ_LINEAR_FAMILIES:
        out_fam = "fq_linear_stabilizer"
    else:
        out_fam = "additive_stabilizer"
    return {
        "id": wid,
        "kind": str(wit["kind"]),
        "curve_kind": family_tag,
        "q": q,
        "n": n,
        "k": k,
        "d": d,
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
    if kind == "abelian_kummer_css_ag_direct":
        return _verify_fiber_direct(wit, family_tag="abelian_kummer_fiber")
    if kind == "abelian_kummer_css_ag_cx":
        return _verify_fiber_cx(wit, family_tag="abelian_kummer_fiber", available_cells=available_cells)
    if kind == "kummer_as_css_ag_direct":
        return _verify_fiber_direct(wit, family_tag="kummer_as_fiber")
    if kind == "kummer_as_css_ag_cx":
        return _verify_fiber_cx(wit, family_tag="kummer_as_fiber", available_cells=available_cells)
    raise ValueError(f"{wid}: unsupported witness kind {kind!r}")
