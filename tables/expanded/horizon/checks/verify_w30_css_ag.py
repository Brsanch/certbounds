"""Exact lower certificate verification for w30 css ag."""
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
MAX_CAB_DEGREE = 64
MAX_CURVE_GENUS = 64
MAX_MULTI_AS_POLY_DEG = 32
MAX_FENG_RAO_T = 512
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
CURVE_KINDS: frozenset[str] = frozenset({
    "cab_affine",
    "cab_projective",
    "kummer_split_inf",
    "multi_as_fiber",
    "char2_herm_as",
})
CSS_AG_DIRECT_KEYS: frozenset[str] = frozenset({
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
    "curve_kind",
    "curve_spec",
    "pts",
    "div1",
    "div2",
    "w",
})
CSS_AG_CX_KEYS: frozenset[str] = frozenset({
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
    "curve_kind",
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
CAB_SPEC_KEYS: frozenset[str] = frozenset({
    "eq_type",
    "a",
    "b",
    "f_coeffs",
    "y_terms",
    "h_coeffs",
})
KUMMER_SPLIT_SPEC_KEYS: frozenset[str] = frozenset({
    "a",
    "b",
    "f_coeffs",
    "inf_count",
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
MAX_FIELD_SIZE = 256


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
    """Exact finite field F_{p^m} with integer labels in [0, p^m)."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None) -> None:
        self.p = p
        self.mod_poly = mod_poly
        self.deg = 1 if mod_poly is None else len(mod_poly) - 1
        self.size = p ** self.deg
        if self.size > MAX_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}")

        if self.deg == 1:
            self._to_vec: list[tuple[int, ...]] = [(x,) for x in range(p)]
            self._add = [[(a + b) % p for b in range(p)] for a in range(p)]
            self._sub = [[(a - b) % p for b in range(p)] for a in range(p)]
            self._mul = [[(a * b) % p for b in range(p)] for a in range(p)]
            self._neg = [(-a) % p for a in range(p)]
            self._inv = [0] + [pow(a, p - 2, p) for a in range(1, p)]
        else:
            if not (mod_poly is not None):
                raise ValueError("invalid certificate invariant")
            deg = self.deg
            q = self.size
            pows = [p ** i for i in range(deg)]
            to_vec: list[tuple[int, ...]] = []
            for idx in range(q):
                rem = idx
                v = [0] * deg
                for i in range(deg):
                    v[i] = rem % p
                    rem //= p
                to_vec.append(tuple(v))
            self._to_vec = to_vec

            def from_vec(v: list[int]) -> int:
                s = 0
                for i in range(deg):
                    s += (v[i] % p) * pows[i]
                return s

            add_t = [[0] * q for _ in range(q)]
            sub_t = [[0] * q for _ in range(q)]
            neg_t = [0] * q
            for a in range(q):
                va = to_vec[a]
                neg_t[a] = from_vec([(-x) % p for x in va])
                for b in range(q):
                    vb = to_vec[b]
                    add_t[a][b] = from_vec([(va[i] + vb[i]) % p for i in range(deg)])
                    sub_t[a][b] = from_vec([(va[i] - vb[i]) % p for i in range(deg)])

            mul_t = [[0] * q for _ in range(q)]
            mp = list(mod_poly)
            for a in range(q):
                va = to_vec[a]
                for b in range(q):
                    vb = to_vec[b]
                    prod = [0] * (2 * deg - 1)
                    for i in range(deg):
                        if va[i]:
                            for j in range(deg):
                                if vb[j]:
                                    prod[i + j] = (prod[i + j] + va[i] * vb[j]) % p
                    for k_idx in range(2 * deg - 2, deg - 1, -1):
                        c = prod[k_idx]
                        if c:
                            sh = k_idx - deg
                            for j in range(deg + 1):
                                if mp[j]:
                                    prod[sh + j] = (prod[sh + j] - c * mp[j]) % p
                    mul_t[a][b] = from_vec(prod[:deg])

            inv_t = [0] * q
            for a in range(1, q):
                for b in range(1, q):
                    if mul_t[a][b] == 1:
                        inv_t[a] = b
                        break
                if inv_t[a] == 0:
                    raise ValueError(f"Non-field: element {a} has no inverse")

            self._add = add_t
            self._sub = sub_t
            self._mul = mul_t
            self._neg = neg_t
            self._inv = inv_t

        # Precompute small powers (0..size-1)
        q = self.size
        self._pow_tbl: list[list[int]] = [[1] * q]
        if q > 1:
            self._pow_tbl.append(list(range(q)))
            for e in range(2, q):
                prev = self._pow_tbl[-1]
                self._pow_tbl.append([self._mul[prev[x]][x] for x in range(q)])

    def add(self, a: int, b: int) -> int:
        return self._add[a][b]

    def sub(self, a: int, b: int) -> int:
        return self._sub[a][b]

    def mul(self, a: int, b: int) -> int:
        return self._mul[a][b]

    def neg(self, a: int) -> int:
        return self._neg[a]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Zero inversion in finite field")
        return self._inv[a]

    def pow(self, a: int, e: int) -> int:
        if e < 0:
            return self.pow(self.inv(a), -e)
        if e == 0:
            return 1
        if a == 0:
            return 0
        e_red = e % (self.size - 1)
        if e_red == 0:
            return 1
        return self._pow_tbl[e_red][a]

    def eval_poly(self, coeffs: list[int], x: int) -> int:
        acc = 0
        mul = self._mul
        add = self._add
        for c in reversed(coeffs):
            acc = add[mul[acc][x]][c]
        return acc

    def rank(self, rows: list[list[int]]) -> int:
        if not rows:
            return 0
        ncols = len(rows[0])
        mat = [list(r) for r in rows]
        nrows = len(mat)
        mul = self._mul
        sub = self._sub
        inv = self._inv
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
                iv = inv[pv]
                piv_row[col:] = [mul[v][iv] for v in piv_row[col:]]
            for r in range(rk + 1, nrows):
                fac = mat[r][col]
                if fac:
                    row_r = mat[r]
                    for j in range(col, ncols):
                        pj = piv_row[j]
                        if pj:
                            row_r[j] = sub[row_r[j]][mul[fac][pj]]
            rk += 1
            if rk == nrows:
                break
        return rk


@functools.lru_cache(maxsize=64)
def _get_field(p: int, mod_poly: tuple[int, ...] | None) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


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
    mul = F._mul
    add = F._add
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = add[res[i + j]][mul[ai][bj]]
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


@functools.lru_cache(maxsize=512)
def compute_feng_rao_order_bound(generators: tuple[int, ...], g: int, t: int) -> tuple[int, int]:
    """Compute exact Feng-Rao order bound d_ORD(t) and t-th pole order rho_{t-1} for <generators>."""
    if not (1 <= t <= MAX_FENG_RAO_T) or not (0 <= g <= MAX_CURVE_GENUS):
        raise ValueError(f"Invalid Feng-Rao arguments generators={generators}, g={g}, t={t}")
    _verify_semigroup_genus(generators, g, "feng_rao")
    m_min = min(generators)
    # Every integer >= 2g belongs to S, so seq[t - 1] <= t - 1 + g and limit <= t + 3g + 1.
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
    # Every 1 <= v < m_min is a gap, so m_min - 1 > expected_g already exceeds expected_g gaps.
    if m_min - 1 > expected_g:
        raise ValueError(
            f"{ctx}: semigroup {generators} has at least {m_min - 1} gaps > expected genus {expected_g}"
        )
    # Any numerical semigroup of genus g has Frobenius number <= 2g - 1, so ALL v >= 2g must be in S.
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
        raise ValueError(
            f"{ctx}: C_{{a,b}} requires 2<=a,b<={MAX_CAB_DEGREE}, gcd(a,b)==1; got ({a},{b})"
        )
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
        if not (0 <= x < F.size and 0 <= y < F.size):
            raise ValueError(f"{ctx}.pts[{idx}]: coordinate outside F_{F.size}")
        if (x, y) in seen:
            raise ValueError(f"{ctx}.pts[{idx}]: duplicate point {(x, y)}")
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
) -> tuple[list[list[int]], int, int, list[int]]:
    """Evaluate C_L(D_aff U {P_inf}, E_M) where (P) = E_M - M P_inf is root-free on D_aff.

    Returns ``(H_rows, t_dim, d_goppa, P_eval_aff)``.
    ``div_spec`` must be ``{"M": M, "P_coeffs": [...]}`` where ``P_coeffs`` has length
    ``t_dim`` (= number of basis elements with pole <= M), top entry nonzero, and P != 0
    on every affine point.
    """
    if not isinstance(div_spec, dict) or set(div_spec.keys()) != {"M", "P_coeffs"}:
        raise ValueError(f"{ctx}: projective divisor requires keys {{'M', 'P_coeffs'}}")
    M = _require_int(div_spec["M"], f"{ctx}.M")
    if M < 2 * g - 1:
        raise ValueError(f"{ctx}: projective Goppa bound requires M={M} >= 2g-1={2 * g - 1}")
    # Collect basis indices with pole <= M
    sel = [idx for idx, po in enumerate(poles) if po <= M]
    if not sel or poles[sel[-1]] != M:
        raise ValueError(f"{ctx}: pole order M={M} is not realized in H(P_infty)")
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
    # Evaluate P(x_j, y_j) on all affine points and require P(P_j) != 0!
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
    d_goppa = M - (2 * g - 2)
    return H_rows, t_dim, d_goppa, p_eval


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


def _validate_kummer_split_and_pts(
    F: ExactFiniteField,
    spec: Any,
    pts_raw: Any,
    n_tot: int,
    ctx: str,
) -> tuple[int, int, int, int, list[int], list[tuple[int, int]]]:
    if not isinstance(spec, dict) or set(spec.keys()) != KUMMER_SPLIT_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid kummer_split_inf keys")
    a = _require_int(spec["a"], f"{ctx}.a")
    b = _require_int(spec["b"], f"{ctx}.b")
    inf_count = _require_int(spec["inf_count"], f"{ctx}.inf_count")
    if a < 2 or a > MAX_CAB_DEGREE or a % F.p == 0 or (F.size - 1) % a != 0:
        raise ValueError(f"{ctx}: invalid Kummer degree a={a} for F_{F.size}")
    if b < a or b > MAX_CAB_DEGREE or b % a != 0:
        raise ValueError(f"{ctx}: split-inf Kummer requires a <= b <= {MAX_CAB_DEGREE} and a | b; got a={a}, b={b}")
    g = (a - 1) * (b - 2) // 2
    if g > MAX_CURVE_GENUS:
        raise ValueError(f"{ctx}: split-inf Kummer genus g={g} exceeds MAX_CURVE_GENUS={MAX_CURVE_GENUS}")
    if not (0 <= inf_count <= a):
        raise ValueError(f"{ctx}: inf_count={inf_count} outside [0, {a}]")
    f_coeffs = _validate_fq_poly(spec["f_coeffs"], F, b, f"{ctx}.f_coeffs")
    if not _fq_is_squarefree(F, f_coeffs):
        raise ValueError(f"{ctx}: split-inf Kummer f(x) is NOT squarefree")
    c_b = f_coeffs[-1]
    zetas = [z for z in range(1, F.size) if F.pow(z, a) == c_b]
    if len(zetas) != a:
        raise ValueError(f"{ctx}: leading coeff {c_b} is not an {a}-th power in F_{F.size}^*")
    n_aff = n_tot - inf_count
    if n_aff < 1:
        raise ValueError(f"{ctx}: need at least 1 affine point (got n_tot={n_tot}, inf_count={inf_count})")
    if not isinstance(pts_raw, list) or len(pts_raw) != n_aff:
        raise ValueError(f"{ctx}: pts must have length {n_aff}")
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
        if F.pow(y, a) != F.eval_poly(f_coeffs, x):
            raise ValueError(f"{ctx}.pts[{idx}]={(x, y)} NOT on y^{a} = f(x)")
        pts.append((x, y))
    return a, b, g, inf_count, zetas, pts


def _build_kummer_split_rows(
    F: ExactFiniteField,
    a: int,
    b: int,
    g: int,
    inf_count: int,
    zetas: list[int],
    pts: list[tuple[int, int]],
    div_spec: Any,
    ctx: str,
) -> tuple[list[list[int]], int, int]:
    """Build exact evaluation matrix for L(G) on split-infinity Kummer curve.

    Returns ``(H_rows, t_dim, d_goppa)``.
    - If ``inf_count == 0`` (affine-only): ``div_spec == {"m_deg": m, "drop_inf": r}`` with
      ``0 <= r < a``, ``M = a*m - r >= 2*g - 1``, ``m >= (a-1)*(b//a)`` (so all ``a`` top
      monomials exist), ``G = m D_infty - (inf_1 + ... + inf_r)``.
    - If ``inf_count >= 1``: ``div_spec == {"m_deg": m, "P_x": [...]}`` where ``P_x`` is a
      monic polynomial of exact degree ``m`` in F_q[x] with NO roots in F_q, giving
      ``G = E_{a*m} = (P_x)_0`` disjoint from all rational points (including all ``inf_count``
      infinity places).
    """
    d0 = b // a
    n_aff = len(pts)
    if inf_count == 0:
        if not isinstance(div_spec, dict) or set(div_spec.keys()) != {"m_deg", "drop_inf"}:
            raise ValueError(f"{ctx}: affine split-Kummer divisor requires {{'m_deg', 'drop_inf'}}")
        m_deg = _require_int(div_spec["m_deg"], f"{ctx}.m_deg")
        drop_r = _require_int(div_spec["drop_inf"], f"{ctx}.drop_inf")
        if not (0 <= drop_r < a):
            raise ValueError(f"{ctx}: drop_inf={drop_r} outside [0, {a - 1}]")
        if m_deg < (a - 1) * d0:
            raise ValueError(f"{ctx}: m_deg={m_deg} must be >= (a-1)*d0={(a - 1) * d0}")
        M = a * m_deg - drop_r
        if M > n_aff + g - 2:
            raise ValueError(f"{ctx}: deg(G)={M} implies t_dim={M + 1 - g} >= n={n_aff}")
        if M < 2 * g - 1:
            raise ValueError(f"{ctx}: deg(G)={M} < 2g-1={2 * g - 1}")
        lower_mons: list[tuple[int, int]] = []
        top_mons: list[tuple[int, int]] = []
        for j in range(a):
            max_i = m_deg - d0 * j
            for i in range(max_i):
                lower_mons.append((i, j))
            top_mons.append((max_i, j))
        rows: list[list[int]] = [
            [F.mul(F.pow(x, i), F.pow(y, j)) for (x, y) in pts]
            for (i, j) in lower_mons
        ]
        top_evals = [
            [F.mul(F.pow(x, i), F.pow(y, j)) for (x, y) in pts]
            for (i, j) in top_mons
        ]
        if drop_r == 0:
            rows.extend(top_evals)
        else:
            vand = [[F.pow(zetas[ell], j) for j in range(a)] for ell in range(drop_r)]
            ns = _fq_nullspace(F, vand, a)
            if len(ns) != a - drop_r:
                raise ValueError(f"{ctx}: internal Vandermonde nullspace mismatch")
            for vec in ns:
                comb = [0] * n_aff
                for j, cj in enumerate(vec):
                    if cj:
                        tj = top_evals[j]
                        for idx in range(n_aff):
                            if tj[idx]:
                                comb[idx] = F.add(comb[idx], F.mul(cj, tj[idx]))
                rows.append(comb)
        t_dim = len(rows)
        if t_dim != M + 1 - g:
            raise ValueError(f"{ctx}: basis dim {t_dim} != M+1-g={M + 1 - g}")
        return rows, t_dim, M - (2 * g - 2)

    # inf_count >= 1: monic root-free P_x of exact degree m_deg
    if not isinstance(div_spec, dict) or set(div_spec.keys()) != {"m_deg", "P_x"}:
        raise ValueError(f"{ctx}: projective split-Kummer divisor requires {{'m_deg', 'P_x'}}")
    m_deg = _require_int(div_spec["m_deg"], f"{ctx}.m_deg")
    if m_deg < (a - 1) * d0:
        raise ValueError(f"{ctx}: m_deg={m_deg} must be >= (a-1)*d0={(a - 1) * d0}")
    n_tot_pts = n_aff + inf_count
    M = a * m_deg
    if M > n_tot_pts + g - 2:
        raise ValueError(f"{ctx}: deg(G)={M} implies t_dim={M + 1 - g} >= n={n_tot_pts}")
    if M < 2 * g - 1:
        raise ValueError(f"{ctx}: deg(G)={M} < 2g-1={2 * g - 1}")
    p_x = _validate_fq_poly(div_spec["P_x"], F, m_deg, f"{ctx}.P_x")
    if p_x[-1] != 1:
        raise ValueError(f"{ctx}.P_x: must be monic")
    # Verify root-free over ALL of F_q (guarantees supp(E_{a*m}) disjoint from ALL rational points!)
    p_inv_by_x: list[int] = []
    for x_val in range(F.size):
        ev = F.eval_poly(p_x, x_val)
        if ev == 0:
            raise ValueError(f"{ctx}.P_x: polynomial vanishes at x={x_val} in F_{F.size}")
        p_inv_by_x.append(F.inv(ev))

    rows = []
    for j in range(a):
        max_i = m_deg - d0 * j
        for i in range(max_i + 1):
            row = [F.mul(F.mul(F.pow(x, i), F.pow(y, j)), p_inv_by_x[x]) for (x, y) in pts]
            if i == max_i:
                for ell in range(inf_count):
                    row.append(F.pow(zetas[ell], j))
            else:
                row.extend([0] * inf_count)
            rows.append(row)
    t_dim = len(rows)
    if t_dim != M + 1 - g:
        raise ValueError(f"{ctx}: basis dim {t_dim} != M+1-g={M + 1 - g}")
    return rows, t_dim, M - (2 * g - 2)


def _as_elem_mul_char2(
    F: ExactFiniteField,
    A: list[list[int]],
    B: list[list[int]],
    f_polys: list[list[int]],
    r: int,
) -> list[list[int]]:
    dim = 1 << r
    res: list[list[int]] = [[] for _ in range(dim)]
    for m1 in range(dim):
        if not A[m1]:
            continue
        for m2 in range(dim):
            if not B[m2]:
                continue
            prod = _fq_poly_mul(F, A[m1], B[m2])
            shared = m1 & m2
            base = m1 ^ m2
            cur: list[tuple[int, list[int]]] = [(base, prod)]
            for bit in range(r):
                if (shared >> bit) & 1:
                    nxt: list[tuple[int, list[int]]] = []
                    fb = f_polys[bit]
                    for bm, po in cur:
                        nxt.append((bm | (1 << bit), po))
                        nxt.append((bm, _fq_poly_mul(F, po, fb)))
                    cur = nxt
            for bm, po in cur:
                res[bm] = _fq_poly_add(F, res[bm], po)
    return res


def _as_elem_shift_char2(F: ExactFiniteField, A: list[list[int]], sm: int, r: int) -> list[list[int]]:
    dim = 1 << r
    res: list[list[int]] = [[] for _ in range(dim)]
    for m in range(dim):
        if not A[m]:
            continue
        cur: list[tuple[int, list[int]]] = [(0, A[m])]
        for bit in range(r):
            if (m >> bit) & 1:
                add1 = (sm >> bit) & 1
                nxt: list[tuple[int, list[int]]] = []
                for bm, po in cur:
                    nxt.append((bm | (1 << bit), po))
                    if add1:
                        nxt.append((bm, po))
                cur = nxt
        for bm, po in cur:
            res[bm] = _fq_poly_add(F, res[bm], po)
    return res


def _as_elem_mul_char3_r2(
    F: ExactFiniteField,
    A: list[list[int]],
    B: list[list[int]],
    f_polys: list[list[int]],
) -> list[list[int]]:
    f1, f2 = f_polys[0], f_polys[1]
    res: list[list[int]] = [[] for _ in range(9)]
    for i1 in range(9):
        if not A[i1]:
            continue
        e1a, e2a = divmod(i1, 3)
        for i2 in range(9):
            if not B[i2]:
                continue
            e1b, e2b = divmod(i2, 3)
            prod = _fq_poly_mul(F, A[i1], B[i2])
            s1, s2 = e1a + e1b, e2a + e2b
            if s1 < 3:
                t1 = [(s1, prod)]
            elif s1 == 3:
                t1 = [(1, prod), (0, _fq_poly_mul(F, prod, f1))]
            else:
                t1 = [(2, prod), (1, _fq_poly_mul(F, prod, f1))]
            for r1, po1 in t1:
                if s2 < 3:
                    t2 = [(s2, po1)]
                elif s2 == 3:
                    t2 = [(1, po1), (0, _fq_poly_mul(F, po1, f2))]
                else:
                    t2 = [(2, po1), (1, _fq_poly_mul(F, po1, f2))]
                for r2, po2 in t2:
                    res[3 * r1 + r2] = _fq_poly_add(F, res[3 * r1 + r2], po2)
    return res


def _as_elem_shift_char3_r2(F: ExactFiniteField, A: list[list[int]], d1: int, d2: int) -> list[list[int]]:
    res: list[list[int]] = [[] for _ in range(9)]
    for idx in range(9):
        if not A[idx]:
            continue
        e1, e2 = divmod(idx, 3)
        c1 = [(0, 1)] if e1 == 0 else ([(1, 1), (0, d1)] if e1 == 1 else [(2, 1), (1, (2 * d1) % 3), (0, (d1 * d1) % 3)])
        c2 = [(0, 1)] if e2 == 0 else ([(1, 1), (0, d2)] if e2 == 1 else [(2, 1), (1, (2 * d2) % 3), (0, (d2 * d2) % 3)])
        for r1, k1 in c1:
            if not k1:
                continue
            for r2, k2 in c2:
                if not k2:
                    continue
                sc = (k1 * k2) % 3
                scaled = [F.mul(sc, v) for v in A[idx]]
                res[3 * r1 + r2] = _fq_poly_add(F, res[3 * r1 + r2], scaled)
    return res


def _multi_as_norm_pole(
    F: ExactFiniteField,
    elem: list[list[int]],
    f_polys: list[list[int]],
    r: int,
    ctx: str,
) -> int:
    """Independently compute exact pole order -v_infty(elem) = deg_x(N_{K/F(x)}(elem))."""
    if all(not po for po in elem):
        raise ValueError(f"{ctx}: zero generator polynomial")
    if F.p == 2:
        dim = 1 << r
        prod: list[list[int]] = [[1]] + [[] for _ in range(dim - 1)]
        for sm in range(dim):
            prod = _as_elem_mul_char2(F, prod, _as_elem_shift_char2(F, elem, sm, r), f_polys, r)
        if any(bool(prod[m]) for m in range(1, dim)):
            raise ValueError(f"{ctx}: Galois norm failed to land in F_q[x]")
        if not prod[0]:
            raise ValueError(f"{ctx}: generator has zero norm")
        return len(prod[0]) - 1
    # p == 3, r == 2
    prod = [[1]] + [[] for _ in range(8)]
    for d1 in range(3):
        for d2 in range(3):
            prod = _as_elem_mul_char3_r2(F, prod, _as_elem_shift_char3_r2(F, elem, d1, d2), f_polys)
    if any(bool(prod[m]) for m in range(1, 9)):
        raise ValueError(f"{ctx}: Galois norm failed to land in F_q[x]")
    if not prod[0]:
        raise ValueError(f"{ctx}: generator has zero norm")
    return len(prod[0]) - 1


@functools.lru_cache(maxsize=128)
def _verify_multi_as_curve_cached(
    p: int,
    mod_poly: tuple[int, ...] | None,
    r: int,
    f_polys_t: tuple[tuple[int, ...], ...],
    gen_polys_t: tuple[tuple[tuple[int, tuple[int, ...]], ...], ...],
) -> tuple[int, tuple[int, ...]]:
    """Deterministic cached Kani-Rosen genus + exact Galois norm pole proof on immutable curve specs."""
    F = _get_field(p, mod_poly)
    dim = (1 << r) if p == 2 else 9
    f_polys = [list(fp) for fp in f_polys_t]

    g = 0
    if p == 2:
        for mask in range(1, 1 << r):
            comb: list[int] = []
            for bit in range(r):
                if (mask >> bit) & 1:
                    comb = _fq_poly_add(F, comb, f_polys[bit])
            deg_c = len(comb) - 1
            if deg_c < 1 or deg_c % 2 == 0:
                raise ValueError(f"multi_as_fiber: character mask {mask} has non-odd degree {deg_c}")
            g += (deg_c - 1) // 2
    else:
        for c1, c2 in ((1, 0), (0, 1), (1, 1), (1, 2)):
            p1 = [F.mul(c1, v) for v in f_polys[0]] if c1 else []
            p2 = [F.mul(c2, v) for v in f_polys[1]] if c2 else []
            comb = _fq_poly_add(F, p1, p2)
            deg_c = len(comb) - 1
            if deg_c < 1 or deg_c % 3 == 0:
                raise ValueError(f"multi_as_fiber: char-3 line {(c1, c2)} has invalid degree {deg_c}")
            g += deg_c - 1

    if g > MAX_CURVE_GENUS:
        raise ValueError(f"multi_as_fiber: Kani-Rosen genus g={g} exceeds MAX_CURVE_GENUS={MAX_CURVE_GENUS}")

    gen_poles: list[int] = []
    for g_idx, g_pairs in enumerate(gen_polys_t):
        elem: list[list[int]] = [[] for _ in range(dim)]
        for b_idx, xp_t in g_pairs:
            elem[b_idx] = list(xp_t)
        po = _multi_as_norm_pole(F, elem, f_polys, r, f"multi_as_fiber.gen_polys[{g_idx}]")
        if po < 1:
            raise ValueError(f"multi_as_fiber.gen_polys[{g_idx}]: generator must have pole order >= 1")
        gen_poles.append(po)

    gens_tuple = tuple(gen_poles)
    _verify_semigroup_genus(gens_tuple, g, "multi_as_fiber.semigroup")
    return g, gens_tuple


def _validate_multi_as_and_pts(
    F: ExactFiniteField,
    spec: Any,
    pts_raw: Any,
    n_tot: int,
    ctx: str,
) -> tuple[int, bool, tuple[int, ...], list[list[list[int]]], list[tuple[int, ...]]]:
    if not isinstance(spec, dict) or set(spec.keys()) != MULTI_AS_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid multi_as_fiber keys")
    r = _require_int(spec["r"], f"{ctx}.r")
    include_inf = _require_bool(spec["include_inf"], f"{ctx}.include_inf")
    if F.p == 2:
        if r not in (2, 3, 4):
            raise ValueError(f"{ctx}: char-2 multi_as_fiber requires r in {{2,3,4}}, got {r}")
        dim = 1 << r
    elif F.p == 3:
        if r != 2:
            raise ValueError(f"{ctx}: char-3 multi_as_fiber requires r == 2, got {r}")
        dim = 9
    else:
        raise ValueError(f"{ctx}: multi_as_fiber supports p in {{2,3}}, got p={F.p}")

    raw_fp = spec["f_polys"]
    if not isinstance(raw_fp, list) or len(raw_fp) != r:
        raise ValueError(f"{ctx}.f_polys: expected list of {r} polynomials")
    f_polys: list[list[int]] = []
    for idx, poly_raw in enumerate(raw_fp):
        if not isinstance(poly_raw, list) or not (2 <= len(poly_raw) <= MAX_MULTI_AS_POLY_DEG + 1):
            raise ValueError(
                f"{ctx}.f_polys[{idx}]: expected polynomial of degree in [1, {MAX_MULTI_AS_POLY_DEG}]"
            )
        poly = [_require_int(c, f"{ctx}.f_polys[{idx}][{j}]") for j, c in enumerate(poly_raw)]
        if any(not (0 <= c < F.size) for c in poly) or poly[-1] == 0:
            raise ValueError(f"{ctx}.f_polys[{idx}]: invalid coefficients or zero leading coeff")
        for j in range(F.p, len(poly), F.p):
            if poly[j] != 0:
                raise ValueError(f"{ctx}.f_polys[{idx}]: non-reduced degree-{j} term (divisible by p={F.p})")
        f_polys.append(poly)

    raw_gens = spec["gen_polys"]
    if not isinstance(raw_gens, list) or not (1 <= len(raw_gens) <= 12):
        raise ValueError(f"{ctx}.gen_polys: expected 1..12 generator polynomials")
    gen_elems: list[list[list[int]]] = []
    gen_polys_t_list: list[tuple[tuple[int, tuple[int, ...]], ...]] = []
    for g_idx, g_raw in enumerate(raw_gens):
        if not isinstance(g_raw, list) or not g_raw:
            raise ValueError(f"{ctx}.gen_polys[{g_idx}]: expected non-empty list of [idx, x_coeffs]")
        elem: list[list[int]] = [[] for _ in range(dim)]
        seen_m: set[int] = set()
        g_pairs: list[tuple[int, tuple[int, ...]]] = []
        for pair in g_raw:
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValueError(f"{ctx}.gen_polys[{g_idx}]: expected [idx, x_coeffs]")
            b_idx = _require_int(pair[0], f"{ctx}.gen_polys[{g_idx}].idx")
            if not (0 <= b_idx < dim) or b_idx in seen_m:
                raise ValueError(f"{ctx}.gen_polys[{g_idx}]: invalid/duplicate basis index {b_idx}")
            seen_m.add(b_idx)
            if not isinstance(pair[1], list) or not (1 <= len(pair[1]) <= MAX_MULTI_AS_POLY_DEG + 1):
                raise ValueError(
                    f"{ctx}.gen_polys[{g_idx}]: x_coeffs length outside [1, {MAX_MULTI_AS_POLY_DEG + 1}]"
                )
            xp = [_require_int(c, f"{ctx}.gen_polys[{g_idx}].x") for c in pair[1]]
            if any(not (0 <= c < F.size) for c in xp) or xp[-1] == 0:
                raise ValueError(f"{ctx}.gen_polys[{g_idx}]: invalid x_coeffs")
            elem[b_idx] = xp
            g_pairs.append((b_idx, tuple(xp)))
        gen_elems.append(elem)
        gen_polys_t_list.append(tuple(sorted(g_pairs)))

    g, gens_tuple = _verify_multi_as_curve_cached(
        F.p,
        F.mod_poly,
        r,
        tuple(tuple(fp) for fp in f_polys),
        tuple(gen_polys_t_list),
    )

    # Validate affine points
    n_aff = n_tot - 1 if include_inf else n_tot
    if n_aff < 1 or not isinstance(pts_raw, list) or len(pts_raw) != n_aff:
        raise ValueError(f"{ctx}: pts must have length {n_aff}")
    pts: list[tuple[int, ...]] = []
    seen_pts: set[tuple[int, ...]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != r + 1:
            raise ValueError(f"{ctx}.pts[{idx}]: expected length {r + 1}")
        coords = tuple(_require_int(v, f"{ctx}.pts[{idx}][{j}]") for j, v in enumerate(pt))
        if any(not (0 <= v < F.size) for v in coords) or coords in seen_pts:
            raise ValueError(f"{ctx}.pts[{idx}]: invalid/duplicate point")
        seen_pts.add(coords)
        xv = coords[0]
        for i in range(r):
            yi = coords[1 + i]
            lhs = F.sub(F.pow(yi, F.p), yi)
            rhs = F.eval_poly(f_polys[i], xv)
            if lhs != rhs:
                raise ValueError(f"{ctx}.pts[{idx}] NOT on equation {i}")
        pts.append(coords)
    return g, include_inf, gens_tuple, gen_elems, pts


def _eval_multi_as_basis(
    F: ExactFiniteField,
    r: int,
    gen_poles: tuple[int, ...],
    gen_elems: list[list[list[int]]],
    pts: list[tuple[int, ...]],
    max_pole: int,
) -> tuple[list[int], list[list[int]]]:
    n_aff = len(pts)
    # Evaluate each generator on all affine points
    gen_vecs: list[list[int]] = []
    for elem in gen_elems:
        vec = [0] * n_aff
        for pt_i, coords in enumerate(pts):
            xv = coords[0]
            ys = coords[1:]
            acc = 0
            for b_idx, xp in enumerate(elem):
                if not xp:
                    continue
                val = F.eval_poly(xp, xv)
                if not val:
                    continue
                if F.p == 2:
                    for bit in range(r):
                        if (b_idx >> bit) & 1:
                            val = F.mul(val, ys[bit])
                else:
                    e1, e2 = divmod(b_idx, 3)
                    if e1:
                        val = F.mul(val, F.pow(ys[0], e1))
                    if e2:
                        val = F.mul(val, F.pow(ys[1], e2))
                acc = F.add(acc, val)
            vec[pt_i] = acc
        gen_vecs.append(vec)

    by_pole: dict[int, list[int]] = {0: [1] * n_aff}
    for v in range(1, max_pole + 1):
        for gp, gv in zip(gen_poles, gen_vecs):
            prev = v - gp
            if prev in by_pole:
                pv = by_pole[prev]
                by_pole[v] = [F.mul(pv[i], gv[i]) for i in range(n_aff)]
                break
    poles_sorted = sorted(by_pole.keys())
    return poles_sorted, [by_pole[v] for v in poles_sorted]
CHAR2_HERM_AS_GENS: tuple[int, ...] = (8, 10, 12, 14, 19, 21, 23)


def _validate_char2_herm_as_and_pts(
    F: ExactFiniteField,
    spec: Any,
    pts_raw: Any,
    n_tot: int,
    ctx: str,
) -> tuple[int, int, bool, list[tuple[int, int, int]]]:
    if F.p != 2:
        raise ValueError(f"{ctx}: char2_herm_as requires p=2")
    if not isinstance(spec, dict) or set(spec.keys()) != CHAR2_HERM_AS_SPEC_KEYS:
        raise ValueError(f"{ctx}.curve_spec: invalid char2_herm_as keys")
    d3 = _require_int(spec["d3"], f"{ctx}.d3")
    d0 = _require_int(spec["d0"], f"{ctx}.d0")
    include_inf = _require_bool(spec["include_inf"], f"{ctx}.include_inf")
    if not (1 <= d3 < F.size) or not (0 <= d0 < F.size):
        raise ValueError(f"{ctx}: invalid (d3={d3}, d0={d0})")
    n_aff = n_tot - 1 if include_inf else n_tot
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
            raise ValueError(f"{ctx}.pts[{idx}]: invalid/duplicate point")
        seen.add((x, y, z))
        if F.add(F.pow(y, 4), y) != F.pow(x, 5):
            raise ValueError(f"{ctx}.pts[{idx}] not on y^4 + y = x^5")
        if F.add(F.mul(z, z), z) != F.add(F.mul(d3, F.pow(x, 3)), d0):
            raise ValueError(f"{ctx}.pts[{idx}] not on z^2 + z = d3*x^3 + d0")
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
    gen_vecs = (xs, ys, zs, ws, e19, e21, e23)
    by_pole: dict[int, list[int]] = {0: [1] * n_aff}
    for v in range(1, max_pole + 1):
        for gp, gv in zip(CHAR2_HERM_AS_GENS, gen_vecs):
            prev = v - gp
            if prev in by_pole:
                pv = by_pole[prev]
                by_pole[v] = [F.mul(pv[i], gv[i]) for i in range(n_aff)]
                break
    poles_sorted = sorted(by_pole.keys())
    return poles_sorted, [by_pole[v] for v in poles_sorted]


def _evaluate_curve_divisors(
    F: ExactFiniteField,
    curve_kind: str,
    curve_spec: Any,
    pts_raw: Any,
    n_base: int,
    div_specs: list[tuple[str, Any]],
    ctx: str,
) -> list[tuple[list[list[int]], int, int]]:
    """Validate curve + points once and evaluate each requested divisor space."""
    if curve_kind not in CURVE_KINDS:
        raise ValueError(f"{ctx}: unsupported curve_kind {curve_kind!r}")

    if curve_kind == "cab_affine":
        a, b, g, pts = _validate_cab_spec_and_pts(F, curve_spec, pts_raw, n_base, ctx)
        ts: list[int] = []
        d_ords: list[int] = []
        rhos: list[int] = []
        for d_name, d_raw in div_specs:
            if not isinstance(d_raw, dict) or set(d_raw.keys()) != {"t"}:
                raise ValueError(f"{ctx}.{d_name}: cab_affine divisor requires {{'t'}}")
            tv = _require_int(d_raw["t"], f"{ctx}.{d_name}.t")
            if not (1 <= tv < n_base):
                raise ValueError(f"{ctx}.{d_name}: t={tv} outside [1, {n_base - 1}]")
            d_o, rho = compute_feng_rao_order_bound((a, b), g, tv)
            ts.append(tv)
            d_ords.append(d_o)
            rhos.append(rho)
        _, all_rows = _eval_cab_monomial_rows(F, a, b, max(rhos), pts)
        out: list[tuple[list[list[int]], int, int]] = []
        for tv, d_o in zip(ts, d_ords):
            out.append((all_rows[:tv], tv, d_o))
        return out

    if curve_kind == "cab_projective":
        if n_base < 2:
            raise ValueError(f"{ctx}: cab_projective requires n_base >= 2")
        a, b, g, pts = _validate_cab_spec_and_pts(F, curve_spec, pts_raw, n_base - 1, ctx)
        max_M = 0
        for d_name, d_raw in div_specs:
            if not isinstance(d_raw, dict) or "M" not in d_raw:
                raise ValueError(f"{ctx}.{d_name}: cab_projective divisor missing 'M'")
            mv = _require_int(d_raw["M"], f"{ctx}.{d_name}.M")
            if mv > n_base + g - 2:
                raise ValueError(f"{ctx}.{d_name}: M={mv} implies t_dim >= n_base={n_base}")
            if mv > max_M:
                max_M = mv
        mons, base_rows = _eval_cab_monomial_rows(F, a, b, max_M, pts)
        poles = [po for po, _, _ in mons]
        out = []
        for d_name, d_raw in div_specs:
            H_rows, t_dim, d_gop, _ = _build_projective_rows_from_basis(
                F, base_rows, poles, d_raw, g, f"{ctx}.{d_name}"
            )
            out.append((H_rows, t_dim, d_gop))
        return out

    if curve_kind == "kummer_split_inf":
        a, b, g, inf_count, zetas, pts = _validate_kummer_split_and_pts(F, curve_spec, pts_raw, n_base, ctx)
        out = []
        for d_name, d_raw in div_specs:
            H_rows, t_dim, d_gop = _build_kummer_split_rows(
                F, a, b, g, inf_count, zetas, pts, d_raw, f"{ctx}.{d_name}"
            )
            out.append((H_rows, t_dim, d_gop))
        return out

    if curve_kind == "multi_as_fiber":
        g, include_inf, gens_tuple, gen_elems, pts = _validate_multi_as_and_pts(
            F, curve_spec, pts_raw, n_base, ctx
        )
        r = _require_int(curve_spec["r"], f"{ctx}.r")
        if not include_inf:
            ts = []
            d_ords = []
            rhos = []
            for d_name, d_raw in div_specs:
                if not isinstance(d_raw, dict) or set(d_raw.keys()) != {"t"}:
                    raise ValueError(f"{ctx}.{d_name}: affine multi_as_fiber divisor requires {{'t'}}")
                tv = _require_int(d_raw["t"], f"{ctx}.{d_name}.t")
                if not (1 <= tv < n_base):
                    raise ValueError(f"{ctx}.{d_name}: t={tv} outside [1, {n_base - 1}]")
                d_o, rho = compute_feng_rao_order_bound(gens_tuple, g, tv)
                ts.append(tv)
                d_ords.append(d_o)
                rhos.append(rho)
            poles, all_rows = _eval_multi_as_basis(F, r, gens_tuple, gen_elems, pts, max(rhos))
            if len(all_rows) < max(ts):
                raise ValueError(f"{ctx}: multi_as_fiber basis count mismatch")
            return [(all_rows[:tv], tv, d_o) for tv, d_o in zip(ts, d_ords)]
        max_M = 0
        for d_name, d_raw in div_specs:
            if not isinstance(d_raw, dict) or "M" not in d_raw:
                raise ValueError(f"{ctx}.{d_name}: projective multi_as_fiber divisor missing 'M'")
            mv = _require_int(d_raw["M"], f"{ctx}.{d_name}.M")
            if mv > n_base + g - 2:
                raise ValueError(f"{ctx}.{d_name}: M={mv} implies t_dim >= n_base={n_base}")
            if mv > max_M:
                max_M = mv
        poles, base_rows = _eval_multi_as_basis(F, r, gens_tuple, gen_elems, pts, max_M)
        out = []
        for d_name, d_raw in div_specs:
            H_rows, t_dim, d_gop, _ = _build_projective_rows_from_basis(
                F, base_rows, poles, d_raw, g, f"{ctx}.{d_name}"
            )
            out.append((H_rows, t_dim, d_gop))
        return out

    # char2_herm_as
    d3, _d0, include_inf, pts3 = _validate_char2_herm_as_and_pts(F, curve_spec, pts_raw, n_base, ctx)
    g = 13
    if not include_inf:
        ts = []
        d_ords = []
        rhos = []
        for d_name, d_raw in div_specs:
            if not isinstance(d_raw, dict) or set(d_raw.keys()) != {"t"}:
                raise ValueError(f"{ctx}.{d_name}: affine char2_herm_as divisor requires {{'t'}}")
            tv = _require_int(d_raw["t"], f"{ctx}.{d_name}.t")
            if not (1 <= tv < n_base):
                raise ValueError(f"{ctx}.{d_name}: t={tv} outside [1, {n_base - 1}]")
            d_o, rho = compute_feng_rao_order_bound(CHAR2_HERM_AS_GENS, g, tv)
            ts.append(tv)
            d_ords.append(d_o)
            rhos.append(rho)
        poles, all_rows = _eval_char2_herm_as_basis(F, pts3, d3, max(rhos))
        return [(all_rows[:tv], tv, d_o) for tv, d_o in zip(ts, d_ords)]
    max_M = 0
    for d_name, d_raw in div_specs:
        if not isinstance(d_raw, dict) or "M" not in d_raw:
            raise ValueError(f"{ctx}.{d_name}: projective char2_herm_as divisor missing 'M'")
        mv = _require_int(d_raw["M"], f"{ctx}.{d_name}.M")
        if mv > n_base + g - 2:
            raise ValueError(f"{ctx}.{d_name}: M={mv} implies t_dim >= n_base={n_base}")
        if mv > max_M:
            max_M = mv
    poles, base_rows = _eval_char2_herm_as_basis(F, pts3, d3, max_M)
    out = []
    for d_name, d_raw in div_specs:
        H_rows, t_dim, d_gop, _ = _build_projective_rows_from_basis(
            F, base_rows, poles, d_raw, g, f"{ctx}.{d_name}"
        )
        out.append((H_rows, t_dim, d_gop))
    return out


def _validate_weights(raw: Any, F: ExactFiniteField, n: int, ctx: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != n:
        raise ValueError(f"{ctx}: w must have length {n}")
    w_vec: list[int] = []
    for idx, wi_raw in enumerate(raw):
        wi = _require_int(wi_raw, f"{ctx}[{idx}]")
        if not (1 <= wi < F.size):
            raise ValueError(f"{ctx}[{idx}]={wi} must be nonzero in [1, {F.size})")
        w_vec.append(wi)
    return w_vec


def _check_weighted_orthogonality(
    F: ExactFiniteField,
    H1: list[list[int]],
    H2: list[list[int]],
    w_vec: list[int],
    n: int,
    ctx: str,
) -> None:
    mul = F._mul
    add = F._add
    for r_idx, hr in enumerate(H1):
        whr = [mul[w_vec[j]][hr[j]] if hr[j] else 0 for j in range(n)]
        for s_idx, hs in enumerate(H2):
            acc = 0
            for j in range(n):
                if whr[j] and hs[j]:
                    acc = add[acc][mul[whr[j]][hs[j]]]
            if acc != 0:
                raise ValueError(f"{ctx}: weighted CSS orthogonality failed at ({r_idx}, {s_idx})")


def _extract_complement_rows(
    F: ExactFiniteField,
    H0: list[list[int]],
    H1: list[list[int]],
    t0: int,
    t1: int,
    ctx: str,
) -> list[list[int]]:
    """Verify rank(H0)==t0, rank(H1)==t1, rowspace(H0) subset rowspace(H1), and return c=t1-t0 complement rows."""
    if F.rank(H0) != t0:
        raise ValueError(f"{ctx}: rank(H0) != {t0}")
    if F.rank(H1) != t1:
        raise ValueError(f"{ctx}: rank(H1) != {t1}")
    # Incremental Gaussian elimination seeded with H0; every row of H1 either lies in span or extends it!
    ncols = len(H0[0])
    basis: list[list[int]] = []
    piv_cols: list[int] = []

    def try_insert(raw_row: list[int]) -> bool:
        v = list(raw_row)
        for brow, pc in zip(basis, piv_cols):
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
                piv_cols.append(j)
                return True
        return False

    for row in H0:
        if not try_insert(row):
            raise ValueError(f"{ctx}: H0 linearly dependent")
    comp: list[list[int]] = []
    for row in H1:
        if try_insert(row):
            comp.append(row)
    if len(basis) != t1 or len(comp) != t1 - t0:
        raise ValueError(
            f"{ctx}: rowspace(H0) is NOT contained in rowspace(H1) (combined rank={len(basis)} != t1={t1})"
        )
    return comp


def _validate_field_header(wit: dict[str, Any], wid: str) -> tuple[int, int, int, ExactFiniteField]:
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


def _verify_css_ag_direct(wit: dict[str, Any]) -> dict[str, Any]:
    wid = str(wit.get("id", "<unknown>"))
    if set(wit.keys()) != CSS_AG_DIRECT_KEYS:
        raise ValueError(f"{wid}: css_ag_direct keys mismatch: {sorted(wit.keys())}")
    q, _p, _m, F = _validate_field_header(wit, wid)
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    if not (1 <= n <= TARGET_HORIZON_BY_Q[q]) or not (0 <= k <= n):
        raise ValueError(f"{wid}: out-of-range (q={q}, n={n}, k={k})")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s) or pt != d or mode != "pure":
        raise ValueError(f"{wid}: css_ag_direct requires pure_to==d in [1,{d_s}] and mode=='pure'")

    curve_kind = wit["curve_kind"]
    evals = _evaluate_curve_divisors(
        F, curve_kind, wit["curve_spec"], wit["pts"], n,
        [("div1", wit["div1"]), ("div2", wit["div2"])], wid,
    )
    (H1, t1, d1_bound), (H2, t2, d2_bound) = evals
    if t1 < 1 or t2 < 1 or t1 + t2 > n or k != n - t1 - t2:
        raise ValueError(f"{wid}: invalid CSS dimensions t1={t1}, t2={t2}, n={n}, k={k}")
    d_bound = min(d1_bound, d2_bound)
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > certified CSS-AG bound {d_bound}")

    if F.rank(H1) != t1:
        raise ValueError(f"{wid}: rank(H1) != t1={t1}")
    if F.rank(H2) != t2:
        raise ValueError(f"{wid}: rank(H2) != t2={t2}")
    w_vec = _validate_weights(wit["w"], F, n, f"{wid}.w")
    _check_weighted_orthogonality(F, H1, H2, w_vec, n, wid)

    return {
        "id": wid,
        "kind": "css_ag_direct",
        "curve_kind": curve_kind,
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": d,
        "mode": "pure",
        "family": "css",
        "parents": [],
    }


def _verify_css_ag_cx(
    wit: dict[str, Any],
    *,
    available_cells: dict[str, dict[str, Any]] | None,
) -> dict[str, Any]:
    wid = str(wit.get("id", "<unknown>"))
    if set(wit.keys()) != CSS_AG_CX_KEYS:
        raise ValueError(f"{wid}: css_ag_cx keys mismatch: {sorted(wit.keys())}")
    q, _p, _m, F = _validate_field_header(wit, wid)
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    n_base = _require_int(wit["n_base"], f"{wid}.n_base")
    c = _require_int(wit["c"], f"{wid}.c")

    if not (1 <= n <= TARGET_HORIZON_BY_Q[q]) or not (0 <= k <= n):
        raise ValueError(f"{wid}: out-of-range (q={q}, n={n}, k={k})")
    if n_base < 2 or c < 1:
        raise ValueError(f"{wid}: invalid n_base={n_base}, c={c}")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [1, d_S={d_s}]")

    curve_kind = wit["curve_kind"]
    evals = _evaluate_curve_divisors(
        F, curve_kind, wit["curve_spec"], wit["pts"], n_base,
        [
            ("div0_x", wit["div0_x"]),
            ("div1_x", wit["div1_x"]),
            ("div0_z", wit["div0_z"]),
            ("div1_z", wit["div1_z"]),
        ],
        wid,
    )
    (H0_x, t0_x, d0_x), (H1_x, t1_x, d1_x), (H0_z, t0_z, d0_z), (H1_z, t1_z, d1_z) = evals
    if t0_x < 1 or t0_z < 1 or t1_x - t0_x != c or t1_z - t0_z != c:
        raise ValueError(f"{wid}: expected t0_x,t0_z >= 1 and t1_x-t0_x == t1_z-t0_z == c={c}")
    if t0_x + t1_z > n_base or t1_x + t0_z != t0_x + t1_z:
        raise ValueError(f"{wid}: invalid CSS-CX dimensions ({t0_x},{t1_x},{t0_z},{t1_z}) for n_base={n_base}")
    expected_k = n_base - t0_x - t1_z
    if k != expected_k:
        raise ValueError(f"{wid}: k={k} != n_base - t0_x - t1_z = {expected_k}")

    # Verify exact ranks & rowspace containment H0_x subset H1_x, H0_z subset H1_z
    B_x = _extract_complement_rows(F, H0_x, H1_x, t0_x, t1_x, f"{wid}.X")
    B_z = _extract_complement_rows(F, H0_z, H1_z, t0_z, t1_z, f"{wid}.Z")

    # Verify first-principles weighted orthogonality H0_x perp_w H1_z and H1_x perp_w H0_z
    w_vec = _validate_weights(wit["w"], F, n_base, f"{wid}.w")
    _check_weighted_orthogonality(F, H0_x, H1_z, w_vec, n_base, f"{wid}.H0x_H1z")
    _check_weighted_orthogonality(F, H1_x, H0_z, w_vec, n_base, f"{wid}.H1x_H0z")

    # Compute exact c x c bilinear Gram matrix M = B_x * diag(w) * B_z^T and verify full rank c!
    mul = F._mul
    add = F._add
    M_gram: list[list[int]] = []
    for bx in B_x:
        wbx = [mul[w_vec[j]][bx[j]] if bx[j] else 0 for j in range(n_base)]
        row_m: list[int] = []
        for bz in B_z:
            acc = 0
            for j in range(n_base):
                if wbx[j] and bz[j]:
                    acc = add[acc][mul[wbx[j]][bz[j]]]
            row_m.append(acc)
        M_gram.append(row_m)
    if F.rank(M_gram) != c:
        raise ValueError(f"{wid}: bilinear Gram rank {F.rank(M_gram)} != c={c}")

    aux_cid = wit["aux_cell_id"]
    if not isinstance(aux_cid, str) or not aux_cid:
        raise ValueError(f"{wid}: invalid aux_cell_id {aux_cid!r}")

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
            "kind": "css_ag_cx",
            "curve_kind": curve_kind,
            "q": q,
            "n": n,
            "k": k,
            "d": d,
            "pure_to": d,
            "mode": "pure",
            "family": "css",
            "parents": [],
        }

    # Live verified auxiliary stabilizer code (n_a > c; strictly requires k >= 1!)
    if k < 1:
        raise ValueError(f"{wid}: non-identity auxiliary CX requires k >= 1 (got k={k})")
    if available_cells is None:
        raise ValueError(f"{wid}: cannot verify non-identity aux {aux_cid!r} with --skip-store")
    aux_cell = available_cells.get(aux_cid)
    if aux_cell is None or not isinstance(aux_cell, dict):
        raise ValueError(f"{wid}: auxiliary cell {aux_cid!r} not found in horizon")
    aux_trust = aux_cell.get("lo_trust")
    if not isinstance(aux_trust, str) or aux_trust not in VALID_CERTIFIED_AUX_TRUSTS:
        raise ValueError(f"{wid}: auxiliary cell {aux_cid!r} has uncertified lo_trust {aux_trust!r}")
    aux_fam = aux_cell.get("lo_fam")
    if not isinstance(aux_fam, str) or aux_fam not in VALID_STABILIZER_FAMILIES:
        raise ValueError(f"{wid}: auxiliary cell {aux_cid!r} has non-stabilizer lo_fam {aux_fam!r}")
    q_a = _require_int(aux_cell["q"], f"{wid}.aux.q")
    n_a = _require_int(aux_cell["n"], f"{wid}.aux.n")
    k_a = _require_int(aux_cell["k"], f"{wid}.aux.k")
    d_a = _require_int(aux_cell["d_lo"], f"{wid}.aux.d_lo")
    d_hi_a = _require_int(aux_cell["d_hi"], f"{wid}.aux.d_hi")
    if aux_cid != f"q{q_a}-n{n_a}-k{k_a}" or n_a < 1 or not (0 <= k_a <= n_a):
        raise ValueError(f"{wid}: malformed auxiliary cell {aux_cid!r} metadata")
    if n_a <= c:
        raise ValueError(
            f"{wid}: non-identity aux {aux_cid!r} requires n_a > c (got n_a={n_a}, c={c}); use 'identity'"
        )
    d_s_a = _quantum_singleton(n_a, k_a)
    if q_a != q or k_a < c or not (1 <= d_a <= d_hi_a <= d_s_a):
        raise ValueError(f"{wid}: invalid aux {aux_cid!r} (q={q_a}, k={k_a}, d_lo={d_a}, d_hi={d_hi_a})")
    if n != n_base + n_a:
        raise ValueError(f"{wid}: CX expects n={n_base + n_a}, got {n}")
    d_bound = min(d1_x, d1_z, d0_x + d_a, d0_z + d_a)
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > CX bound {d_bound}")
    expected_cx_mode = "pure" if d == 1 else "degenerate"
    if pt != 1 or mode != expected_cx_mode:
        raise ValueError(
            f"{wid}: non-identity CX with d={d} requires pure_to==1 and mode=={expected_cx_mode!r}"
        )

    if aux_fam == "css":
        cert_fam = "css"
    elif aux_fam in FQ_LINEAR_FAMILIES:
        cert_fam = "fq_linear_stabilizer"
    else:
        cert_fam = "additive_stabilizer"
    return {
        "id": wid,
        "kind": "css_ag_cx",
        "curve_kind": curve_kind,
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": 1,
        "mode": expected_cx_mode,
        "family": cert_fam,
        "parents": [aux_cid],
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
    if kind == "css_ag_direct":
        return _verify_css_ag_direct(wit)
    if kind == "css_ag_cx":
        return _verify_css_ag_cx(wit, available_cells=available_cells)
    raise ValueError(f"{wid}: unsupported witness kind {kind!r}")
