"""Exact stabilizer construction checks for w7 track2."""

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
})

FIBER_TYPES: frozenset[str] = frozenset({
    "kummer_kummer",
    "kummer_additive",
    "char2_bi_as",
})

DC_SUBKINDS: frozenset[str] = frozenset({
    "f2_type2_dc",
    "f2_type2_bdc",
    "f3_type3_dc",
    "f3_type3_bdc",
    "f3_type3_ndc",
    "f4_herm_dc",
    "f4_herm_bdc",
})

WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")

MAX_FIELD_SIZE = 4096

_POP16: tuple[int, ...] = tuple(bin(i).count("1") for i in range(65536))


def _popcount(x: int) -> int:
    c = 0
    while x:
        c += _POP16[x & 65535]
        x >>= 16
    return c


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


def _prime_power_factors(q: int) -> tuple[int, int]:
    if q < 2:
        raise ValueError(f"Invalid prime power q={q}")
    d = 2
    while d * d <= q:
        if q % d == 0:
            p = d
            r = 0
            rem = q
            while rem % p == 0:
                rem //= p
                r += 1
            if rem != 1:
                raise ValueError(f"q={q} is not a prime power")
            return p, r
        d += 1 if d == 2 else 2
    return q, 1


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _fp_strip(poly: list[int], p: int) -> list[int]:
    out = [c % p for c in poly]
    while out and out[-1] == 0:
        out.pop()
    return out


def _fp_poly_mod(a: list[int], b: list[int], p: int) -> list[int]:
    r = _fp_strip(a, p)
    b = _fp_strip(b, p)
    if not b:
        raise ValueError("Division by zero polynomial over F_p")
    db = len(b) - 1
    inv_lc = pow(b[-1], p - 2, p)
    while len(r) - 1 >= db and r:
        coef = (r[-1] * inv_lc) % p
        shift = len(r) - 1 - db
        for i in range(db + 1):
            r[shift + i] = (r[shift + i] - coef * b[i]) % p
        while r and r[-1] == 0:
            r.pop()
    return r


def _fp_poly_mul_mod(a: list[int], b: list[int], mod: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    prod = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    prod[i + j] = (prod[i + j] + ai * bj) % p
    return _fp_poly_mod(prod, mod, p)


def _fp_poly_pow_mod(base: list[int], exp: int, mod: list[int], p: int) -> list[int]:
    res = [1]
    b = _fp_poly_mod(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _fp_poly_mul_mod(res, b, mod, p)
        b = _fp_poly_mul_mod(b, b, mod, p)
        e >>= 1
    return res


def _fp_poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = _fp_strip(a, p)
    b = _fp_strip(b, p)
    while b:
        a, b = b, _fp_poly_mod(a, b, p)
    if a:
        inv_lc = pow(a[-1], p - 2, p)
        a = [(c * inv_lc) % p for c in a]
    return a


@functools.lru_cache(maxsize=256)
def _is_irreducible_fp(mod_poly: tuple[int, ...], p: int) -> bool:
    if not _is_prime(p) or len(mod_poly) < 2 or mod_poly[-1] % p != 1:
        return False
    deg = len(mod_poly) - 1
    mod = [c % p for c in mod_poly]
    if deg == 1:
        return True
    x_poly = [0, 1]
    if _fp_poly_pow_mod(x_poly, p ** deg, mod, p) != x_poly:
        return False
    for pf in _prime_factors(deg):
        h = _fp_poly_pow_mod(x_poly, p ** (deg // pf), mod, p)
        diff = list(h)
        while len(diff) < 2:
            diff.append(0)
        diff[1] = (diff[1] - 1) % p
        if len(_fp_poly_gcd(diff, mod, p)) != 1:
            return False
    return True


def _validate_mod_poly(raw: Any, p: int, deg: int, name: str) -> tuple[int, ...] | None:
    if deg == 1:
        if raw is not None:
            raise ValueError(f"{name}: prime field requires mod_poly=null")
        return None
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{name}: expected monic irreducible poly of degree {deg}")
    coeffs = tuple(_require_int(c, f"{name}[{i}]") for i, c in enumerate(raw))
    if any(not (0 <= c < p) for c in coeffs) or coeffs[-1] != 1:
        raise ValueError(f"{name}: polynomial must be monic over F_{p}")
    if not _is_irreducible_fp(coeffs, p):
        raise ValueError(f"{name}: polynomial {list(coeffs)} is NOT irreducible over F_{p}")
    return coeffs


class ExactFiniteField:
    """Exact finite field F_{p^d} represented as integers 0..p^d-1 (base-p polynomial encoding)."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None = None) -> None:
        if not _is_prime(p):
            raise ValueError(f"Characteristic p={p} must be prime")
        self.p = p
        if mod_poly is None:
            self.deg = 1
            self.mod_poly: tuple[int, ...] | None = None
        else:
            if not _is_irreducible_fp(mod_poly, p):
                raise ValueError(f"mod_poly={mod_poly} not irreducible over F_{p}")
            self.deg = len(mod_poly) - 1
            self.mod_poly = mod_poly
        self.size = p ** self.deg
        if self.size > MAX_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}")

        pows = [p ** i for i in range(self.deg)]
        self._to_vec: list[tuple[int, ...]] = [
            tuple((x // pows[i]) % p for i in range(self.deg)) for x in range(self.size)
        ]

        if self.deg == 1:
            self._add_tbl = [[(a + b) % p for b in range(p)] for a in range(p)]
            self._sub_tbl = [[(a - b) % p for b in range(p)] for a in range(p)]
            self._neg_tbl = [(-a) % p for a in range(p)]
        else:
            self._add_tbl = []
            self._sub_tbl = []
            self._neg_tbl = [0] * self.size
            for a in range(self.size):
                va = self._to_vec[a]
                na = 0
                for i in range(self.deg):
                    na += ((-va[i]) % p) * pows[i]
                self._neg_tbl[a] = na
            if self.size <= 512:
                for a in range(self.size):
                    va = self._to_vec[a]
                    arow = [0] * self.size
                    srow = [0] * self.size
                    for b in range(self.size):
                        vb = self._to_vec[b]
                        sa = ss = 0
                        for i in range(self.deg):
                            sa += ((va[i] + vb[i]) % p) * pows[i]
                            ss += ((va[i] - vb[i]) % p) * pows[i]
                        arow[b] = sa
                        srow[b] = ss
                    self._add_tbl.append(arow)
                    self._sub_tbl.append(srow)

        self._pows = pows
        self.order = self.size - 1
        prim = self._find_primitive()
        self.prim = prim
        self.exp_tbl = [0] * (2 * self.order + 2)
        self.log_tbl = [-1] * self.size
        cur = 1
        for i in range(self.order):
            self.exp_tbl[i] = cur
            self.exp_tbl[i + self.order] = cur
            self.log_tbl[cur] = i
            cur = self._mul_raw(cur, prim)
        self.exp_tbl[2 * self.order] = 1
        self.inv_tbl = [0] * self.size
        for x in range(1, self.size):
            self.inv_tbl[x] = self.exp_tbl[(self.order - self.log_tbl[x]) % self.order]

    def _mul_raw(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        if self.deg == 1:
            return (a * b) % self.p
        p = self.p
        d = self.deg
        va = self._to_vec[a]
        vb = self._to_vec[b]
        prod = [0] * (2 * d - 1)
        for i, ai in enumerate(va):
            if ai:
                for j, bj in enumerate(vb):
                    if bj:
                        prod[i + j] = (prod[i + j] + ai * bj) % p
        if not (self.mod_poly is not None):
            raise ValueError("invalid certificate invariant")
        mp = self.mod_poly
        for k in range(2 * d - 2, d - 1, -1):
            c = prod[k]
            if c:
                for j in range(d):
                    if mp[j]:
                        prod[k - d + j] = (prod[k - d + j] - c * mp[j]) % p
        res = 0
        for i in range(d):
            res += prod[i] * self._pows[i]
        return res

    def _pow_raw(self, a: int, e: int) -> int:
        res = 1
        base = a
        while e > 0:
            if e & 1:
                res = self._mul_raw(res, base)
            base = self._mul_raw(base, base)
            e >>= 1
        return res

    def _find_primitive(self) -> int:
        if self.order == 1:
            return 1
        pfs = _prime_factors(self.order)
        for g in range(2, self.size):
            if all(self._pow_raw(g, self.order // pf) != 1 for pf in pfs):
                return g
        raise RuntimeError(f"Failed to find primitive element of F_{self.size}")

    def add(self, a: int, b: int) -> int:
        if self._add_tbl:
            return self._add_tbl[a][b]
        va, vb = self._to_vec[a], self._to_vec[b]
        p = self.p
        res = 0
        for i in range(self.deg):
            res += ((va[i] + vb[i]) % p) * self._pows[i]
        return res

    def sub(self, a: int, b: int) -> int:
        if self._sub_tbl:
            return self._sub_tbl[a][b]
        va, vb = self._to_vec[a], self._to_vec[b]
        p = self.p
        res = 0
        for i in range(self.deg):
            res += ((va[i] - vb[i]) % p) * self._pows[i]
        return res

    def neg(self, a: int) -> int:
        return self._neg_tbl[a]

    def mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Zero has no multiplicative inverse")
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.exp_tbl[(self.log_tbl[a] * (e % self.order)) % self.order]

    def eval_poly(self, coeffs: list[int], x: int) -> int:
        acc = 0
        for c in reversed(coeffs):
            acc = self.add(self.mul(acc, x), c)
        return acc

    def rank(self, rows: list[list[int]]) -> int:
        if not rows:
            return 0
        mat = [list(r) for r in rows]
        nrows = len(mat)
        ncols = len(mat[0])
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
            inv_p = self.inv(mat[rk][col])
            row_rk = mat[rk]
            if inv_p != 1:
                for c in range(col, ncols):
                    if row_rk[c]:
                        row_rk[c] = self.mul(row_rk[c], inv_p)
            for r in range(rk + 1, nrows):
                fac = mat[r][col]
                if fac:
                    row_r = mat[r]
                    row_r[col] = 0
                    for c in range(col + 1, ncols):
                        if row_rk[c]:
                            row_r[c] = self.sub(row_r[c], self.mul(fac, row_rk[c]))
            rk += 1
            if rk == nrows:
                break
        return rk


@functools.lru_cache(maxsize=64)
def _get_field(p: int, mod_poly: tuple[int, ...] | None) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


def _fq_poly_strip(coeffs: list[int]) -> list[int]:
    out = list(coeffs)
    while out and out[-1] == 0:
        out.pop()
    return out


def _fq_poly_mod(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    r = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    if not b:
        raise ValueError("Division by zero polynomial over F_Q")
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
        m = i % p
        if m != 0 and a[i] != 0:
            acc = 0
            for _ in range(m):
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


@functools.lru_cache(maxsize=256)
def _semigroup_elements(gens: tuple[int, ...], limit: int) -> tuple[int, ...]:
    reachable = [False] * (limit + 1)
    reachable[0] = True
    for g in gens:
        for v in range(g, limit + 1):
            if reachable[v - g]:
                reachable[v] = True
    return tuple(i for i in range(limit + 1) if reachable[i])


@functools.lru_cache(maxsize=4096)
def compute_feng_rao_order_bound(gens: tuple[int, ...], genus: int, t: int) -> tuple[int, int]:
    """Return exact (d_ORD(t), rho_{t-1}) for numerical semigroup generated by ``gens`` of genus ``genus``.

    For t == 0, returns (1, -1). For t >= 1, returns (d_ORD(C_L(D, rho_{t-1} P_inf)^perp), rho_{t-1}).
    """
    if t == 0:
        return 1, -1
    if t < 1:
        raise ValueError(f"Invalid t={t}")
    limit = max(2 * genus + t + 4 * max(gens) + 16, 40)
    sg = _semigroup_elements(gens, limit)
    while len(sg) < t + 2 * genus + 2:
        limit *= 2
        sg = _semigroup_elements(gens, limit)
    # Verify exact genus (number of gaps in semigroup == genus)
    sg_set = set(sg)
    max_gap_check = sg[len(sg) - 1]
    gaps = sum(1 for x in range(max_gap_check + 1) if x not in sg_set)
    if gaps != genus:
        raise ValueError(f"Semigroup {gens} has {gaps} gaps != claimed genus {genus}")

    rho_tm1 = sg[t - 1]
    # Feng-Rao: d_ORD(t) = min_{r >= t} nu(rho_r), where nu(m) = |{(a,b) in H^2 : a+b = m}|
    # For m >= 4*genus - 1, nu(m) = m + 1 - 2*genus is strictly increasing!
    # Check all r >= t with rho_r <= max(4*genus, rho_tm1 + 2*genus + 2)
    stop_val = max(4 * genus + 2, rho_tm1 + 2 * genus + 2)
    best = 10 ** 9
    for r in range(t, len(sg)):
        m = sg[r]
        if m > stop_val:
            break
        nu = 0
        for a in sg:
            if a > m:
                break
            if (m - a) in sg_set:
                nu += 1
        if nu < best:
            best = nu
    return best, rho_tm1


def _semigroup_dim_at(gens: tuple[int, ...], genus: int, m: int) -> int:
    """Return |{s in H(gens) : s <= m}| verifying exact semigroup genus."""
    if m < 0:
        return 0
    limit = max(m + 2, 4 * genus + 2 * max(gens) + 16)
    sg = _semigroup_elements(gens, limit)
    sg_set = set(sg)
    gaps = sum(1 for x in range(limit + 1) if x not in sg_set)
    if gaps != genus:
        raise ValueError(f"Semigroup {gens} has {gaps} gaps != claimed genus {genus}")
    cnt = 0
    for s in sg:
        if s <= m:
            cnt += 1
        else:
            break
    return cnt


def _validate_poly_coeffs(raw: Any, F: ExactFiniteField, deg: int, name: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{name}: expected polynomial of exact degree {deg}")
    out = [_require_int(c, f"{name}[{i}]") for i, c in enumerate(raw)]
    if any(not (0 <= c < F.size) for c in out) or out[-1] == 0:
        raise ValueError(f"{name}: invalid coefficients or zero leading coeff over F_{F.size}")
    return out


def _validate_additive_y_terms(raw: Any, F: ExactFiniteField, a: int, name: str) -> list[tuple[int, int]]:
    if not isinstance(raw, list) or not raw:
        raise ValueError(f"{name}: additive y_terms must be non-empty list")
    p = F.p
    terms: list[tuple[int, int]] = []
    seen_exps: set[int] = set()
    has_lead = False
    has_lin = False
    for idx, item in enumerate(raw):
        if not isinstance(item, list) or len(item) != 2:
            raise ValueError(f"{name}[{idx}]: expected [exp, coeff]")
        exp = _require_int(item[0], f"{name}[{idx}][0]")
        coef = _require_int(item[1], f"{name}[{idx}][1]")
        if exp < 1 or exp > a or exp in seen_exps:
            raise ValueError(f"{name}[{idx}]: invalid/duplicate exponent {exp}")
        # Verify exp is a power of p
        rem = exp
        while rem % p == 0:
            rem //= p
        if rem != 1:
            raise ValueError(f"{name}[{idx}]: exponent {exp} is not a power of p={p}")
        if not (1 <= coef < F.size):
            raise ValueError(f"{name}[{idx}]: invalid nonzero coeff {coef}")
        seen_exps.add(exp)
        terms.append((exp, coef))
        if exp == a:
            has_lead = True
        if exp == 1:
            has_lin = True
    if not has_lead or not has_lin:
        raise ValueError(f"{name}: separable additive poly requires both y^{a} and y^1 terms")
    return terms


def _eval_additive(F: ExactFiniteField, y_terms: list[tuple[int, int]], y: int) -> int:
    acc = 0
    for exp, coef in y_terms:
        acc = F.add(acc, F.mul(coef, F.pow(y, exp)))
    return acc


def _validate_cab_curve_and_points(
    F: ExactFiniteField,
    eq_type: Any,
    a: int,
    b: int,
    f_raw: Any,
    y_terms_raw: Any,
    pts_raw: Any,
    N: int,
    wid: str,
) -> tuple[int, list[tuple[int, int]]]:
    if eq_type not in CAB_EQ_TYPES:
        raise ValueError(f"{wid}: unsupported eq_type {eq_type!r}")
    if a < 2 or b < 2 or math.gcd(a, b) != 1:
        raise ValueError(f"{wid}: C_{{a,b}} requires a,b >= 2 with gcd(a,b)=1")
    f_coeffs = _validate_poly_coeffs(f_raw, F, b, f"{wid}.f_coeffs")
    p = F.p
    Q = F.size
    if eq_type == "kummer":
        if y_terms_raw is not None:
            raise ValueError(f"{wid}: kummer curve requires y_terms=null")
        if a % p == 0:
            raise ValueError(f"{wid}: kummer curve requires p={p} not dividing a={a}")
        if not _fq_is_squarefree(F, f_coeffs):
            raise ValueError(f"{wid}: kummer f(x) is not squarefree over F_{Q}")
        y_terms: list[tuple[int, int]] = []
    else:
        rem = a
        while rem % p == 0:
            rem //= p
        if rem != 1 or b % p == 0:
            raise ValueError(f"{wid}: additive curve requires a=p^r and p not dividing b")
        y_terms = _validate_additive_y_terms(y_terms_raw, F, a, f"{wid}.y_terms")

    g = (a - 1) * (b - 1) // 2
    if not isinstance(pts_raw, list) or len(pts_raw) != N:
        raise ValueError(f"{wid}: pts must have length {N}")
    pts: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 2:
            raise ValueError(f"{wid}.pts[{idx}]: expected [x, y]")
        x = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
        y = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
        if not (0 <= x < Q and 0 <= y < Q) or (x, y) in seen:
            raise ValueError(f"{wid}.pts[{idx}]: invalid/duplicate point {(x, y)}")
        seen.add((x, y))
        rhs = F.eval_poly(f_coeffs, x)
        lhs = F.pow(y, a) if eq_type == "kummer" else _eval_additive(F, y_terms, y)
        if lhs != rhs:
            raise ValueError(f"{wid}.pts[{idx}]={(x, y)} is NOT on curve")
        pts.append((x, y))
    return g, pts


def _validate_fiber_curve_and_points(
    F: ExactFiniteField,
    fp_type: Any,
    a1: int,
    b1: int,
    a2: int,
    b2: int,
    f1_raw: Any,
    f2_raw: Any,
    z_terms_raw: Any,
    pts_raw: Any,
    N: int,
    wid: str,
) -> tuple[int, tuple[int, int, int], list[tuple[int, int, int]]]:
    if fp_type not in FIBER_TYPES:
        raise ValueError(f"{wid}: unsupported fp_type {fp_type!r}")
    if a1 < 2 or a2 < 2 or b1 < 2 or b2 < 2:
        raise ValueError(f"{wid}: fiber curve requires a1, a2, b1, b2 >= 2")
    p = F.p
    Q = F.size
    f1_coeffs = _validate_poly_coeffs(f1_raw, F, b1, f"{wid}.f1_coeffs")
    f2_coeffs = _validate_poly_coeffs(f2_raw, F, b2, f"{wid}.f2_coeffs")
    z_terms: list[tuple[int, int]] = []

    if fp_type == "kummer_kummer":
        if z_terms_raw is not None:
            raise ValueError(f"{wid}: kummer_kummer requires z_terms=null")
        if math.gcd(a1, a2) != 1 or a1 % p == 0 or a2 % p == 0 or math.gcd(a1, b1) != 1 or math.gcd(a2, b2) != 1:
            raise ValueError(f"{wid}: kummer_kummer divisibility violated")
        if not _fq_is_squarefree(F, f1_coeffs) or not _fq_is_squarefree(F, f2_coeffs):
            raise ValueError(f"{wid}: kummer_kummer f1, f2 must be squarefree")
        if len(_fq_poly_gcd(F, f1_coeffs, f2_coeffs)) != 1:
            raise ValueError(f"{wid}: kummer_kummer requires gcd(f1, f2) == 1")
        g = (a2 * (a1 - 1) * (b1 - 1) + (a2 - 1) * (a1 * b2 - 1)) // 2
        gens = (a1 * a2, b1 * a2, a1 * b2)
    elif fp_type == "kummer_additive":
        if a1 % p == 0 or math.gcd(a1, b1) != 1 or b2 % p == 0 or math.gcd(a1, a2) != 1:
            raise ValueError(f"{wid}: kummer_additive divisibility violated")
        if not _fq_is_squarefree(F, f1_coeffs):
            raise ValueError(f"{wid}: kummer_additive f1 must be squarefree")
        z_terms = _validate_additive_y_terms(z_terms_raw, F, a2, f"{wid}.z_terms")
        g = (a2 * (a1 - 1) * (b1 - 1) + (a2 - 1) * (a1 * b2 - 1)) // 2
        gens = (a1 * a2, b1 * a2, a1 * b2)
    else:
        if z_terms_raw is not None:
            raise ValueError(f"{wid}: char2_bi_as requires z_terms=null")
        if p != 2 or a1 != 2 or a2 != 2 or b1 != 3 or b2 < 5 or b2 % 2 != 1:
            raise ValueError(f"{wid}: char2_bi_as parameter mismatch")
        if f1_coeffs[2] != 0 or any(f2_coeffs[e] != 0 for e in range(2, b2, 2)):
            raise ValueError(f"{wid}: char2_bi_as even coeffs must be 0")
        g = b2
        gens = (4, 6, 2 * b2 - 3)

    if not isinstance(pts_raw, list) or len(pts_raw) != N:
        raise ValueError(f"{wid}: pts must have length {N}")
    pts: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 3:
            raise ValueError(f"{wid}.pts[{idx}]: expected [x, y, z]")
        x = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
        y = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
        z = _require_int(pt[2], f"{wid}.pts[{idx}][2]")
        if not (0 <= x < Q and 0 <= y < Q and 0 <= z < Q) or (x, y, z) in seen:
            raise ValueError(f"{wid}.pts[{idx}]: invalid/duplicate point")
        seen.add((x, y, z))
        rhs1 = F.eval_poly(f1_coeffs, x)
        rhs2 = F.eval_poly(f2_coeffs, x)
        if fp_type == "kummer_kummer":
            if F.pow(y, a1) != rhs1 or F.pow(z, a2) != rhs2:
                raise ValueError(f"{wid}.pts[{idx}] NOT on curve")
        elif fp_type == "kummer_additive":
            if F.pow(y, a1) != rhs1 or _eval_additive(F, z_terms, z) != rhs2:
                raise ValueError(f"{wid}.pts[{idx}] NOT on curve")
        else:
            if F.add(F.mul(y, y), y) != rhs1 or F.add(F.mul(z, z), z) != rhs2:
                raise ValueError(f"{wid}.pts[{idx}] NOT on curve")
        pts.append((x, y, z))
    return g, gens, pts


def _validate_matrix_fq2(raw: Any, F2: ExactFiniteField, nrows: int, ncols: int, name: str) -> tuple[tuple[int, ...], ...]:
    if not isinstance(raw, list) or len(raw) != nrows:
        raise ValueError(f"{name}: expected {nrows} rows")
    Q = F2.size
    out: list[tuple[int, ...]] = []
    for r, row in enumerate(raw):
        if not isinstance(row, list) or len(row) != ncols:
            raise ValueError(f"{name}[{r}]: expected length {ncols}")
        vals = tuple(_require_int(v, f"{name}[{r}][{c}]") for c, v in enumerate(row))
        if any(not (0 <= v < Q) for v in vals):
            raise ValueError(f"{name}[{r}]: entry out of [0, {Q})")
        out.append(vals)
    return tuple(out)


def _hdot(F2: ExactFiniteField, conj: list[int], u: tuple[int, ...], v: tuple[int, ...]) -> int:
    acc = 0
    for a, b in zip(u, v):
        if a and b:
            acc = F2.add(acc, F2.mul(a, conj[b]))
    return acc


def _exact_min_weight_fq2(F2: ExactFiniteField, rows: tuple[tuple[int, ...], ...]) -> int:
    """Compute exact minimum Hamming weight of a small linear code over F_{q^2}."""
    k = len(rows)
    n = len(rows[0])
    Q = F2.size
    if Q ** k > 100000:
        raise ValueError(f"Inner code size {Q}^{k} exceeds exact enumeration limit")
    best = n + 1

    def dfs(idx: int, cur: list[int], nz: bool) -> None:
        nonlocal best
        if idx == k:
            if nz:
                w = sum(1 for x in cur if x)
                if w < best:
                    best = w
            return
        row = rows[idx]
        # Scalar 0
        dfs(idx + 1, cur, nz)
        # If first nonzero coefficient, normalize to 1 (saves factor Q-1!)
        scalars = (1,) if not nz else range(1, Q)
        for a in scalars:
            nxt = [F2.add(cur[c], F2.mul(a, row[c])) if row[c] else cur[c] for c in range(n)]
            dfs(idx + 1, nxt, True)

    dfs(0, [0] * n, False)
    return best


@functools.lru_cache(maxsize=64)
def _verify_lagrangian_pair(
    p: int,
    m: int,
    mod_poly: tuple[int, ...],
    s: int,
    L1: tuple[tuple[int, ...], ...],
    L2: tuple[tuple[int, ...], ...],
) -> tuple[int, int]:
    """Verify L1 perp_H L1, L2 perp_H L2, <L2, L1>_H = I_s, and return exact (d(L1), d(L2))."""
    q = p ** m
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    conj = [F2.pow(x, q) for x in range(Q)]
    for i in range(s):
        for j in range(s):
            if _hdot(F2, conj, L1[i], L1[j]) != 0:
                raise ValueError(f"L1 is NOT Hermitian self-orthogonal at ({i}, {j})")
            if _hdot(F2, conj, L2[i], L2[j]) != 0:
                raise ValueError(f"L2 is NOT Hermitian self-orthogonal at ({i}, {j})")
            exp_ip = 1 if i == j else 0
            if _hdot(F2, conj, L2[i], L1[j]) != exp_ip:
                raise ValueError(f"Cross-Gram <L2[{i}], L1[{j}]>_H != {exp_ip}")
    d1 = _exact_min_weight_fq2(F2, L1)
    d2 = _exact_min_weight_fq2(F2, L2)
    return d1, d2


@functools.lru_cache(maxsize=16)
def _verify_5q_hyperbolic_split(
    mod_poly: tuple[int, ...],
    L1: tuple[tuple[int, ...], ...],
    L2: tuple[tuple[int, ...], ...],
    v0: tuple[int, ...],
) -> tuple[int, int]:
    """Verify F_4^5 = L1 + L2 + <v0> for [[5, 1, 3]]_2 and return exact (d(L1), d(L1^perp_H))."""
    F4 = _get_field(2, mod_poly)
    if F4.size != 4:
        raise ValueError("5-qubit hyperbolic split requires F_4")
    conj = [F4.pow(x, 2) for x in range(4)]
    for i in range(2):
        for j in range(2):
            if _hdot(F4, conj, L1[i], L1[j]) != 0:
                raise ValueError("5q L1 not Hermitian-SO")
            if _hdot(F4, conj, L2[i], L2[j]) != 0:
                raise ValueError("5q L2 not Hermitian-SO")
            if _hdot(F4, conj, L2[i], L1[j]) != (1 if i == j else 0):
                raise ValueError("5q <L2, L1>_H != I_2")
        if _hdot(F4, conj, v0, L1[i]) != 0 or _hdot(F4, conj, v0, L2[i]) != 0:
            raise ValueError("5q v0 not Hermitian-orthogonal to L1 + L2")
    if _hdot(F4, conj, v0, v0) != 1:
        raise ValueError("5q <v0, v0>_H != 1")
    d_l1 = _exact_min_weight_fq2(F4, L1)
    d_l1_perp = _exact_min_weight_fq2(F4, L1 + (v0,))
    return d_l1, d_l1_perp


def _verify_lagrangian_herm_grs(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify Theorem D Lagrangian-split Hermitian GCC on MDS GRS over F_{q^{2s}}."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "s", "n", "k", "d", "pure",
        "N", "K1", "K2", "mod_poly", "L1", "L2",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    s = _require_int(wit["s"], f"{wid}.s")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    N = _require_int(wit["N"], f"{wid}.N")
    K1 = _require_int(wit["K1"], f"{wid}.K1")
    K2 = _require_int(wit["K2"], f"{wid}.K2")

    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    if not pure or s < 1 or s > 4 or n != 2 * s * N:
        raise ValueError(f"{wid}: invalid lagrangian_herm_grs parameters")
    Q_ext = (q * q) ** s
    if not (1 <= N <= Q_ext + 1):
        raise ValueError(f"{wid}: MDS GRS length N={N} exceeds Q_ext+1={Q_ext + 1}")
    if not (0 <= K1 <= N and 0 <= K2 <= N and K1 + K2 <= N):
        raise ValueError(f"{wid}: invalid outer dimensions K1={K1}, K2={K2}, N={N}")
    if N == Q_ext + 1 and K1 > 0 and K2 > 0 and K1 + K2 == N - 1:
        raise ValueError(
            f"{wid}: nested MDS pair at N=Q_ext+1={N} with gap=1 (K1={K1}, K2={K2}) requires a nonexistent (Q+2)-arc"
        )
    exp_k = 2 * s * (N - K1 - K2)
    if k != exp_k:
        raise ValueError(f"{wid}: k={k} != {exp_k}")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    L1 = _validate_matrix_fq2(wit["L1"], F2, s, 2 * s, f"{wid}.L1")
    L2 = _validate_matrix_fq2(wit["L2"], F2, s, 2 * s, f"{wid}.L2")
    d_l1, d_l2 = _verify_lagrangian_pair(p, m, mod_poly, s, L1, L2)

    # B_2^perp has dim N - K2 -> MDS distance K2 + 1 (if K2 < N else inf)
    # B_1^perp has dim N - K1 -> MDS distance K1 + 1 (if K1 < N else inf)
    # Nonzero c(u', v') in S^{perp_H}:
    #   v'=0, u'!=0 -> wt >= d(L2) * D_A
    #   u'=0, v'!=0 -> wt >= d(L1) * D_B
    #   u'!=0, v'!=0 -> wt >= max(D_A, D_B)
    INF = 10 ** 9
    D_A = (K2 + 1) if K2 < N else INF
    D_B = (K1 + 1) if K1 < N else INF
    terms = []
    if K2 < N:
        terms.append(d_l2 * D_A)
    if K1 < N:
        terms.append(d_l1 * D_B)
    if K1 < N and K2 < N:
        terms.append(max(D_A, D_B))
    if not terms:
        raise ValueError(f"{wid}: trivial zero dual code")
    d_bound = min(terms)
    # F_4-Hermitian self-dual (q=2, k=0) codes are strictly even-weight!
    if q == 2 and k == 0 and (d_bound % 2 == 1):
        d_bound += 1
    if d < 1 or d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > Lagrangian GRS bound {d_bound}")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_lagrangian_herm_ag(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify Theorem D (s=1) Lagrangian-split Hermitian Plotkin on smooth C_{a,b} AG curves."""
    exp_keys = {
        "id", "kind", "stage", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
        "N", "a", "b", "m1", "m2", "mod_poly", "L1", "L2", "f_coeffs", "y_terms", "pts",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    N = _require_int(wit["N"], f"{wid}.N")
    a = _require_int(wit["a"], f"{wid}.a")
    b = _require_int(wit["b"], f"{wid}.b")
    m1 = _require_int(wit["m1"], f"{wid}.m1")
    m2 = _require_int(wit["m2"], f"{wid}.m2")

    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    if not pure or N < 2 or n != 2 * N or not (0 <= m1 <= m2 < N):
        raise ValueError(f"{wid}: invalid lagrangian_herm_ag parameters")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    L1 = _validate_matrix_fq2(wit["L1"], F2, 1, 2, f"{wid}.L1")
    L2 = _validate_matrix_fq2(wit["L2"], F2, 1, 2, f"{wid}.L2")
    d_l1, d_l2 = _verify_lagrangian_pair(p, m, mod_poly, 1, L1, L2)

    g, _ = _validate_cab_curve_and_points(
        F2, wit["eq_type"], a, b, wit["f_coeffs"], wit["y_terms"], wit["pts"], N, wid
    )
    gens = (a, b)
    # Because m1 <= m2 < N, ev_D on L(m2 P_inf) is strictly injective!
    K1 = _semigroup_dim_at(gens, g, m1)
    K2p = _semigroup_dim_at(gens, g, m2)
    exp_k = 2 * (K2p - K1)
    if k != exp_k:
        raise ValueError(f"{wid}: k={k} != 2*(K2'-K1)={exp_k}")
    D_A = N - m2
    D_B, _ = compute_feng_rao_order_bound(gens, g, K1)
    d_bound = min(d_l2 * D_A, d_l1 * D_B, max(D_A, D_B))
    if q == 2 and k == 0 and (d_bound % 2 == 1):
        d_bound += 1
    if d < 1 or d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > Lagrangian AG bound {d_bound}")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_lagrangian_herm_fiber_ag(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify Theorem D (s=1) Lagrangian-split Hermitian Plotkin on telescopic fiber curves."""
    exp_keys = {
        "id", "kind", "stage", "fp_type", "q", "p", "m", "n", "k", "d", "pure",
        "N", "a1", "b1", "a2", "b2", "m1", "m2", "mod_poly", "L1", "L2",
        "f1_coeffs", "f2_coeffs", "z_terms", "pts",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    N = _require_int(wit["N"], f"{wid}.N")
    a1 = _require_int(wit["a1"], f"{wid}.a1")
    b1 = _require_int(wit["b1"], f"{wid}.b1")
    a2 = _require_int(wit["a2"], f"{wid}.a2")
    b2 = _require_int(wit["b2"], f"{wid}.b2")
    m1 = _require_int(wit["m1"], f"{wid}.m1")
    m2 = _require_int(wit["m2"], f"{wid}.m2")

    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    if not pure or N < 2 or n != 2 * N or not (0 <= m1 <= m2 < N):
        raise ValueError(f"{wid}: invalid lagrangian_herm_fiber_ag parameters")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    L1 = _validate_matrix_fq2(wit["L1"], F2, 1, 2, f"{wid}.L1")
    L2 = _validate_matrix_fq2(wit["L2"], F2, 1, 2, f"{wid}.L2")
    d_l1, d_l2 = _verify_lagrangian_pair(p, m, mod_poly, 1, L1, L2)

    g, gens, _ = _validate_fiber_curve_and_points(
        F2, wit["fp_type"], a1, b1, a2, b2,
        wit["f1_coeffs"], wit["f2_coeffs"], wit["z_terms"], wit["pts"], N, wid
    )
    K1 = _semigroup_dim_at(gens, g, m1)
    K2p = _semigroup_dim_at(gens, g, m2)
    exp_k = 2 * (K2p - K1)
    if k != exp_k:
        raise ValueError(f"{wid}: k={k} != 2*(K2'-K1)={exp_k}")
    D_A = N - m2
    D_B, _ = compute_feng_rao_order_bound(gens, g, K1)
    d_bound = min(d_l2 * D_A, d_l1 * D_B, max(D_A, D_B))
    if q == 2 and k == 0 and (d_bound % 2 == 1):
        d_bound += 1
    if d < 1 or d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > Lagrangian fiber AG bound {d_bound}")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _rotl_bits(x: int, s: int, ell: int, mask: int) -> int:
    if s == 0:
        return x
    return ((x << s) | (x >> (ell - s))) & mask


def _f3_nrot(p1: int, p2: int, s: int, ell: int, mask: int) -> tuple[int, int]:
    if s == 0:
        return p1, p2
    lo1 = (p1 << s) & mask
    lo2 = (p2 << s) & mask
    hi1 = p1 >> (ell - s)
    hi2 = p2 >> (ell - s)
    return lo1 | hi2, lo2 | hi1


def _f3_add_bits(a1: int, a2: int, b1: int, b2: int, mask: int) -> tuple[int, int]:
    a0 = (~(a1 | a2)) & mask
    b0 = (~(b1 | b2)) & mask
    r1 = (a1 & b0) | (a0 & b1) | (a2 & b2)
    r2 = (a2 & b0) | (a0 & b2) | (a1 & b1)
    return r1, r2


def _f3_dot_bits(a1: int, a2: int, b1: int, b2: int) -> int:
    return (_popcount((a1 & b1) | (a2 & b2)) - _popcount((a1 & b2) | (a2 & b1))) % 3


def _f4_hdot_bits(alo: int, ahi: int, blo: int, bhi: int) -> int:
    cblo = blo ^ bhi
    cbhi = bhi
    plo = (alo & cblo) ^ (ahi & cbhi)
    phi = (alo & cbhi) ^ (ahi & cblo) ^ (ahi & cbhi)
    return (_popcount(plo) & 1) | ((_popcount(phi) & 1) << 1)


def _check_canonical_f2_dc(rows: list[int], ell: int, max_bad: int) -> None:
    pop16 = _POP16
    if 1 + _popcount(rows[0]) <= max_bad:
        raise ValueError("Found low-weight F2 DC codeword at w=1")
    max_w = max_bad // 2
    for w in range(2, max_w + 1):
        max_last = ell - (ell + w - 1) // w
        # Recursive helper with local bindings for speed in pure Python
        def dfs(prev: int, rem: int, max_g: int, cur_v: int) -> None:
            if rem == 1:
                # Leaf loop unrolled!
                lim = max_last
                for i in range(prev + 1, lim + 1):
                    g = i - prev
                    fin_g = ell - i
                    if g > fin_g or fin_g < max_g:
                        continue
                    v = cur_v ^ rows[i]
                    wt = pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535]
                    if w + wt <= max_bad:
                        raise ValueError(f"Found F2 DC codeword of weight {w + wt} <= {max_bad}")
                return
            lim = max_last - (rem - 1)
            for i in range(prev + 1, lim + 1):
                g = i - prev
                if g > ell - i:
                    continue
                ng = g if g > max_g else max_g
                dfs(i, rem - 1, ng, cur_v ^ rows[i])

        dfs(0, w - 1, 0, rows[0])


def _check_canonical_f2_bdc(rows: list[int], ell: int, mask: int, max_bad: int) -> None:
    pop16 = _POP16
    if 1 + ell <= max_bad:
        raise ValueError("Found low-weight F2 BDC codeword at u_circ=0")
    max_w = max_bad // 2
    for u0 in (0, 1):
        base_v = (rows[0] ^ mask) if u0 else rows[0]
        if (1 + u0) + 1 + _popcount(base_v) <= max_bad:
            raise ValueError(f"Found low-weight F2 BDC codeword at w=1, u0={u0}")
        for w in range(2, max_w - u0 + 1):
            max_last = ell - (ell + w - 1) // w
            u_plus_v0 = w + u0 + (w & 1)

            def dfs(prev: int, rem: int, max_g: int, cur_v: int) -> None:
                if rem == 1:
                    lim = max_last
                    for i in range(prev + 1, lim + 1):
                        g = i - prev
                        fin_g = ell - i
                        if g > fin_g or fin_g < max_g:
                            continue
                        v = cur_v ^ rows[i]
                        wt = pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535]
                        if u_plus_v0 + wt <= max_bad:
                            raise ValueError(f"Found F2 BDC codeword of weight {u_plus_v0 + wt} <= {max_bad}")
                    return
                lim = max_last - (rem - 1)
                for i in range(prev + 1, lim + 1):
                    g = i - prev
                    if g > ell - i:
                        continue
                    ng = g if g > max_g else max_g
                    dfs(i, rem - 1, ng, cur_v ^ rows[i])

            dfs(0, w - 1, 0, base_v)


def _check_canonical_f4_dc(rows_lo: list[tuple[int, int, int]], rows_hi: list[tuple[int, int, int]], ell: int, max_bad: int) -> None:
    pop16 = _POP16
    r0_lo, r0_hi = rows_lo[0][0], rows_hi[0][0]
    if 1 + _popcount(r0_lo | r0_hi) <= max_bad:
        raise ValueError("Found low-weight F4 DC codeword at w=1")
    max_w = max_bad // 2
    for w in range(2, max_w + 1):
        max_last = ell - (ell + w - 1) // w

        def dfs(prev: int, rem: int, max_g: int, clo: int, chi: int) -> None:
            if rem == 1:
                lim = max_last
                for i in range(prev + 1, lim + 1):
                    g = i - prev
                    fin_g = ell - i
                    if g > fin_g or fin_g < max_g:
                        continue
                    rlo = rows_lo[i]
                    rhi = rows_hi[i]
                    v = (clo ^ rlo[0]) | (chi ^ rhi[0])
                    if w + pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535] <= max_bad:
                        raise ValueError("Found low-weight F4 DC codeword")
                    v = (clo ^ rlo[1]) | (chi ^ rhi[1])
                    if w + pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535] <= max_bad:
                        raise ValueError("Found low-weight F4 DC codeword")
                    v = (clo ^ rlo[2]) | (chi ^ rhi[2])
                    if w + pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535] <= max_bad:
                        raise ValueError("Found low-weight F4 DC codeword")
                return
            lim = max_last - (rem - 1)
            for i in range(prev + 1, lim + 1):
                g = i - prev
                if g > ell - i:
                    continue
                ng = g if g > max_g else max_g
                rlo = rows_lo[i]
                rhi = rows_hi[i]
                dfs(i, rem - 1, ng, clo ^ rlo[0], chi ^ rhi[0])
                dfs(i, rem - 1, ng, clo ^ rlo[1], chi ^ rhi[1])
                dfs(i, rem - 1, ng, clo ^ rlo[2], chi ^ rhi[2])

        dfs(0, w - 1, 0, r0_lo, r0_hi)


def _check_canonical_f4_bdc(
    rows_lo: list[tuple[int, int, int]],
    rows_hi: list[tuple[int, int, int]],
    ell: int,
    mask: int,
    alpha: int,
    max_bad: int,
) -> None:
    pop16 = _POP16
    if 1 + alpha + ell <= max_bad:
        raise ValueError("Found low-weight F4 BDC codeword at u_circ=0")
    max_w = max_bad // 2
    ones_lo = (0, mask, 0, mask)
    ones_hi = (0, 0, mask, mask)
    r0_lo, r0_hi = rows_lo[0][0], rows_hi[0][0]
    for u0 in (0, 1, 2, 3):
        b_u0 = 1 if u0 else 0
        b_v0 = (u0 if alpha else 0) ^ 1
        blo = ones_lo[u0] ^ r0_lo
        bhi = ones_hi[u0] ^ r0_hi
        if 1 + b_u0 + (1 if b_v0 else 0) + _popcount(blo | bhi) <= max_bad:
            raise ValueError("Found low-weight F4 BDC codeword at w=1")
        for w in range(2, max_w - b_u0 + 1):
            max_last = ell - (ell + w - 1) // w
            u_wt = w + b_u0

            def dfs(prev: int, rem: int, max_g: int, v0: int, clo: int, chi: int) -> None:
                if rem == 1:
                    lim = max_last
                    for i in range(prev + 1, lim + 1):
                        g = i - prev
                        fin_g = ell - i
                        if g > fin_g or fin_g < max_g:
                            continue
                        rlo = rows_lo[i]
                        rhi = rows_hi[i]
                        v = (clo ^ rlo[0]) | (chi ^ rhi[0])
                        if u_wt + (1 if (v0 ^ 1) else 0) + pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535] <= max_bad:
                            raise ValueError("Found low-weight F4 BDC codeword")
                        v = (clo ^ rlo[1]) | (chi ^ rhi[1])
                        if u_wt + (1 if (v0 ^ 2) else 0) + pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535] <= max_bad:
                            raise ValueError("Found low-weight F4 BDC codeword")
                        v = (clo ^ rlo[2]) | (chi ^ rhi[2])
                        if u_wt + (1 if (v0 ^ 3) else 0) + pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535] <= max_bad:
                            raise ValueError("Found low-weight F4 BDC codeword")
                    return
                lim = max_last - (rem - 1)
                for i in range(prev + 1, lim + 1):
                    g = i - prev
                    if g > ell - i:
                        continue
                    ng = g if g > max_g else max_g
                    rlo = rows_lo[i]
                    rhi = rows_hi[i]
                    dfs(i, rem - 1, ng, v0 ^ 1, clo ^ rlo[0], chi ^ rhi[0])
                    dfs(i, rem - 1, ng, v0 ^ 2, clo ^ rlo[1], chi ^ rhi[1])
                    dfs(i, rem - 1, ng, v0 ^ 3, clo ^ rlo[2], chi ^ rhi[2])

            dfs(0, w - 1, 0, b_v0, blo, bhi)


def _check_canonical_f3_dc(rows_p1: list[int], rows_p2: list[int], ell: int, mask: int, max_bad: int) -> None:
    pop16 = _POP16
    if 1 + _popcount(rows_p1[0] | rows_p2[0]) <= max_bad:
        raise ValueError("Found low-weight F3 DC/NDC codeword at w=1")
    max_w = max_bad // 2
    for w in range(2, max_w + 1):
        max_last = ell - (ell + w - 1) // w

        def dfs(prev: int, rem: int, max_g: int, c1: int, c2: int) -> None:
            if rem == 1:
                lim = max_last
                c0 = (~(c1 | c2)) & mask
                for i in range(prev + 1, lim + 1):
                    g = i - prev
                    fin_g = ell - i
                    if g > fin_g or fin_g < max_g:
                        continue
                    b1 = rows_p1[i]
                    b2 = rows_p2[i]
                    # +row: zero positions are (c0 & b0) | (c1 & b2) | (c2 & b1) -> nonzero is ~(that) & mask!
                    b0 = (~(b1 | b2)) & mask
                    # Exact nonzero mask for (c + b) mod 3:
                    # zero iff (c==0 and b==0) or (c==1 and b==2) or (c==2 and b==1)
                    z_p = (c0 & b0) | (c1 & b2) | (c2 & b1)
                    v = mask ^ z_p
                    if w + pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535] <= max_bad:
                        raise ValueError("Found low-weight F3 DC/NDC codeword")
                    # -row: swap b1 <-> b2
                    z_m = (c0 & b0) | (c1 & b1) | (c2 & b2)
                    v = mask ^ z_m
                    if w + pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535] <= max_bad:
                        raise ValueError("Found low-weight F3 DC/NDC codeword")
                return
            lim = max_last - (rem - 1)
            c0 = (~(c1 | c2)) & mask
            for i in range(prev + 1, lim + 1):
                g = i - prev
                if g > ell - i:
                    continue
                ng = g if g > max_g else max_g
                b1 = rows_p1[i]
                b2 = rows_p2[i]
                b0 = (~(b1 | b2)) & mask
                dfs(i, rem - 1, ng, (c1 & b0) | (c0 & b1) | (c2 & b2), (c2 & b0) | (c0 & b2) | (c1 & b1))
                dfs(i, rem - 1, ng, (c1 & b0) | (c0 & b2) | (c2 & b1), (c2 & b0) | (c0 & b1) | (c1 & b2))

        dfs(0, w - 1, 0, rows_p1[0], rows_p2[0])


def _check_canonical_f3_bdc(
    rows_p1: list[int],
    rows_p2: list[int],
    ell: int,
    mask: int,
    alpha: int,
    max_bad: int,
) -> None:
    pop16 = _POP16
    if 1 + (1 if alpha else 0) + ell <= max_bad:
        raise ValueError("Found low-weight F3 BDC codeword at u_circ=0")
    max_w = max_bad // 2
    ones_p1 = (0, mask, 0)
    ones_p2 = (0, 0, mask)
    for u0 in (0, 1, 2):
        b_u0 = 1 if u0 else 0
        b_v0 = (u0 * alpha + 1) % 3
        b1, b2 = _f3_add_bits(ones_p1[u0], ones_p2[u0], rows_p1[0], rows_p2[0], mask)
        if 1 + b_u0 + (1 if b_v0 else 0) + _popcount(b1 | b2) <= max_bad:
            raise ValueError("Found low-weight F3 BDC codeword at w=1")
        for w in range(2, max_w - b_u0 + 1):
            max_last = ell - (ell + w - 1) // w
            u_wt = w + b_u0

            def dfs(prev: int, rem: int, max_g: int, v0: int, c1: int, c2: int) -> None:
                if rem == 1:
                    lim = max_last
                    c0 = (~(c1 | c2)) & mask
                    v0_p = 1 if ((v0 + 1) % 3) else 0
                    v0_m = 1 if ((v0 + 2) % 3) else 0
                    for i in range(prev + 1, lim + 1):
                        g = i - prev
                        fin_g = ell - i
                        if g > fin_g or fin_g < max_g:
                            continue
                        r1 = rows_p1[i]
                        r2 = rows_p2[i]
                        r0 = (~(r1 | r2)) & mask
                        v = mask ^ ((c0 & r0) | (c1 & r2) | (c2 & r1))
                        if u_wt + v0_p + pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535] <= max_bad:
                            raise ValueError("Found low-weight F3 BDC codeword")
                        v = mask ^ ((c0 & r0) | (c1 & r1) | (c2 & r2))
                        if u_wt + v0_m + pop16[v & 65535] + pop16[(v >> 16) & 65535] + pop16[(v >> 32) & 65535] + pop16[(v >> 48) & 65535] <= max_bad:
                            raise ValueError("Found low-weight F3 BDC codeword")
                    return
                lim = max_last - (rem - 1)
                c0 = (~(c1 | c2)) & mask
                v0_p = (v0 + 1) % 3
                v0_m = (v0 + 2) % 3
                for i in range(prev + 1, lim + 1):
                    g = i - prev
                    if g > ell - i:
                        continue
                    ng = g if g > max_g else max_g
                    r1 = rows_p1[i]
                    r2 = rows_p2[i]
                    r0 = (~(r1 | r2)) & mask
                    dfs(i, rem - 1, ng, v0_p, (c1 & r0) | (c0 & r1) | (c2 & r2), (c2 & r0) | (c0 & r2) | (c1 & r1))
                    dfs(i, rem - 1, ng, v0_m, (c1 & r0) | (c0 & r2) | (c2 & r1), (c2 & r0) | (c0 & r1) | (c1 & r2))

            dfs(0, w - 1, 0, b_v0, b1, b2)


def _parse_hex_mask(raw: Any, ell: int, name: str) -> int:
    if not isinstance(raw, str) or not raw:
        raise ValueError(f"{name}: expected non-empty hex string")
    try:
        val = int(raw, 16)
    except ValueError as exc:
        raise ValueError(f"{name}: invalid hex string {raw!r}") from exc
    if val < 0 or val >= (1 << ell):
        raise ValueError(f"{name}: hex value {raw!r} outside [0, 2^{ell})")
    return val


def _verify_exact_selfdual_dc(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify exact-distance self-dual DC / BDC / NDC code over F_2 (Type II), F_3 (Type III), F_4 (Hermitian)."""
    exp_keys = {"id", "kind", "stage", "subkind", "q", "n", "k", "d", "pure", "ell", "alpha", "v1_hex", "v2_hex"}
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    subkind = wit["subkind"]
    if subkind not in DC_SUBKINDS:
        raise ValueError(f"{wid}: unsupported subkind {subkind!r}")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    ell = _require_int(wit["ell"], f"{wid}.ell")
    alpha = _require_int(wit["alpha"], f"{wid}.alpha")

    if not pure or k != 0 or not (2 <= ell <= 62):
        raise ValueError(f"{wid}: invalid exact_selfdual_dc parameters")
    is_bordered = subkind.endswith("_bdc")
    exp_n = (2 * ell + 2) if is_bordered else (2 * ell)
    if n != exp_n:
        raise ValueError(f"{wid}: n={n} != {exp_n}")
    mask = (1 << ell) - 1
    v1 = _parse_hex_mask(wit["v1_hex"], ell, f"{wid}.v1_hex")
    v2 = _parse_hex_mask(wit["v2_hex"], ell, f"{wid}.v2_hex")

    if subkind in ("f2_type2_dc", "f2_type2_bdc"):
        if q != 2 or v2 != 0 or alpha != 0 or n % 8 != 0 or d < 4 or d % 4 != 0:
            raise ValueError(f"{wid}: invalid F2 Type II parameters")
        if subkind == "f2_type2_dc":
            if ell % 4 != 0 or _popcount(v1) % 4 != 3:
                raise ValueError(f"{wid}: F2 Type II DC row weight not 0 mod 4")
            for s in range(1, ell // 2 + 1):
                if _popcount(v1 & _rotl_bits(v1, s, ell, mask)) & 1:
                    raise ValueError(f"{wid}: F2 Type II DC not self-orthogonal at shift {s}")
            rows = [_rotl_bits(v1, i, ell, mask) for i in range(ell)]
            _check_canonical_f2_dc(rows, ell, d - 4)
        else:
            if ell % 4 != 3 or _popcount(v1) % 4 != 2:
                raise ValueError(f"{wid}: F2 Type II BDC row weight not 0 mod 4")
            for s in range(1, ell // 2 + 1):
                if (_popcount(v1 & _rotl_bits(v1, s, ell, mask)) & 1) == 0:
                    raise ValueError(f"{wid}: F2 Type II BDC not self-orthogonal at shift {s}")
            rows = [_rotl_bits(v1, i, ell, mask) for i in range(ell)]
            _check_canonical_f2_bdc(rows, ell, mask, d - 4)
        fam = "css"

    elif subkind in ("f3_type3_dc", "f3_type3_bdc", "f3_type3_ndc"):
        if q != 3 or (v1 & v2) != 0 or n % 4 != 0 or d < 3 or d % 3 != 0:
            raise ValueError(f"{wid}: invalid F3 Type III parameters")
        if subkind == "f3_type3_dc":
            if alpha != 0 or _f3_dot_bits(v1, v2, v1, v2) != 2:
                raise ValueError(f"{wid}: F3 Type III DC diagonal dot != 2")
            for s in range(1, ell // 2 + 1):
                r1, r2 = _rotl_bits(v1, s, ell, mask), _rotl_bits(v2, s, ell, mask)
                if _f3_dot_bits(v1, v2, r1, r2) != 0:
                    raise ValueError(f"{wid}: F3 Type III DC not orthogonal at shift {s}")
            rows_p1 = [_rotl_bits(v1, i, ell, mask) for i in range(ell)]
            rows_p2 = [_rotl_bits(v2, i, ell, mask) for i in range(ell)]
            _check_canonical_f3_dc(rows_p1, rows_p2, ell, mask, d - 3)
        elif subkind == "f3_type3_ndc":
            if alpha != 0 or _f3_dot_bits(v1, v2, v1, v2) != 2:
                raise ValueError(f"{wid}: F3 Type III NDC diagonal dot != 2")
            for s in range(1, ell):
                r1, r2 = _f3_nrot(v1, v2, s, ell, mask)
                if _f3_dot_bits(v1, v2, r1, r2) != 0:
                    raise ValueError(f"{wid}: F3 Type III NDC not orthogonal at shift {s}")
            rows_p1 = []
            rows_p2 = []
            for i in range(ell):
                r1, r2 = _f3_nrot(v1, v2, i, ell, mask)
                rows_p1.append(r1)
                rows_p2.append(r2)
            _check_canonical_f3_dc(rows_p1, rows_p2, ell, mask, d - 3)
        else:
            if not (0 <= alpha <= 2) or (alpha * alpha + ell) % 3 != 2:
                raise ValueError(f"{wid}: F3 Type III BDC border orthogonality failed")
            sum_a = (_popcount(v1) - _popcount(v2)) % 3
            if (alpha + sum_a) % 3 != 0 or _f3_dot_bits(v1, v2, v1, v2) != 1:
                raise ValueError(f"{wid}: F3 Type III BDC row dot failed")
            for s in range(1, ell // 2 + 1):
                r1, r2 = _rotl_bits(v1, s, ell, mask), _rotl_bits(v2, s, ell, mask)
                if _f3_dot_bits(v1, v2, r1, r2) != 2:
                    raise ValueError(f"{wid}: F3 Type III BDC not orthogonal at shift {s}")
            rows_p1 = [_rotl_bits(v1, i, ell, mask) for i in range(ell)]
            rows_p2 = [_rotl_bits(v2, i, ell, mask) for i in range(ell)]
            _check_canonical_f3_bdc(rows_p1, rows_p2, ell, mask, alpha, d - 3)
        fam = "css"

    else:  # f4_herm_dc / f4_herm_bdc
        if q != 2 or d < 2 or d % 2 != 0:
            raise ValueError(f"{wid}: invalid F4 Hermitian DC parameters")
        rows_lo: list[tuple[int, int, int]] = []
        rows_hi: list[tuple[int, int, int]] = []
        for i in range(ell):
            rlo = _rotl_bits(v1, i, ell, mask)
            rhi = _rotl_bits(v2, i, ell, mask)
            # *1=(rlo, rhi), *w=(rhi, rlo^rhi), *w^2=(rlo^rhi, rlo)
            rows_lo.append((rlo, rhi, rlo ^ rhi))
            rows_hi.append((rhi, rlo ^ rhi, rlo))
        if subkind == "f4_herm_dc":
            if alpha != 0 or _f4_hdot_bits(v1, v2, v1, v2) != 1:
                raise ValueError(f"{wid}: F4 Hermitian DC diagonal dot != 1")
            for s in range(1, ell // 2 + 1):
                if _f4_hdot_bits(v1, v2, rows_lo[s][0], rows_hi[s][0]) != 0:
                    raise ValueError(f"{wid}: F4 Hermitian DC not orthogonal at shift {s}")
            _check_canonical_f4_dc(rows_lo, rows_hi, ell, d - 2)
        else:
            if alpha not in (0, 1) or ((alpha + ell) & 1) != 1:
                raise ValueError(f"{wid}: F4 Hermitian BDC border alpha={alpha} invalid for ell={ell}")
            if _f4_hdot_bits(v1, v2, v1, v2) != 0:
                raise ValueError(f"{wid}: F4 Hermitian BDC diagonal dot != 0")
            sum_a = (_popcount(v1) & 1) | ((_popcount(v2) & 1) << 1)
            if sum_a != alpha:
                raise ValueError(f"{wid}: F4 Hermitian BDC row sum {sum_a} != alpha={alpha}")
            for s in range(1, ell // 2 + 1):
                if _f4_hdot_bits(v1, v2, rows_lo[s][0], rows_hi[s][0]) != 1:
                    raise ValueError(f"{wid}: F4 Hermitian BDC not orthogonal at shift {s}")
            _check_canonical_f4_bdc(rows_lo, rows_hi, ell, mask, alpha, d - 2)
        fam = "fq2_hermitian"

    return {
        "q": q, "n": n, "k": 0, "d": d, "pure_to": d, "mode": "pure",
        "family": fam, "parents": [],
    }


def _cell_pure_to_int(cell: dict[str, Any]) -> int:
    k = int(cell["k"])
    n = int(cell["n"])
    d_lo = int(cell["d_lo"])
    if k == n:
        return max(1, d_lo)
    if k == 0:
        return d_lo
    pt = cell.get("lo_pure_to")
    if _is_strict_int(pt) and int(pt) >= 1:
        return min(int(pt), d_lo)
    if cell.get("lo_mode") == "pure":
        return d_lo
    return 1


def _parent_variants(
    cid: str,
    available_cells: dict[str, Any],
    ctx: str,
) -> list[tuple[int, int, int, int, int, str]]:
    if not isinstance(cid, str) or cid not in available_cells:
        raise ValueError(f"{ctx}: parent cell {cid!r} has no verified premise")
    entry = available_cells[cid]
    raw_list = entry if isinstance(entry, list) else [entry]
    out: list[tuple[int, int, int, int, int, str]] = []
    for c in raw_list:
        fam = str(c["lo_fam"])
        if fam not in VALID_STABILIZER_FAMILIES:
            raise ValueError(f"{ctx}: parent {cid} has non-stabilizer family {fam!r}")
        out.append((
            int(c["q"]),
            int(c["n"]),
            int(c["k"]),
            int(c["d_lo"]),
            _cell_pure_to_int(c),
            fam,
        ))
    return out


def _verify_hyperbolic_5q_gcc(wit: dict[str, Any], available_cells: dict[str, Any]) -> dict[str, Any]:
    """Verify Theorem E Hyperbolic-Split Stabilizer GCC with inner [[5, 1, 3]]_2 (q = 2, n = 5N)."""
    exp_keys = {
        "id", "kind", "stage", "q", "n", "k", "d", "pure", "N",
        "mod_poly_f4", "L1", "L2", "v0", "outer_kind", "outer_spec", "q0_parent_id",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    N = _require_int(wit["N"], f"{wid}.N")
    if q != 2 or not pure or N < 2 or n != 5 * N:
        raise ValueError(f"{wid}: invalid hyperbolic_5q_gcc parameters")

    mp_f4 = _validate_mod_poly(wit["mod_poly_f4"], 2, 2, f"{wid}.mod_poly_f4")
    if not (mp_f4 is not None):
        raise ValueError("invalid certificate invariant")
    F4 = _get_field(2, mp_f4)
    L1 = _validate_matrix_fq2(wit["L1"], F4, 2, 5, f"{wid}.L1")
    L2 = _validate_matrix_fq2(wit["L2"], F4, 2, 5, f"{wid}.L2")
    v0_raw = wit["v0"]
    if not isinstance(v0_raw, list) or len(v0_raw) != 5:
        raise ValueError(f"{wid}.v0: expected length 5")
    v0 = tuple(_require_int(x, f"{wid}.v0[{i}]") for i, x in enumerate(v0_raw))
    if any(not (0 <= x < 4) for x in v0):
        raise ValueError(f"{wid}.v0: entry outside F_4")
    d_l1, d_l1_perp = _verify_5q_hyperbolic_split(mp_f4, L1, L2, v0)

    q0_cid = wit["q0_parent_id"]
    variants = _parent_variants(q0_cid, available_cells, f"{wid}.q0")
    pq, pn, pk = variants[0][0], variants[0][1], variants[0][2]
    if pq != 2 or pn != N:
        raise ValueError(f"{wid}: q0 parent {q0_cid} has (q={pq}, n={pn}) != (2, {N})")
    best_ppt = max(v[4] for v in variants)
    has_herm = any(v[5] == "fq2_hermitian" and d_l1_perp * v[4] >= d for v in variants)

    outer_kind = wit["outer_kind"]
    spec = wit["outer_spec"]
    if not isinstance(spec, dict):
        raise ValueError(f"{wid}.outer_spec: expected object")
    if outer_kind == "grs_f16":
        if set(spec.keys()) != {"K1", "K2"}:
            raise ValueError(f"{wid}.outer_spec: invalid grs_f16 keys")
        if N > 17:
            raise ValueError(f"{wid}: grs_f16 requires N <= 17")
        K1 = _require_int(spec["K1"], f"{wid}.outer_spec.K1")
        K2 = _require_int(spec["K2"], f"{wid}.outer_spec.K2")
        if not (0 <= K1 <= N and 0 <= K2 <= N and K1 + K2 <= N) or (K1 == N and K2 == N):
            raise ValueError(f"{wid}: invalid grs_f16 K1={K1}, K2={K2}, N={N}")
        if N == 17 and K1 > 0 and K2 > 0 and K1 + K2 == N - 1:
            raise ValueError(
                f"{wid}: grs_f16 at N=17 with gap=1 (K1={K1}, K2={K2}) requires a nonexistent 18-arc"
            )
        exp_k = pk + 4 * (N - K1 - K2)
        INF = 10 ** 9
        D_A = (K2 + 1) if K2 < N else INF
        D_B = (K1 + 1) if K1 < N else INF
    elif outer_kind == "cab_ag_f16":
        if set(spec.keys()) != {"eq_type", "a", "b", "m1", "m2", "mod_poly_f16", "f_coeffs", "y_terms", "pts"}:
            raise ValueError(f"{wid}.outer_spec: invalid cab_ag_f16 keys")
        mp16 = _validate_mod_poly(spec["mod_poly_f16"], 2, 4, f"{wid}.mod_poly_f16")
        if not (mp16 is not None):
            raise ValueError("invalid certificate invariant")
        F16 = _get_field(2, mp16)
        a = _require_int(spec["a"], f"{wid}.a")
        b = _require_int(spec["b"], f"{wid}.b")
        m1 = _require_int(spec["m1"], f"{wid}.m1")
        m2 = _require_int(spec["m2"], f"{wid}.m2")
        if not (0 <= m1 <= m2 < N):
            raise ValueError(f"{wid}: cab_ag_f16 requires 0 <= m1 <= m2 < N")
        g, _ = _validate_cab_curve_and_points(
            F16, spec["eq_type"], a, b, spec["f_coeffs"], spec["y_terms"], spec["pts"], N, wid
        )
        gens = (a, b)
        K1 = _semigroup_dim_at(gens, g, m1)
        K2p = _semigroup_dim_at(gens, g, m2)
        exp_k = pk + 4 * (K2p - K1)
        D_A = N - m2
        D_B, _ = compute_feng_rao_order_bound(gens, g, K1)
    else:
        raise ValueError(f"{wid}: unsupported outer_kind {outer_kind!r}")

    if k != exp_k:
        raise ValueError(f"{wid}: k={k} != {exp_k}")
    d_bound = min(d_l1_perp * best_ppt, d_l1 * D_B, D_A)
    if d < 1 or d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > hyperbolic_5q_gcc bound {d_bound}")

    out_fam = "fq2_hermitian" if has_herm else "additive_stabilizer"
    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": out_fam, "parents": [q0_cid],
    }


def _verify_basis_expand(wit: dict[str, Any], available_cells: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode", "r_exp", "parent_cell_id"}
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    r_exp = _require_int(wit["r_exp"], f"{wid}.r_exp")
    if mode_claim not in ("pure", "degenerate") or r_exp < 2:
        raise ValueError(f"{wid}: invalid basis_expand mode/r_exp")
    cid = wit["parent_cell_id"]
    variants = _parent_variants(cid, available_cells, f"{wid}.parent")
    pq, pn, pk = variants[0][0], variants[0][1], variants[0][2]
    if pq != q ** r_exp:
        raise ValueError(f"{wid}: parent q={pq} != {q}^{r_exp}")
    if n != r_exp * pn or k != r_exp * pk:
        raise ValueError(f"{wid}: (n, k)=({n}, {k}) != ({r_exp * pn}, {r_exp * pk})")
    lin_variants = [v for v in variants if v[5] in FQ_LINEAR_FAMILIES]
    if not lin_variants:
        raise ValueError(f"{wid}: basis_expand requires F_{pq}-linear parent family, got {variants[0][5]!r}")
    # Check if any verified F_{pq}-linear variant supports (d, pt_claim)
    ok_variant = False
    max_pd = max(v[3] for v in lin_variants)
    for _, _, _, pd, ppt, _ in lin_variants:
        pt_bound = d if k == 0 else min(d, ppt)
        if 1 <= d <= pd and 1 <= pt_claim <= pt_bound:
            ok_variant = True
            break
    if not ok_variant:
        if d < 1 or d > max_pd:
            raise ValueError(f"{wid}: claimed d={d} > parent d={max_pd}")
        raise ValueError(f"{wid}: claimed pure_to={pt_claim} exceeds all verified linear parent variants")
    if mode_claim == "pure" and pt_claim < d:
        raise ValueError(f"{wid}: pure mode requires pure_to >= d")
    if k == 0 and mode_claim != "pure":
        raise ValueError(f"{wid}: k=0 requires mode='pure'")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": pt_claim, "mode": mode_claim,
        "family": "fq_linear_stabilizer", "parents": [cid],
    }


def verify_witness_record(
    wit: dict[str, Any],
    *,
    available_cells: dict[str, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.match(wid):
        raise ValueError(f"Invalid witness id: {wid!r}")
    kind = wit.get("kind")
    stage = _require_int(wit.get("stage"), f"{wid}.stage")
    if stage == 1:
        if kind == "lagrangian_herm_grs":
            res = _verify_lagrangian_herm_grs(wit)
        elif kind == "lagrangian_herm_ag":
            res = _verify_lagrangian_herm_ag(wit)
        elif kind == "lagrangian_herm_fiber_ag":
            res = _verify_lagrangian_herm_fiber_ag(wit)
        elif kind == "exact_selfdual_dc":
            res = _verify_exact_selfdual_dc(wit)
        else:
            raise ValueError(f"{wid}: unsupported Stage 1 witness kind {kind!r}")
    elif stage == 2:
        if available_cells is None:
            raise ValueError(f"{wid}: Stage 2 witness requires available_cells")
        if kind == "hyperbolic_5q_gcc":
            res = _verify_hyperbolic_5q_gcc(wit, available_cells)
        elif kind == "basis_expand":
            res = _verify_basis_expand(wit, available_cells)
        else:
            raise ValueError(f"{wid}: unsupported Stage 2 witness kind {kind!r}")
    else:
        raise ValueError(f"{wid}: unsupported stage {stage}")

    q, n, k, d = res["q"], res["n"], res["k"], res["d"]
    if q not in TARGET_HORIZON_BY_Q or not (1 <= n <= TARGET_HORIZON_BY_Q[q]) or not (0 <= k <= n):
        raise ValueError(f"{wid}: (q={q}, n={n}, k={k}) outside target horizon")
    if not (1 <= d <= _quantum_singleton(n, k)):
        raise ValueError(f"{wid}: d={d} violates Quantum Singleton bound {_quantum_singleton(n, k)}")
    res["stage"] = stage
    res["kind"] = kind
    return res
