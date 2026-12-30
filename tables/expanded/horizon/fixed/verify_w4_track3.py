"""Exact stabilizer construction checks for w4 track3."""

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
    "char2_hyperelliptic",
})

FIBER_TYPES: frozenset[str] = frozenset({
    "kummer_kummer",
    "kummer_additive",
    "char2_bi_as",
})

HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})

ROOS_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "J"})

VLW_CERT_KEYS: frozenset[str] = frozenset({"kind", "target_d", "tree"})

WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")

MAX_FIELD_SIZE = 4096

MAX_VLW_NODES = 512

MAX_QT_EXACT_D = 7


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


def _fp_poly_mul_mod(a: list[int], b: list[int], mod_p: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    prod = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    prod[i + j] = (prod[i + j] + ai * bj) % p
    return _fp_poly_mod(prod, mod_p, p)


def _fp_poly_pow_mod(base: list[int], exp: int, mod_p: list[int], p: int) -> list[int]:
    res = [1]
    cur = _fp_poly_mod(base, mod_p, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _fp_poly_mul_mod(res, cur, mod_p, p)
        e >>= 1
        if e:
            cur = _fp_poly_mul_mod(cur, cur, mod_p, p)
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


def _is_irreducible_fp(mod_poly: tuple[int, ...], p: int) -> bool:
    """Exact Rabin irreducibility test for a monic polynomial over F_p."""
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] != 1:
        return False
    if deg == 1:
        return True
    mp = list(mod_poly)
    x_poly = [0, 1]
    for r in _prime_factors(deg):
        xp = _fp_poly_pow_mod(x_poly, p ** (deg // r), mp, p)
        diff = list(xp)
        if len(diff) < 2:
            diff += [0] * (2 - len(diff))
        diff[1] = (diff[1] - 1) % p
        if len(_fp_poly_gcd(diff, mp, p)) != 1:
            return False
    xp_full = _fp_poly_pow_mod(x_poly, p ** deg, mp, p)
    return _fp_strip(xp_full, p) == [0, 1]


def _rank_fp(mat: list[list[int]], p: int) -> int:
    if not mat:
        return 0
    nrows = len(mat)
    ncols = len(mat[0])
    A = [[x % p for x in row] for row in mat]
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
        inv_v = pow(A[rk][col], p - 2, p)
        row_rk = A[rk]
        if inv_v != 1:
            for c in range(col, ncols):
                row_rk[c] = (row_rk[c] * inv_v) % p
        for r in range(rk + 1, nrows):
            fac = A[r][col]
            if fac:
                row_r = A[r]
                row_r[col] = 0
                for c in range(col + 1, ncols):
                    if row_rk[c]:
                        row_r[c] = (row_r[c] - fac * row_rk[c]) % p
        rk += 1
        if rk == nrows:
            break
    return rk


class ExactFiniteField:
    """Exact finite field F_{p^d} represented by base-p digits in [0, p^d)."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None) -> None:
        self.p = p
        if mod_poly is None:
            self.deg = 1
            self.mod_poly: tuple[int, ...] | None = None
            self.size = p
        else:
            self.deg = len(mod_poly) - 1
            self.mod_poly = mod_poly
            self.size = p ** self.deg
        self.order = self.size - 1

        if self.size > MAX_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}")

        if self.deg == 1:
            self._is_prime_field = True
            self._char2 = (p == 2)
            facs = _prime_factors(self.order)
            gen = 1
            for g in range(2, p):
                if all(pow(g, self.order // r, p) != 1 for r in facs):
                    gen = g
                    break
            self.exp_tbl = [0] * (2 * self.order + 2)
            self.log_tbl = [-1] * self.size
            cur = 1
            for e in range(self.order):
                self.exp_tbl[e] = cur
                self.exp_tbl[e + self.order] = cur
                self.log_tbl[cur] = e
                cur = (cur * gen) % p
        else:
            self._is_prime_field = False
            self._char2 = (p == 2)
            if not (mod_poly is not None):
                raise ValueError("invalid certificate invariant")
            self._to_vec: list[tuple[int, ...]] = []
            for x in range(self.size):
                v = []
                tmp = x
                for _ in range(self.deg):
                    v.append(tmp % p)
                    tmp //= p
                self._to_vec.append(tuple(v))
            self._pows_p = [p ** i for i in range(self.deg)]
            self.neg_tbl = [0] * self.size
            for x in range(self.size):
                vx = self._to_vec[x]
                nv = 0
                for i in range(self.deg):
                    nv += ((-vx[i]) % p) * self._pows_p[i]
                self.neg_tbl[x] = nv

            facs = _prime_factors(self.order)
            gen = -1
            for cand in range(2, self.size):
                if self._raw_pow(cand, self.order) != 1:
                    continue
                if all(self._raw_pow(cand, self.order // r) != 1 for r in facs):
                    gen = cand
                    break
            if gen < 0:
                raise ValueError(f"No primitive element found for F_{self.size}")
            self.exp_tbl = [0] * (2 * self.order + 2)
            self.log_tbl = [-1] * self.size
            cur = 1
            for e in range(self.order):
                self.exp_tbl[e] = cur
                self.exp_tbl[e + self.order] = cur
                self.log_tbl[cur] = e
                cur = self._raw_mul(cur, gen)

        # Precompute small dense lookup tables when size <= 128 for blazing-fast QT/AG verification
        self.inv_tbl = [0] + [self.exp_tbl[self.order - self.log_tbl[a]] for a in range(1, self.size)]
        if self.size <= 128:
            self.add_tbl: list[list[int]] | None = [[self.add(a, b) for b in range(self.size)] for a in range(self.size)]
            self.sub_tbl: list[list[int]] | None = [[self.sub(a, b) for b in range(self.size)] for a in range(self.size)]
            self.mul_tbl: list[list[int]] | None = [[self.mul(a, b) for b in range(self.size)] for a in range(self.size)]
        else:
            self.add_tbl = None
            self.sub_tbl = None
            self.mul_tbl = None

    def _raw_mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        p = self.p
        deg = self.deg
        mp = self.mod_poly
        if not (mp is not None):
            raise ValueError("invalid certificate invariant")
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
        for k in range(2 * deg - 2, deg - 1, -1):
            ck = prod[k]
            if ck:
                shift = k - deg
                for i in range(deg):
                    if mp[i]:
                        prod[shift + i] = (prod[shift + i] - ck * mp[i]) % p
                prod[k] = 0
        res = 0
        for i in range(deg):
            res += prod[i] * self._pows_p[i]
        return res

    def _raw_pow(self, a: int, e: int) -> int:
        res = 1
        cur = a
        while e > 0:
            if e & 1:
                res = self._raw_mul(res, cur)
            e >>= 1
            if e:
                cur = self._raw_mul(cur, cur)
        return res

    def add(self, a: int, b: int) -> int:
        if self._is_prime_field:
            s = a + b
            return s - self.p if s >= self.p else s
        if self._char2:
            return a ^ b
        p = self.p
        va = self._to_vec[a]
        vb = self._to_vec[b]
        res = 0
        pows = self._pows_p
        for i in range(self.deg):
            c = va[i] + vb[i]
            if c >= p:
                c -= p
            res += c * pows[i]
        return res

    def neg(self, a: int) -> int:
        if self._is_prime_field:
            return 0 if a == 0 else self.p - a
        return self.neg_tbl[a]

    def sub(self, a: int, b: int) -> int:
        if self._is_prime_field:
            d = a - b
            return d + self.p if d < 0 else d
        if self._char2:
            return a ^ b
        return self.add(a, self.neg_tbl[b])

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
        return self.exp_tbl[(self.log_tbl[a] * e) % self.order]

    def eval_poly(self, coeffs: list[int], x: int) -> int:
        val = coeffs[-1]
        for i in range(len(coeffs) - 2, -1, -1):
            val = self.add(self.mul(val, x), coeffs[i])
        return val

    def rank(self, mat: list[list[int]]) -> int:
        if not mat:
            return 0
        nrows = len(mat)
        ncols = len(mat[0])
        A = [list(row) for row in mat]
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
            inv_p = self.inv(A[rk][col])
            row_rk = A[rk]
            if inv_p != 1:
                for c in range(col, ncols):
                    if row_rk[c]:
                        row_rk[c] = self.mul(row_rk[c], inv_p)
            for r in range(rk + 1, nrows):
                fac = A[r][col]
                if fac != 0:
                    row_r = A[r]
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


@functools.lru_cache(maxsize=32)
def _frob_r1_rank_table(p: int, m: int, mod_poly: tuple[int, ...]) -> tuple[int, ...]:
    """Exact F_p-rank of the r=1 Frobenius-twist alternating form B_c(x,y) = Tr(c(x y^p - y x^p))."""
    F2 = _get_field(p, mod_poly)
    deg = 2 * m
    Q = F2.size
    basis = [p ** i for i in range(deg)]
    tr_tbl = [0] * Q
    for x in range(Q):
        acc = 0
        cur = x
        for _ in range(deg):
            acc = F2.add(acc, cur)
            cur = F2.pow(cur, p)
        tr_tbl[x] = acc
    pair_diff = [[0] * deg for _ in range(deg)]
    for i in range(deg):
        ei = basis[i]
        ei_p = F2.pow(ei, p)
        for j in range(deg):
            ej = basis[j]
            ej_p = F2.pow(ej, p)
            pair_diff[i][j] = F2.sub(F2.mul(ei, ej_p), F2.mul(ej, ei_p))
    out = [0] * Q
    for c in range(1, Q):
        mat = [[tr_tbl[F2.mul(c, pair_diff[i][j])] for j in range(deg)] for i in range(deg)]
        out[c] = _rank_fp(mat, p)
    return tuple(out)


def _validate_mod_poly(raw: Any, p: int, deg: int, name: str) -> tuple[int, ...] | None:
    if deg == 1:
        if raw is not None:
            raise ValueError(f"{name}: mod_poly must be null for prime field (deg=1)")
        return None
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{name}: mod_poly must be list of length {deg + 1}")
    coeffs = []
    for idx, c in enumerate(raw):
        ci = _require_int(c, f"{name}[{idx}]")
        if not (0 <= ci < p):
            raise ValueError(f"{name}[{idx}]={ci} outside [0, {p})")
        coeffs.append(ci)
    if coeffs[-1] != 1:
        raise ValueError(f"{name}: mod_poly must be monic")
    mp = tuple(coeffs)
    if not _is_irreducible_fp(mp, p):
        raise ValueError(f"{name}: mod_poly {coeffs} is NOT irreducible over F_{p}")
    return mp


def _fq_poly_strip(poly: list[int]) -> list[int]:
    out = list(poly)
    while out and out[-1] == 0:
        out.pop()
    return out


def _fq_poly_add(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    la, lb = len(a), len(b)
    n = max(la, lb)
    out = [F.add(a[i] if i < la else 0, b[i] if i < lb else 0) for i in range(n)]
    return _fq_poly_strip(out)


def _fq_poly_mul(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    a = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = F.add(out[i + j], F.mul(ai, bj))
    return _fq_poly_strip(out)


def _fq_poly_deriv(F: ExactFiniteField, a: list[int]) -> list[int]:
    p = F.p
    if len(a) <= 1:
        return []
    out = []
    for i in range(1, len(a)):
        mult = i % p
        if mult == 0 or a[i] == 0:
            out.append(0)
        else:
            acc = 0
            cur = a[i]
            rem = mult
            while rem > 0:
                if rem & 1:
                    acc = F.add(acc, cur)
                rem >>= 1
                if rem:
                    cur = F.add(cur, cur)
            out.append(acc)
    return _fq_poly_strip(out)


def _fq_poly_gcd(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    a = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    while b:
        inv_lc = F.inv(b[-1])
        db = len(b) - 1
        r = list(a)
        while len(r) - 1 >= db and r:
            coef = F.mul(r[-1], inv_lc)
            shift = len(r) - 1 - db
            for i in range(db + 1):
                if b[i]:
                    r[shift + i] = F.sub(r[shift + i], F.mul(coef, b[i]))
            while r and r[-1] == 0:
                r.pop()
        a, b = b, r
    if a:
        inv_lc = F.inv(a[-1])
        a = [F.mul(c, inv_lc) for c in a]
    return a


def _fq_is_squarefree(F: ExactFiniteField, coeffs: list[int]) -> bool:
    c = _fq_poly_strip(coeffs)
    if len(c) <= 1:
        return False
    return len(_fq_poly_gcd(F, c, _fq_poly_deriv(F, c))) == 1


@functools.lru_cache(maxsize=256)
def _semigroup_data(gens: tuple[int, ...], limit: int) -> tuple[tuple[int, ...], tuple[bool, ...]]:
    in_h = [False] * (limit + 1)
    in_h[0] = True
    for g_val in gens:
        for v in range(g_val, limit + 1):
            if in_h[v - g_val]:
                in_h[v] = True
    H = tuple(v for v in range(limit + 1) if in_h[v])
    return H, tuple(in_h)


@functools.lru_cache(maxsize=4096)
def compute_feng_rao_order_bound(gens: tuple[int, ...], expected_g: int, t: int) -> tuple[int, int]:
    """Return exact (d_ORD(t), rho_{t-1}) for numerical semigroup H = <gens>."""
    if t < 1:
        raise ValueError(f"t must be >= 1, got {t}")
    lim = max(4 * expected_g + 20, t + 4 * expected_g + 24)
    H, in_h = _semigroup_data(gens, lim)
    while len(H) <= t or H[t] + 2 * expected_g > lim:
        lim *= 2
        H, in_h = _semigroup_data(gens, lim)

    gap_count = sum(1 for v in range(2 * expected_g + 1) if not in_h[v])
    if gap_count != expected_g:
        raise ValueError(f"Semigroup {gens} has {gap_count} gaps in [0, {2 * expected_g}], expected g={expected_g}")
    if any(not in_h[v] for v in range(2 * expected_g, min(lim + 1, 2 * expected_g + max(gens) + 1))):
        raise ValueError(f"Semigroup {gens} still has gaps >= 2*g={2 * expected_g}")

    rho_tm1 = H[t - 1]
    rho_t = H[t]
    cutoff = rho_t + 2 * expected_g
    best_nu = cutoff + 1
    for l in range(t, len(H)):
        m_val = H[l]
        if m_val > cutoff:
            break
        nu = 0
        for a_val in H:
            if a_val > m_val:
                break
            if in_h[m_val - a_val]:
                nu += 1
        if nu < best_nu:
            best_nu = nu
    return best_nu, rho_tm1


def _validate_poly_coeffs(raw: Any, F: ExactFiniteField, expected_deg: int, name: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != expected_deg + 1:
        raise ValueError(f"{name}: expected polynomial of length {expected_deg + 1}")
    out = []
    for idx, c in enumerate(raw):
        ci = _require_int(c, f"{name}[{idx}]")
        if not (0 <= ci < F.size):
            raise ValueError(f"{name}[{idx}]={ci} outside [0, {F.size})")
        out.append(ci)
    if out[-1] == 0:
        raise ValueError(f"{name}: leading coefficient must be nonzero (deg {expected_deg})")
    return out


def _validate_additive_y_terms(raw: Any, F: ExactFiniteField, a: int, name: str) -> list[tuple[int, int]]:
    p = F.p
    if a < p:
        raise ValueError(f"{name}: a={a} < p={p}")
    rem = a
    s = 0
    while rem % p == 0:
        rem //= p
        s += 1
    if rem != 1 or s < 1:
        raise ValueError(f"{name}: a={a} must be a positive power of p={p}")
    if not isinstance(raw, list) or not raw:
        raise ValueError(f"{name}: y_terms must be a non-empty list of [deg, coeff]")
    seen_degs: set[int] = set()
    terms: list[tuple[int, int]] = []
    allowed_degs = {p ** j for j in range(s + 1)}
    for idx, pair in enumerate(raw):
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError(f"{name}[{idx}]: expected [deg, coeff]")
        deg_i = _require_int(pair[0], f"{name}[{idx}][0]")
        coef_i = _require_int(pair[1], f"{name}[{idx}][1]")
        if deg_i not in allowed_degs or deg_i in seen_degs:
            raise ValueError(f"{name}[{idx}]: invalid/duplicate additive degree {deg_i}")
        if not (1 <= coef_i < F.size):
            raise ValueError(f"{name}[{idx}]: coeff {coef_i} out of [1, {F.size})")
        seen_degs.add(deg_i)
        terms.append((deg_i, coef_i))
    if 1 not in seen_degs or a not in seen_degs:
        raise ValueError(f"{name}: additive polynomial must have nonzero c_0 (deg 1) and c_s (deg {a})")
    return terms


def _eval_additive(F: ExactFiniteField, terms: list[tuple[int, int]], y: int) -> int:
    acc = 0
    for deg_i, coef_i in terms:
        acc = F.add(acc, F.mul(coef_i, F.pow(y, deg_i)))
    return acc


def _validate_cab_equation_and_points(
    F: ExactFiniteField,
    eq_type: str,
    a: int,
    b: int,
    f_raw: Any,
    y_terms_raw: Any,
    h_raw: Any,
    pts_raw: Any,
    n_pts: int,
    wid: str,
) -> tuple[int, list[tuple[int, int]]]:
    if eq_type not in CAB_EQ_TYPES:
        raise ValueError(f"{wid}: unsupported eq_type {eq_type!r}")
    if a < 2 or b < 2 or math.gcd(a, b) != 1:
        raise ValueError(f"{wid}: C_{{a,b}} requires a>=2, b>=2, gcd(a,b)==1")
    g = (a - 1) * (b - 1) // 2
    f_coeffs = _validate_poly_coeffs(f_raw, F, b, f"{wid}.f_coeffs")
    y_terms: list[tuple[int, int]] = []
    h_coeffs: list[int] = []

    if eq_type == "kummer":
        if y_terms_raw is not None or h_raw is not None:
            raise ValueError(f"{wid}: kummer requires y_terms=null and h_coeffs=null")
        if a % F.p == 0:
            raise ValueError(f"{wid}: kummer requires p not dividing a")
        if not _fq_is_squarefree(F, f_coeffs):
            raise ValueError(f"{wid}: kummer f(x) is NOT squarefree")
    elif eq_type == "additive":
        if h_raw is not None:
            raise ValueError(f"{wid}: additive requires h_coeffs=null")
        if b % F.p == 0:
            raise ValueError(f"{wid}: additive requires p not dividing b")
        y_terms = _validate_additive_y_terms(y_terms_raw, F, a, f"{wid}.y_terms")
    else:  # char2_hyperelliptic
        if y_terms_raw is not None:
            raise ValueError(f"{wid}: char2_hyperelliptic requires y_terms=null")
        if F.p != 2 or a != 2 or b % 2 != 1 or b < 3:
            raise ValueError(f"{wid}: char2_hyperelliptic requires p=2, a=2, odd b>=3")
        if not isinstance(h_raw, list) or not (1 <= len(h_raw) <= g + 1):
            raise ValueError(f"{wid}: h_coeffs invalid length")
        h_coeffs = _fq_poly_strip([_require_int(c, f"{wid}.h_coeffs[{i}]") for i, c in enumerate(h_raw)])
        if not h_coeffs or any(not (0 <= c < F.size) for c in h_coeffs):
            raise ValueError(f"{wid}: invalid h_coeffs")
        hp = _fq_poly_deriv(F, h_coeffs)
        fp = _fq_poly_deriv(F, f_coeffs)
        disc_poly = _fq_poly_add(
            F,
            _fq_poly_mul(F, _fq_poly_mul(F, hp, hp), f_coeffs),
            _fq_poly_mul(F, fp, fp),
        )
        if len(_fq_poly_gcd(F, h_coeffs, disc_poly)) != 1:
            raise ValueError(f"{wid}: char2_hyperelliptic curve is SINGULAR")

    if not isinstance(pts_raw, list) or len(pts_raw) != n_pts:
        raise ValueError(f"{wid}: pts must have length {n_pts}")
    pts: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 2:
            raise ValueError(f"{wid}.pts[{idx}]: expected [x, y]")
        x = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
        y = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
        if not (0 <= x < F.size and 0 <= y < F.size):
            raise ValueError(f"{wid}.pts[{idx}]: coordinate out of range")
        if (x, y) in seen:
            raise ValueError(f"{wid}.pts[{idx}]: duplicate point {(x, y)}")
        seen.add((x, y))
        rhs = F.eval_poly(f_coeffs, x)
        if eq_type == "kummer":
            lhs = F.pow(y, a)
        elif eq_type == "additive":
            lhs = _eval_additive(F, y_terms, y)
        else:
            hx = F.eval_poly(h_coeffs, x)
            lhs = F.add(F.mul(y, y), F.mul(hx, y))
        if lhs != rhs:
            raise ValueError(f"{wid}.pts[{idx}]={(x, y)} NOT on curve ({lhs} != {rhs})")
        pts.append((x, y))
    return g, pts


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


def _fiber_monomials(p_x: int, p_y: int, p_z: int, a1: int, a2: int, max_pole: int) -> list[tuple[int, int, int, int]]:
    mons: list[tuple[int, int, int, int]] = []
    for j in range(a1):
        pj = p_y * j
        if pj > max_pole:
            break
        for l in range(a2):
            pjl = pj + p_z * l
            if pjl > max_pole:
                break
            max_i = (max_pole - pjl) // p_x
            for i in range(max_i + 1):
                mons.append((p_x * i + pjl, i, j, l))
    mons.sort()
    return mons


def _eval_cab_rows(F: ExactFiniteField, a: int, b: int, max_pole: int, pts: list[tuple[int, int]]) -> list[list[int]]:
    n_pts = len(pts)
    mons = _cab_monomials(a, b, max_pole)
    max_i = max((mi for _, mi, _ in mons), default=0)
    x_pows = [[1] * n_pts for _ in range(max_i + 1)]
    for i in range(1, max_i + 1):
        prev = x_pows[i - 1]
        x_pows[i] = [F.mul(prev[idx], pts[idx][0]) for idx in range(n_pts)]
    y_pows = [[1] * n_pts for _ in range(a)]
    for j_exp in range(1, a):
        prev = y_pows[j_exp - 1]
        y_pows[j_exp] = [F.mul(prev[idx], pts[idx][1]) for idx in range(n_pts)]
    return [
        [F.mul(x_pows[mi][idx], y_pows[mj][idx]) for idx in range(n_pts)]
        for (_, mi, mj) in mons
    ]


def _check_twisted_orthogonality(
    F: ExactFiniteField,
    rows: list[list[int]],
    weights: list[int],
    twist_exp: int,
    wid: str,
    label: str,
    full_basis_rows: list[list[int]] | None = None,
) -> None:
    """Verify sum_j weights[j] * rows[r][j] * (rows[s][j])^{twist_exp} == 0 for all r, s."""
    t = len(rows)
    n_pts = len(weights)
    # Fast path when full_basis_rows spans L((twist_exp+1)*rho_{t-1} P_infty)
    if full_basis_rows is not None:
        all_zero = True
        for brow in full_basis_rows:
            acc = 0
            for j in range(n_pts):
                bj = brow[j]
                if bj:
                    acc = F.add(acc, F.mul(weights[j], bj))
            if acc != 0:
                all_zero = False
                break
        if all_zero:
            return

    # Direct exact pairwise verification
    pow_tbl = [F.pow(x, twist_exp) for x in range(F.size)]
    rows_tw = [[pow_tbl[v] for v in row] for row in rows]
    mul_t = F.mul_tbl
    add_t = F.add_tbl
    if mul_t is not None and add_t is not None:
        for r in range(t):
            hr = rows[r]
            whr = [mul_t[weights[j]][hr[j]] if hr[j] else 0 for j in range(n_pts)]
            for s in range(t):
                hs = rows_tw[s]
                acc = 0
                for j in range(n_pts):
                    a = whr[j]
                    b = hs[j]
                    if a and b:
                        acc = add_t[acc][mul_t[a][b]]
                if acc != 0:
                    raise ValueError(f"{wid}: {label} orthogonality failed at ({r}, {s})")
    else:
        for r in range(t):
            hr = rows[r]
            whr = [F.mul(weights[j], hr[j]) if hr[j] else 0 for j in range(n_pts)]
            for s in range(t):
                hs = rows_tw[s]
                acc = 0
                for j in range(n_pts):
                    if whr[j] and hs[j]:
                        acc = F.add(acc, F.mul(whr[j], hs[j]))
                if acc != 0:
                    raise ValueError(f"{wid}: {label} orthogonality failed at ({r}, {s})")


def _check_euclidean_cross_orthogonality(
    F: ExactFiniteField,
    rows1: list[list[int]],
    rows2: list[list[int]],
    lam: list[int],
    wid: str,
    full_basis_rows: list[list[int]] | None = None,
) -> None:
    """Verify sum_j lam[j] * rows1[r][j] * rows2[s][j] == 0 for all r, s."""
    n_pts = len(lam)
    if full_basis_rows is not None:
        all_zero = True
        for brow in full_basis_rows:
            acc = 0
            for j in range(n_pts):
                bj = brow[j]
                if bj:
                    acc = F.add(acc, F.mul(lam[j], bj))
            if acc != 0:
                all_zero = False
                break
        if all_zero:
            return
    mul_t = F.mul_tbl
    add_t = F.add_tbl
    for r, hr in enumerate(rows1):
        whr = [F.mul(lam[j], hr[j]) if hr[j] else 0 for j in range(n_pts)]
        for s, hs in enumerate(rows2):
            acc = 0
            if mul_t is not None and add_t is not None:
                for j in range(n_pts):
                    a, b = whr[j], hs[j]
                    if a and b:
                        acc = add_t[acc][mul_t[a][b]]
            else:
                for j in range(n_pts):
                    if whr[j] and hs[j]:
                        acc = F.add(acc, F.mul(whr[j], hs[j]))
            if acc != 0:
                raise ValueError(f"{wid}: Euclidean cross-orthogonality failed at ({r}, {s})")


def _validate_defining_set(
    raw: Any,
    name: str,
    *,
    modulus: int,
    mult: int,
    allow_empty: bool = False,
    residue_mod: tuple[int, int] | None = None,
) -> set[int]:
    if not isinstance(raw, list):
        raise ValueError(f"{name}: must be a list of ints")
    if not raw and not allow_empty:
        raise ValueError(f"{name}: must be non-empty")
    zset: set[int] = set()
    for idx, val in enumerate(raw):
        z = _require_int(val, f"{name}[{idx}]")
        if not (0 <= z < modulus):
            raise ValueError(f"{name}[{idx}]={z} out of [0, {modulus})")
        if residue_mod is not None:
            r_mod, r_rem = residue_mod
            if z % r_mod != r_rem:
                raise ValueError(f"{name}[{idx}]={z} violates z % {r_mod} == {r_rem}")
        if z in zset:
            raise ValueError(f"{name}: duplicate exponent {z}")
        zset.add(z)
    for z in sorted(zset):
        mate = (z * mult) % modulus
        if mate not in zset:
            raise ValueError(f"{name}: not closed under *{mult} mod {modulus}: {z} -> {mate}")
    return zset


def _verify_ht_roos_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int = 1,
) -> int:
    if not isinstance(cert, dict):
        raise ValueError(f"{name}: certificate must be an object")
    if not zeros:
        raise ValueError(f"{name}: empty defining set cannot certify d >= 2")
    keys = set(cert.keys())
    if keys != HT_CERT_KEYS and keys != ROOS_CERT_KEYS:
        raise ValueError(f"{name}: invalid HT/Roos cert keys {sorted(keys)}")
    n_mod = step * n_len
    z0 = _require_int(cert["z0"], f"{name}.z0")
    c1 = _require_int(cert["c1"], f"{name}.c1")
    c2 = _require_int(cert["c2"], f"{name}.c2")
    delta = _require_int(cert["delta"], f"{name}.delta")
    if not (0 <= z0 < n_mod) or z0 % step != 1 % step:
        raise ValueError(f"{name}.z0={z0} invalid")
    if not (1 <= c1 < n_len) or math.gcd(c1, n_len) != 1:
        raise ValueError(f"{name}.c1={c1} invalid")
    if not (1 <= c2 < n_len) or math.gcd(c2, n_len) != 1:
        raise ValueError(f"{name}.c2={c2} invalid")
    if delta < 2:
        raise ValueError(f"{name}.delta={delta} < 2")

    if keys == HT_CERT_KEYS:
        s = _require_int(cert["s"], f"{name}.s")
        if s < 0:
            raise ValueError(f"{name}.s={s} < 0")
        bound = delta + s
        if bound > n_len or bound > len(zeros) + 1:
            raise ValueError(f"{name}: HT bound {bound} exceeds cap")
        j_list = list(range(s + 1))
    else:
        raw_j = cert["J"]
        if not isinstance(raw_j, list) or len(raw_j) < 2:
            raise ValueError(f"{name}.J invalid")
        j_list = [_require_int(v, f"{name}.J[{i}]") for i, v in enumerate(raw_j)]
        if j_list[0] != 0 or any(j_list[i] <= j_list[i - 1] for i in range(1, len(j_list))):
            raise ValueError(f"{name}.J must be strictly increasing starting at 0")
        if j_list[-1] >= n_len:
            raise ValueError(f"{name}.J[-1] >= n_len")
        gaps = (j_list[-1] + 1) - len(j_list)
        if gaps > delta - 2:
            raise ValueError(f"{name}: Roos gap count {gaps} > delta - 2")
        bound = delta + len(j_list) - 1
        if bound > n_len or bound > len(zeros) + 1:
            raise ValueError(f"{name}: Roos bound {bound} exceeds cap")

    for j in j_list:
        base_j = (z0 + j * c2 * step) % n_mod
        for i in range(delta - 1):
            idx = (base_j + i * c1 * step) % n_mod
            if idx not in zeros:
                raise ValueError(f"{name}: missing root {idx} at (i={i}, j={j})")
    return bound


def _cyclotomic_coset(rep: int, modulus: int, mult: int) -> frozenset[int]:
    c: set[int] = set()
    cur = rep % modulus
    while cur not in c:
        c.add(cur)
        cur = (cur * mult) % modulus
    return frozenset(c)


def _verify_vlw_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    mult: int,
    step: int = 1,
) -> int:
    if not isinstance(cert, dict) or set(cert.keys()) != VLW_CERT_KEYS or cert.get("kind") != "vlw":
        raise ValueError(f"{name}: malformed vLW certificate")
    target_d = _require_int(cert["target_d"], f"{name}.target_d")
    if target_d < 2 or target_d > n_len or target_d > len(zeros) + 1:
        raise ValueError(f"{name}: target_d={target_d} out of range")
    n_mod = step * n_len
    nodes_seen = [0]

    def check_node(node: Any, z_in: frozenset[int], z_out: frozenset[int]) -> None:
        nodes_seen[0] += 1
        if nodes_seen[0] > MAX_VLW_NODES:
            raise ValueError(f"{name}: vLW tree exceeds max node cap {MAX_VLW_NODES}")
        if not isinstance(node, dict) or "t" not in node:
            raise ValueError(f"{name}: malformed vLW node")
        t = node["t"]
        if t == "full":
            if len(z_in) != n_len:
                raise ValueError(f"{name}: 'full' leaf requires |Z_in| == {n_len}")
            return
        if t == "ht":
            if set(node.keys()) != {"t", "cert"}:
                raise ValueError(f"{name}: invalid 'ht' leaf keys")
            bd = _verify_ht_roos_cert(node["cert"], f"{name}.ht", zeros=set(z_in), n_len=n_len, step=step)
            if bd < target_d:
                raise ValueError(f"{name}: 'ht' leaf bound {bd} < target_d={target_d}")
            return
        if t == "chain":
            if set(node.keys()) != {"t", "ops"} or not isinstance(node["ops"], list):
                raise ValueError(f"{name}: invalid 'chain' leaf")
            A: set[int] = set()
            for step_idx, raw_op in enumerate(node["ops"]):
                if not isinstance(raw_op, list) or len(raw_op) != 2:
                    raise ValueError(f"{name}.ops[{step_idx}]: expected [s, b]")
                s = _require_int(raw_op[0], f"{name}.ops[{step_idx}][0]")
                b = _require_int(raw_op[1], f"{name}.ops[{step_idx}][1]")
                if not (0 <= s < n_len) or not (0 <= b < n_mod) or b % step != 1 % step:
                    raise ValueError(f"{name}.ops[{step_idx}]: invalid s={s} or b={b}")
                diff = (s * step) % n_mod
                shifted = {(a + diff) % n_mod for a in A}
                if not (shifted <= z_in):
                    raise ValueError(f"{name}.ops[{step_idx}]: shifted A not subset of Z_in")
                if b not in z_out or b in shifted:
                    raise ValueError(f"{name}.ops[{step_idx}]: invalid extension b={b}")
                A = shifted | {b}
            if len(A) < target_d:
                raise ValueError(f"{name}: chain reached |A|={len(A)} < target_d={target_d}")
            return
        if t == "branch":
            if set(node.keys()) != {"t", "rep", "out", "in"}:
                raise ValueError(f"{name}: invalid 'branch' node keys")
            rep = _require_int(node["rep"], f"{name}.rep")
            if not (0 <= rep < n_mod) or rep % step != 1 % step:
                raise ValueError(f"{name}: invalid branch rep={rep}")
            coset = _cyclotomic_coset(rep, n_mod, mult)
            if (coset & z_in) or (coset & z_out):
                raise ValueError(f"{name}: branch coset of {rep} already decided")
            check_node(node["out"], z_in, z_out | coset)
            check_node(node["in"], z_in | coset, z_out)
            return
        raise ValueError(f"{name}: unknown vLW node type {t!r}")

    check_node(cert["tree"], frozenset(zeros), frozenset())
    return target_d


def verify_distance_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    mult: int,
    step: int = 1,
) -> int:
    if isinstance(cert, dict) and cert.get("kind") == "vlw":
        return _verify_vlw_cert(cert, name, zeros=zeros, n_len=n_len, mult=mult, step=step)
    return _verify_ht_roos_cert(cert, name, zeros=zeros, n_len=n_len, step=step)


def _proj_check_orbit_rep(
    F: ExactFiniteField,
    cols: list[list[int]],
    r_rows: int,
    max_w: int,
    fixed_idx: int,
) -> bool:
    """Return True iff NO subset of <= max_w columns containing fixed_idx is linearly dependent."""
    n = len(cols)
    mul_t = F.mul_tbl
    sub_t = F.sub_tbl
    inv_t = F.inv_tbl
    if mul_t is None or sub_t is None:
        raise ValueError(f"Exact QT column check requires field size <= 128, got {F.size}")

    c0 = cols[fixed_idx]
    piv0 = -1
    for i in range(r_rows):
        if c0[i]:
            piv0 = i
            break
    if piv0 < 0:
        return False
    if max_w <= 1:
        return True
    m_inv0 = mul_t[inv_t[c0[piv0]]]
    c0n = [m_inv0[x] for x in c0]

    rem: list[list[int]] = []
    for j in range(n):
        if j == fixed_idx:
            continue
        cj = cols[j]
        fac = cj[piv0]
        if fac:
            mf = mul_t[fac]
            rem.append([sub_t[cj[i]][mf[c0n[i]]] for i in range(r_rows)])
        else:
            rem.append(cj)

    nr = len(rem)
    if max_w == 2:
        for v in rem:
            if not any(v):
                return False
        return True

    shift = (F.size - 1).bit_length()

    def norm_key(v: list[int]) -> int:
        for i in range(r_rows):
            vi = v[i]
            if vi:
                mi = mul_t[inv_t[vi]]
                key = 0
                for x in v:
                    key = (key << shift) | mi[x]
                return key
        return 0

    if max_w == 3:
        seen: set[int] = set()
        for v in rem:
            nk = norm_key(v)
            if nk == 0 or nk in seen:
                return False
            seen.add(nk)
        return True

    if max_w == 4:
        for a in range(nr):
            va = rem[a]
            pa = -1
            for i in range(r_rows):
                if va[i]:
                    pa = i
                    break
            if pa < 0:
                return False
            ma = mul_t[inv_t[va[pa]]]
            van = [ma[x] for x in va]
            seen = set()
            for b in range(a + 1, nr):
                vb = rem[b]
                fac = vb[pa]
                if fac:
                    mf = mul_t[fac]
                    w = [sub_t[vb[i]][mf[van[i]]] for i in range(r_rows)]
                else:
                    w = vb
                nk = norm_key(w)
                if nk == 0 or nk in seen:
                    return False
                seen.add(nk)
        return True

    if max_w == 5:
        for a in range(nr):
            va = rem[a]
            pa = -1
            for i in range(r_rows):
                if va[i]:
                    pa = i
                    break
            if pa < 0:
                return False
            ma = mul_t[inv_t[va[pa]]]
            van = [ma[x] for x in va]
            rem2: list[list[int]] = []
            for b in range(a + 1, nr):
                vb = rem[b]
                fac = vb[pa]
                if fac:
                    mf = mul_t[fac]
                    rem2.append([sub_t[vb[i]][mf[van[i]]] for i in range(r_rows)])
                else:
                    rem2.append(vb)
            nr2 = len(rem2)
            for b in range(nr2):
                vb = rem2[b]
                pb = -1
                for i in range(r_rows):
                    if vb[i]:
                        pb = i
                        break
                if pb < 0:
                    return False
                mb = mul_t[inv_t[vb[pb]]]
                vbn = [mb[x] for x in vb]
                seen = set()
                for c in range(b + 1, nr2):
                    vc = rem2[c]
                    fac = vc[pb]
                    if fac:
                        mf = mul_t[fac]
                        w = [sub_t[vc[i]][mf[vbn[i]]] for i in range(r_rows)]
                    else:
                        w = vc
                    nk = norm_key(w)
                    if nk == 0 or nk in seen:
                        return False
                    seen.add(nk)
        return True

    if max_w == 6:
        for a in range(nr):
            va = rem[a]
            pa = -1
            for i in range(r_rows):
                if va[i]:
                    pa = i
                    break
            if pa < 0:
                return False
            ma = mul_t[inv_t[va[pa]]]
            van = [ma[x] for x in va]
            rem2 = []
            for b in range(a + 1, nr):
                vb = rem[b]
                fac = vb[pa]
                if fac:
                    mf = mul_t[fac]
                    rem2.append([sub_t[vb[i]][mf[van[i]]] for i in range(r_rows)])
                else:
                    rem2.append(vb)
            nr2 = len(rem2)
            for b in range(nr2):
                vb = rem2[b]
                pb = -1
                for i in range(r_rows):
                    if vb[i]:
                        pb = i
                        break
                if pb < 0:
                    return False
                mb = mul_t[inv_t[vb[pb]]]
                vbn = [mb[x] for x in vb]
                rem3: list[list[int]] = []
                for c in range(b + 1, nr2):
                    vc = rem2[c]
                    fac = vc[pb]
                    if fac:
                        mf = mul_t[fac]
                        rem3.append([sub_t[vc[i]][mf[vbn[i]]] for i in range(r_rows)])
                    else:
                        rem3.append(vc)
                nr3 = len(rem3)
                for c in range(nr3):
                    vc = rem3[c]
                    pc = -1
                    for i in range(r_rows):
                        if vc[i]:
                            pc = i
                            break
                    if pc < 0:
                        return False
                    mc = mul_t[inv_t[vc[pc]]]
                    vcn = [mc[x] for x in vc]
                    seen = set()
                    for e in range(c + 1, nr3):
                        ve = rem3[e]
                        fac = ve[pc]
                        if fac:
                            mf = mul_t[fac]
                            w = [sub_t[ve[i]][mf[vcn[i]]] for i in range(r_rows)]
                        else:
                            w = ve
                        nk = norm_key(w)
                        if nk == 0 or nk in seen:
                            return False
                        seen.add(nk)
        return True

    raise ValueError(f"Unsupported exact QT check max_w={max_w}")


def _validate_grs_S_and_p_poly(
    F2: ExactFiniteField,
    S_raw: Any,
    p_raw: Any,
    N: int,
    t1: int,
    t2: int,
    wid: str,
) -> list[int | str]:
    Q = F2.size
    if not isinstance(S_raw, list) or len(S_raw) != N:
        raise ValueError(f"{wid}: S must have length {N}")
    S_pts: list[int | str] = []
    seen: set[int | str] = set()
    has_inf = False
    for idx, x in enumerate(S_raw):
        if x == "inf":
            if has_inf:
                raise ValueError(f"{wid}: duplicate 'inf' in S")
            has_inf = True
            seen.add("inf")
            S_pts.append("inf")
        else:
            xi = _require_int(x, f"{wid}.S[{idx}]")
            if not (0 <= xi < Q) or xi in seen:
                raise ValueError(f"{wid}: invalid/duplicate S[{idx}]={xi}")
            seen.add(xi)
            S_pts.append(xi)

    if has_inf:
        if N != Q + 1:
            raise ValueError(f"{wid}: projective GRS with 'inf' strictly requires N == q^2 + 1 == {Q + 1}")
        delta = N - t1 - t2
        if not isinstance(p_raw, list) or len(p_raw) != delta + 1:
            raise ValueError(f"{wid}: projective Plotkin requires monic root-free p_poly of degree {delta}")
        p_coeffs = [_require_int(v, f"{wid}.p_poly[{i}]") for i, v in enumerate(p_raw)]
        if any(not (0 <= v < Q) for v in p_coeffs) or p_coeffs[-1] != 1:
            raise ValueError(f"{wid}: p_poly must be monic over F_{Q}")
        # Verify p_poly(x) != 0 for ALL x in F_{q^2}
        for x in range(Q):
            if F2.eval_poly(p_coeffs, x) == 0:
                raise ValueError(f"{wid}: p_poly has root x={x} in F_{Q}")
    else:
        if p_raw is not None:
            raise ValueError(f"{wid}: affine GRS Plotkin requires p_poly=null")
    return S_pts


def _verify_frob_ag_common(wit: dict[str, Any], kind: str) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
        "a", "b", "t", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "c",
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
    a = _require_int(wit["a"], f"{wid}.a")
    b = _require_int(wit["b"], f"{wid}.b")
    t = _require_int(wit["t"], f"{wid}.t")
    if not _is_prime(p) or m < 2 or q != p ** m:
        raise ValueError(f"{wid}: {kind} requires composite q = p^m with m >= 2")
    if t < 1:
        raise ValueError(f"{wid}: t must be >= 1")
    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    g, pts = _validate_cab_equation_and_points(
        F2, wit["eq_type"], a, b, wit["f_coeffs"], wit["y_terms"], wit["h_coeffs"], wit["pts"], n, wid
    )
    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    c_raw = wit["c"]
    if not isinstance(c_raw, list) or len(c_raw) != n:
        raise ValueError(f"{wid}: c must have length {n}")
    c_vec = []
    for idx, ci_raw in enumerate(c_raw):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q):
            raise ValueError(f"{wid}.c[{idx}]={ci} outside [1, {Q})")
        c_vec.append(ci)

    if kind == "frob_pfaffian_ag":
        if k != n - 2 * t or k < 0 or not pure:
            raise ValueError(f"{wid}: frob_pfaffian_ag requires k = n - 2t >= 0 and pure=true")
        for idx, ci in enumerate(c_vec):
            if rank_tbl[ci] != full_rk:
                raise ValueError(f"{wid}: site {idx} rank={rank_tbl[ci]} != {full_rk}")
        pt_out = d
        mode_out = "pure"
    else:
        if k != n - 2 * t - 1 or k < 1 or pure:
            raise ValueError(f"{wid}: frob_hybrid_ag strictly requires k = n - 2t - 1 >= 1 and pure=false")
        defect_sum = 0
        for idx, ci in enumerate(c_vec):
            rk = rank_tbl[ci]
            if rk < 2 or rk > full_rk or rk % 2 != 0:
                raise ValueError(f"{wid}: site {idx} invalid rank={rk}")
            defect_sum += (full_rk - rk) // 2
        if defect_sum != m:
            raise ValueError(f"{wid}: half-rank defect sum={defect_sum} != m={m}")
        pt_out = 1
        mode_out = "degenerate"

    d_ord, rho_tm1 = compute_feng_rao_order_bound((a, b), g, t)
    if d > d_ord:
        raise ValueError(f"{wid}: claimed d={d} > Feng-Rao order bound {d_ord}")

    max_pole = (p + 1) * rho_tm1
    full_rows = _eval_cab_rows(F2, a, b, max_pole, pts)
    eval_t = full_rows[:t]
    if rho_tm1 >= n and F2.rank(eval_t) != t:
        raise ValueError(f"{wid}: evaluation matrix rank != t={t}")
    _check_twisted_orthogonality(
        F2, eval_t, c_vec, p, wid, "Frobenius-twist AG",
        full_basis_rows=full_rows if max_pole <= n + 2 * g - 2 else None,
    )
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": pt_out, "mode": mode_out,
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_frob_pfaffian_fiber_ag(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "fp_type", "q", "p", "m", "n", "k", "d", "pure",
        "a1", "b1", "a2", "b2", "t", "mod_poly", "f1_coeffs", "f2_coeffs", "z_terms", "pts", "c",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    fp_type = wit["fp_type"]
    if fp_type not in FIBER_TYPES:
        raise ValueError(f"{wid}: unsupported fp_type {fp_type!r}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    a1 = _require_int(wit["a1"], f"{wid}.a1")
    b1 = _require_int(wit["b1"], f"{wid}.b1")
    a2 = _require_int(wit["a2"], f"{wid}.a2")
    b2 = _require_int(wit["b2"], f"{wid}.b2")
    t = _require_int(wit["t"], f"{wid}.t")
    if not _is_prime(p) or m < 2 or q != p ** m:
        raise ValueError(f"{wid}: frob_pfaffian_fiber_ag requires composite q = p^m, m >= 2")
    if not pure or t < 1 or k != n - 2 * t or k < 0:
        raise ValueError(f"{wid}: invalid frob_pfaffian_fiber_ag parameters")
    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    if a1 < 2 or a2 < 2 or b1 < 2 or b2 < 2:
        raise ValueError(f"{wid}: require a1, a2, b1, b2 >= 2")
    f1_coeffs = _validate_poly_coeffs(wit["f1_coeffs"], F2, b1, f"{wid}.f1_coeffs")
    f2_coeffs = _validate_poly_coeffs(wit["f2_coeffs"], F2, b2, f"{wid}.f2_coeffs")

    z_terms: list[tuple[int, int]] = []
    alpha_bi_as = 0
    if fp_type == "kummer_kummer":
        if wit["z_terms"] is not None:
            raise ValueError(f"{wid}: kummer_kummer requires z_terms=null")
        if math.gcd(a1, a2) != 1 or a1 % p == 0 or a2 % p == 0 or math.gcd(a1, b1) != 1 or math.gcd(a2, b2) != 1:
            raise ValueError(f"{wid}: kummer_kummer divisibility violated")
        if not _fq_is_squarefree(F2, f1_coeffs) or not _fq_is_squarefree(F2, f2_coeffs):
            raise ValueError(f"{wid}: kummer_kummer f1, f2 must be squarefree")
        if len(_fq_poly_gcd(F2, f1_coeffs, f2_coeffs)) != 1:
            raise ValueError(f"{wid}: kummer_kummer requires gcd(f1, f2) == 1")
        g = (a2 * (a1 - 1) * (b1 - 1) + (a2 - 1) * (a1 * b2 - 1)) // 2
        p_x, p_y, p_z = a1 * a2, b1 * a2, a1 * b2
    elif fp_type == "kummer_additive":
        if a1 % p == 0 or math.gcd(a1, b1) != 1 or b2 % p == 0 or math.gcd(a1, a2) != 1:
            raise ValueError(f"{wid}: kummer_additive divisibility violated")
        if not _fq_is_squarefree(F2, f1_coeffs):
            raise ValueError(f"{wid}: kummer_additive f1 must be squarefree")
        z_terms = _validate_additive_y_terms(wit["z_terms"], F2, a2, f"{wid}.z_terms")
        g = (a2 * (a1 - 1) * (b1 - 1) + (a2 - 1) * (a1 * b2 - 1)) // 2
        p_x, p_y, p_z = a1 * a2, b1 * a2, a1 * b2
    else:  # char2_bi_as
        if wit["z_terms"] is not None:
            raise ValueError(f"{wid}: char2_bi_as requires z_terms=null")
        if p != 2 or a1 != 2 or a2 != 2 or b1 != 3 or b2 < 5 or b2 % 2 != 1:
            raise ValueError(f"{wid}: char2_bi_as parameter mismatch")
        if f1_coeffs[2] != 0 or any(f2_coeffs[e] != 0 for e in range(2, b2, 2)):
            raise ValueError(f"{wid}: char2_bi_as even coeffs must be 0")
        g = b2
        p_x, p_y, p_z = 4, 6, 2 * b2 - 3
        ratio = F2.mul(f2_coeffs[b2], F2.inv(f1_coeffs[3]))
        alpha_bi_as = F2.pow(ratio, 1 << (2 * m - 1))
        if F2.mul(alpha_bi_as, alpha_bi_as) != ratio:
            raise ValueError(f"{wid}: internal char-2 sqrt check failed")

    pts_raw = wit["pts"]
    c_raw = wit["c"]
    if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(c_raw, list) or len(c_raw) != n:
        raise ValueError(f"{wid}: pts and c must have length {n}")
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
        rhs1 = F2.eval_poly(f1_coeffs, x)
        rhs2 = F2.eval_poly(f2_coeffs, x)
        if fp_type == "kummer_kummer":
            if F2.pow(y, a1) != rhs1 or F2.pow(z, a2) != rhs2:
                raise ValueError(f"{wid}.pts[{idx}] NOT on curve")
        elif fp_type == "kummer_additive":
            if F2.pow(y, a1) != rhs1 or _eval_additive(F2, z_terms, z) != rhs2:
                raise ValueError(f"{wid}.pts[{idx}] NOT on curve")
        else:
            if F2.add(F2.mul(y, y), y) != rhs1 or F2.add(F2.mul(z, z), z) != rhs2:
                raise ValueError(f"{wid}.pts[{idx}] NOT on curve")
        pts.append((x, y, z))

    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    c_vec = []
    for idx, ci_raw in enumerate(c_raw):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q) or rank_tbl[ci] != full_rk:
            raise ValueError(f"{wid}: site {idx} c={ci} does not have full rank {full_rk}")
        c_vec.append(ci)

    d_ord, rho_tm1 = compute_feng_rao_order_bound((p_x, p_y, p_z), g, t)
    if d > d_ord:
        raise ValueError(f"{wid}: claimed d={d} > Feng-Rao order bound {d_ord}")

    max_pole = (p + 1) * rho_tm1
    mons = _fiber_monomials(p_x, p_y, p_z, a1, a2, max_pole)
    if len(mons) < t:
        raise ValueError(f"{wid}: fiber monomial count mismatch")
    if fp_type == "char2_bi_as":
        shift_exp = (b2 - 3) // 2
        z_eff = [F2.add(z, F2.mul(alpha_bi_as, F2.mul(y, F2.pow(x, shift_exp)))) for (x, y, z) in pts]
    else:
        z_eff = [z for (_, _, z) in pts]
    max_i = max(mi for _, mi, _, _ in mons)
    x_pows = [[1] * n for _ in range(max_i + 1)]
    for i in range(1, max_i + 1):
        prev = x_pows[i - 1]
        x_pows[i] = [F2.mul(prev[idx], pts[idx][0]) for idx in range(n)]
    y_pows = [[1] * n for _ in range(a1)]
    for j in range(1, a1):
        prev = y_pows[j - 1]
        y_pows[j] = [F2.mul(prev[idx], pts[idx][1]) for idx in range(n)]
    z_pows = [[1] * n for _ in range(a2)]
    for l in range(1, a2):
        prev = z_pows[l - 1]
        z_pows[l] = [F2.mul(prev[idx], z_eff[idx]) for idx in range(n)]
    full_rows = [
        [F2.mul(F2.mul(x_pows[mi][idx], y_pows[mj][idx]), z_pows[ml][idx]) for idx in range(n)]
        for (_, mi, mj, ml) in mons
    ]
    eval_t = full_rows[:t]
    if rho_tm1 >= n and F2.rank(eval_t) != t:
        raise ValueError(f"{wid}: fiber evaluation rank != t={t}")
    _check_twisted_orthogonality(
        F2, eval_t, c_vec, p, wid, "Frobenius-twist fiber AG",
        full_basis_rows=full_rows if max_pole <= n + 2 * g - 2 else None,
    )
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_frob_plotkin_grs(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "N", "t1", "t2", "mod_poly", "S", "c", "p_poly",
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
    t1 = _require_int(wit["t1"], f"{wid}.t1")
    t2 = _require_int(wit["t2"], f"{wid}.t2")
    if not _is_prime(p) or m < 2 or q != p ** m:
        raise ValueError(f"{wid}: frob_plotkin_grs requires composite q = p^m, m >= 2")
    if not pure or n != 2 * N or t1 < 1 or t2 < 1 or t1 + t2 > N or k != 2 * N - 2 * (t1 + t2):
        raise ValueError(f"{wid}: invalid frob_plotkin_grs parameters")
    d_bound = min(2 * (t1 + 1), t2 + 1)
    if d > d_bound:
        raise ValueError(f"{wid}: d={d} > Plotkin bound {d_bound}")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    # Under site weights (c, -c), B_{(c,-c)}((u,u),(v,v)) = B_c(u,v) - B_c(u,v) = 0 for all prime p.

    S_pts = _validate_grs_S_and_p_poly(F2, wit["S"], wit["p_poly"], N, t1, t2, wid)
    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    c_raw = wit["c"]
    if not isinstance(c_raw, list) or len(c_raw) != N:
        raise ValueError(f"{wid}: c must have length {N}")
    c_vec = []
    for idx, ci_raw in enumerate(c_raw):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q) or rank_tbl[ci] != full_rk:
            raise ValueError(f"{wid}: site {idx} rank != {full_rk}")
        c_vec.append(ci)

    exps = sorted({a + p * b for a in range(t1) for b in range(t1)})
    inf_exp = (p + 1) * (t1 - 1)
    for mom in exps:
        acc = 0
        for x, ci in zip(S_pts, c_vec):
            if x == "inf":
                pw = 1 if mom == inf_exp else 0
            else:
                pw = F2.pow(x, mom)
            if pw:
                acc = F2.add(acc, F2.mul(ci, pw))
        if acc != 0:
            raise ValueError(f"{wid}: Frobenius moment {mom} != 0 (got {acc})")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_frob_plotkin_ag(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
        "N", "a", "b", "t1", "t2", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "c", "lam",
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
    t1 = _require_int(wit["t1"], f"{wid}.t1")
    t2 = _require_int(wit["t2"], f"{wid}.t2")
    if not _is_prime(p) or m < 2 or q != p ** m:
        raise ValueError(f"{wid}: frob_plotkin_ag requires composite q = p^m, m >= 2")
    if not pure or n != 2 * N or t1 < 1 or t2 < 1 or t1 + t2 > N or k != 2 * N - 2 * (t1 + t2):
        raise ValueError(f"{wid}: invalid frob_plotkin_ag parameters")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    # Under site weights (c, -c), B_{(c,-c)}((u,u),(v,v)) = B_c(u,v) - B_c(u,v) = 0 for all prime p.

    g, pts = _validate_cab_equation_and_points(
        F2, wit["eq_type"], a, b, wit["f_coeffs"], wit["y_terms"], wit["h_coeffs"], wit["pts"], N, wid
    )
    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    c_raw, lam_raw = wit["c"], wit["lam"]
    if not isinstance(c_raw, list) or len(c_raw) != N or not isinstance(lam_raw, list) or len(lam_raw) != N:
        raise ValueError(f"{wid}: c and lam must have length {N}")
    c_vec = []
    lam_vec = []
    for idx in range(N):
        ci = _require_int(c_raw[idx], f"{wid}.c[{idx}]")
        li = _require_int(lam_raw[idx], f"{wid}.lam[{idx}]")
        if not (1 <= ci < Q) or rank_tbl[ci] != full_rk:
            raise ValueError(f"{wid}: site {idx} c rank != {full_rk}")
        if not (1 <= li < Q):
            raise ValueError(f"{wid}: site {idx} lam={li} out of [1, {Q})")
        c_vec.append(ci)
        lam_vec.append(li)

    d1, rho1 = compute_feng_rao_order_bound((a, b), g, t1)
    d2, rho2 = compute_feng_rao_order_bound((a, b), g, t2)
    d_bound = min(2 * d1, d2)
    if d > d_bound:
        raise ValueError(f"{wid}: d={d} > Plotkin AG bound {d_bound} (d1={d1}, d2={d2})")

    max_pole = max((p + 1) * rho1, rho1 + rho2)
    full_rows = _eval_cab_rows(F2, a, b, max_pole, pts)
    rows1 = full_rows[:t1]
    rows2 = full_rows[:t2]
    if rho1 >= N and F2.rank(rows1) != t1:
        raise ValueError(f"{wid}: rank(H1) != t1={t1}")
    if rho2 >= N and F2.rank(rows2) != t2:
        raise ValueError(f"{wid}: rank(G2) != t2={t2}")

    # 1. H1 B_{c,p}-self-orthogonal
    frob_pole = (p + 1) * rho1
    mons_frob_cnt = len(_cab_monomials(a, b, frob_pole))
    _check_twisted_orthogonality(
        F2, rows1, c_vec, p, wid, "frob_plotkin_ag H1",
        full_basis_rows=full_rows[:mons_frob_cnt] if frob_pole <= N + 2 * g - 2 else None,
    )
    # 2. G2 subset H1^{perp_Eucl}: sum_i lam_i f_a(P_i) f_b(P_i) == 0 for a < t1, b < t2
    cross_pole = rho1 + rho2
    mons_cross_cnt = len(_cab_monomials(a, b, cross_pole))
    _check_euclidean_cross_orthogonality(
        F2, rows1, rows2, lam_vec, wid,
        full_basis_rows=full_rows[:mons_cross_cnt] if cross_pole <= N + 2 * g - 2 else None,
    )
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_hermitian_plotkin_grs(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "N", "t1", "t2", "mod_poly", "S", "w", "p_poly",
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
    t1 = _require_int(wit["t1"], f"{wid}.t1")
    t2 = _require_int(wit["t2"], f"{wid}.t2")
    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    if not pure or n != 2 * N or t1 < 1 or t2 < 1 or t1 + t2 > N or k != 2 * N - 2 * (t1 + t2):
        raise ValueError(f"{wid}: invalid hermitian_plotkin_grs parameters")
    d_bound = min(2 * (t1 + 1), t2 + 1)
    if d > d_bound:
        raise ValueError(f"{wid}: d={d} > Plotkin bound {d_bound}")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    S_pts = _validate_grs_S_and_p_poly(F2, wit["S"], wit["p_poly"], N, t1, t2, wid)
    w_raw = wit["w"]
    if not isinstance(w_raw, list) or len(w_raw) != N:
        raise ValueError(f"{wid}: w must have length {N}")
    w_vec = []
    for idx, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}.w[{idx}]={wi} is not in F_{q}*")
        w_vec.append(wi)

    exps = sorted({a + q * b for a in range(t1) for b in range(t1)})
    inf_exp = (q + 1) * (t1 - 1)
    for mom in exps:
        acc = 0
        for x, wi in zip(S_pts, w_vec):
            if x == "inf":
                pw = 1 if mom == inf_exp else 0
            else:
                pw = F2.pow(x, mom)
            if pw:
                acc = F2.add(acc, F2.mul(wi, pw))
        if acc != 0:
            raise ValueError(f"{wid}: Hermitian GRS moment {mom} != 0 (got {acc})")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_hermitian_plotkin_ag(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
        "N", "a", "b", "t1", "t2", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "w", "lam",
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
    t1 = _require_int(wit["t1"], f"{wid}.t1")
    t2 = _require_int(wit["t2"], f"{wid}.t2")
    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    if not pure or n != 2 * N or t1 < 1 or t2 < 1 or t1 + t2 > N or k != 2 * N - 2 * (t1 + t2):
        raise ValueError(f"{wid}: invalid hermitian_plotkin_ag parameters")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    g, pts = _validate_cab_equation_and_points(
        F2, wit["eq_type"], a, b, wit["f_coeffs"], wit["y_terms"], wit["h_coeffs"], wit["pts"], N, wid
    )
    w_raw, lam_raw = wit["w"], wit["lam"]
    if not isinstance(w_raw, list) or len(w_raw) != N or not isinstance(lam_raw, list) or len(lam_raw) != N:
        raise ValueError(f"{wid}: w and lam must have length {N}")
    w_vec = []
    lam_vec = []
    for idx in range(N):
        wi = _require_int(w_raw[idx], f"{wid}.w[{idx}]")
        li = _require_int(lam_raw[idx], f"{wid}.lam[{idx}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}.w[{idx}]={wi} is not in F_{q}*")
        if not (1 <= li < Q):
            raise ValueError(f"{wid}.lam[{idx}]={li} out of [1, {Q})")
        w_vec.append(wi)
        lam_vec.append(li)

    d1, rho1 = compute_feng_rao_order_bound((a, b), g, t1)
    d2, rho2 = compute_feng_rao_order_bound((a, b), g, t2)
    d_bound = min(2 * d1, d2)
    if d > d_bound:
        raise ValueError(f"{wid}: d={d} > Hermitian Plotkin AG bound {d_bound} (d1={d1}, d2={d2})")

    max_pole = max((q + 1) * rho1, rho1 + rho2)
    full_rows = _eval_cab_rows(F2, a, b, max_pole, pts)
    rows1 = full_rows[:t1]
    rows2 = full_rows[:t2]
    if rho1 >= N and F2.rank(rows1) != t1:
        raise ValueError(f"{wid}: rank(H1) != t1={t1}")
    if rho2 >= N and F2.rank(rows2) != t2:
        raise ValueError(f"{wid}: rank(G2) != t2={t2}")

    herm_pole = (q + 1) * rho1
    mons_h_cnt = len(_cab_monomials(a, b, herm_pole))
    _check_twisted_orthogonality(
        F2, rows1, w_vec, q, wid, "hermitian_plotkin_ag H1",
        full_basis_rows=full_rows[:mons_h_cnt] if herm_pole <= N + 2 * g - 2 else None,
    )
    cross_pole = rho1 + rho2
    mons_c_cnt = len(_cab_monomials(a, b, cross_pole))
    _check_euclidean_cross_orthogonality(
        F2, rows1, rows2, lam_vec, wid,
        full_basis_rows=full_rows[:mons_c_cnt] if cross_pole <= N + 2 * g - 2 else None,
    )
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_plotkin_constacyclic(wit: dict[str, Any], blocks: int) -> dict[str, Any]:
    if blocks == 2:
        exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_base", "r", "Z_1", "Z_2", "cert1", "cert2"}
    else:
        exp_keys = {
            "id", "kind", "stage", "q", "n", "k", "d", "pure",
            "n_base", "r", "Z_1", "Z_2", "Z_3", "cert1", "cert2", "cert3",
        }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p, _ = _prime_power_factors(q)
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    n_base = _require_int(wit["n_base"], f"{wid}.n_base")
    r_tw = _require_int(wit["r"], f"{wid}.r")
    if blocks == 3 and q < 3:
        raise ValueError(f"{wid}: 3-block Hermitian Plotkin requires q >= 3")
    if not pure or n_base < 2 or n != blocks * n_base or math.gcd(n_base, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
        raise ValueError(f"{wid}: invalid plotkin_constacyclic_m{blocks} parameters")
    n_mod = r_tw * n_base
    Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw))
    Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw))
    neg_q_Z1 = {(-q * z) % n_mod for z in Z1}
    if Z1 & neg_q_Z1:
        raise ValueError(f"{wid}: H1 not Hermitian-SO (Z_1 cap (-q*Z_1) != empty)")
    if Z2 & neg_q_Z1:
        raise ValueError(f"{wid}: H2 not Hermitian-orthogonal to H1 (Z_2 cap (-q*Z_1) != empty)")
    d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_base, mult=q * q, step=r_tw)
    d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_base, mult=q * q, step=r_tw)

    if blocks == 2:
        exp_k = 2 * n_base - 2 * (len(Z1) + len(Z2))
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        if d > min(2 * d1, d2):
            raise ValueError(f"{wid}: d={d} > min(2*d1, d2)={min(2 * d1, d2)}")
    else:
        Z3 = _validate_defining_set(wit["Z_3"], f"{wid}.Z_3", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw))
        neg_q_Z2 = {(-q * z) % n_mod for z in Z2}
        if (Z3 & neg_q_Z1) or (Z3 & neg_q_Z2):
            raise ValueError(f"{wid}: H3 not Hermitian-orthogonal to H1, H2")
        d3 = verify_distance_cert(wit["cert3"], f"{wid}.cert3", zeros=Z3, n_len=n_base, mult=q * q, step=r_tw)
        exp_k = 3 * n_base - 2 * (len(Z1) + len(Z2) + len(Z3))
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        if d > min(3 * d1, 2 * d2, d3):
            raise ValueError(f"{wid}: d={d} > min(3*d1, 2*d2, d3)={min(3 * d1, 2 * d2, d3)}")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_qt_spectral_hermitian(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "ell", "r_tw", "m_blk", "mod_poly", "zeta", "rows",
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
    ell = _require_int(wit["ell"], f"{wid}.ell")
    r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
    m_blk = _require_int(wit["m_blk"], f"{wid}.m_blk")
    zeta = _require_int(wit["zeta"], f"{wid}.zeta")
    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    if not pure or ell < 2 or m_blk < 1 or n != ell * m_blk or r_tw < 1 or (q + 1) % r_tw != 0:
        raise ValueError(f"{wid}: invalid qt_spectral_hermitian parameters")
    if not (2 <= d <= MAX_QT_EXACT_D):
        raise ValueError(f"{wid}: d={d} outside [2, {MAX_QT_EXACT_D}]")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    n_mod = r_tw * ell
    if (Q - 1) % n_mod != 0 or not (1 <= zeta < Q):
        raise ValueError(f"{wid}: invalid n_mod={n_mod} or zeta={zeta}")
    # Verify exact multiplicative order of zeta is n_mod
    if F2.pow(zeta, n_mod) != 1:
        raise ValueError(f"{wid}: zeta^{n_mod} != 1")
    for pf in _prime_factors(n_mod):
        if F2.pow(zeta, n_mod // pf) == 1:
            raise ValueError(f"{wid}: zeta does not have exact order {n_mod}")

    raw_rows = wit["rows"]
    if not isinstance(raw_rows, list) or not raw_rows:
        raise ValueError(f"{wid}: rows must be a non-empty list")
    r_rows = len(raw_rows)
    if k != n - 2 * r_rows or k < 0:
        raise ValueError(f"{wid}: k={k} != n - 2*r = {n - 2 * r_rows}")

    H: list[list[int]] = []
    for ri, rspec in enumerate(raw_rows):
        if not isinstance(rspec, dict) or set(rspec.keys()) != {"j", "u"}:
            raise ValueError(f"{wid}.rows[{ri}]: expected {{'j', 'u'}}")
        jf = _require_int(rspec["j"], f"{wid}.rows[{ri}].j")
        if not (0 <= jf < n_mod) or jf % r_tw != 1 % r_tw:
            raise ValueError(f"{wid}.rows[{ri}].j={jf} invalid for r_tw={r_tw}, n_mod={n_mod}")
        raw_u = rspec["u"]
        if not isinstance(raw_u, list) or len(raw_u) != m_blk:
            raise ValueError(f"{wid}.rows[{ri}].u: expected length {m_blk}")
        u_vec = [_require_int(v, f"{wid}.rows[{ri}].u[{bi}]") for bi, v in enumerate(raw_u)]
        if any(not (0 <= v < Q) for v in u_vec):
            raise ValueError(f"{wid}.rows[{ri}].u: entry out of [0, {Q})")
        # Build row [u_b * zeta^{j * t} for b in 0..m_blk-1 for t in 0..ell-1]
        zj = F2.pow(zeta, jf)
        pows_t = [1] * ell
        for t in range(1, ell):
            pows_t[t] = F2.mul(pows_t[t - 1], zj)
        row_full: list[int] = []
        for b in range(m_blk):
            ub = u_vec[b]
            row_full.extend(F2.mul(ub, pt) for pt in pows_t)
        H.append(row_full)

    # 1. Exact Hermitian self-orthogonality H H^dagger == 0
    conj_tbl = [F2.pow(x, q) for x in range(Q)]
    mul_t = F2.mul_tbl
    add_t = F2.add_tbl
    if mul_t is None or add_t is None:
        raise ValueError(f"{wid}: qt_spectral_hermitian requires Q = q^2 <= 128, got {Q}")
    for i in range(r_rows):
        hi = H[i]
        for j in range(i, r_rows):
            hj = H[j]
            acc = 0
            for c in range(n):
                a_v, b_v = hi[c], hj[c]
                if a_v and b_v:
                    acc = add_t[acc][mul_t[a_v][conj_tbl[b_v]]]
            if acc != 0:
                raise ValueError(f"{wid}: H H^dagger != 0 at ({i}, {j})")

    # 2. Exact full row rank
    if F2.rank(H) != r_rows:
        raise ValueError(f"{wid}: rank(H) != {r_rows}")

    # 3. Exact distance proof via constacyclic orbit-reduced projective normalization
    # Because T_lambda scales each row i by zeta^{j_i} (and lambda = zeta^{ell} has |lambda|^2 = 1),
    # linear dependence of columns is invariant under simultaneous cyclic shift of every ell-block!
    # Therefore EVERY minimal dependent set of <= d - 1 columns has a constacyclic shift containing
    # column b * ell for some block b in {0, ..., m_blk - 1}.
    cols = [[H[ri][ci] for ri in range(r_rows)] for ci in range(n)]
    max_w = d - 1
    for b in range(m_blk):
        if not _proj_check_orbit_rep(F2, cols, r_rows, max_w, b * ell):
            raise ValueError(f"{wid}: found dependent column subset of weight <= {max_w} in block {b}")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_qt_poly_hermitian(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify exact-distance polynomial m-block quasi-twisted / constacyclic Hermitian-SO code."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "ell", "m_blk", "r_rows", "lam", "mod_poly", "g_polys",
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
    ell = _require_int(wit["ell"], f"{wid}.ell")
    m_blk = _require_int(wit["m_blk"], f"{wid}.m_blk")
    r_rows = _require_int(wit["r_rows"], f"{wid}.r_rows")
    lam = _require_int(wit["lam"], f"{wid}.lam")
    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    if not pure or ell < 2 or m_blk < 1 or n != ell * m_blk or r_rows < 1 or r_rows > ell:
        raise ValueError(f"{wid}: invalid qt_poly_hermitian parameters")
    if k != n - 2 * r_rows or k < 0 or not (2 <= d <= MAX_QT_EXACT_D):
        raise ValueError(f"{wid}: invalid k={k} or d={d}")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    if not (1 <= lam < Q) or F2.pow(lam, q + 1) != 1:
        raise ValueError(f"{wid}: lam={lam} must satisfy lam^(q+1) == 1 in F_{Q}*")

    raw_gp = wit["g_polys"]
    if not isinstance(raw_gp, list) or len(raw_gp) != m_blk:
        raise ValueError(f"{wid}: g_polys must have length {m_blk}")
    g_polys: list[list[int]] = []
    for bi, rp in enumerate(raw_gp):
        if not isinstance(rp, list) or len(rp) != ell:
            raise ValueError(f"{wid}.g_polys[{bi}]: expected length {ell}")
        pv = [_require_int(c, f"{wid}.g_polys[{bi}][{i}]") for i, c in enumerate(rp)]
        if any(not (0 <= c < Q) for c in pv):
            raise ValueError(f"{wid}.g_polys[{bi}]: coeff out of [0, {Q})")
        g_polys.append(pv)

    # Build full ell x (m_blk * ell) lambda-constacyclic shift matrix H_full
    H_full: list[list[int]] = []
    for s in range(ell):
        row: list[int] = []
        for pv in g_polys:
            blk_row = [0] * ell
            for j in range(ell):
                cj = pv[j]
                if not cj:
                    continue
                pos = j + s
                if pos >= ell:
                    blk_row[pos - ell] = F2.mul(lam, cj)
                else:
                    blk_row[pos] = cj
            row.extend(blk_row)
        H_full.append(row)

    # 1. Exact Hermitian self-orthogonality: since T_lambda is Hermitian-unitary (lam^{q+1} == 1),
    #    checking <H_full[0], H_full[s]>_H == 0 for all s in 0..ell-1 is equivalent to H_full H_full^dagger == 0!
    conj_tbl = [F2.pow(x, q) for x in range(Q)]
    mul_t = F2.mul_tbl
    add_t = F2.add_tbl
    if mul_t is None or add_t is None:
        raise ValueError(f"{wid}: qt_poly_hermitian requires Q = q^2 <= 128, got {Q}")
    h0 = H_full[0]
    for s in range(ell):
        hs = H_full[s]
        acc = 0
        for ci in range(n):
            a_v, b_v = h0[ci], hs[ci]
            if a_v and b_v:
                acc = add_t[acc][mul_t[a_v][conj_tbl[b_v]]]
        if acc != 0:
            raise ValueError(f"{wid}: H H^dagger != 0 at shift {s}")

    # 2. Extract exact RREF row basis of H_full and verify exact rank == r_rows
    A = [list(row) for row in H_full]
    rk = 0
    for col in range(n):
        piv = -1
        for r in range(rk, ell):
            if A[r][col]:
                piv = r
                break
        if piv < 0:
            continue
        if piv != rk:
            A[rk], A[piv] = A[piv], A[rk]
        inv_p = F2.inv(A[rk][col])
        row_rk = A[rk]
        if inv_p != 1:
            row_rk = [F2.mul(x, inv_p) for x in row_rk]
            A[rk] = row_rk
        for r in range(rk + 1, ell):
            fac = A[r][col]
            if fac:
                row_r = A[r]
                row_r[col] = 0
                for c in range(col + 1, n):
                    if row_rk[c]:
                        row_r[c] = F2.sub(row_r[c], F2.mul(fac, row_rk[c]))
        rk += 1
        if rk == ell:
            break
    if rk != r_rows:
        raise ValueError(f"{wid}: rank(H)={rk} != claimed r_rows={r_rows}")

    H_basis = A[:r_rows]
    cols = [[H_basis[ri][ci] for ri in range(r_rows)] for ci in range(n)]
    max_w = d - 1
    for b in range(m_blk):
        if not _proj_check_orbit_rep(F2, cols, r_rows, max_w, b * ell):
            raise ValueError(f"{wid}: found dependent column subset of weight <= {max_w} in block {b}")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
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


def _verify_parent_cell(
    cid: str,
    available_cells: dict[str, dict[str, Any]],
    ctx: str,
) -> tuple[int, int, int, int, int, str]:
    if not isinstance(cid, str) or cid not in available_cells:
        raise ValueError(f"{ctx}: parent cell {cid!r} has no verified premise")
    c = available_cells[cid]
    fam = str(c["lo_fam"])
    if fam not in VALID_STABILIZER_FAMILIES:
        raise ValueError(f"{ctx}: parent {cid} has non-stabilizer family {fam!r}")
    return (
        int(c["q"]),
        int(c["n"]),
        int(c["k"]),
        int(c["d_lo"]),
        _cell_pure_to_int(c),
        fam,
    )


def _verify_gqcc_rs(wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode", "n_in", "deltas", "outer_parents"}
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    if mode_claim not in ("pure", "degenerate"):
        raise ValueError(f"{wid}: invalid mode {mode_claim!r}")
    n_in = _require_int(wit["n_in"], f"{wid}.n_in")
    if q < 3 or not (2 <= n_in <= q - 1):
        raise ValueError(f"{wid}: gqcc_rs requires q >= 3 and 2 <= n_in <= q - 1")
    raw_deltas = wit["deltas"]
    if not isinstance(raw_deltas, list) or len(raw_deltas) < 2:
        raise ValueError(f"{wid}: deltas must have length >= 2")
    deltas = [_require_int(x, f"{wid}.deltas[{i}]") for i, x in enumerate(raw_deltas)]
    if any(x < 1 for x in deltas) or sum(deltas) != n_in:
        raise ValueError(f"{wid}: invalid deltas={deltas} for n_in={n_in}")
    ds: list[int] = []
    acc = 0
    for dlt in deltas:
        ds.append(acc + 1)
        acc += dlt

    outer_cids = wit["outer_parents"]
    if not isinstance(outer_cids, list) or len(outer_cids) != len(deltas):
        raise ValueError(f"{wid}: outer_parents length mismatch")
    N_val: int | None = None
    ks: list[int] = []
    d_outs: list[int] = []
    p_outs: list[int] = []
    all_fq_lin = True
    for j, (dlt, ocid) in enumerate(zip(deltas, outer_cids)):
        qo_exp = q ** dlt
        oq, on, ok, od, opt, ofam = _verify_parent_cell(ocid, available_cells, f"{wid}.outer[{j}]")
        if oq != qo_exp:
            raise ValueError(f"{wid}.outer[{j}]: q={oq} != {qo_exp}")
        if N_val is None:
            N_val = on
        elif on != N_val:
            raise ValueError(f"{wid}.outer[{j}]: N={on} != {N_val}")
        ks.append(ok)
        d_outs.append(od)
        p_outs.append(opt)
        if ofam not in FQ_LINEAR_FAMILIES and not _is_prime(oq):
            all_fq_lin = False

    if not (N_val is not None):
        raise ValueError("invalid certificate invariant")
    nt = N_val * n_in
    kt = sum(dlt * kj for dlt, kj in zip(deltas, ks))
    if n != nt or k != kt:
        raise ValueError(f"{wid}: (n,k)=({n},{k}) != ({nt},{kt})")

    j_pos = [j for j, kj in enumerate(ks) if kj >= 1]
    if not j_pos:
        d_bound = min(p_outs[j] * ds[j] for j in range(len(deltas)))
        pt_bound = d_bound
    else:
        max_j = max(j_pos)
        terms = [d_outs[j] * ds[j] for j in j_pos]
        for ell in range(max_j):
            if ks[ell] < N_val:
                terms.append(p_outs[ell] * ds[ell])
        d_bound = min(terms)
        pt_terms = [d_bound] + [p_outs[j] * ds[j] for j in range(len(deltas)) if ks[j] < N_val]
        pt_bound = min(pt_terms)

    if d > d_bound or d_bound > _quantum_singleton(nt, kt):
        raise ValueError(f"{wid}: d={d} > derived GQCC bound {d_bound}")
    if not (1 <= pt_claim <= min(pt_bound, d)):
        raise ValueError(f"{wid}: pure_to={pt_claim} exceeds derived {min(pt_bound, d)}")
    if mode_claim == "pure" and kt >= 1 and pt_claim < d:
        raise ValueError(f"{wid}: mode='pure' inconsistent with pure_to={pt_claim} < d={d}")
    if kt == 0 and (mode_claim != "pure" or pt_claim != d):
        raise ValueError(f"{wid}: k=0 requires mode='pure' and pure_to == d")
    fam = "fq_linear_stabilizer" if (_is_prime(q) or all_fq_lin) else "additive_stabilizer"
    return {
        "q": q, "n": nt, "k": kt, "d": d, "pure_to": pt_claim, "mode": mode_claim,
        "family": fam, "parents": list(outer_cids),
    }


def _verify_cx_lab_aux(wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]) -> dict[str, Any]:
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p, _ = _prime_power_factors(q)
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    sub = wit.get("submode")
    if sub != "hermitian":
        raise ValueError(f"{wid}: unsupported cx_lab_aux submode {sub!r}")
    exp_keys = {
        "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
        "n_0", "r", "Z_0", "cert0", "cert_clean", "aux_cell_id",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
    r_tw = _require_int(wit["r"], f"{wid}.r")
    if n_0 < 2 or math.gcd(n_0, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
        raise ValueError(f"{wid}: invalid n_0/r")
    n_mod = r_tw * n_0
    Z_0 = _validate_defining_set(wit["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw))
    ov = Z_0 & {(-q * z) % n_mod for z in Z_0}
    e = len(ov)
    if e < 1:
        raise ValueError(f"{wid}: require defect e >= 1")
    d0 = verify_distance_cert(wit["cert0"], f"{wid}.cert0", zeros=Z_0, n_len=n_0, mult=q * q, step=r_tw)
    Z_clean = Z_0 - ov
    if not Z_clean:
        if wit["cert_clean"] is not None:
            raise ValueError(f"{wid}: cert_clean must be null when Z_clean is empty")
        d_clean = 1
    else:
        d_clean = verify_distance_cert(wit["cert_clean"], f"{wid}.cert_clean", zeros=Z_clean, n_len=n_0, mult=q * q, step=r_tw)
    exp_k = n_0 - 2 * len(Z_0) + e
    aux_id = wit["aux_cell_id"]
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    if aux_id == "identity":
        if n != n_0 + e or exp_k < 0 or k != exp_k or d > min(d0, d_clean + 1):
            raise ValueError(f"{wid}: identity CX mismatch")
        if mode_claim != "pure" or pt_claim != d:
            raise ValueError(f"{wid}: identity CX must be pure with pure_to == d")
        return {
            "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
            "family": "fq_linear_stabilizer", "parents": [],
        }
    aq, na, ka, da, _, afam = _verify_parent_cell(aux_id, available_cells, f"{wid}.aux")
    if aq != q or ka < e:
        raise ValueError(f"{wid}: aux {aux_id} incompatible")
    if n != n_0 + na or exp_k < 1 or k != exp_k:
        raise ValueError(f"{wid}: non-identity CX requires k >= 1 and n == n_0 + n_a")
    if mode_claim != "degenerate" or pt_claim != 1:
        raise ValueError(f"{wid}: non-identity CX must be degenerate with pure_to=1")
    if d > min(d0, d_clean + da):
        raise ValueError(f"{wid}: d={d} > min(d0={d0}, d_clean+da={d_clean + da})")
    fq_lin = _is_prime(q) or (afam in FQ_LINEAR_FAMILIES)
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
        "family": "fq_linear_stabilizer" if fq_lin else "additive_stabilizer",
        "parents": [aux_id],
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
        raise ValueError(f"Invalid witness id: {wid!r}")
    kind = wit.get("kind")
    stage = _require_int(wit.get("stage"), f"{wid}.stage")
    if stage not in (1, 2):
        raise ValueError(f"{wid}: stage must be 1 or 2, got {stage}")

    q = _require_int(wit.get("q"), f"{wid}.q")
    n = _require_int(wit.get("n"), f"{wid}.n")
    k = _require_int(wit.get("k"), f"{wid}.k")
    d = _require_int(wit.get("d"), f"{wid}.d")
    _prime_power_factors(q)
    if n < 2 or not (0 <= k <= n) or not (2 <= d <= _quantum_singleton(n, k)):
        raise ValueError(f"{wid}: invalid (q,n,k,d)=({q},{n},{k},{d})")

    if kind in ("frob_pfaffian_ag", "frob_hybrid_ag"):
        if stage != 1:
            raise ValueError(f"{wid}: {kind} must have stage=1")
        return _verify_frob_ag_common(wit, kind)
    if kind == "frob_pfaffian_fiber_ag":
        if stage != 1:
            raise ValueError(f"{wid}: {kind} must have stage=1")
        return _verify_frob_pfaffian_fiber_ag(wit)
    if kind == "frob_plotkin_grs":
        if stage != 1:
            raise ValueError(f"{wid}: {kind} must have stage=1")
        return _verify_frob_plotkin_grs(wit)
    if kind == "frob_plotkin_ag":
        if stage != 1:
            raise ValueError(f"{wid}: {kind} must have stage=1")
        return _verify_frob_plotkin_ag(wit)
    if kind == "hermitian_plotkin_grs":
        if stage != 1:
            raise ValueError(f"{wid}: {kind} must have stage=1")
        return _verify_hermitian_plotkin_grs(wit)
    if kind == "hermitian_plotkin_ag":
        if stage != 1:
            raise ValueError(f"{wid}: {kind} must have stage=1")
        return _verify_hermitian_plotkin_ag(wit)
    if kind == "plotkin_constacyclic_m2":
        if stage != 1:
            raise ValueError(f"{wid}: {kind} must have stage=1")
        return _verify_plotkin_constacyclic(wit, 2)
    if kind == "plotkin_constacyclic_m3":
        if stage != 1:
            raise ValueError(f"{wid}: {kind} must have stage=1")
        return _verify_plotkin_constacyclic(wit, 3)
    if kind == "qt_spectral_hermitian":
        if stage != 1:
            raise ValueError(f"{wid}: {kind} must have stage=1")
        return _verify_qt_spectral_hermitian(wit)
    if kind == "qt_poly_hermitian":
        if stage != 1:
            raise ValueError(f"{wid}: {kind} must have stage=1")
        return _verify_qt_poly_hermitian(wit)

    avail = available_cells if available_cells is not None else {}
    if kind == "gqcc_rs":
        if stage != 2:
            raise ValueError(f"{wid}: {kind} must have stage=2")
        return _verify_gqcc_rs(wit, avail)
    if kind == "cx_lab_aux":
        if stage != 2:
            raise ValueError(f"{wid}: {kind} must have stage=2")
        return _verify_cx_lab_aux(wit, avail)

    raise ValueError(f"{wid}: unsupported witness kind {kind!r}")
