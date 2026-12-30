"""Exact stabilizer construction checks for w8 track3."""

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

WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")

MAX_FIELD_SIZE = 4096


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


def _fp_strip(poly: list[int], p: int) -> list[int]:
    out = [c % p for c in poly]
    while out and out[-1] == 0:
        out.pop()
    return out


def _fp_poly_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] = a[i] % p
    for i in range(len(b)):
        out[i] = (out[i] - b[i]) % p
    return _fp_strip(out, p)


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


def _fp_poly_mul_mod(a: list[int], b: list[int], mod_poly: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    prod = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    prod[i + j] = (prod[i + j] + ai * bj) % p
    return _fp_poly_mod(prod, mod_poly, p)


def _fp_poly_pow_mod(base: list[int], exp: int, mod_poly: list[int], p: int) -> list[int]:
    res = [1]
    b = _fp_poly_mod(base, mod_poly, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _fp_poly_mul_mod(res, b, mod_poly, p)
        e >>= 1
        if e:
            b = _fp_poly_mul_mod(b, b, mod_poly, p)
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
    """Exact Rabin irreducibility test for monic polynomial over F_p."""
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] != 1:
        return False
    if deg == 1:
        return True
    mp = list(mod_poly)
    x_poly = [0, 1]
    for r in _prime_factors(deg):
        xp = _fp_poly_pow_mod(x_poly, p ** (deg // r), mp, p)
        diff = _fp_poly_sub(xp, x_poly, p)
        if _fp_poly_gcd(diff, mp, p) != [1]:
            return False
    xp_full = _fp_poly_pow_mod(x_poly, p ** deg, mp, p)
    return _fp_poly_sub(xp_full, x_poly, p) == []


class ExactFiniteField:
    """Exact finite field F_{p^d} with log/exp and dense tables for size <= 256."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None) -> None:
        if not _is_prime(p):
            raise ValueError(f"Characteristic p={p} is not prime")
        self.p = p
        if mod_poly is None:
            self.deg = 1
            self.mod_poly: tuple[int, ...] = (0, 1)
        else:
            if not _is_irreducible_fp(mod_poly, p):
                raise ValueError(f"mod_poly {mod_poly} is not monic irreducible over F_{p}")
            self.deg = len(mod_poly) - 1
            self.mod_poly = mod_poly
        self.size = p ** self.deg
        if self.size > MAX_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds cap {MAX_FIELD_SIZE}")
        self.order = self.size - 1
        self._is_prime_field = (self.deg == 1)
        self._char2 = (p == 2)

        if self._is_prime_field:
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
            self.neg_tbl = [(-a) % p for a in range(p)]
        else:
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

        self.inv_tbl = [0] + [self.exp_tbl[self.order - self.log_tbl[a]] for a in range(1, self.size)]
        if self.size <= 256:
            self.add_tbl: list[list[int]] | None = [
                [self._add_slow(a, b) for b in range(self.size)] for a in range(self.size)
            ]
            self.sub_tbl: list[list[int]] | None = [
                [self._sub_slow(a, b) for b in range(self.size)] for a in range(self.size)
            ]
            self.mul_tbl: list[list[int]] | None = [
                [self._mul_slow(a, b) for b in range(self.size)] for a in range(self.size)
            ]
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

    def _add_slow(self, a: int, b: int) -> int:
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

    def _sub_slow(self, a: int, b: int) -> int:
        if self._is_prime_field:
            d = a - b
            return d + self.p if d < 0 else d
        if self._char2:
            return a ^ b
        return self._add_slow(a, self.neg_tbl[b])

    def _mul_slow(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]]

    def add(self, a: int, b: int) -> int:
        if self.add_tbl is not None:
            return self.add_tbl[a][b]
        return self._add_slow(a, b)

    def sub(self, a: int, b: int) -> int:
        if self.sub_tbl is not None:
            return self.sub_tbl[a][b]
        return self._sub_slow(a, b)

    def neg(self, a: int) -> int:
        return self.neg_tbl[a]

    def mul(self, a: int, b: int) -> int:
        if self.mul_tbl is not None:
            return self.mul_tbl[a][b]
        return self._mul_slow(a, b)

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Inverse of 0")
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.exp_tbl[(self.log_tbl[a] * e) % self.order]

    def eval_poly(self, coeffs: list[int], x: int) -> int:
        acc = 0
        for c in reversed(coeffs):
            acc = self.add(self.mul(acc, x), c)
        return acc

    def trace_fp(self, a: int) -> int:
        acc = 0
        cur = a
        for _ in range(self.deg):
            acc = self.add(acc, cur)
            cur = self.pow(cur, self.p)
        if not (0 <= acc < self.p):
            raise RuntimeError(f"Trace {acc} not in F_{self.p}")
        return acc

    def rank(self, mat: list[list[int]]) -> int:
        if not mat:
            return 0
        nrows = len(mat)
        ncols = len(mat[0])
        A = [list(r) for r in mat]
        rk = 0
        mt = self.mul_tbl
        st = self.sub_tbl
        it = self.inv_tbl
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
            inv_p = it[A[rk][col]]
            row_rk = A[rk]
            if inv_p != 1:
                if mt is not None:
                    m_inv = mt[inv_p]
                    for c in range(col, ncols):
                        if row_rk[c]:
                            row_rk[c] = m_inv[row_rk[c]]
                else:
                    for c in range(col, ncols):
                        if row_rk[c]:
                            row_rk[c] = self.mul(row_rk[c], inv_p)
            for r in range(rk + 1, nrows):
                fac = A[r][col]
                if fac:
                    row_r = A[r]
                    row_r[col] = 0
                    if mt is not None and st is not None:
                        m_fac = mt[fac]
                        for c in range(col + 1, ncols):
                            if row_rk[c]:
                                row_r[c] = st[row_r[c]][m_fac[row_rk[c]]]
                    else:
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


def _validate_mod_poly(raw: Any, p: int, deg: int, ctx: str) -> tuple[int, ...] | None:
    if deg == 1:
        if raw is not None and raw != [0, 1]:
            raise ValueError(f"{ctx}: degree-1 field requires mod_poly null or [0,1]")
        return None
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{ctx}: expected mod_poly of length {deg + 1}")
    coeffs = tuple(_require_int(c, f"{ctx}[{i}]") for i, c in enumerate(raw))
    if any(not (0 <= c < p) for c in coeffs) or coeffs[-1] != 1:
        raise ValueError(f"{ctx}: mod_poly must be monic over F_{p}")
    if not _is_irreducible_fp(coeffs, p):
        raise ValueError(f"{ctx}: mod_poly {coeffs} is reducible over F_{p}")
    return coeffs


def _fp_matrix_rank(mat: list[list[int]], p: int) -> int:
    if not mat:
        return 0
    nrows = len(mat)
    ncols = len(mat[0])
    A = [[x % p for x in r] for r in mat]
    rk = 0
    inv_t = [0] + [pow(a, p - 2, p) for a in range(1, p)]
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
        iv = inv_t[A[rk][col]]
        row_rk = A[rk]
        if iv != 1:
            for c in range(col, ncols):
                row_rk[c] = (row_rk[c] * iv) % p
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


@functools.lru_cache(maxsize=32)
def _frob_r1_rank_table(p: int, m: int, mod_poly: tuple[int, ...]) -> tuple[int, ...]:
    """Exact F_p-rank of B_c(u, v) = Tr_{F_{p^{2m}}/F_p}(c * (u*v^p - u^p*v)) for every c in F_{p^{2m}}."""
    F2 = _get_field(p, mod_poly)
    d = 2 * m
    Q = F2.size
    basis = [p ** i for i in range(d)]
    pows_p = [F2.pow(e, p) for e in basis]
    pair_diff = [
        [F2.sub(F2.mul(basis[i], pows_p[j]), F2.mul(pows_p[i], basis[j])) for j in range(d)]
        for i in range(d)
    ]
    traces = [F2.trace_fp(x) for x in range(Q)]
    ranks = [0] * Q
    for c in range(1, Q):
        gram = [[traces[F2.mul(c, pair_diff[i][j])] for j in range(d)] for i in range(d)]
        ranks[c] = _fp_matrix_rank(gram, p)
    return tuple(ranks)


def _fq_poly_strip(poly: list[int]) -> list[int]:
    out = list(poly)
    while out and out[-1] == 0:
        out.pop()
    return out


def _fq_poly_add(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    la, lb = len(a), len(b)
    n = max(la, lb)
    return _fq_poly_strip([F.add(a[i] if i < la else 0, b[i] if i < lb else 0) for i in range(n)])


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
    return tuple(v for v in range(limit + 1) if in_h[v]), tuple(in_h)


@functools.lru_cache(maxsize=4096)
def compute_feng_rao_order_bound(generators: tuple[int, ...], g: int, t: int) -> tuple[int, int]:
    """Compute exact Feng-Rao order bound d_ORD(t) and t-th pole order rho_{t-1} for semigroup <generators>."""
    if t < 1 or g < 0:
        raise ValueError(f"Invalid t={t}, g={g}")
    lim = max(4 * g + 4 * t + 24, 64)
    H, in_h = _semigroup_data(generators, lim)
    while len(H) <= t or H[t] + 2 * g + 2 > lim:
        lim *= 2
        H, in_h = _semigroup_data(generators, lim)
    gaps = sum(1 for v in range(2 * g + 1) if not in_h[v])
    if gaps != g:
        raise ValueError(f"Semigroup {generators} has {gaps} gaps != expected g={g}")
    rho_tm1 = H[t - 1]
    cutoff = H[t] + 2 * g
    best_nu = cutoff + 1
    for ell_idx in range(t, len(H)):
        m_val = H[ell_idx]
        if m_val > cutoff:
            break
        nu = 0
        for s_val in H:
            if s_val > m_val:
                break
            if in_h[m_val - s_val]:
                nu += 1
        if nu < best_nu:
            best_nu = nu
    return best_nu, rho_tm1


def _validate_poly_coeffs(raw: Any, F: ExactFiniteField, expected_deg: int, name: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != expected_deg + 1:
        raise ValueError(f"{name}: expected polynomial of length {expected_deg + 1}")
    out = [_require_int(c, f"{name}[{i}]") for i, c in enumerate(raw)]
    if any(not (0 <= c < F.size) for c in out) or out[-1] == 0:
        raise ValueError(f"{name}: invalid coeff or zero leading term (deg {expected_deg})")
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
    if not isinstance(raw, list) or len(raw) < 2:
        raise ValueError(f"{name}: y_terms must have >= 2 terms")
    allowed = {p ** j for j in range(s + 1)}
    seen: set[int] = set()
    terms: list[tuple[int, int]] = []
    for idx, pair in enumerate(raw):
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError(f"{name}[{idx}]: expected [exp, coeff]")
        ex = _require_int(pair[0], f"{name}[{idx}][0]")
        co = _require_int(pair[1], f"{name}[{idx}][1]")
        if ex not in allowed or ex in seen or not (1 <= co < F.size):
            raise ValueError(f"{name}[{idx}]: invalid/duplicate additive y-term")
        seen.add(ex)
        terms.append((ex, co))
    if 1 not in seen or a not in seen:
        raise ValueError(f"{name}: y_terms must include nonzero y^{a} and y^1 (for smoothness)")
    return terms


def _validate_cab_equation(
    F2: ExactFiniteField,
    eq_type: Any,
    a: int,
    b: int,
    f_raw: Any,
    y_terms_raw: Any,
    h_raw: Any,
    wid: str,
) -> tuple[int, list[int], list[tuple[int, int]], list[int]]:
    """Validate smooth C_{a,b} curve (kummer, additive, or char2_hyperelliptic)."""
    if eq_type not in CAB_EQ_TYPES:
        raise ValueError(f"{wid}: unsupported eq_type {eq_type!r}")
    if a < 2 or b < 2 or math.gcd(a, b) != 1:
        raise ValueError(f"{wid}: C_{{a,b}} requires a>=2, b>=2, gcd(a,b)==1")
    g = (a - 1) * (b - 1) // 2
    fc = _validate_poly_coeffs(f_raw, F2, b, f"{wid}.f_coeffs")
    yt: list[tuple[int, int]] = []
    hc: list[int] = []

    if eq_type == "kummer":
        if y_terms_raw is not None or h_raw is not None:
            raise ValueError(f"{wid}: kummer requires y_terms=null and h_coeffs=null")
        if a % F2.p == 0:
            raise ValueError(f"{wid}: kummer requires p={F2.p} not dividing a={a}")
        if not _fq_is_squarefree(F2, fc):
            raise ValueError(f"{wid}: kummer f_coeffs is NOT squarefree")
    elif eq_type == "additive":
        if h_raw is not None:
            raise ValueError(f"{wid}: additive requires h_coeffs=null")
        if b % F2.p == 0:
            raise ValueError(f"{wid}: additive requires p={F2.p} not dividing b={b}")
        yt = _validate_additive_y_terms(y_terms_raw, F2, a, f"{wid}.y_terms")
    else:  # char2_hyperelliptic
        if y_terms_raw is not None:
            raise ValueError(f"{wid}: char2_hyperelliptic requires y_terms=null")
        if F2.p != 2 or a != 2 or b % 2 != 1 or b < 3:
            raise ValueError(f"{wid}: char2_hyperelliptic requires p=2, a=2, odd b>=3")
        if not isinstance(h_raw, list) or not (1 <= len(h_raw) <= g + 1):
            raise ValueError(f"{wid}: h_coeffs invalid length")
        hc = _fq_poly_strip([_require_int(c, f"{wid}.h_coeffs[{i}]") for i, c in enumerate(h_raw)])
        if not hc or any(not (0 <= c < F2.size) for c in hc):
            raise ValueError(f"{wid}: invalid h_coeffs")
        hp = _fq_poly_deriv(F2, hc)
        fp = _fq_poly_deriv(F2, fc)
        disc = _fq_poly_add(
            F2,
            _fq_poly_mul(F2, _fq_poly_mul(F2, hp, hp), fc),
            _fq_poly_mul(F2, fp, fp),
        )
        if len(_fq_poly_gcd(F2, hc, disc)) != 1:
            raise ValueError(f"{wid}: char2_hyperelliptic curve is SINGULAR")

    return g, fc, yt, hc


def _check_point_on_cab(
    F2: ExactFiniteField,
    eq_type: str,
    a: int,
    x: int,
    y: int,
    fc: list[int],
    yt: list[tuple[int, int]],
    hc: list[int],
) -> bool:
    rhs = F2.eval_poly(fc, x)
    if eq_type == "kummer":
        lhs = F2.pow(y, a)
    elif eq_type == "additive":
        lhs = 0
        for ex, co in yt:
            lhs = F2.add(lhs, F2.mul(co, F2.pow(y, ex)))
    else:
        hx = F2.eval_poly(hc, x)
        lhs = F2.add(F2.mul(y, y), F2.mul(hx, y))
    return lhs == rhs


def _cab_monomials_up_to(a: int, b: int, max_pole: int) -> list[tuple[int, int, int]]:
    """Return all (i, j, a*i + b*j) with 0 <= j < a and a*i + b*j <= max_pole, sorted by pole order."""
    mons: list[tuple[int, int, int]] = []
    for j in range(a):
        bj = b * j
        if bj > max_pole:
            break
        max_i = (max_pole - bj) // a
        for i in range(max_i + 1):
            mons.append((i, j, a * i + bj))
    mons.sort(key=lambda item: item[2])
    return mons


def _eval_cab_rows(
    F2: ExactFiniteField, a: int, b: int, max_pole: int, pts: list[tuple[int, int]]
) -> list[list[int]]:
    mons = _cab_monomials_up_to(a, b, max_pole)
    n_pts = len(pts)
    max_i = max((i for i, _, _ in mons), default=0)
    x_pows = [[1] * n_pts for _ in range(max_i + 1)]
    for i in range(1, max_i + 1):
        prev = x_pows[i - 1]
        x_pows[i] = [F2.mul(prev[idx], pts[idx][0]) for idx in range(n_pts)]
    y_pows = [[1] * n_pts for _ in range(a)]
    for j in range(1, a):
        prev = y_pows[j - 1]
        y_pows[j] = [F2.mul(prev[idx], pts[idx][1]) for idx in range(n_pts)]
    return [
        [F2.mul(x_pows[i][idx], y_pows[j][idx]) for idx in range(n_pts)]
        for i, j, _ in mons
    ]


def _check_twisted_orthogonality(
    F2: ExactFiniteField,
    eval_rows: list[list[int]],
    weights: list[int],
    twist_exp: int,
    wid: str,
    label: str,
    *,
    hermitian_sym: bool = False,
) -> None:
    """Directly verify sum_j weights[j] * row_r[j] * row_s[j]^{twist_exp} == 0 for ALL r, s.

    When ``hermitian_sym=True`` (used ONLY when twist_exp == q and every weight lies in F_q^*),
    G_{s,r} == G_{r,s}^q so verifying 0 <= r <= s < t is mathematically equivalent to all pairs.
    """
    t = len(eval_rows)
    n = len(weights)
    pow_tw = [F2.pow(v, twist_exp) for v in range(F2.size)]
    tw_rows = [[pow_tw[v] for v in row] for row in eval_rows]
    mt = F2.mul_tbl
    at = F2.add_tbl
    if mt is not None and at is not None:
        for r in range(t):
            rr = eval_rows[r]
            c_rr = [mt[weights[j]][rr[j]] for j in range(n)]
            s_start = r if hermitian_sym else 0
            for s in range(s_start, t):
                acc = 0
                for a_v, b_v in zip(c_rr, tw_rows[s]):
                    acc = at[acc][mt[a_v][b_v]]
                if acc != 0:
                    raise ValueError(f"{wid}: {label} orthogonality failed at ({r}, {s}) (got {acc})")
    else:
        for r in range(t):
            rr = eval_rows[r]
            c_rr = [F2.mul(weights[j], rr[j]) if rr[j] else 0 for j in range(n)]
            s_start = r if hermitian_sym else 0
            for s in range(s_start, t):
                acc = 0
                for a_v, b_v in zip(c_rr, tw_rows[s]):
                    if a_v and b_v:
                        acc = F2.add(acc, F2.mul(a_v, b_v))
                if acc != 0:
                    raise ValueError(f"{wid}: {label} orthogonality failed at ({r}, {s}) (got {acc})")


def _validate_proj_pts_and_P(
    F2: ExactFiniteField,
    eq_type: str,
    a: int,
    b: int,
    M: int,
    t: int,
    n: int,
    fc: list[int],
    yt: list[tuple[int, int]],
    hc: list[int],
    raw_P: Any,
    raw_pts: Any,
    wid: str,
) -> list[list[int]]:
    """Validate projective points + root-free pole-order-M divisor poly P(x, y); return t x n eval matrix."""
    Q = F2.size
    mons = _cab_monomials_up_to(a, b, M)
    if len(mons) != t or mons[-1][2] != M:
        raise ValueError(f"{wid}: monomial basis mismatch for M={M}, t={t}")

    if not isinstance(raw_P, list) or len(raw_P) != len(mons):
        raise ValueError(f"{wid}: P_coeffs length mismatch (expected {len(mons)})")
    P_coeffs = [_require_int(c, f"{wid}.P_coeffs[{i}]") for i, c in enumerate(raw_P)]
    if any(not (0 <= c < Q) for c in P_coeffs) or P_coeffs[-1] == 0:
        raise ValueError(f"{wid}: P_coeffs invalid or top pole-order-{M} coeff is zero")
    inv_top_P = F2.inv(P_coeffs[-1])

    if not isinstance(raw_pts, list) or len(raw_pts) != n:
        raise ValueError(f"{wid}: pts must have length n={n}")
    pts_clean: list[tuple[int, int] | str] = []
    seen_pts: set[Any] = set()
    for idx, pt in enumerate(raw_pts):
        if pt == "inf":
            if "inf" in seen_pts:
                raise ValueError(f"{wid}: duplicate 'inf' in pts")
            seen_pts.add("inf")
            pts_clean.append("inf")
        else:
            if not isinstance(pt, list) or len(pt) != 2:
                raise ValueError(f"{wid}: pts[{idx}] must be [x, y] or 'inf'")
            xv = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
            yv = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
            if not (0 <= xv < Q and 0 <= yv < Q):
                raise ValueError(f"{wid}: pts[{idx}] out of F_{Q}")
            if not _check_point_on_cab(F2, eq_type, a, xv, yv, fc, yt, hc):
                raise ValueError(f"{wid}: pts[{idx}]=({xv},{yv}) not on curve")
            key = (xv, yv)
            if key in seen_pts:
                raise ValueError(f"{wid}: duplicate point {key}")
            seen_pts.add(key)
            pts_clean.append(key)

    # Precompute powers on affine points for fast exact P(Q) & evaluation matrix construction
    max_i = max((i for i, _, _ in mons), default=0)
    x_pows: list[list[int]] = [[1] * n for _ in range(max_i + 1)]
    y_pows: list[list[int]] = [[1] * n for _ in range(a)]
    for idx, pt in enumerate(pts_clean):
        if pt == "inf":
            continue
        xv, yv = pt
        for i in range(1, max_i + 1):
            x_pows[i][idx] = F2.mul(x_pows[i - 1][idx], xv)
        for j in range(1, a):
            y_pows[j][idx] = F2.mul(y_pows[j - 1][idx], yv)

    inv_P_at_pt: list[int] = []
    for idx, pt in enumerate(pts_clean):
        if pt == "inf":
            inv_P_at_pt.append(0)
        else:
            pval = 0
            for (i_e, j_e, _), pc in zip(mons, P_coeffs):
                if pc:
                    pval = F2.add(pval, F2.mul(pc, F2.mul(x_pows[i_e][idx], y_pows[j_e][idx])))
            if pval == 0:
                raise ValueError(f"{wid}: P vanishes at pts[{idx}]={pt}")
            inv_P_at_pt.append(F2.inv(pval))

    eval_rows: list[list[int]] = []
    for i_e, j_e, po in mons:
        xp = x_pows[i_e]
        yp = y_pows[j_e]
        inf_val = inv_top_P if po == M else 0
        row = [
            inf_val if pts_clean[idx] == "inf"
            else F2.mul(F2.mul(xp[idx], yp[idx]), inv_P_at_pt[idx])
            for idx in range(n)
        ]
        eval_rows.append(row)
    return eval_rows


def _verify_frob_proj_common(wit: dict[str, Any], kind: str) -> dict[str, Any]:
    """Verify projective smooth C_{a,b} Frobenius-Pfaffian AG code (pure or hybrid)."""
    exp_keys = {
        "id", "kind", "stage", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
        "a", "b", "M", "t", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "P_coeffs", "pts", "c",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    a = _require_int(wit["a"], f"{wid}.a")
    b = _require_int(wit["b"], f"{wid}.b")
    M = _require_int(wit["M"], f"{wid}.M")
    t = _require_int(wit["t"], f"{wid}.t")
    if not _is_prime(p) or m < 2 or q != p ** m or t < 1:
        raise ValueError(f"{wid}: {kind} requires composite q = p^m (m >= 2) and t >= 1")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    eq_type = wit["eq_type"]
    g, fc, yt, hc = _validate_cab_equation(
        F2, eq_type, a, b, wit["f_coeffs"], wit["y_terms"], wit["h_coeffs"], wid
    )

    if M < 2 * g or n <= M:
        raise ValueError(f"{wid}: require 2g={2 * g} <= M={M} < n={n}")
    if t != M + 1 - g:
        raise ValueError(f"{wid}: t={t} != M + 1 - g = {M + 1 - g}")
    d_gop = M - 2 * g + 2
    if d > d_gop:
        raise ValueError(f"{wid}: claimed d={d} > Goppa bound {d_gop}")

    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    raw_c = wit["c"]
    if not isinstance(raw_c, list) or len(raw_c) != n:
        raise ValueError(f"{wid}: c must have length n={n}")
    c_vec: list[int] = []
    for idx, ci_raw in enumerate(raw_c):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q):
            raise ValueError(f"{wid}: c[{idx}]={ci} out of [1, {Q})")
        c_vec.append(ci)

    if kind == "frob_pfaffian_ag_proj":
        if not pure or k != n - 2 * t or k < 0:
            raise ValueError(f"{wid}: frob_pfaffian_ag_proj requires pure=true and k = n - 2t >= 0")
        for idx, ci in enumerate(c_vec):
            if rank_tbl[ci] != full_rk:
                raise ValueError(f"{wid}: site {idx} c={ci} fails full rank {full_rk} (got {rank_tbl[ci]})")
        pt_out = d
        mode_out = "pure"
    else:
        if pure or k != n - 2 * t - 1 or k < 1:
            raise ValueError(f"{wid}: frob_hybrid_ag_proj strictly requires pure=false and k = n - 2t - 1 >= 1")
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

    eval_rows = _validate_proj_pts_and_P(
        F2, eq_type, a, b, M, t, n, fc, yt, hc, wit["P_coeffs"], wit["pts"], wid
    )
    _check_twisted_orthogonality(F2, eval_rows, c_vec, p, wid, kind)
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": pt_out, "mode": mode_out,
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_frob_aff_common(wit: dict[str, Any], kind: str) -> dict[str, Any]:
    """Verify affine smooth C_{a,b} Frobenius-Pfaffian AG code (pure or hybrid, exact Feng-Rao)."""
    exp_keys = {
        "id", "kind", "stage", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
        "a", "b", "t", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "c",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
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
    if not _is_prime(p) or m < 2 or q != p ** m or t < 1:
        raise ValueError(f"{wid}: invalid {kind} params")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    eq_type = wit["eq_type"]
    g, fc, yt, hc = _validate_cab_equation(
        F2, eq_type, a, b, wit["f_coeffs"], wit["y_terms"], wit["h_coeffs"], wid
    )

    raw_pts = wit["pts"]
    if not isinstance(raw_pts, list) or len(raw_pts) != n:
        raise ValueError(f"{wid}: pts must have length n={n}")
    pts: list[tuple[int, int]] = []
    seen_pts: set[tuple[int, int]] = set()
    for idx, pt in enumerate(raw_pts):
        if not isinstance(pt, list) or len(pt) != 2:
            raise ValueError(f"{wid}: affine pts[{idx}] must be [x, y]")
        xv = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
        yv = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
        if not (0 <= xv < Q and 0 <= yv < Q):
            raise ValueError(f"{wid}: pts[{idx}] out of F_{Q}")
        if not _check_point_on_cab(F2, eq_type, a, xv, yv, fc, yt, hc):
            raise ValueError(f"{wid}: pts[{idx}]=({xv},{yv}) not on curve")
        key = (xv, yv)
        if key in seen_pts:
            raise ValueError(f"{wid}: duplicate point {key}")
        seen_pts.add(key)
        pts.append(key)

    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    raw_c = wit["c"]
    if not isinstance(raw_c, list) or len(raw_c) != n:
        raise ValueError(f"{wid}: c must have length n={n}")
    c_vec: list[int] = []
    for idx, ci_raw in enumerate(raw_c):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q):
            raise ValueError(f"{wid}: c[{idx}]={ci} out of [1, {Q})")
        c_vec.append(ci)

    if kind == "frob_pfaffian_ag":
        if not pure or k != n - 2 * t or k < 0:
            raise ValueError(f"{wid}: frob_pfaffian_ag requires pure=true and k = n - 2t >= 0")
        for idx, ci in enumerate(c_vec):
            if rank_tbl[ci] != full_rk:
                raise ValueError(f"{wid}: site {idx} rank={rank_tbl[ci]} != {full_rk}")
        pt_out = d
        mode_out = "pure"
    else:
        if pure or k != n - 2 * t - 1 or k < 1:
            raise ValueError(f"{wid}: frob_hybrid_ag strictly requires pure=false and k = n - 2t - 1 >= 1")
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
    eval_t = _eval_cab_rows(F2, a, b, rho_tm1, pts)
    if len(eval_t) != t:
        raise ValueError(f"{wid}: internal eval_t len {len(eval_t)} != t={t}")
    if rho_tm1 >= n and F2.rank(eval_t) != t:
        raise ValueError(f"{wid}: evaluation matrix rank != t={t}")
    _check_twisted_orthogonality(F2, eval_t, c_vec, p, wid, kind)
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": pt_out, "mode": mode_out,
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_rains_puncture_ag_herm(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify projective or affine smooth C_{a,b} Hermitian AG Rains Puncture Code -> pure fq2_hermitian."""
    exp_keys = {
        "id", "kind", "stage", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
        "a", "b", "M", "t", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "P_coeffs", "pts", "w",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    a = _require_int(wit["a"], f"{wid}.a")
    b = _require_int(wit["b"], f"{wid}.b")
    M = _require_int(wit["M"], f"{wid}.M")
    t = _require_int(wit["t"], f"{wid}.t")
    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid (q,p,m)")
    if not pure or t < 1 or k != n - 2 * t or k < 0:
        raise ValueError(f"{wid}: invalid (n,k,t,pure)")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    eq_type = wit["eq_type"]
    g, fc, yt, hc = _validate_cab_equation(
        F2, eq_type, a, b, wit["f_coeffs"], wit["y_terms"], wit["h_coeffs"], wid
    )

    raw_w = wit["w"]
    if not isinstance(raw_w, list) or len(raw_w) != n:
        raise ValueError(f"{wid}: w must have length n={n}")
    w_vec: list[int] = []
    for idx, wj_raw in enumerate(raw_w):
        wj = _require_int(wj_raw, f"{wid}.w[{idx}]")
        if not (1 <= wj < Q) or F2.pow(wj, q) != wj:
            raise ValueError(f"{wid}: w[{idx}]={wj} is not in F_{q}^*")
        w_vec.append(wj)

    raw_P = wit["P_coeffs"]
    raw_pts = wit["pts"]
    if raw_P is None:
        if not isinstance(raw_pts, list) or len(raw_pts) != n:
            raise ValueError(f"{wid}: pts must have length n={n}")
        pts_aff: list[tuple[int, int]] = []
        seen_aff: set[tuple[int, int]] = set()
        for idx, pt in enumerate(raw_pts):
            if not isinstance(pt, list) or len(pt) != 2:
                raise ValueError(f"{wid}: affine mode forbids 'inf' at pts[{idx}]")
            xv = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
            yv = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
            if not (0 <= xv < Q and 0 <= yv < Q) or not _check_point_on_cab(F2, eq_type, a, xv, yv, fc, yt, hc):
                raise ValueError(f"{wid}: pts[{idx}] not on curve")
            key = (xv, yv)
            if key in seen_aff:
                raise ValueError(f"{wid}: duplicate point {key}")
            seen_aff.add(key)
            pts_aff.append(key)
        d_ord, rho_tm1 = compute_feng_rao_order_bound((a, b), g, t)
        if M != rho_tm1 or d > d_ord:
            raise ValueError(f"{wid}: affine M={M}!=rho={rho_tm1} or d={d}>d_ord={d_ord}")
        eval_rows = _eval_cab_rows(F2, a, b, rho_tm1, pts_aff)
        if rho_tm1 >= n and F2.rank(eval_rows) != t:
            raise ValueError(f"{wid}: affine eval rank != t={t}")
    else:
        if M < 2 * g or n <= M or t != M + 1 - g:
            raise ValueError(f"{wid}: projective mode requires 2g={2 * g} <= M={M} < n={n} and t=M+1-g")
        d_gop = M - 2 * g + 2
        if d > d_gop:
            raise ValueError(f"{wid}: claimed d={d} > Goppa bound {d_gop}")
        eval_rows = _validate_proj_pts_and_P(
            F2, eq_type, a, b, M, t, n, fc, yt, hc, raw_P, raw_pts, wid
        )

    _check_twisted_orthogonality(F2, eval_rows, w_vec, q, wid, "rains_puncture_ag_herm", hermitian_sym=True)
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _cell_pure_to_int(cell: dict[str, Any]) -> int:
    d_lo = int(cell["d_lo"])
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


def _verify_basis_expand(
    wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    """Verify exact F_{q^r} -> F_q symplectic basis expansion (valid for all stabilizers when q prime)."""
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode", "r_exp", "parent_cell_id"}
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    r_exp = _require_int(wit["r_exp"], f"{wid}.r_exp")
    if r_exp < 2:
        raise ValueError(f"{wid}: r_exp must be >= 2")
    pcid = wit["parent_cell_id"]
    pq, pn, pk, pd, ppt, pfam = _verify_parent_cell(pcid, available_cells, f"{wid}.parent")
    if pq != q ** r_exp:
        raise ValueError(f"{wid}: parent q={pq} != q^{r_exp}={q ** r_exp}")
    if not _is_prime(q) and pfam not in FQ_LINEAR_FAMILIES:
        raise ValueError(f"{wid}: composite q={q} basis_expand requires F_{{q^r}}-linear parent")
    if n != r_exp * pn or k != r_exp * pk or d > pd:
        raise ValueError(f"{wid}: parameter mismatch for basis_expand")
    if not (1 <= pt_claim <= min(ppt, d)):
        raise ValueError(f"{wid}: pure_to={pt_claim} exceeds parent pure_to={ppt}")
    if mode_claim not in ("pure", "degenerate"):
        raise ValueError(f"{wid}: invalid mode {mode_claim!r}")
    if mode_claim == "pure" and pt_claim < d:
        raise ValueError(f"{wid}: mode='pure' inconsistent with pure_to={pt_claim} < d={d}")
    if k == 0 and (mode_claim != "pure" or pt_claim != d):
        raise ValueError(f"{wid}: k=0 requires mode='pure' and pure_to == d")
    if pfam == "css":
        out_fam = "css"
    elif _is_prime(q) or pfam in FQ_LINEAR_FAMILIES:
        out_fam = "fq_linear_stabilizer"
    else:
        out_fam = "additive_stabilizer"
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": pt_claim, "mode": mode_claim,
        "family": out_fam, "parents": [pcid],
    }


def _verify_bundled_concat_stage2(
    wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    """Verify exact vertical tower or same-q single/bundled concatenation."""
    exp_keys = {
        "id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode",
        "m_tower", "r_bundle", "outer_cell_id", "inner_cell_id",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    m_tower = _require_int(wit["m_tower"], f"{wid}.m_tower")
    r_bundle = _require_int(wit["r_bundle"], f"{wid}.r_bundle")
    if m_tower < 1 or r_bundle < 1:
        raise ValueError(f"{wid}: invalid m_tower/r_bundle")
    outer_cid = wit["outer_cell_id"]
    inner_cid = wit["inner_cell_id"]
    oq, on, ok, od, _, ofam = _verify_parent_cell(outer_cid, available_cells, f"{wid}.outer")
    iq, in_n, in_k, in_d, in_pt, ifam = _verify_parent_cell(inner_cid, available_cells, f"{wid}.inner")
    if iq != q or oq != q ** m_tower:
        raise ValueError(f"{wid}: alphabet mismatch outer q={oq}, inner q={iq}, m={m_tower}")
    if ok < 1 or on % r_bundle != 0 or in_k != r_bundle * m_tower or in_n <= in_k or in_d < 2:
        raise ValueError(f"{wid}: invalid concat params")
    blocks = on // r_bundle
    d_blk = (od + r_bundle - 1) // r_bundle
    d_bound = d_blk * in_d
    if n != blocks * in_n or k != ok * m_tower or d > d_bound:
        raise ValueError(f"{wid}: derived parameter mismatch")
    if mode_claim != "degenerate":
        raise ValueError(f"{wid}: bundled_concat_stage2 must have mode='degenerate'")
    pt_max = min(in_pt, d) if r_bundle == 1 else 1
    if not (1 <= pt_claim <= pt_max):
        raise ValueError(f"{wid}: pure_to={pt_claim} > {pt_max}")
    fq_lin = _is_prime(q) or (
        (ofam in FQ_LINEAR_FAMILIES or _is_prime(oq)) and (ifam in FQ_LINEAR_FAMILIES)
    )
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": pt_claim, "mode": "degenerate",
        "family": "fq_linear_stabilizer" if fq_lin else "additive_stabilizer",
        "parents": [outer_cid, inner_cid],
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
    if q not in TARGET_HORIZON_BY_Q:
        raise ValueError(f"{wid}: unsupported alphabet q={q}")
    if not (1 <= n <= TARGET_HORIZON_BY_Q[q]) or not (0 <= k <= n):
        raise ValueError(f"{wid}: (n,k)=({n},{k}) outside horizon for q={q}")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [1, d_S={d_s}]")

    if stage == 1:
        if kind in ("frob_pfaffian_ag_proj", "frob_hybrid_ag_proj"):
            return _verify_frob_proj_common(wit, str(kind))
        if kind in ("frob_pfaffian_ag", "frob_hybrid_ag"):
            return _verify_frob_aff_common(wit, str(kind))
        if kind == "rains_puncture_ag_herm":
            return _verify_rains_puncture_ag_herm(wit)
        raise ValueError(f"{wid}: unknown stage-1 witness kind {kind!r}")

    if available_cells is None:
        raise ValueError(f"{wid}: stage-2 witness requires available_cells")
    if kind == "basis_expand":
        return _verify_basis_expand(wit, available_cells)
    if kind == "bundled_concat_stage2":
        return _verify_bundled_concat_stage2(wit, available_cells)
    raise ValueError(f"{wid}: unknown stage-2 witness kind {kind!r}")
