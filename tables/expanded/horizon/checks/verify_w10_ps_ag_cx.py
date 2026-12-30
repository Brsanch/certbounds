"""Exact lower certificate verification for w10 ps ag cx."""
from __future__ import annotations

import functools
import math
from operator import mul as _op_mul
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
PS_AG_CX_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "q",
    "p",
    "m",
    "r",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "curve_type",
    "a",
    "b",
    "tv0",
    "tv1",
    "d0",
    "d1",
    "c",
    "mod_poly",
    "f_coeffs",
    "y_terms",
    "e1",
    "e2",
    "supp",
    "mu_sub",
    "aux_cell_id",
})
BASIS_EXPAND_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "q",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "r_exp",
    "parent_cell_id",
})
WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")
MAX_FIELD_SIZE = 4096


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name}: expected strict int, got {type(val).__name__}")
    return int(val)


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


def _parity_int(x: int) -> int:
    """Python 3.9+ safe bit parity without int.bit_count()."""
    return bin(x).count("1") & 1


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


@functools.lru_cache(maxsize=256)
def _is_irreducible_fp(mod_poly: tuple[int, ...], p: int) -> bool:
    if not _is_prime(p):
        return False
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] % p != 1:
        return False
    if deg == 1:
        return True
    mp = [c % p for c in mod_poly]
    x_poly = [0, 1]
    for pf in _prime_factors(deg):
        xp = _fp_poly_pow_mod(x_poly, p ** (deg // pf), mp, p)
        diff = _fp_poly_sub(xp, x_poly, p)
        if _fp_poly_gcd(diff, mp, p) != [1]:
            return False
    xp_full = _fp_poly_pow_mod(x_poly, p ** deg, mp, p)
    return _fp_poly_sub(xp_full, x_poly, p) == []


def _validate_mod_poly(raw: Any, p: int, deg: int, ctx: str) -> tuple[int, ...]:
    if deg < 2:
        raise ValueError(f"{ctx}: extension field degree must be >= 2, got {deg}")
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{ctx}: expected mod_poly of length {deg + 1}")
    coeffs = tuple(_require_int(c, f"{ctx}[{i}]") for i, c in enumerate(raw))
    if any(not (0 <= c < p) for c in coeffs) or coeffs[-1] != 1:
        raise ValueError(f"{ctx}: mod_poly must be monic over F_{p}")
    if not _is_irreducible_fp(coeffs, p):
        raise ValueError(f"{ctx}: mod_poly {list(coeffs)} is reducible over F_{p}")
    return coeffs


class ExactFiniteField:
    """Exact finite field F_{p^d} represented as integers 0..p^d - 1 (base-p poly repr)."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None = None) -> None:
        if not _is_prime(p):
            raise ValueError(f"Characteristic p={p} is not prime")
        self.p = p
        if mod_poly is None:
            self.deg = 1
            self.mod_poly: tuple[int, ...] | None = None
        else:
            if not _is_irreducible_fp(mod_poly, p):
                raise ValueError(f"mod_poly {mod_poly} is not monic irreducible over F_{p}")
            self.deg = len(mod_poly) - 1
            self.mod_poly = mod_poly
        self.size = p ** self.deg
        if self.size > MAX_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}")

        pows = [p ** i for i in range(self.deg)]
        self._pows = pows
        self._to_vec: list[tuple[int, ...]] = [
            tuple((x // pows[i]) % p for i in range(self.deg)) for x in range(self.size)
        ]

        self._add_tbl: list[list[int]] = []
        self._sub_tbl: list[list[int]] = []
        if self.deg == 1:
            self._add_tbl = [[(a + b) % p for b in range(p)] for a in range(p)]
            self._sub_tbl = [[(a - b) % p for b in range(p)] for a in range(p)]
            self._neg_tbl = [(-a) % p for a in range(p)]
        else:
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


@functools.lru_cache(maxsize=64)
def _get_field(p: int, mod_poly: tuple[int, ...] | None) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


class SubfieldContext:
    """Canonical F_q subfield & F_q-linear coordinate isomorphism pi: K = F_{q^r} -> F_q^r."""

    def __init__(self, p: int, m: int, r: int, mod_poly: tuple[int, ...]) -> None:
        self.p = p
        self.m = m
        self.q = p ** m
        self.r = r
        self.K = _get_field(p, mod_poly)
        Q = self.K.size
        q = self.q
        if Q != q ** r:
            raise ValueError(f"Field size {Q} != q^r = {q}^{r}")

        fq_raw = [x for x in range(Q) if self.K.pow(x, q) == x]
        if len(fq_raw) != q:
            raise RuntimeError(f"Subfield F_{q} size mismatch: got {len(fq_raw)}")

        if q == 4:
            w = next(x for x in fq_raw if x not in (0, 1))
            wp1 = self.K.add(w, 1)
            if self.K.add(self.K.mul(w, w), wp1) != 0:
                raise RuntimeError("F_4 primitive element failed w^2 + w + 1 == 0")
            fq_elems = [0, 1, w, wp1]
        elif m == 1:
            if fq_raw != list(range(p)):
                raise RuntimeError(f"Prime subfield F_{p} mismatch: {fq_raw}")
            fq_elems = list(range(p))
        else:
            fq_elems = sorted(fq_raw)

        self.fq_elems: tuple[int, ...] = tuple(fq_elems)
        self.fq_idx: dict[int, int] = {x: i for i, x in enumerate(fq_elems)}

        self.add_q = [[self.fq_idx[self.K.add(fq_elems[a], fq_elems[b])] for b in range(q)] for a in range(q)]
        self.sub_q = [[self.fq_idx[self.K.sub(fq_elems[a], fq_elems[b])] for b in range(q)] for a in range(q)]
        self.mul_q = [[self.fq_idx[self.K.mul(fq_elems[a], fq_elems[b])] for b in range(q)] for a in range(q)]
        self.inv_q = [0] + [self.fq_idx[self.K.inv(fq_elems[a])] for a in range(1, q)]
        self.neg_q = [self.sub_q[0][a] for a in range(q)]

        # Trace_{K/F_q}(u) = sum_{j=0}^{r-1} u^{q^j} in F_q
        tr_idx = [0] * Q
        for u in range(Q):
            acc = 0
            cur = u
            for _ in range(r):
                acc = self.K.add(acc, cur)
                cur = self.K.pow(cur, q)
            if acc not in self.fq_idx:
                raise RuntimeError(f"Trace_{Q}/{q}({u}) = {acc} not in F_{q}")
            tr_idx[u] = self.fq_idx[acc]

        # Canonical F_q-basis {1, z, z^2, ..., z^{r-1}} where z = p represents X in F_p[X]/(M(X))
        z = p
        z_pows = [1]
        for _ in range(1, r):
            z_pows.append(self.K.mul(z_pows[-1], z))
        self.pi_tbl: list[tuple[int, ...]] = [
            tuple(tr_idx[self.K.mul(z_pows[s], u)] for s in range(r)) for u in range(Q)
        ]
        if len(set(self.pi_tbl)) != Q:
            raise RuntimeError(f"Canonical F_{q}-basis trace map failed injectivity on F_{Q}")


@functools.lru_cache(maxsize=64)
def _get_subfield_ctx(p: int, m: int, r: int, mod_poly: tuple[int, ...]) -> SubfieldContext:
    return SubfieldContext(p, m, r, mod_poly)


def _fq_poly_strip(coeffs: list[int]) -> list[int]:
    out = list(coeffs)
    while out and out[-1] == 0:
        out.pop()
    return out


def _fq_poly_mod(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    r = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    if not b:
        raise ValueError("Division by zero polynomial over K")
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


@functools.lru_cache(maxsize=512)
def compute_feng_rao_order_bound(generators: tuple[int, ...], g: int, t: int) -> tuple[int, int]:
    """Compute exact Feng-Rao order bound d_ORD(t) and t-th pole order rho_{t-1} for <generators>."""
    if t < 1 or g < 0:
        raise ValueError(f"Invalid t={t}, g={g}")
    max_val = max(4 * g + 4 * t + 4 * max(generators) + 20, 64)
    while True:
        in_s = [False] * (max_val + 1)
        in_s[0] = True
        for v in range(max_val + 1):
            if in_s[v]:
                for gen in generators:
                    if v + gen <= max_val:
                        in_s[v + gen] = True
        seq = [v for v in range(max_val + 1) if in_s[v]]
        gaps = [v for v in range(2 * g + 1) if not in_s[v]]
        if len(gaps) != g:
            raise ValueError(f"Semigroup {generators} has {len(gaps)} gaps != expected g={g}")
        if len(seq) >= t + 2 * g + 3:
            rho_t = seq[t]
            limit = max(rho_t + 2 * g + 2, 4 * g)
            if max_val >= limit:
                break
        max_val *= 2

    rho_tm1 = seq[t - 1]
    limit = max(seq[t] + 2 * g + 2, 4 * g)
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


def _validate_cab_curve(
    K: ExactFiniteField,
    curve_type: Any,
    a: int,
    b: int,
    f_coeffs: Any,
    y_terms: Any,
    wid: str,
) -> tuple[int, list[int], list[tuple[int, int]] | None]:
    """Validate smooth projective C_{a,b} curve ('additive' or 'kummer') over K."""
    p = K.p
    Q = K.size
    if a < 2 or b < 2 or a > 256 or b > 256 or math.gcd(a, b) != 1:
        raise ValueError(f"{wid}: invalid C_{{a,b}} parameters (a={a}, b={b})")
    if not isinstance(f_coeffs, list) or len(f_coeffs) != b + 1:
        raise ValueError(f"{wid}: f_coeffs must have length b+1={b + 1}")
    fc = [_require_int(c, f"{wid}.f_coeffs[{i}]") for i, c in enumerate(f_coeffs)]
    if any(not (0 <= c < Q) for c in fc) or fc[-1] == 0:
        raise ValueError(f"{wid}: f_coeffs invalid or leading coeff zero")

    g = (a - 1) * (b - 1) // 2

    if curve_type == "additive":
        tmp_a = a
        while tmp_a % p == 0:
            tmp_a //= p
        if tmp_a != 1:
            raise ValueError(f"{wid}: additive C_{{a,b}} requires a={a} to be a power of p={p}")
        if not isinstance(y_terms, list) or len(y_terms) < 2:
            raise ValueError(f"{wid}: additive curve requires y_terms list with >= 2 terms")
        yt: list[tuple[int, int]] = []
        seen_e: set[int] = set()
        has_a = False
        has_1 = False
        for idx, item in enumerate(y_terms):
            if not isinstance(item, list) or len(item) != 2:
                raise ValueError(f"{wid}: y_terms[{idx}] must be [exp, coeff]")
            ex = _require_int(item[0], f"{wid}.y_terms[{idx}][0]")
            co = _require_int(item[1], f"{wid}.y_terms[{idx}][1]")
            if ex < 1 or ex > a or ex in seen_e or not (1 <= co < Q):
                raise ValueError(f"{wid}: invalid y_terms[{idx}]")
            te = ex
            while te % p == 0:
                te //= p
            if te != 1:
                raise ValueError(f"{wid}: additive y-term exponent {ex} not a power of p={p}")
            seen_e.add(ex)
            if ex == a:
                has_a = True
            if ex == 1:
                has_1 = True
            yt.append((ex, co))
        if not (has_a and has_1):
            raise ValueError(f"{wid}: additive y_terms must include both y^{a} and y^1 (for smoothness)")
        return g, fc, yt

    if curve_type == "kummer":
        if y_terms is not None:
            raise ValueError(f"{wid}: kummer curve requires y_terms=null")
        if math.gcd(a, p) != 1:
            raise ValueError(f"{wid}: kummer curve requires gcd(a={a}, p={p}) == 1")
        if not _fq_is_squarefree(K, fc):
            raise ValueError(f"{wid}: kummer curve f(x) is NOT squarefree over F_{Q}")
        return g, fc, None

    raise ValueError(f"{wid}: unsupported curve_type {curve_type!r} (expected 'additive' or 'kummer')")


@functools.lru_cache(maxsize=64)
def enumerate_cab_points_canonical(
    p: int,
    mod_poly: tuple[int, ...],
    curve_type: str,
    a: int,
    f_coeffs: tuple[int, ...],
    y_terms: tuple[tuple[int, int], ...] | None,
) -> tuple[tuple[int, int], ...]:
    """Canonically enumerate all affine K-rational points on smooth C_{a,b} in lexicographical (x, y) order."""
    K = _get_field(p, mod_poly)
    Q = K.size
    by_val: dict[int, list[int]] = {}
    if curve_type == "additive":
        if not (y_terms is not None):
            raise ValueError("invalid certificate invariant")
        for y in range(Q):
            lhs = 0
            for ex, co in y_terms:
                lhs = K.add(lhs, K.mul(co, K.pow(y, ex)))
            by_val.setdefault(lhs, []).append(y)
    else:
        for y in range(Q):
            by_val.setdefault(K.pow(y, a), []).append(y)
    fc_list = list(f_coeffs)
    pts: list[tuple[int, int]] = []
    for x in range(Q):
        rhs = K.eval_poly(fc_list, x)
        ys = by_val.get(rhs)
        if ys:
            for y in ys:
                pts.append((x, y))
    return tuple(pts)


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


def _rank_fq_matrix(mat: list[list[int]], ctx: SubfieldContext) -> int:
    """Compute exact F_q-rank of a small/medium matrix over canonical F_q indices 0..q-1."""
    if not mat:
        return 0
    ncols = len(mat[0])
    if ncols == 0:
        return 0
    sub_q = ctx.sub_q
    mul_q = ctx.mul_q
    inv_q = ctx.inv_q
    pivs: dict[int, tuple[list[int], list[int]]] = {}
    for raw_row in mat:
        row = list(raw_row)
        for col in sorted(pivs):
            fac = row[col]
            if fac:
                prow, nz_cols = pivs[col]
                m_f = mul_q[fac]
                row[col] = 0
                for c in nz_cols:
                    row[c] = sub_q[row[c]][m_f[prow[c]]]
        pcol = -1
        for c in range(ncols):
            if row[c]:
                pcol = c
                break
        if pcol >= 0:
            iv = inv_q[row[pcol]]
            if iv != 1:
                m_iv = mul_q[iv]
                for c in range(pcol, ncols):
                    if row[c]:
                        row[c] = m_iv[row[c]]
            nz_cols = [c for c in range(pcol + 1, ncols) if row[c]]
            pivs[pcol] = (row, nz_cols)
    return len(pivs)


def _verify_cx_symplectic_f2(
    R_good_ab: list[tuple[list[int], list[int]]],
    R_bad_ab: list[tuple[list[int], list[int]]],
    n_eff: int,
    ctx: SubfieldContext,
    wid: str,
) -> tuple[int, int, int]:
    """Exact F_2 verification of R_good Omega R_full^T == 0, rk1, and Gram half-rank c."""
    def _reduce(rows_ab: list[tuple[list[int], list[int]]]) -> dict[int, int]:
        pivs: dict[int, int] = {}
        for ra, rb in rows_ab:
            x = 0
            for c in range(n_eff):
                if ra[c]:
                    x |= (1 << c)
                if rb[c]:
                    x |= (1 << (n_eff + c))
            while x:
                lsb = (x & -x).bit_length() - 1
                p = pivs.get(lsb)
                if p is None:
                    pivs[lsb] = x
                    break
                x ^= p
        return pivs

    pivs_good = _reduce(R_good_ab)
    pivs_bad = _reduce(R_bad_ab)
    b_good = [pivs_good[c] for c in sorted(pivs_good)]
    b_bad = [pivs_bad[c] for c in sorted(pivs_bad)]
    rk0 = len(b_good)
    nb = len(b_bad)

    # Exact rk1 = rank(R_full) = rank(B_good + B_bad)
    pivs_full = dict(pivs_good)
    for x in b_bad:
        cur = x
        while cur:
            lsb = (cur & -cur).bit_length() - 1
            p = pivs_full.get(lsb)
            if p is None:
                pivs_full[lsb] = cur
                break
            cur ^= p
    rk1 = len(pivs_full)

    mask = (1 << n_eff) - 1
    ga = [row & mask for row in b_good]
    gb = [row >> n_eff for row in b_good]
    ba = [row & mask for row in b_bad]
    bb = [row >> n_eff for row in b_bad]

    # Check B_good Omega B_good^T == 0
    for u in range(rk0):
        au, bu = ga[u], gb[u]
        for w in range(u + 1, rk0):
            if _parity_int((au & gb[w]) ^ (bu & ga[w])) != 0:
                raise ValueError(f"{wid}: R_good * Omega * R_good^T != 0 over F_2 at ({u}, {w})")

    # Check B_good Omega B_bad^T == 0
    for u in range(rk0):
        au, bu = ga[u], gb[u]
        for v in range(nb):
            if _parity_int((au & bb[v]) ^ (bu & ba[v])) != 0:
                raise ValueError(f"{wid}: R_good * Omega * R_bad^T != 0 over F_2 at ({u}, {v})")

    # Exact Gram matrix G = B_bad Omega B_bad^T
    G = [[0] * nb for _ in range(nb)]
    for u in range(nb):
        au, bu = ba[u], bb[u]
        for v in range(u + 1, nb):
            val = _parity_int((au & bb[v]) ^ (bu & ba[v]))
            if val:
                G[u][v] = 1
                G[v][u] = 1
    rk_gram = _rank_fq_matrix(G, ctx)
    if rk_gram % 2 != 0 or rk_gram < 2:
        raise ValueError(f"{wid}: invalid F_2 symplectic Gram rank {rk_gram}")
    return rk0, rk1, rk_gram // 2


def _verify_cx_symplectic_f4(
    R_good_ab: list[tuple[list[int], list[int]]],
    R_bad_ab: list[tuple[list[int], list[int]]],
    n_eff: int,
    ctx: SubfieldContext,
    wid: str,
) -> tuple[int, int, int]:
    """Exact bit-plane-packed F_4 verification of R_good Omega R_full^T == 0, rk1, and Gram half-rank c."""
    def _insert_f4(pivs: dict[int, tuple[int, int]], v0: int, v1: int) -> None:
        nz = v0 | v1
        while nz:
            lsb = (nz & -nz).bit_length() - 1
            p = pivs.get(lsb)
            if p is None:
                bit = 1 << lsb
                b0 = 1 if (v0 & bit) else 0
                b1 = 1 if (v1 & bit) else 0
                if b1:
                    if b0:
                        v0, v1 = v1, v0 ^ v1
                    else:
                        v0, v1 = v0 ^ v1, v0
                pivs[lsb] = (v0, v1)
                return
            p0, p1 = p
            bit = 1 << lsb
            b0 = 1 if (v0 & bit) else 0
            b1 = 1 if (v1 & bit) else 0
            if b1:
                if b0:
                    v0 ^= p0 ^ p1
                    v1 ^= p0
                else:
                    v0 ^= p1
                    v1 ^= p0 ^ p1
            else:
                v0 ^= p0
                v1 ^= p1
            nz = v0 | v1

    def _reduce(rows_ab: list[tuple[list[int], list[int]]]) -> dict[int, tuple[int, int]]:
        pivs: dict[int, tuple[int, int]] = {}
        for ra, rb in rows_ab:
            v0 = 0
            v1 = 0
            for c in range(n_eff):
                va = ra[c]
                if va & 1:
                    v0 |= (1 << c)
                if va & 2:
                    v1 |= (1 << c)
                vb = rb[c]
                if vb & 1:
                    v0 |= (1 << (n_eff + c))
                if vb & 2:
                    v1 |= (1 << (n_eff + c))
            _insert_f4(pivs, v0, v1)
        return pivs

    pivs_good = _reduce(R_good_ab)
    pivs_bad = _reduce(R_bad_ab)
    b_good = [pivs_good[c] for c in sorted(pivs_good)]
    b_bad = [pivs_bad[c] for c in sorted(pivs_bad)]
    rk0 = len(b_good)
    nb = len(b_bad)

    pivs_full = dict(pivs_good)
    for v0, v1 in b_bad:
        _insert_f4(pivs_full, v0, v1)
    rk1 = len(pivs_full)

    mask = (1 << n_eff) - 1
    ga0 = [x & mask for x, _ in b_good]
    ga1 = [y & mask for _, y in b_good]
    gb0 = [x >> n_eff for x, _ in b_good]
    gb1 = [y >> n_eff for _, y in b_good]

    ba0 = [x & mask for x, _ in b_bad]
    ba1 = [y & mask for _, y in b_bad]
    bb0 = [x >> n_eff for x, _ in b_bad]
    bb1 = [y >> n_eff for _, y in b_bad]

    # Check B_good Omega B_good^T == 0
    for u in range(rk0):
        ua0, ua1, ub0, ub1 = ga0[u], ga1[u], gb0[u], gb1[u]
        for w in range(u + 1, rk0):
            s0 = (ua0 & gb0[w]) ^ (ua1 & gb1[w]) ^ (ub0 & ga0[w]) ^ (ub1 & ga1[w])
            s1 = (ua0 & gb1[w]) ^ (ua1 & gb0[w]) ^ (ua1 & gb1[w]) ^ (ub0 & ga1[w]) ^ (ub1 & ga0[w]) ^ (ub1 & ga1[w])
            if _parity_int(s0) != 0 or _parity_int(s1) != 0:
                raise ValueError(f"{wid}: R_good * Omega * R_good^T != 0 over F_4 at ({u}, {w})")

    # Check B_good Omega B_bad^T == 0
    for u in range(rk0):
        ua0, ua1, ub0, ub1 = ga0[u], ga1[u], gb0[u], gb1[u]
        for v in range(nb):
            s0 = (ua0 & bb0[v]) ^ (ua1 & bb1[v]) ^ (ub0 & ba0[v]) ^ (ub1 & ba1[v])
            s1 = (ua0 & bb1[v]) ^ (ua1 & bb0[v]) ^ (ua1 & bb1[v]) ^ (ub0 & ba1[v]) ^ (ub1 & ba0[v]) ^ (ub1 & ba1[v])
            if _parity_int(s0) != 0 or _parity_int(s1) != 0:
                raise ValueError(f"{wid}: R_good * Omega * R_bad^T != 0 over F_4 at ({u}, {v})")

    # Exact Gram matrix G = B_bad Omega B_bad^T over F_4 (char 2 -> symmetric with zero diagonal)
    G = [[0] * nb for _ in range(nb)]
    for u in range(nb):
        ua0, ua1, ub0, ub1 = ba0[u], ba1[u], bb0[u], bb1[u]
        for v in range(u + 1, nb):
            s0 = (ua0 & bb0[v]) ^ (ua1 & bb1[v]) ^ (ub0 & ba0[v]) ^ (ub1 & ba1[v])
            s1 = (ua0 & bb1[v]) ^ (ua1 & bb0[v]) ^ (ua1 & bb1[v]) ^ (ub0 & ba1[v]) ^ (ub1 & ba0[v]) ^ (ub1 & ba1[v])
            val = _parity_int(s0) | (_parity_int(s1) << 1)
            if val:
                G[u][v] = val
                G[v][u] = val
    rk_gram = _rank_fq_matrix(G, ctx)
    if rk_gram % 2 != 0 or rk_gram < 2:
        raise ValueError(f"{wid}: invalid F_4 symplectic Gram rank {rk_gram}")
    return rk0, rk1, rk_gram // 2


def _verify_cx_symplectic_general(
    R_good_ab: list[tuple[list[int], list[int]]],
    R_bad_ab: list[tuple[list[int], list[int]]],
    n_eff: int,
    ctx: SubfieldContext,
    wid: str,
) -> tuple[int, int, int]:
    """Exact general-F_q verification of R_good Omega R_full^T == 0, rk1, and Gram half-rank c."""
    ncols = 2 * n_eff
    sub_q = ctx.sub_q
    mul_q = ctx.mul_q
    inv_q = ctx.inv_q
    add_q = ctx.add_q
    neg_q = ctx.neg_q

    def _insert_row(pivs: dict[int, tuple[list[int], list[int]]], raw_row: list[int]) -> None:
        row = list(raw_row)
        for col in sorted(pivs):
            fac = row[col]
            if fac:
                prow, nz_cols = pivs[col]
                m_f = mul_q[fac]
                row[col] = 0
                for c in nz_cols:
                    row[c] = sub_q[row[c]][m_f[prow[c]]]
        pcol = -1
        for c in range(ncols):
            if row[c]:
                pcol = c
                break
        if pcol >= 0:
            iv = inv_q[row[pcol]]
            if iv != 1:
                m_iv = mul_q[iv]
                for c in range(pcol, ncols):
                    if row[c]:
                        row[c] = m_iv[row[c]]
            nz_cols = [c for c in range(pcol + 1, ncols) if row[c]]
            pivs[pcol] = (row, nz_cols)

    pivs_good: dict[int, tuple[list[int], list[int]]] = {}
    for ra, rb in R_good_ab:
        _insert_row(pivs_good, ra + rb)
    pivs_bad: dict[int, tuple[list[int], list[int]]] = {}
    for ra, rb in R_bad_ab:
        _insert_row(pivs_bad, ra + rb)

    b_good = [pivs_good[c][0] for c in sorted(pivs_good)]
    b_bad = [pivs_bad[c][0] for c in sorted(pivs_bad)]
    rk0 = len(b_good)
    nb = len(b_bad)

    pivs_full = dict(pivs_good)
    for brow in b_bad:
        _insert_row(pivs_full, brow)
    rk1 = len(pivs_full)

    ga = [row[:n_eff] for row in b_good]
    gb = [row[n_eff:] for row in b_good]
    ba = [row[:n_eff] for row in b_bad]
    bb = [row[n_eff:] for row in b_bad]

    G = [[0] * nb for _ in range(nb)]
    if ctx.m == 1:
        p = ctx.p
        for u in range(rk0):
            au, bu = ga[u], gb[u]
            for w in range(u + 1, rk0):
                val = (sum(map(_op_mul, au, gb[w])) - sum(map(_op_mul, bu, ga[w]))) % p
                if val != 0:
                    raise ValueError(f"{wid}: R_good * Omega * R_good^T != 0 over F_{p} at ({u}, {w})")
            for v in range(nb):
                val = (sum(map(_op_mul, au, bb[v])) - sum(map(_op_mul, bu, ba[v]))) % p
                if val != 0:
                    raise ValueError(f"{wid}: R_good * Omega * R_bad^T != 0 over F_{p} at ({u}, {v})")
        for u in range(nb):
            au, bu = ba[u], bb[u]
            for v in range(u + 1, nb):
                val = (sum(map(_op_mul, au, bb[v])) - sum(map(_op_mul, bu, ba[v]))) % p
                if val:
                    G[u][v] = val
                    G[v][u] = (p - val) % p
    else:
        for u in range(rk0):
            au, bu = ga[u], gb[u]
            for w in range(u + 1, rk0):
                aw, bw = ga[w], gb[w]
                acc = 0
                for c in range(n_eff):
                    acc = add_q[acc][sub_q[mul_q[au[c]][bw[c]]][mul_q[bu[c]][aw[c]]]]
                if acc != 0:
                    raise ValueError(f"{wid}: R_good * Omega * R_good^T != 0 over F_{ctx.q} at ({u}, {w})")
            for v in range(nb):
                av, bv = ba[v], bb[v]
                acc = 0
                for c in range(n_eff):
                    acc = add_q[acc][sub_q[mul_q[au[c]][bv[c]]][mul_q[bu[c]][av[c]]]]
                if acc != 0:
                    raise ValueError(f"{wid}: R_good * Omega * R_bad^T != 0 over F_{ctx.q} at ({u}, {v})")
        for u in range(nb):
            au, bu = ba[u], bb[u]
            for v in range(u + 1, nb):
                av, bv = ba[v], bb[v]
                acc = 0
                for c in range(n_eff):
                    acc = add_q[acc][sub_q[mul_q[au[c]][bv[c]]][mul_q[bu[c]][av[c]]]]
                if acc:
                    G[u][v] = acc
                    G[v][u] = neg_q[acc]

    rk_gram = _rank_fq_matrix(G, ctx)
    if rk_gram % 2 != 0 or rk_gram < 2:
        raise ValueError(f"{wid}: invalid F_{ctx.q} symplectic Gram rank {rk_gram}")
    return rk0, rk1, rk_gram // 2


def _cell_pure_to_int(cell: dict[str, Any]) -> int:
    d_lo = int(cell["d_lo"])
    pt = cell.get("lo_pure_to")
    if _is_strict_int(pt) and int(pt) >= 1:
        return min(int(pt), d_lo)
    if cell.get("lo_mode") == "pure":
        return d_lo
    return 1


def _verify_parent_cell(
    cid: Any,
    available_cells: dict[str, dict[str, Any]],
    ctx_name: str,
) -> tuple[int, int, int, int, int, str]:
    if not isinstance(cid, str) or cid not in available_cells:
        raise ValueError(f"{ctx_name}: parent cell {cid!r} not found in verified store")
    c = available_cells[cid]
    fam = str(c["lo_fam"])
    if fam not in VALID_STABILIZER_FAMILIES:
        raise ValueError(f"{ctx_name}: parent {cid} has non-stabilizer family {fam!r}")
    return (
        int(c["q"]),
        int(c["n"]),
        int(c["k"]),
        int(c["d_lo"]),
        _cell_pure_to_int(c),
        fam,
    )


def _resolve_cx_aux(
    aux_id: Any,
    *,
    q: int,
    c: int,
    available_cells: dict[str, dict[str, Any]] | None,
    ctx_name: str,
) -> tuple[int, int, str, list[str]]:
    """Resolve auxiliary quantum code [[n_aux, >= c, d_aux]]_q for Construction X."""
    if aux_id == "identity":
        return c, 1, "fq_linear_stabilizer", []
    if available_cells is None:
        raise ValueError(f"{ctx_name}: non-identity aux {aux_id!r} requires available_cells")
    aq, n_aux, k_aux, d_aux, _, afam = _verify_parent_cell(aux_id, available_cells, ctx_name)
    if aq != q:
        raise ValueError(f"{ctx_name}: aux alphabet q={aq} != {q}")
    if k_aux < c:
        raise ValueError(f"{ctx_name}: aux k={k_aux} < required c={c}")
    if d_aux < 1 or n_aux < k_aux:
        raise ValueError(f"{ctx_name}: invalid aux params n={n_aux}, k={k_aux}, d={d_aux}")
    out_fam = "fq_linear_stabilizer" if (_is_prime(q) or afam in FQ_LINEAR_FAMILIES) else "additive_stabilizer"
    return n_aux, d_aux, out_fam, [str(aux_id)]


def _verify_ps_ag_cx(
    wit: dict[str, Any],
    *,
    available_cells: dict[str, dict[str, Any]] | None,
) -> dict[str, Any]:
    """Independently verify a Symplectic-Punctured AG Subspace Construction X witness."""
    wid = wit["id"]
    if set(wit.keys()) != PS_AG_CX_KEYS:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")

    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    r = _require_int(wit["r"], f"{wid}.r")
    n_tot = _require_int(wit["n"], f"{wid}.n")
    k_tot = _require_int(wit["k"], f"{wid}.k")
    d_tot = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    curve_type = wit["curve_type"]
    a = _require_int(wit["a"], f"{wid}.a")
    b = _require_int(wit["b"], f"{wid}.b")
    tv0 = _require_int(wit["tv0"], f"{wid}.tv0")
    tv1 = _require_int(wit["tv1"], f"{wid}.tv1")
    d0_claim = _require_int(wit["d0"], f"{wid}.d0")
    d1_claim = _require_int(wit["d1"], f"{wid}.d1")
    c_claim = _require_int(wit["c"], f"{wid}.c")

    if not (2 <= p <= q) or not (1 <= m <= 5) or not (3 <= r <= 12):
        raise ValueError(f"{wid}: invalid field parameters (q={q}, p={p}, m={m}, r={r}; require r >= 3)")
    if not _is_prime(p) or q != p ** m:
        raise ValueError(f"{wid}: invalid field parameters (q={q}, p={p}, m={m}, r={r}; require r >= 3)")
    if q ** r > MAX_FIELD_SIZE:
        raise ValueError(f"{wid}: field size q^r = {q}^{r} exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}")

    # Honest purity and Construction X parameter invariants
    if pt_claim != 1 or mode_claim != "degenerate":
        raise ValueError(
            f"{wid}: ps_ag_cx requires pure_to=1 and mode='degenerate' (got pure_to={pt_claim}, mode={mode_claim!r})"
        )
    if k_tot < 1:
        raise ValueError(f"{wid}: ps_ag_cx Construction X requires k >= 1 (got k={k_tot})")
    if c_claim < 1:
        raise ValueError(f"{wid}: ps_ag_cx requires Gram half-rank c >= 1 (got c={c_claim})")
    if not (1 <= tv0 < tv1):
        raise ValueError(f"{wid}: require 1 <= tv0 < tv1 (got tv0={tv0}, tv1={tv1})")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, m * r, f"{wid}.mod_poly")
    ctx = _get_subfield_ctx(p, m, r, mod_poly)
    K = ctx.K
    Q = K.size

    # 1. Validate curve smoothness and re-enumerate curve affine points canonically
    g, fc, yt = _validate_cab_curve(K, curve_type, a, b, wit["f_coeffs"], wit["y_terms"], wid)
    all_pts = enumerate_cab_points_canonical(
        p,
        mod_poly,
        str(curve_type),
        a,
        tuple(fc),
        None if yt is None else tuple(yt),
    )
    n_curve = len(all_pts)

    # Validate 2D F_q-subspace V = span_{F_q}(e1, e2) subset K
    e1 = _require_int(wit["e1"], f"{wid}.e1")
    e2 = _require_int(wit["e2"], f"{wid}.e2")
    if not (1 <= e1 < Q) or not (1 <= e2 < Q):
        raise ValueError(f"{wid}: e1={e1}, e2={e2} must be nonzero in F_{Q}")
    ratio = K.mul(e2, K.inv(e1))
    if K.pow(ratio, q) == ratio:
        raise ValueError(f"{wid}: (e1={e1}, e2={e2}) are F_{q}-linearly dependent")

    # Validate support indices into canonical curve points
    raw_supp = wit["supp"]
    if not isinstance(raw_supp, list) or len(raw_supp) < 2:
        raise ValueError(f"{wid}: supp must be a list of length >= 2")
    n_eff = len(raw_supp)
    if n_eff > TARGET_HORIZON_BY_Q[q]:
        raise ValueError(f"{wid}: n_eff={n_eff} exceeds horizon {TARGET_HORIZON_BY_Q[q]} for q={q}")
    if tv1 > 2 * TARGET_HORIZON_BY_Q[q]:
        raise ValueError(f"{wid}: tv1={tv1} exceeds safe cap")

    supp: list[int] = []
    prev_s = -1
    for idx, s_raw in enumerate(raw_supp):
        sv = _require_int(s_raw, f"{wid}.supp[{idx}]")
        if sv <= prev_s or sv >= n_curve:
            raise ValueError(f"{wid}: supp must be strictly increasing in [0, {n_curve}) (bad supp[{idx}]={sv})")
        prev_s = sv
        supp.append(sv)
    pts_sub = [all_pts[s] for s in supp]

    # Validate nonzero F_q^* multipliers mu_sub (as elements of F_q^* subset K)
    raw_mu = wit["mu_sub"]
    if not isinstance(raw_mu, list) or len(raw_mu) != n_eff:
        raise ValueError(f"{wid}: mu_sub must have length n_eff={n_eff}")
    mu_idx: list[int] = []
    for idx, mj_raw in enumerate(raw_mu):
        mj = _require_int(mj_raw, f"{wid}.mu_sub[{idx}]")
        if not (1 <= mj < Q) or K.pow(mj, q) != mj:
            raise ValueError(f"{wid}: mu_sub[{idx}]={mj} is not in F_{q}^* subset F_{Q}")
        mu_idx.append(ctx.fq_idx[mj])

    # 2. Exact Feng-Rao order bounds d0 = d_ORD(tv0) and d1 = d_ORD(tv1)
    d0_ord, rho0 = compute_feng_rao_order_bound((a, b), g, tv0)
    d1_ord, rho1 = compute_feng_rao_order_bound((a, b), g, tv1)
    if not (1 <= d0_claim <= d0_ord):
        raise ValueError(f"{wid}: claimed d0={d0_claim} exceeds Feng-Rao bound d_ORD({tv0})={d0_ord}")
    if not (1 <= d1_claim <= d1_ord):
        raise ValueError(f"{wid}: claimed d1={d1_claim} exceeds Feng-Rao bound d_ORD({tv1})={d1_ord}")

    # 3. Rebuild exact evaluation matrix H1 (tv1 x n_eff) and F_q-symplectic matrices R_good, R_bad
    mons = _cab_monomials_up_to(a, b, rho1)
    if len(mons) != tv1:
        raise ValueError(f"{wid}: monomial count {len(mons)} != tv1={tv1}")
    if mons[tv0 - 1][2] != rho0:
        raise ValueError(f"{wid}: inner monomial pole order mismatch at tv0={tv0}")

    max_i = max(ie for ie, _, _ in mons)
    x_pows = [[1] * n_eff for _ in range(max_i + 1)]
    for ie in range(1, max_i + 1):
        prev = x_pows[ie - 1]
        x_pows[ie] = [K.mul(prev[c], pts_sub[c][0]) for c in range(n_eff)]
    y_pows = [[1] * n_eff for _ in range(a)]
    for je in range(1, a):
        prev = y_pows[je - 1]
        y_pows[je] = [K.mul(prev[c], pts_sub[c][1]) for c in range(n_eff)]

    H1 = [[K.mul(x_pows[ie][c], y_pows[je][c]) for c in range(n_eff)] for ie, je, _ in mons]

    pi_tbl = ctx.pi_tbl
    mul_q = ctx.mul_q
    pi_e1 = [pi_tbl[K.mul(v, e1)] for v in range(Q)]
    pi_e2 = [pi_tbl[K.mul(v, e2)] for v in range(Q)]

    R_good_ab: list[tuple[list[int], list[int]]] = []
    for hrow in H1[:tv0]:
        for s in range(r):
            ra = [pi_e1[hrow[c]][s] for c in range(n_eff)]
            rb = [mul_q[mu_idx[c]][pi_e2[hrow[c]][s]] for c in range(n_eff)]
            R_good_ab.append((ra, rb))

    R_bad_ab: list[tuple[list[int], list[int]]] = []
    for hrow in H1[tv0:tv1]:
        for s in range(r):
            ra = [pi_e1[hrow[c]][s] for c in range(n_eff)]
            rb = [mul_q[mu_idx[c]][pi_e2[hrow[c]][s]] for c in range(n_eff)]
            R_bad_ab.append((ra, rb))

    # 4. Exact F_q verification: R_good Omega R_full^T == 0, rk1 = rank(R_full), 2c = rank(R_bad Omega R_bad^T)
    if q == 2:
        rk0, rk1, c_exact = _verify_cx_symplectic_f2(R_good_ab, R_bad_ab, n_eff, ctx, wid)
    elif q == 4:
        rk0, rk1, c_exact = _verify_cx_symplectic_f4(R_good_ab, R_bad_ab, n_eff, ctx, wid)
    else:
        rk0, rk1, c_exact = _verify_cx_symplectic_general(R_good_ab, R_bad_ab, n_eff, ctx, wid)

    if c_exact < 1 or c_claim != c_exact:
        raise ValueError(f"{wid}: claimed c={c_claim} != exact symplectic Gram half-rank {c_exact}")
    if rk1 - rk0 < 2 * c_exact:
        raise ValueError(f"{wid}: rank consistency failed: rk1-rk0={rk1 - rk0} < 2c={2 * c_exact}")

    # 5. Auxiliary stabilizer & exact Construction X parameter checks
    n_aux, d_aux, out_fam, parents = _resolve_cx_aux(
        wit["aux_cell_id"], q=q, c=c_exact, available_cells=available_cells, ctx_name=f"{wid}.aux"
    )
    if n_tot != n_eff + n_aux:
        raise ValueError(f"{wid}: n={n_tot} != n_eff + n_aux = {n_eff + n_aux}")
    exp_k = n_eff - rk1 + c_exact
    if exp_k < 1 or k_tot != exp_k:
        raise ValueError(f"{wid}: k={k_tot} != n_eff - rk1 + c = {exp_k} (n_eff={n_eff}, rk1={rk1}, c={c_exact})")
    d_bound = min(d1_claim, d0_claim + d_aux)
    if d_tot > d_bound:
        raise ValueError(
            f"{wid}: claimed d={d_tot} > min(d1={d1_claim}, d0+d_aux={d0_claim + d_aux}) = {d_bound}"
        )

    return {
        "q": q,
        "n": n_tot,
        "k": k_tot,
        "d": d_tot,
        "pure_to": 1,
        "mode": "degenerate",
        "family": out_fam,
        "parents": parents,
    }


def _verify_basis_expand(
    wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    """Verify exact F_{q^r} -> F_q symplectic basis expansion."""
    wid = wit["id"]
    if set(wit.keys()) != BASIS_EXPAND_KEYS:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    r_exp = _require_int(wit["r_exp"], f"{wid}.r_exp")
    if not (2 <= r_exp <= 12):
        raise ValueError(f"{wid}: r_exp must be in [2, 12], got {r_exp}")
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
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": pt_claim,
        "mode": mode_claim,
        "family": out_fam,
        "parents": [pcid],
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

    if kind == "ps_ag_cx":
        return _verify_ps_ag_cx(wit, available_cells=available_cells)

    if stage != 2:
        raise ValueError(f"{wid}: kind {kind!r} requires stage=2")
    if available_cells is None:
        raise ValueError(f"{wid}: stage-2 witness requires available_cells")
    if kind == "basis_expand":
        return _verify_basis_expand(wit, available_cells)
    raise ValueError(f"{wid}: unknown witness kind {kind!r}")
