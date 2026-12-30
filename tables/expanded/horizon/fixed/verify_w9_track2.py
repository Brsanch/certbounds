"""Exact stabilizer construction checks for w9 track2."""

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

HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})

ROOS_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "J"})

WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")

MAX_BASE_FIELD_SIZE = 64

MAX_SSRS_R = 28

MAX_SUBGROUP_N = 4096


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


def _mult_order(a: int, mod: int) -> int:
    if mod == 1:
        return 1
    if math.gcd(a, mod) != 1:
        raise ValueError(f"gcd({a}, {mod}) != 1")
    cur = a % mod
    ord_val = 1
    while cur != 1:
        cur = (cur * a) % mod
        ord_val += 1
    return ord_val


def _popcount_py39(x: int) -> int:
    """Python 3.9 compatible exact popcount (zero int.bit_count usage)."""
    return bin(x).count("1")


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
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] != 1:
        return False
    if deg == 1:
        return True
    mp = list(mod_poly)
    x_poly = [0, 1]
    for pf in _prime_factors(deg):
        xp = _fp_poly_pow_mod(x_poly, p ** (deg // pf), mp, p)
        diff = _fp_poly_sub(xp, x_poly, p)
        if _fp_poly_gcd(diff, mp, p) != [1]:
            return False
    xp_full = _fp_poly_pow_mod(x_poly, p ** deg, mp, p)
    return _fp_poly_sub(xp_full, x_poly, p) == []


class ExactFiniteField:
    """Exact finite field F_{p^m} with precomputed arithmetic tables."""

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
        if self.size > MAX_BASE_FIELD_SIZE:
            raise ValueError(f"Base field size {self.size} exceeds cap {MAX_BASE_FIELD_SIZE}")

        n = self.size
        d = self.deg
        if d == 1:
            self.add_tbl = [[(a + b) % p for b in range(p)] for a in range(p)]
            self.sub_tbl = [[(a - b) % p for b in range(p)] for a in range(p)]
            self.neg_tbl = [(-a) % p for a in range(p)]
            self.mul_tbl = [[(a * b) % p for b in range(p)] for a in range(p)]
            self.inv_tbl = [0] + [pow(a, p - 2, p) for a in range(1, p)]
        else:
            vec: list[list[int]] = []
            for x in range(n):
                cur = x
                v = [0] * d
                for i in range(d):
                    v[i] = cur % p
                    cur //= p
                vec.append(v)

            def pack(v: list[int]) -> int:
                acc = 0
                for i in range(d - 1, -1, -1):
                    acc = acc * p + v[i]
                return acc

            self.add_tbl = [
                [pack([(vec[a][i] + vec[b][i]) % p for i in range(d)]) for b in range(n)]
                for a in range(n)
            ]
            self.sub_tbl = [
                [pack([(vec[a][i] - vec[b][i]) % p for i in range(d)]) for b in range(n)]
                for a in range(n)
            ]
            self.neg_tbl = [pack([(-vec[a][i]) % p for i in range(d)]) for a in range(n)]

            red = [(-self.mod_poly[i]) % p for i in range(d)]
            mul_x = [0] * n
            for a in range(n):
                va = vec[a]
                top = va[d - 1]
                nv = [0] * d
                for i in range(d - 1, 0, -1):
                    nv[i] = va[i - 1]
                if top:
                    for i in range(d):
                        nv[i] = (nv[i] + top * red[i]) % p
                mul_x[a] = pack(nv)

            mul_tbl = [[0] * n for _ in range(n)]
            for a in range(1, n):
                pows = [a]
                for _ in range(1, d):
                    pows.append(mul_x[pows[-1]])
                row = mul_tbl[a]
                add_t = self.add_tbl
                for b in range(1, n):
                    vb = vec[b]
                    acc = 0
                    for i in range(d):
                        ci = vb[i]
                        if ci:
                            term = pows[i]
                            for _ in range(ci):
                                acc = add_t[acc][term]
                    row[b] = acc
            self.mul_tbl = mul_tbl

            inv_tbl = [0] * n
            for a in range(1, n):
                row = mul_tbl[a]
                for b in range(1, n):
                    if row[b] == 1:
                        inv_tbl[a] = b
                        break
                if inv_tbl[a] == 0:
                    raise ValueError(f"Element {a} non-invertible (mod_poly reducible)")
            self.inv_tbl = inv_tbl

    def add(self, a: int, b: int) -> int:
        return self.add_tbl[a][b]

    def sub(self, a: int, b: int) -> int:
        return self.sub_tbl[a][b]

    def neg(self, a: int) -> int:
        return self.neg_tbl[a]

    def mul(self, a: int, b: int) -> int:
        return self.mul_tbl[a][b]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Inverse of 0")
        return self.inv_tbl[a]

    def rank(self, mat: list[list[int]]) -> int:
        if not mat:
            return 0
        if self.size == 2:
            basis: dict[int, int] = {}
            for row in mat:
                x = 0
                for c, bit in enumerate(row):
                    if bit:
                        x |= 1 << c
                while x:
                    hb = x.bit_length() - 1
                    bv = basis.get(hb)
                    if bv is not None:
                        x ^= bv
                    else:
                        basis[hb] = x
                        break
            return len(basis)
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
                m_inv = mt[inv_p]
                for c in range(col, ncols):
                    if row_rk[c]:
                        row_rk[c] = m_inv[row_rk[c]]
            for r in range(rk + 1, nrows):
                fac = A[r][col]
                if fac:
                    row_r = A[r]
                    m_fac = mt[fac]
                    row_r[col] = 0
                    for c in range(col + 1, ncols):
                        if row_rk[c]:
                            row_r[c] = st[row_r[c]][m_fac[row_rk[c]]]
            rk += 1
            if rk == nrows:
                break
        return rk


@functools.lru_cache(maxsize=64)
def _get_base_field(p: int, mod_poly: tuple[int, ...] | None) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


def _validate_mod_poly_fp(raw: Any, p: int, deg: int, ctx: str) -> tuple[int, ...] | None:
    if deg == 1:
        if raw is None:
            return None
        if not (isinstance(raw, list) and len(raw) == 2 and all(_is_strict_int(c) for c in raw) and raw == [0, 1]):
            raise ValueError(f"{ctx}: degree-1 base field requires mod_poly_fq null or [0,1]")
        return None
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{ctx}: expected mod_poly_fq of length {deg + 1}")
    coeffs = tuple(_require_int(c, f"{ctx}[{i}]") for i, c in enumerate(raw))
    if any(not (0 <= c < p) for c in coeffs) or coeffs[-1] != 1:
        raise ValueError(f"{ctx}: mod_poly_fq must be monic over F_{p}")
    if not _is_irreducible_fp(coeffs, p):
        raise ValueError(f"{ctx}: mod_poly_fq {coeffs} is reducible over F_{p}")
    return coeffs


class ExactFqExtension:
    """Exact polynomial extension K = F_q[y]/(mod_poly_ext) of degree r over F_q."""

    def __init__(self, Fq: ExactFiniteField, mod_poly_ext: tuple[int, ...]) -> None:
        self.Fq = Fq
        self.q = Fq.size
        self.r = len(mod_poly_ext) - 1
        if self.r < 2 or self.r > MAX_SSRS_R:
            raise ValueError(f"Invalid extension degree r={self.r}")
        if any(not (0 <= c < self.q) for c in mod_poly_ext) or mod_poly_ext[-1] != 1:
            raise ValueError("mod_poly_ext must be monic over F_q")
        self.g = list(mod_poly_ext)
        if not self._is_irreducible_fq(self.g):
            raise ValueError(f"mod_poly_ext {mod_poly_ext} is reducible over F_{self.q}")
        self.zero: tuple[int, ...] = tuple([0] * self.r)
        self.one: tuple[int, ...] = tuple([1] + [0] * (self.r - 1))
        self._exp_tbl: list[tuple[int, ...]] | None = None
        self._log_tbl: dict[tuple[int, ...], int] | None = None
        if self.q ** self.r <= 1024:
            self._init_dlog_tables()

    def _init_dlog_tables(self) -> None:
        order = self.q ** self.r - 1
        pfs = _prime_factors(order)
        gen: tuple[int, ...] | None = None
        cands: list[list[int]] = [[0, 1]] + [[c, 1] for c in range(1, self.q)]
        if self.r >= 3:
            cands.extend([[c, 0, 1] for c in range(self.q)])
        for c in cands:
            t = self.pad(c)
            if t != self.zero and all(self._pow_direct(t, order // pf) != self.one for pf in pfs):
                gen = t
                break
        if gen is None:
            for idx in range(1, order + 1):
                cur = idx
                v = [0] * self.r
                for i in range(self.r):
                    v[i] = cur % self.q
                    cur //= self.q
                t = tuple(v)
                if all(self._pow_direct(t, order // pf) != self.one for pf in pfs):
                    gen = t
                    break
        if gen is not None:
            exp_tbl: list[tuple[int, ...]] = [self.one]
            log_tbl: dict[tuple[int, ...], int] = {self.one: 0}
            cur_el = self.one
            for e in range(1, order):
                cur_el = self.mul(cur_el, gen)
                exp_tbl.append(cur_el)
                log_tbl[cur_el] = e
            self._exp_tbl = exp_tbl
            self._log_tbl = log_tbl

    def _pow_direct(self, a: tuple[int, ...], e: int) -> tuple[int, ...]:
        if e == 0:
            return self.one
        if a == self.zero:
            return self.zero
        return self.pad(self._poly_pow_mod(list(a), e, self.g))

    def _strip(self, a: list[int]) -> list[int]:
        out = list(a)
        while out and out[-1] == 0:
            out.pop()
        return out

    def _poly_divmod(self, a: list[int], b: list[int]) -> tuple[list[int], list[int]]:
        Fq = self.Fq
        rem = self._strip(a)
        div = self._strip(b)
        if not div:
            raise ValueError("Division by zero polynomial over F_q")
        db = len(div) - 1
        if len(rem) - 1 < db:
            return [], rem
        quo = [0] * (len(rem) - db)
        inv_lc = Fq.inv(div[-1])
        mt, st = Fq.mul_tbl, Fq.sub_tbl
        while len(rem) - 1 >= db and rem:
            coef = mt[rem[-1]][inv_lc]
            m_c = mt[coef]
            shift = len(rem) - 1 - db
            quo[shift] = coef
            for i in range(db + 1):
                if div[i]:
                    rem[shift + i] = st[rem[shift + i]][m_c[div[i]]]
            while rem and rem[-1] == 0:
                rem.pop()
        return self._strip(quo), rem

    def _poly_mod(self, a: list[int], b: list[int]) -> list[int]:
        _, rem = self._poly_divmod(a, b)
        return rem

    def _poly_sub(self, a: list[int], b: list[int]) -> list[int]:
        Fq = self.Fq
        n = max(len(a), len(b))
        out = [0] * n
        for i in range(len(a)):
            out[i] = a[i]
        for i in range(len(b)):
            out[i] = Fq.sub(out[i], b[i])
        return self._strip(out)

    def _poly_mul(self, a: list[int], b: list[int]) -> list[int]:
        if not a or not b:
            return []
        Fq = self.Fq
        prod = [0] * (len(a) + len(b) - 1)
        mt, at = Fq.mul_tbl, Fq.add_tbl
        for i, ai in enumerate(a):
            if ai:
                m_ai = mt[ai]
                for j, bj in enumerate(b):
                    if bj:
                        prod[i + j] = at[prod[i + j]][m_ai[bj]]
        return self._strip(prod)

    def _poly_mul_mod(self, a: list[int], b: list[int], modp: list[int]) -> list[int]:
        if not a or not b:
            return []
        return self._poly_mod(self._poly_mul(a, b), modp)

    def _poly_pow_mod(self, base: list[int], exp: int, modp: list[int]) -> list[int]:
        res = [1]
        b = self._poly_mod(base, modp)
        e = exp
        while e > 0:
            if e & 1:
                res = self._poly_mul_mod(res, b, modp)
            e >>= 1
            if e:
                b = self._poly_mul_mod(b, b, modp)
        return res

    def _poly_gcd(self, a: list[int], b: list[int]) -> list[int]:
        Fq = self.Fq
        a = self._strip(a)
        b = self._strip(b)
        while b:
            a, b = b, self._poly_mod(a, b)
        if a:
            iv = Fq.inv(a[-1])
            a = [Fq.mul(c, iv) for c in a]
        return a

    def _is_irreducible_fq(self, g: list[int]) -> bool:
        deg = len(g) - 1
        Fq = self.Fq
        q = self.q
        xp = [0, 1]
        for pf in _prime_factors(deg):
            p1 = self._poly_pow_mod(xp, q ** (deg // pf), g)
            diff = list(p1) + [0] * max(0, 2 - len(p1))
            diff[1] = Fq.sub(diff[1], 1)
            if self._poly_gcd(diff, g) != [1]:
                return False
        p_all = self._poly_pow_mod(xp, q ** deg, g)
        diff = list(p_all) + [0] * max(0, 2 - len(p_all))
        diff[1] = Fq.sub(diff[1], 1)
        return self._strip(diff) == []

    def pad(self, poly: list[int]) -> tuple[int, ...]:
        if len(poly) > self.r:
            raise ValueError("Extension element length exceeds r")
        return tuple(poly + [0] * (self.r - len(poly)))

    def mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        return self.pad(self._poly_mul_mod(list(a), list(b), self.g))

    def inv(self, a: tuple[int, ...]) -> tuple[int, ...]:
        """Exact multiplicative inverse in K^* via polynomial extended Euclidean algorithm."""
        if a == self.zero:
            raise ZeroDivisionError("Inverse of 0 in extension field")
        old_r, r_cur = list(self.g), self._strip(list(a))
        old_t, t_cur = [], [1]
        while r_cur:
            q_poly, rem = self._poly_divmod(old_r, r_cur)
            old_r, r_cur = r_cur, rem
            old_t, t_cur = t_cur, self._poly_sub(old_t, self._poly_mul(q_poly, t_cur))
        if len(old_r) != 1 or old_r[0] == 0:
            raise ValueError("Element non-invertible in extension field (mod_poly reducible)")
        iv = self.Fq.inv(old_r[0])
        res = [self.Fq.mul(c, iv) for c in self._poly_mod(old_t, self.g)]
        out = self.pad(res)
        if self.mul(a, out) != self.one:
            raise ValueError("Internal extension inverse check failed")
        return out

    def pow(self, a: tuple[int, ...], e: int) -> tuple[int, ...]:
        if e == 0:
            return self.one
        if a == self.zero:
            return self.zero
        if self._exp_tbl is not None and self._log_tbl is not None:
            order = len(self._exp_tbl)
            return self._exp_tbl[(self._log_tbl[a] * e) % order]
        return self._pow_direct(a, e)

    def has_exact_order(self, a: tuple[int, ...], order: int) -> bool:
        if order < 1 or a == self.zero:
            return False
        if order == 1:
            return a == self.one
        if self.pow(a, order) != self.one:
            return False
        for pf in _prime_factors(order):
            if self.pow(a, order // pf) == self.one:
                return False
        return True

    def in_subfield(self, x: tuple[int, ...], d_sub: int) -> bool:
        if d_sub < 1 or self.r % d_sub != 0:
            return False
        return self.pow(x, self.q ** d_sub) == x

    def has_exact_degree_over_fq(self, beta: tuple[int, ...], d_sub: int) -> bool:
        if d_sub < 2 or self.r % d_sub != 0:
            return False
        if self.pow(beta, self.q ** d_sub) != beta:
            return False
        for pf in _prime_factors(d_sub):
            if self.pow(beta, self.q ** (d_sub // pf)) == beta:
                return False
        return True


@functools.lru_cache(maxsize=64)
def _get_fq_extension(
    p: int, mod_poly_fq: tuple[int, ...] | None, mod_poly_ext: tuple[int, ...]
) -> ExactFqExtension:
    Fq = _get_base_field(p, mod_poly_fq)
    return ExactFqExtension(Fq, mod_poly_ext)


def _validate_ext_elem(raw: Any, q: int, r: int, ctx: str) -> tuple[int, ...]:
    if not isinstance(raw, list) or len(raw) != r:
        raise ValueError(f"{ctx}: expected length-{r} list over F_{q}")
    vals = tuple(_require_int(c, f"{ctx}[{i}]") for i, c in enumerate(raw))
    if any(not (0 <= c < q) for c in vals):
        raise ValueError(f"{ctx}: coefficient out of [0, {q})")
    return vals


def _validate_ssrs_basis_pair(
    K: ExactFqExtension, e1: tuple[int, ...], e2: tuple[int, ...], d_sub: int, ctx: str
) -> None:
    """Verify e1, e2 in F_{q^{d_sub}}, e1 != 0, and e2 * e1^{-1} has exact degree d_sub over F_q."""
    if e1 == K.zero or e2 == K.zero:
        raise ValueError(f"{ctx}: e1 and e2 must be nonzero")
    if not K.in_subfield(e1, d_sub):
        raise ValueError(f"{ctx}: e1={e1} not in subfield F_{K.q}^{d_sub}")
    if not K.in_subfield(e2, d_sub):
        raise ValueError(f"{ctx}: e2={e2} not in subfield F_{K.q}^{d_sub}")
    beta = K.mul(e2, K.inv(e1))
    if not K.has_exact_degree_over_fq(beta, d_sub):
        raise ValueError(f"{ctx}: e2*e1^-1={beta} does not have exact degree d_sub={d_sub} over F_{K.q}")


def verify_distance_cert(
    cert: Any, ctx: str, *, zeros: frozenset[int], n_len: int, step: int
) -> int:
    """Verify exact BCH/Hartmann-Tzeng or Roos distance certificate on zeros subset Z_{n_len*step}."""
    if not isinstance(cert, dict):
        raise ValueError(f"{ctx}: cert must be a JSON object")
    keys = set(cert.keys())
    modulus = n_len * step
    if keys == HT_CERT_KEYS:
        z0 = _require_int(cert["z0"], f"{ctx}.z0")
        c1 = _require_int(cert["c1"], f"{ctx}.c1")
        c2 = _require_int(cert["c2"], f"{ctx}.c2")
        delta = _require_int(cert["delta"], f"{ctx}.delta")
        s = _require_int(cert["s"], f"{ctx}.s")
        if not (0 <= z0 < modulus) or delta < 2 or s < 0 or delta + s > n_len:
            raise ValueError(f"{ctx}: invalid HT params")
        if not (1 <= c1 < n_len) or math.gcd(c1, n_len) != 1:
            raise ValueError(f"{ctx}: gcd(c1={c1}, n={n_len}) != 1")
        if not (0 <= c2 < n_len):
            raise ValueError(f"{ctx}: c2={c2} out of range [0, {n_len})")
        if s > 0 and (not (1 <= c2 < n_len) or math.gcd(c2, n_len) != 1):
            raise ValueError(f"{ctx}: gcd(c2={c2}, n={n_len}) != 1")
        d1 = (c1 * step) % modulus
        d2 = (c2 * step) % modulus
        for j in range(s + 1):
            for i in range(delta - 1):
                if (z0 + i * d1 + j * d2) % modulus not in zeros:
                    raise ValueError(f"{ctx}: HT missing zero at i={i}, j={j}")
        return delta + s
    if keys == ROOS_CERT_KEYS:
        z0 = _require_int(cert["z0"], f"{ctx}.z0")
        c1 = _require_int(cert["c1"], f"{ctx}.c1")
        c2 = _require_int(cert["c2"], f"{ctx}.c2")
        delta = _require_int(cert["delta"], f"{ctx}.delta")
        J_raw = cert["J"]
        if not isinstance(J_raw, list) or not J_raw:
            raise ValueError(f"{ctx}: Roos J must be non-empty")
        J = sorted(_require_int(x, f"{ctx}.J[{i}]") for i, x in enumerate(J_raw))
        if len(set(J)) != len(J) or J[0] < 0 or J[-1] >= n_len:
            raise ValueError(f"{ctx}: invalid Roos J")
        if not (0 <= z0 < modulus) or delta < 2 or delta + len(J) - 1 > n_len:
            raise ValueError(f"{ctx}: invalid Roos params")
        if not (1 <= c1 < n_len) or math.gcd(c1, n_len) != 1:
            raise ValueError(f"{ctx}: gcd(c1, n) != 1")
        if not (0 <= c2 < n_len):
            raise ValueError(f"{ctx}: c2={c2} out of range [0, {n_len})")
        if len(J) > 1 and (not (1 <= c2 < n_len) or math.gcd(c2, n_len) != 1):
            raise ValueError(f"{ctx}: gcd(c2, n) != 1")
        holes = (J[-1] - J[0] + 1) - len(J)
        if holes > delta - 2:
            raise ValueError(f"{ctx}: Roos holes={holes} > delta-2={delta - 2}")
        d1 = (c1 * step) % modulus
        d2 = (c2 * step) % modulus
        for j in J:
            for i in range(delta - 1):
                if (z0 + i * d1 + j * d2) % modulus not in zeros:
                    raise ValueError(f"{ctx}: Roos missing zero at i={i}, j={j}")
        return delta + len(J) - 1
    raise ValueError(f"{ctx}: unrecognized distance cert keys {sorted(keys)}")


@functools.lru_cache(maxsize=512)
def _coset_structure(q: int, M: int, g: int) -> tuple[dict[int, int], dict[int, int], tuple[int, ...]]:
    """Compute q-cyclotomic cosets of {x in Z_M : x == 1 mod g}."""
    res_req = 1 % g
    cid: dict[int, int] = {}
    cpos: dict[int, int] = {}
    csz: list[int] = []
    for x in range(res_req, M, g):
        if x in cid:
            continue
        ci = len(csz)
        cur = x
        pos = 0
        while cur not in cid:
            cid[cur] = ci
            cpos[cur] = pos
            cur = (cur * q) % M
            pos += 1
        csz.append(pos)
    return cid, cpos, tuple(csz)


def _ssrs_closure_and_codim(
    q: int, M: int, g: int, d_sub: int, Z_gen: list[int]
) -> tuple[frozenset[int], int]:
    """Compute exact q^{d_sub}-closure Z_bar and exact F_q-codimension of D = D_RS(Z_gen) cap V^n."""
    cid, cpos, csz = _coset_structure(q, M, g)
    qd = pow(q, d_sub, M)
    Z_bar: set[int] = set()
    used_res: dict[int, int] = {}
    codim = 0
    for x in Z_gen:
        cur = x
        while cur not in Z_bar:
            Z_bar.add(cur)
            cur = (cur * qd) % M
        ci = cid[x]
        mc = csz[ci]
        res = cpos[x] % d_sub
        if ci not in used_res:
            if mc % d_sub == 0:
                used_res[ci] = res
                codim += mc
            else:
                used_res[ci] = -1
                codim += 2 * mc
        elif used_res[ci] != -1 and used_res[ci] != res:
            used_res[ci] = -1
            codim += mc
    return frozenset(Z_bar), codim


def _minimal_q_dsub_reps(Z_set: frozenset[int], q: int, M: int, d_sub: int) -> list[int]:
    """Pick one canonical minimal generator per q^{d_sub}-subcoset in Z_set."""
    qd = pow(q, d_sub, M)
    covered: set[int] = set()
    reps: list[int] = []
    for x in sorted(Z_set):
        if x in covered:
            continue
        reps.append(x)
        cur = x
        while cur not in covered:
            covered.add(cur)
            cur = (cur * qd) % M
    return reps


@functools.lru_cache(maxsize=64)
def _subgroup_powers(
    p: int,
    mod_poly_fq: tuple[int, ...] | None,
    mod_poly_ext: tuple[int, ...],
    alpha: tuple[int, ...],
    N: int,
) -> tuple[tuple[tuple[int, ...], ...], tuple[int, ...] | None]:
    """Verify alpha has exact order N in K^* and cache all powers alpha^0..alpha^{N-1}."""
    K = _get_fq_extension(p, mod_poly_fq, mod_poly_ext)
    if not K.has_exact_order(alpha, N):
        raise ValueError(f"alpha={alpha} does not have exact order N={N}")
    pows: list[tuple[int, ...]] = [K.one]
    for _ in range(1, N):
        pows.append(K.mul(pows[-1], alpha))
    if K.mul(pows[-1], alpha) != K.one:
        raise ValueError(f"alpha^{N} != 1")
    if K.q == 2:
        pows_int = tuple(sum((v[l] << l) for l in range(K.r)) for v in pows)
        return tuple(pows), pows_int
    return tuple(pows), None


@functools.lru_cache(maxsize=64)
def _scaled_subgroup_powers(
    p: int,
    mod_poly_fq: tuple[int, ...] | None,
    mod_poly_ext: tuple[int, ...],
    alpha: tuple[int, ...],
    e1: tuple[int, ...],
    e2: tuple[int, ...],
    N: int,
) -> tuple[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]]:
    """Cache (e1 * alpha^u, e2 * alpha^u) for u = 0..N-1."""
    K = _get_fq_extension(p, mod_poly_fq, mod_poly_ext)
    pows, _ = _subgroup_powers(p, mod_poly_fq, mod_poly_ext, alpha, N)
    p1 = tuple(K.mul(e1, v) for v in pows)
    p2 = tuple(K.mul(e2, v) for v in pows)
    return p1, p2


def _explicit_symplectic_gram_rank(
    Fq: ExactFiniteField,
    A_rows: list[list[int]],
    B_rows: list[list[int]],
    weights: list[int],
    ctx: str,
) -> int:
    """Compute exact F_q-rank of skew-symmetric Gram matrix G * Omega_w * G^T."""
    R = len(A_rows)
    if R != len(B_rows):
        raise ValueError(f"{ctx}: A_rows/B_rows length mismatch")
    if R == 0:
        return 0
    n = len(weights)
    if Fq.size == 2:
        # Weights over F_2^* are identically 1; bit-pack rows for fast exact inner products
        if any(w != 1 for w in weights):
            raise ValueError(f"{ctx}: F_2 weights must all equal 1")
        a_masks: list[int] = []
        b_masks: list[int] = []
        for u in range(R):
            au, bu = A_rows[u], B_rows[u]
            am = 0
            bm = 0
            for j in range(n):
                if au[j]:
                    am |= 1 << j
                if bu[j]:
                    bm |= 1 << j
            a_masks.append(am)
            b_masks.append(bm)
        gram: list[list[int]] = [[0] * R for _ in range(R)]
        for u in range(R):
            am_u, bm_u = a_masks[u], b_masks[u]
            for v in range(u + 1, R):
                ip = _popcount_py39((am_u & b_masks[v]) ^ (bm_u & a_masks[v])) & 1
                if ip:
                    gram[u][v] = 1
                    gram[v][u] = 1
        return Fq.rank(gram)

    mt, at, st, nt = Fq.mul_tbl, Fq.add_tbl, Fq.sub_tbl, Fq.neg_tbl
    # Pre-multiply B_rows by weights: w_j*(a1*b2 - b1*a2) = a1*(w_j*b2) - (w_j*b1)*a2
    Bw_rows = [[mt[weights[j]][B_rows[u][j]] for j in range(n)] for u in range(R)]
    gram_q: list[list[int]] = [[0] * R for _ in range(R)]
    for u in range(R):
        au, bwu = A_rows[u], Bw_rows[u]
        for v in range(u + 1, R):
            av, bwv = A_rows[v], Bw_rows[v]
            acc = 0
            for j in range(n):
                diff = st[mt[au[j]][bwv[j]]][mt[bwu[j]][av[j]]]
                if diff:
                    acc = at[acc][diff]
            if acc:
                gram_q[u][v] = acc
                gram_q[v][u] = nt[acc]
    return Fq.rank(gram_q)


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


def _resolve_cx_aux(
    aux_id: Any,
    *,
    q: int,
    c: int,
    available_cells: dict[str, dict[str, Any]] | None,
    ctx: str,
) -> tuple[int, int, str, list[str]]:
    """Resolve auxiliary quantum code [[n_aux, >= c, d_aux]]_q for Construction X."""
    if aux_id == "identity":
        return c, 1, "fq_linear_stabilizer", []
    if available_cells is None:
        raise ValueError(f"{ctx}: non-identity aux {aux_id!r} requires available_cells")
    aq, n_aux, k_aux, d_aux, _, afam = _verify_parent_cell(aux_id, available_cells, ctx)
    if aq != q:
        raise ValueError(f"{ctx}: aux alphabet q={aq} != {q}")
    if k_aux < c:
        raise ValueError(f"{ctx}: aux k={k_aux} < required c={c}")
    if d_aux < 1 or n_aux < k_aux:
        raise ValueError(f"{ctx}: invalid aux params n={n_aux}, k={k_aux}, d={d_aux}")
    out_fam = "fq_linear_stabilizer" if (_is_prime(q) or afam in FQ_LINEAR_FAMILIES) else "additive_stabilizer"
    return n_aux, d_aux, out_fam, [str(aux_id)]


def _verify_ssrs_cx_common(
    wit: dict[str, Any],
    *,
    extended: bool,
    available_cells: dict[str, dict[str, Any]] | None,
) -> dict[str, Any]:
    """Verify general constacyclic / shifted / q^{d_sub}-closed SSRS Construction X (and extended n_cyc+1)."""
    wid = wit["id"]
    base_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure_to", "mode",
        "g", "r", "d_sub", "s",
        "mod_poly_fq", "mod_poly_ext", "alpha", "e1", "e2",
        "Z_1_gen", "c", "cert1", "cert0", "aux_cell_id",
    }
    if extended:
        exp_keys = base_keys | {"n_cyc", "cert1_ext", "cert0_ext"}
    else:
        exp_keys = base_keys | {"n_base"}
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")

    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n_tot = _require_int(wit["n"], f"{wid}.n")
    k_tot = _require_int(wit["k"], f"{wid}.k")
    d_tot = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    g = _require_int(wit["g"], f"{wid}.g")
    r = _require_int(wit["r"], f"{wid}.r")
    d_sub = _require_int(wit["d_sub"], f"{wid}.d_sub")
    s = _require_int(wit["s"], f"{wid}.s")
    c_claim = _require_int(wit["c"], f"{wid}.c")

    if not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid prime power (p={p}, m={m}, q={q})")
    # Honest purity rule for all Construction X witnesses
    if pt != 1 or mode != "degenerate":
        raise ValueError(f"{wid}: Construction X must have pure_to=1 and mode='degenerate' (got pure_to={pt}, mode={mode!r})")
    if k_tot < 1:
        raise ValueError(f"{wid}: Construction X requires k >= 1 (got k={k_tot})")
    if c_claim < 1:
        raise ValueError(f"{wid}: Construction X requires Gram half-rank c >= 1 (got c={c_claim})")

    n_cyc = _require_int(wit["n_cyc"], f"{wid}.n_cyc") if extended else _require_int(wit["n_base"], f"{wid}.n_base")
    if n_cyc < 3 or math.gcd(n_cyc, q) != 1:
        raise ValueError(f"{wid}: invalid cyclic length {n_cyc} for q={q}")
    if g < 1 or (q - 1) % g != 0:
        raise ValueError(f"{wid}: g={g} must divide q-1={q - 1}")
    if extended and (g != 1 or s != 0):
        raise ValueError(f"{wid}: ssrs_ext_cx requires g=1 and s=0")

    M = g * n_cyc
    r_exact = _mult_order(q, M)
    if r != r_exact or not (2 <= r <= MAX_SSRS_R):
        raise ValueError(f"{wid}: r={r} != ord_{M}({q})={r_exact} or out of [2, {MAX_SSRS_R}]")
    if d_sub < 2 or r % d_sub != 0:
        raise ValueError(f"{wid}: invalid d_sub={d_sub} for r={r}")
    if not (0 <= s < M) or (s * (q - 1)) % M != 0 or (s + 2) % g != 0:
        raise ValueError(f"{wid}: invalid F_q^*-twist shift s={s} for (q={q}, g={g}, M={M})")

    mp_fq = _validate_mod_poly_fp(wit["mod_poly_fq"], p, m, f"{wid}.mod_poly_fq")
    raw_mpe = wit["mod_poly_ext"]
    if not isinstance(raw_mpe, list) or len(raw_mpe) != r + 1:
        raise ValueError(f"{wid}: mod_poly_ext must have length {r + 1}")
    mp_ext = tuple(_require_int(c_v, f"{wid}.mod_poly_ext[{i}]") for i, c_v in enumerate(raw_mpe))
    K = _get_fq_extension(p, mp_fq, mp_ext)

    alpha = _validate_ext_elem(wit["alpha"], q, r, f"{wid}.alpha")
    e1 = _validate_ext_elem(wit["e1"], q, r, f"{wid}.e1")
    e2 = _validate_ext_elem(wit["e2"], q, r, f"{wid}.e2")
    _validate_ssrs_basis_pair(K, e1, e2, d_sub, wid)

    pows, _ = _subgroup_powers(p, mp_fq, mp_ext, alpha, M)
    p1, p2 = _scaled_subgroup_powers(p, mp_fq, mp_ext, alpha, e1, e2, M)

    # Verify gamma = alpha^s lies in F_q^*
    gam_elem = pows[s]
    if gam_elem[0] == 0 or any(gam_elem[i] != 0 for i in range(1, r)):
        raise ValueError(f"{wid}: alpha^{s} is not in F_{q}^*")
    gam = gam_elem[0]
    gam_pows = [1] * n_cyc
    for j in range(1, n_cyc):
        gam_pows[j] = K.Fq.mul(gam_pows[j - 1], gam)

    raw_Z = wit["Z_1_gen"]
    if not isinstance(raw_Z, list) or not raw_Z:
        raise ValueError(f"{wid}: Z_1_gen must be a non-empty list")
    res_req = 1 % g
    Z_1_gen: list[int] = []
    seen_z: set[int] = set()
    for idx, z_raw in enumerate(raw_Z):
        z = _require_int(z_raw, f"{wid}.Z_1_gen[{idx}]")
        if not (0 <= z < M) or z % g != res_req or z in seen_z:
            raise ValueError(f"{wid}: invalid/duplicate Z_1_gen[{idx}]={z}")
        seen_z.add(z)
        Z_1_gen.append(z)

    # Exact q^{d_sub}-closure Z_{1,bar} and exact F_q-codimension s_1 = dim(S_1)
    Z_1_bar, s_1 = _ssrs_closure_and_codim(q, M, g, d_sub, Z_1_gen)
    if extended and 0 in Z_1_bar:
        raise ValueError(f"{wid}: ssrs_ext_cx requires 0 not in Z_1_bar")

    # Exact algebraic partition Z_{1,bar} = Z_0 U Z_bad guaranteeing S_0 perp_s S_1
    forb_q_inv = [pow(pow(q, t, M), -1, M) for t in range(1, r) if t % d_sub != 0]
    Z_bad_set: set[int] = set()
    for z in Z_1_bar:
        for fqi in forb_q_inv:
            if (-(z + s) * fqi) % M in Z_1_bar:
                Z_bad_set.add(z)
                break
    Z_0 = Z_1_bar - Z_bad_set
    if not Z_bad_set:
        raise ValueError(f"{wid}: Z_bad is empty (code is already self-orthogonal; c=0)")

    # Build explicit G_bad over minimal q^{d_sub}-orbit reps of Z_bad and compute EXACT Gram rank 2c
    Z_bad_gen = _minimal_q_dsub_reps(frozenset(Z_bad_set), q, M, d_sub)
    A_bad: list[list[int]] = []
    B_bad: list[list[int]] = []
    for z in Z_bad_gen:
        a_blk = [[0] * n_cyc for _ in range(r)]
        b_blk = [[0] * n_cyc for _ in range(r)]
        for j in range(n_cyc):
            idx_m = (z * j) % M
            v1 = p1[idx_m]
            v2 = p2[idx_m]
            for l in range(r):
                a_blk[l][j] = v1[l]
                b_blk[l][j] = v2[l]
        A_bad.extend(a_blk)
        B_bad.extend(b_blk)

    rk_gram = _explicit_symplectic_gram_rank(K.Fq, A_bad, B_bad, gam_pows, f"{wid}.gram")
    if rk_gram % 2 != 0 or rk_gram < 2:
        raise ValueError(f"{wid}: invalid symplectic Gram rank {rk_gram}")
    c_exact = rk_gram // 2
    if c_claim != c_exact:
        raise ValueError(f"{wid}: claimed c={c_claim} != exact symplectic Gram half-rank {c_exact}")

    # Distance certificates on Z_{1,bar} and Z_0 (and extended + {0} when extended=True)
    d1_cyc = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z_1_bar, n_len=n_cyc, step=g)
    if not Z_0:
        if wit["cert0"] is not None:
            raise ValueError(f"{wid}: cert0 must be null when Z_0 is empty")
        d2_cyc = 1
    else:
        d2_cyc = verify_distance_cert(wit["cert0"], f"{wid}.cert0", zeros=Z_0, n_len=n_cyc, step=g)

    if not extended:
        d1, d2 = d1_cyc, d2_cyc
        n_eff = n_cyc
        s_1_eff = s_1
    else:
        d1_zero = verify_distance_cert(
            wit["cert1_ext"], f"{wid}.cert1_ext", zeros=Z_1_bar | {0}, n_len=n_cyc, step=1
        )
        d2_zero = verify_distance_cert(
            wit["cert0_ext"], f"{wid}.cert0_ext", zeros=Z_0 | {0}, n_len=n_cyc, step=1
        )
        d1 = min(d1_cyc + 1, d1_zero)
        d2 = min(d2_cyc + 1, d2_zero)
        n_eff = n_cyc + 1
        s_1_eff = s_1 + 2

    n_aux, d_aux, out_fam, parents = _resolve_cx_aux(
        wit["aux_cell_id"], q=q, c=c_exact, available_cells=available_cells, ctx=f"{wid}.aux"
    )
    if n_tot != n_eff + n_aux:
        raise ValueError(f"{wid}: n={n_tot} != n_eff + n_aux = {n_eff + n_aux}")
    exp_k = n_eff - s_1_eff + c_exact
    if exp_k < 1 or k_tot != exp_k:
        raise ValueError(f"{wid}: k={k_tot} != n_eff - s_1_eff + c = {exp_k}")
    d_bound = min(d1, d2 + d_aux)
    if d_tot > d_bound:
        raise ValueError(f"{wid}: claimed d={d_tot} > min(d1={d1}, d2+d_aux={d2 + d_aux}) = {d_bound}")

    return {
        "q": q, "n": n_tot, "k": k_tot, "d": d_tot, "pure_to": 1, "mode": "degenerate",
        "family": out_fam, "parents": parents,
    }


def _eso_reps_pair(q: int, N: int, r: int, d_sub: int, Z_0: frozenset[int], Z_1: frozenset[int]) -> tuple[int, ...]:
    """Return distinct q-cyclotomic coset reps of E_SO(Z_0, Z_1) mod N."""
    if not Z_0:
        return ()
    forb_q = [pow(q, t, N) for t in range(1, r) if t % d_sub != 0]
    eso_raw: set[int] = set()
    for i1 in Z_0:
        for i2 in Z_1:
            for fq in forb_q:
                eso_raw.add((i1 + fq * i2) % N)
    covered: set[int] = set()
    reps: list[int] = []
    for e in sorted(eso_raw):
        if e not in covered:
            reps.append(e)
            cur = e
            while cur not in covered:
                covered.add(cur)
                cur = (cur * q) % N
    return tuple(reps)


def _verify_ssrs_puncture_cyclic_cx(
    wit: dict[str, Any],
    *,
    available_cells: dict[str, dict[str, Any]] | None,
) -> dict[str, Any]:
    """Verify symplectic-punctured cyclic subgroup SSRS Construction X."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure_to", "mode",
        "n_base", "r", "d_sub", "N", "mod_poly_fq", "mod_poly_ext",
        "alpha", "e1", "e2", "Z_1_gen", "Z_0_gen", "c", "cert1", "cert0",
        "mu_nonzero", "aux_cell_id",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")

    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n_tot = _require_int(wit["n"], f"{wid}.n")
    k_tot = _require_int(wit["k"], f"{wid}.k")
    d_tot = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    n_base = _require_int(wit["n_base"], f"{wid}.n_base")
    r = _require_int(wit["r"], f"{wid}.r")
    d_sub = _require_int(wit["d_sub"], f"{wid}.d_sub")
    N = _require_int(wit["N"], f"{wid}.N")
    c_claim = _require_int(wit["c"], f"{wid}.c")

    if not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid prime power")
    if pt != 1 or mode != "degenerate":
        raise ValueError(f"{wid}: Construction X must have pure_to=1 and mode='degenerate'")
    if k_tot < 1 or c_claim < 1:
        raise ValueError(f"{wid}: Construction X requires k >= 1 and c >= 1")
    if not (2 <= r <= MAX_SSRS_R) or d_sub < 2 or r % d_sub != 0:
        raise ValueError(f"{wid}: invalid (r={r}, d_sub={d_sub})")
    if N < 3 or N > MAX_SUBGROUP_N or not (1 <= n_base <= N) or math.gcd(N, p) != 1 or (q ** r - 1) % N != 0:
        raise ValueError(f"{wid}: invalid subgroup order N={N} or n_base={n_base}")

    mp_fq = _validate_mod_poly_fp(wit["mod_poly_fq"], p, m, f"{wid}.mod_poly_fq")
    raw_mpe = wit["mod_poly_ext"]
    if not isinstance(raw_mpe, list) or len(raw_mpe) != r + 1:
        raise ValueError(f"{wid}: mod_poly_ext must have length {r + 1}")
    mp_ext = tuple(_require_int(c_v, f"{wid}.mod_poly_ext[{i}]") for i, c_v in enumerate(raw_mpe))
    K = _get_fq_extension(p, mp_fq, mp_ext)

    alpha = _validate_ext_elem(wit["alpha"], q, r, f"{wid}.alpha")
    e1 = _validate_ext_elem(wit["e1"], q, r, f"{wid}.e1")
    e2 = _validate_ext_elem(wit["e2"], q, r, f"{wid}.e2")
    _validate_ssrs_basis_pair(K, e1, e2, d_sub, wid)

    pows, pows_int = _subgroup_powers(p, mp_fq, mp_ext, alpha, N)
    p1, p2 = _scaled_subgroup_powers(p, mp_fq, mp_ext, alpha, e1, e2, N)

    raw_Z1 = wit["Z_1_gen"]
    raw_Z0 = wit["Z_0_gen"]
    if not isinstance(raw_Z1, list) or not raw_Z1:
        raise ValueError(f"{wid}: Z_1_gen must be a non-empty list")
    if not isinstance(raw_Z0, list):
        raise ValueError(f"{wid}: Z_0_gen must be a list")

    Z_1_gen: list[int] = []
    seen_1: set[int] = set()
    for idx, z_raw in enumerate(raw_Z1):
        z = _require_int(z_raw, f"{wid}.Z_1_gen[{idx}]")
        if not (0 <= z < N) or z in seen_1:
            raise ValueError(f"{wid}: invalid/duplicate Z_1_gen[{idx}]={z}")
        seen_1.add(z)
        Z_1_gen.append(z)

    Z_0_gen: list[int] = []
    seen_0: set[int] = set()
    for idx, z_raw in enumerate(raw_Z0):
        z = _require_int(z_raw, f"{wid}.Z_0_gen[{idx}]")
        if not (0 <= z < N) or z in seen_0:
            raise ValueError(f"{wid}: invalid/duplicate Z_0_gen[{idx}]={z}")
        seen_0.add(z)
        Z_0_gen.append(z)

    Z_1_bar, _ = _ssrs_closure_and_codim(q, N, 1, d_sub, Z_1_gen)
    Z_0_bar = frozenset() if not Z_0_gen else _ssrs_closure_and_codim(q, N, 1, d_sub, Z_0_gen)[0]
    if not (Z_0_bar < Z_1_bar):
        raise ValueError(f"{wid}: Z_0 must be a strict subset of Z_1_bar")
    Z_bad = Z_1_bar - Z_0_bar

    d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z_1_bar, n_len=N, step=1)
    if not Z_0_bar:
        if wit["cert0"] is not None:
            raise ValueError(f"{wid}: cert0 must be null when Z_0 is empty")
        d2 = 1
    else:
        d2 = verify_distance_cert(wit["cert0"], f"{wid}.cert0", zeros=Z_0_bar, n_len=N, step=1)

    raw_mu = wit["mu_nonzero"]
    if not isinstance(raw_mu, list) or len(raw_mu) != n_base:
        raise ValueError(f"{wid}: mu_nonzero must have length n_base={n_base}")
    pos_list: list[int] = []
    mu_vals: list[int] = []
    seen_pos: set[int] = set()
    for idx, item in enumerate(raw_mu):
        if not isinstance(item, list) or len(item) != 2:
            raise ValueError(f"{wid}: mu_nonzero[{idx}] must be [pos, val]")
        pos = _require_int(item[0], f"{wid}.mu[{idx}][0]")
        val = _require_int(item[1], f"{wid}.mu[{idx}][1]")
        if not (0 <= pos < N) or pos in seen_pos or not (1 <= val < q):
            raise ValueError(f"{wid}: invalid/duplicate mu_nonzero[{idx}]={item}")
        seen_pos.add(pos)
        pos_list.append(pos)
        mu_vals.append(val)

    # Verify exact S_0(mu) perp_s S_1(mu) via E_SO(Z_0_bar, Z_1_bar)
    eso_reps = _eso_reps_pair(q, N, r, d_sub, Z_0_bar, Z_1_bar)
    if q == 2 and pows_int is not None:
        for e in eso_reps:
            acc_bits = 0
            for pos in pos_list:
                acc_bits ^= pows_int[(e * pos) % N]
            if acc_bits != 0:
                raise ValueError(f"{wid}: S_0 perp_s S_1 failed at E_SO rep e={e}")
    else:
        at, mt = K.Fq.add_tbl, K.Fq.mul_tbl
        for e in eso_reps:
            acc = [0] * r
            for pos, mv in zip(pos_list, mu_vals):
                pv = pows[(e * pos) % N]
                m_mv = mt[mv]
                for l in range(r):
                    if pv[l]:
                        acc[l] = at[acc[l]][m_mv[pv[l]]]
            if any(acc):
                raise ValueError(f"{wid}: S_0 perp_s S_1 failed at E_SO rep e={e}")

    # Exact explicit rank s_1 = rank_Fq(G_{S_1}|_S) on punctured support S
    Z_1_reps = _minimal_q_dsub_reps(Z_1_bar, q, N, d_sub)
    S1_rows: list[list[int]] = []
    for z in Z_1_reps:
        a_blk = [[0] * n_base for _ in range(r)]
        b_blk = [[0] * n_base for _ in range(r)]
        for col_idx, pos in enumerate(pos_list):
            idx_p = (z * pos) % N
            v1 = p1[idx_p]
            v2 = p2[idx_p]
            for l in range(r):
                a_blk[l][col_idx] = v1[l]
                b_blk[l][col_idx] = v2[l]
        for l in range(r):
            S1_rows.append(a_blk[l] + b_blk[l])
    s_1 = K.Fq.rank(S1_rows)

    # Exact explicit symplectic Gram rank 2c = rank_Fq(G_bad * Omega_mu * G_bad^T)
    Z_bad_reps = _minimal_q_dsub_reps(Z_bad, q, N, d_sub)
    A_bad: list[list[int]] = []
    B_bad: list[list[int]] = []
    for z in Z_bad_reps:
        a_blk = [[0] * n_base for _ in range(r)]
        b_blk = [[0] * n_base for _ in range(r)]
        for col_idx, pos in enumerate(pos_list):
            idx_p = (z * pos) % N
            v1 = p1[idx_p]
            v2 = p2[idx_p]
            for l in range(r):
                a_blk[l][col_idx] = v1[l]
                b_blk[l][col_idx] = v2[l]
        A_bad.extend(a_blk)
        B_bad.extend(b_blk)

    rk_gram = _explicit_symplectic_gram_rank(K.Fq, A_bad, B_bad, mu_vals, f"{wid}.gram")
    if rk_gram % 2 != 0 or rk_gram < 2:
        raise ValueError(f"{wid}: invalid symplectic Gram rank {rk_gram}")
    c_exact = rk_gram // 2
    if c_claim != c_exact:
        raise ValueError(f"{wid}: claimed c={c_claim} != exact symplectic Gram half-rank {c_exact}")

    n_aux, d_aux, out_fam, parents = _resolve_cx_aux(
        wit["aux_cell_id"], q=q, c=c_exact, available_cells=available_cells, ctx=f"{wid}.aux"
    )
    if n_tot != n_base + n_aux:
        raise ValueError(f"{wid}: n={n_tot} != n_base + n_aux = {n_base + n_aux}")
    exp_k = n_base - s_1 + c_exact
    if exp_k < 1 or k_tot != exp_k:
        raise ValueError(f"{wid}: k={k_tot} != n_base - s_1 + c = {exp_k}")
    d_bound = min(d1, d2 + d_aux)
    if d_tot > d_bound:
        raise ValueError(f"{wid}: claimed d={d_tot} > min(d1={d1}, d2+d_aux={d2 + d_aux}) = {d_bound}")

    return {
        "q": q, "n": n_tot, "k": k_tot, "d": d_tot, "pure_to": 1, "mode": "degenerate",
        "family": out_fam, "parents": parents,
    }


@functools.lru_cache(maxsize=256)
def _poly_eso_pair_signatures(q: int, r: int, d_sub: int, L0: int, L1: int) -> tuple[tuple[int, int], ...]:
    """Return canonical (e, z0) signatures for E_SO({0..L0-1}, {0..L1-1}) on affine K."""
    if L0 == 0:
        return ()
    Q_m1 = q ** r - 1
    seen: set[tuple[int, int]] = set()
    out: list[tuple[int, int]] = []
    for t in range(1, r):
        if t % d_sub == 0:
            continue
        qt = q ** t
        for i1 in range(L0):
            for i2 in range(L1):
                e = i1 + qt * i2
                z0 = 1 if (i1 == 0 and i2 == 0) else 0
                if e == 0:
                    sig = (0, z0)
                else:
                    e_red = e % Q_m1 or Q_m1
                    orb = [((e_red * (q ** kk)) % Q_m1) or Q_m1 for kk in range(r)]
                    sig = (min(orb), z0)
                if sig not in seen:
                    seen.add(sig)
                    out.append((e, z0))
    return tuple(out)


def _verify_ssrs_puncture_poly_cx(
    wit: dict[str, Any],
    *,
    available_cells: dict[str, dict[str, Any]] | None,
) -> dict[str, Any]:
    """Verify symplectic-punctured affine K (or P^1(K) when L0=0) SSRS Construction X."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure_to", "mode",
        "n_base", "r", "d_sub", "L0", "L1", "mod_poly_fq", "mod_poly_ext",
        "e1", "e2", "c", "pts", "mu", "aux_cell_id",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")

    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n_tot = _require_int(wit["n"], f"{wid}.n")
    k_tot = _require_int(wit["k"], f"{wid}.k")
    d_tot = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    n_base = _require_int(wit["n_base"], f"{wid}.n_base")
    r = _require_int(wit["r"], f"{wid}.r")
    d_sub = _require_int(wit["d_sub"], f"{wid}.d_sub")
    L0 = _require_int(wit["L0"], f"{wid}.L0")
    L1 = _require_int(wit["L1"], f"{wid}.L1")
    c_claim = _require_int(wit["c"], f"{wid}.c")

    if not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid prime power")
    if pt != 1 or mode != "degenerate":
        raise ValueError(f"{wid}: Construction X must have pure_to=1 and mode='degenerate'")
    if k_tot < 1 or c_claim < 1:
        raise ValueError(f"{wid}: Construction X requires k >= 1 and c >= 1")
    if not (2 <= r <= MAX_SSRS_R) or d_sub < 2 or r % d_sub != 0:
        raise ValueError(f"{wid}: invalid (r={r}, d_sub={d_sub})")
    if not (0 <= L0 < L1 < n_base):
        raise ValueError(f"{wid}: require 0 <= L0 < L1 < n_base (got L0={L0}, L1={L1}, n_base={n_base})")

    mp_fq = _validate_mod_poly_fp(wit["mod_poly_fq"], p, m, f"{wid}.mod_poly_fq")
    raw_mpe = wit["mod_poly_ext"]
    if not isinstance(raw_mpe, list) or len(raw_mpe) != r + 1:
        raise ValueError(f"{wid}: mod_poly_ext must have length {r + 1}")
    mp_ext = tuple(_require_int(c_v, f"{wid}.mod_poly_ext[{i}]") for i, c_v in enumerate(raw_mpe))
    K = _get_fq_extension(p, mp_fq, mp_ext)

    e1 = _validate_ext_elem(wit["e1"], q, r, f"{wid}.e1")
    e2 = _validate_ext_elem(wit["e2"], q, r, f"{wid}.e2")
    _validate_ssrs_basis_pair(K, e1, e2, d_sub, wid)

    raw_pts = wit["pts"]
    raw_mu = wit["mu"]
    if not isinstance(raw_pts, list) or len(raw_pts) != n_base:
        raise ValueError(f"{wid}: pts must have length n_base={n_base}")
    if not isinstance(raw_mu, list) or len(raw_mu) != n_base:
        raise ValueError(f"{wid}: mu must have length n_base={n_base}")

    pts: list[tuple[int, ...] | str] = []
    seen_pts: set[Any] = set()
    mu_vec: list[int] = []
    for idx in range(n_base):
        pt_v = raw_pts[idx]
        if pt_v == "inf":
            if L0 != 0:
                raise ValueError(f"{wid}: 'inf' only permitted when L0 == 0 (got L0={L0})")
            if "inf" in seen_pts:
                raise ValueError(f"{wid}: duplicate 'inf' in pts")
            seen_pts.add("inf")
            pts.append("inf")
        else:
            ev = _validate_ext_elem(pt_v, q, r, f"{wid}.pts[{idx}]")
            if ev in seen_pts:
                raise ValueError(f"{wid}: duplicate point {ev} in pts")
            seen_pts.add(ev)
            pts.append(ev)
        mv = _require_int(raw_mu[idx], f"{wid}.mu[{idx}]")
        if not (1 <= mv < q):
            raise ValueError(f"{wid}: mu[{idx}]={mv} out of [1, {q})")
        mu_vec.append(mv)

    # Verify exact S_0(mu) perp_s S_1(mu) on affine K (trivial when L0 == 0)
    if L0 > 0:
        sigs = _poly_eso_pair_signatures(q, r, d_sub, L0, L1)
        at, mt = K.Fq.add_tbl, K.Fq.mul_tbl
        for e, z0 in sigs:
            acc = [0] * r
            for j, pt_v in enumerate(pts):
                mv = mu_vec[j]
                if pt_v == K.zero:
                    if z0:
                        acc[0] = at[acc[0]][mv]
                else:
                    if not (isinstance(pt_v, tuple)):
                        raise ValueError("invalid certificate invariant")
                    pv = K.pow(pt_v, e)
                    m_mv = mt[mv]
                    for l in range(r):
                        if pv[l]:
                            acc[l] = at[acc[l]][m_mv[pv[l]]]
            if any(acc):
                raise ValueError(f"{wid}: poly S_0 perp_s S_1 failed at (e={e}, z0={z0})")

    # Build explicit evaluation rows for i = 0..L1-1
    A_all: list[list[int]] = []
    B_all: list[list[int]] = []
    cur_pows: list[tuple[int, ...]] = [
        K.zero if pt_v == "inf" else K.one for pt_v in pts
    ]
    for i in range(L1):
        a_blk = [[0] * n_base for _ in range(r)]
        b_blk = [[0] * n_base for _ in range(r)]
        for j, pt_v in enumerate(pts):
            if pt_v == "inf":
                val = K.one if i == L1 - 1 else K.zero
            else:
                val = cur_pows[j]
            v1 = K.mul(val, e1)
            v2 = K.mul(val, e2)
            for l in range(r):
                a_blk[l][j] = v1[l]
                b_blk[l][j] = v2[l]
        A_all.extend(a_blk)
        B_all.extend(b_blk)
        if i + 1 < L1:
            for j, pt_v in enumerate(pts):
                if pt_v != "inf":
                    if not (isinstance(pt_v, tuple)):
                        raise ValueError("invalid certificate invariant")
                    cur_pows[j] = K.mul(cur_pows[j], pt_v)

    s_1 = K.Fq.rank([A_all[u] + B_all[u] for u in range(len(A_all))])
    A_bad = A_all[L0 * r:]
    B_bad = B_all[L0 * r:]
    rk_gram = _explicit_symplectic_gram_rank(K.Fq, A_bad, B_bad, mu_vec, f"{wid}.gram")
    if rk_gram % 2 != 0 or rk_gram < 2:
        raise ValueError(f"{wid}: invalid symplectic Gram rank {rk_gram}")
    c_exact = rk_gram // 2
    if c_claim != c_exact:
        raise ValueError(f"{wid}: claimed c={c_claim} != exact symplectic Gram half-rank {c_exact}")

    d1 = L1 + 1
    d2 = L0 + 1
    n_aux, d_aux, out_fam, parents = _resolve_cx_aux(
        wit["aux_cell_id"], q=q, c=c_exact, available_cells=available_cells, ctx=f"{wid}.aux"
    )
    if n_tot != n_base + n_aux:
        raise ValueError(f"{wid}: n={n_tot} != n_base + n_aux = {n_base + n_aux}")
    exp_k = n_base - s_1 + c_exact
    if exp_k < 1 or k_tot != exp_k:
        raise ValueError(f"{wid}: k={k_tot} != n_base - s_1 + c = {exp_k}")
    d_bound = min(d1, d2 + d_aux)
    if d_tot > d_bound:
        raise ValueError(f"{wid}: claimed d={d_tot} > min(d1={d1}, d2+d_aux={d2 + d_aux}) = {d_bound}")

    return {
        "q": q, "n": n_tot, "k": k_tot, "d": d_tot, "pure_to": 1, "mode": "degenerate",
        "family": out_fam, "parents": parents,
    }


def _verify_basis_expand(
    wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    """Verify exact F_{q^r} -> F_q symplectic basis expansion."""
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

    if kind == "ssrs_cx":
        return _verify_ssrs_cx_common(wit, extended=False, available_cells=available_cells)
    if kind == "ssrs_ext_cx":
        return _verify_ssrs_cx_common(wit, extended=True, available_cells=available_cells)
    if kind == "ssrs_puncture_cyclic_cx":
        return _verify_ssrs_puncture_cyclic_cx(wit, available_cells=available_cells)
    if kind == "ssrs_puncture_poly_cx":
        return _verify_ssrs_puncture_poly_cx(wit, available_cells=available_cells)

    if stage != 2:
        raise ValueError(f"{wid}: kind {kind!r} requires stage=2")
    if available_cells is None:
        raise ValueError(f"{wid}: stage-2 witness requires available_cells")
    if kind == "basis_expand":
        return _verify_basis_expand(wit, available_cells)
    if kind == "bundled_concat_stage2":
        return _verify_bundled_concat_stage2(wit, available_cells)
    raise ValueError(f"{wid}: unknown witness kind {kind!r}")
