"""Exact stabilizer construction checks for w7 track4."""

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
}

VALID_STABILIZER_FAMILIES: frozenset[str] = frozenset({
    "fq2_hermitian",
    "css",
    "graph_state",
    "fq_linear_stabilizer",
    "additive_stabilizer",
})

ALLOWED_RECORD_FAMILIES: dict[str, frozenset[str]] = {
    "fq2_hermitian": frozenset({"fq2_hermitian", "fq_linear_stabilizer", "additive_stabilizer"}),
    "css": frozenset({"css", "fq_linear_stabilizer", "additive_stabilizer"}),
    "fq_linear_stabilizer": frozenset({"fq_linear_stabilizer", "additive_stabilizer"}),
    "additive_stabilizer": frozenset({"additive_stabilizer"}),
}

WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")

HEX_RE = re.compile(r"^[0-9a-f]+$")

HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})

ROOS_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "J"})

_POP16 = [bin(i).count("1") for i in range(65536)]

_F4_MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))

_F4_INV = (0, 1, 3, 2)

_F4_CONJ = (0, 1, 3, 2)

_GP_CACHE: dict[tuple[int, frozenset[int]], int] = {}

_IRRED_F2_CACHE: dict[int, int] = {}

_F2_G_CACHE: dict[tuple[int, frozenset[int]], int] = {}

_F4_HDUAL_CACHE: dict[tuple[int, int, frozenset[int]], list[list[int]]] = {}

_QT_PARENT_D_CACHE: dict[tuple[Any, ...], tuple[int, list[list[int]]]] = {}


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
        raise ValueError(f"{name}: expected int, got {type(val).__name__}")
    return int(val)


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name}: expected bool, got {type(val).__name__}")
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
    out: list[int] = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        out.append(x)
    return out


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _f2_poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def _f2_poly_divmod(dividend: int, divisor: int) -> tuple[int, int]:
    if divisor == 0:
        raise ValueError("Division by zero polynomial over F_2")
    deg_d = divisor.bit_length() - 1
    q = 0
    rem = dividend
    while rem:
        deg_r = rem.bit_length() - 1
        if deg_r < deg_d:
            break
        sh = deg_r - deg_d
        q ^= 1 << sh
        rem ^= divisor << sh
    return q, rem


def _f2_poly_mod(dividend: int, divisor: int) -> int:
    return _f2_poly_divmod(dividend, divisor)[1]


def _f2_poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, _f2_poly_mod(a, b)
    return a


def _f2m_mul(a: int, b: int, irred: int, m: int) -> int:
    res = 0
    hi = 1 << m
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & hi:
            a ^= irred
        b >>= 1
    return res


def _f2m_pow(a: int, e: int, irred: int, m: int) -> int:
    res = 1
    base = a
    while e > 0:
        if e & 1:
            res = _f2m_mul(res, base, irred, m)
        base = _f2m_mul(base, base, irred, m)
        e >>= 1
    return res


def _is_irred_f2(poly: int, m: int) -> bool:
    if poly.bit_length() - 1 != m or not (poly & 1):
        return False

    def x_pow_2k_mod(k: int) -> int:
        cur = 2
        for _ in range(k):
            cur = _f2m_mul(cur, cur, poly, m)
        return cur

    if x_pow_2k_mod(m) != 2:
        return False
    for pf in _prime_factors(m):
        if _f2_poly_gcd(x_pow_2k_mod(m // pf) ^ 2, poly) != 1:
            return False
    return True


def _first_irred_f2(m: int) -> int:
    cached = _IRRED_F2_CACHE.get(m)
    if cached is not None:
        return cached
    if m == 1:
        _IRRED_F2_CACHE[1] = 0b11
        return 0b11
    for cand in range((1 << m) | 1, 1 << (m + 1), 2):
        if _is_irred_f2(cand, m):
            _IRRED_F2_CACHE[m] = cand
            return cand
    raise ValueError(f"No irreducible polynomial over F_2 of degree {m}")


def _primitive_element_f2m(irred: int, m: int) -> int:
    order = (1 << m) - 1
    pdivs = _prime_factors(order)
    for g in range(2, 1 << m):
        if all(_f2m_pow(g, order // pd, irred, m) != 1 for pd in pdivs):
            return g
    raise ValueError(f"No primitive element for F_{{2^{m}}}")


def _mult_order(base: int, mod: int) -> int:
    if mod == 1:
        return 1
    if math.gcd(base, mod) != 1:
        raise ValueError(f"gcd({base}, {mod}) != 1")
    cur = base % mod
    ord_val = 1
    while cur != 1:
        cur = (cur * base) % mod
        ord_val += 1
        if ord_val > mod:
            raise ValueError(f"Failed to compute mult order of {base} mod {mod}")
    return ord_val


def _f2_binary_cyclic_generator_from_z(z_set: set[int], n_len: int) -> int:
    """Compute exact g(x) = prod_{z in z_set} (x - alpha^z) in F_2[x] for 2-closed z_set."""
    key = (n_len, frozenset(z_set))
    cached = _F2_G_CACHE.get(key)
    if cached is not None:
        return cached
    m = _mult_order(2, n_len)
    irred = _first_irred_f2(m)
    prim = _primitive_element_f2m(irred, m)
    alpha = _f2m_pow(prim, ((1 << m) - 1) // n_len, irred, m)
    # Verify exact order of alpha
    if _f2m_pow(alpha, n_len, irred, m) != 1:
        raise ValueError("alpha^n != 1")
    for pf in _prime_factors(n_len):
        if _f2m_pow(alpha, n_len // pf, irred, m) == 1:
            raise ValueError("alpha does not have exact order n")

    visited: set[int] = set()
    g_poly = 1
    for z in sorted(z_set):
        if z in visited:
            continue
        coset: list[int] = []
        cur = z % n_len
        while cur not in visited:
            visited.add(cur)
            coset.append(cur)
            cur = (2 * cur) % n_len
        # Minimal polynomial prod_{c in coset} (x + alpha^c)
        poly = [1]
        for c in coset:
            root = _f2m_pow(alpha, c, irred, m)
            nxt = [0] * (len(poly) + 1)
            for i, cf in enumerate(poly):
                nxt[i + 1] ^= cf
                if cf:
                    nxt[i] ^= _f2m_mul(cf, root, irred, m)
            poly = nxt
        mp_int = 0
        for i, cf in enumerate(poly):
            if cf not in (0, 1):
                raise ValueError("Minimal polynomial failed to descend to F_2")
            if cf == 1:
                mp_int |= 1 << i
        g_poly = _f2_poly_mul(g_poly, mp_int)
    if g_poly.bit_length() - 1 != len(z_set):
        raise ValueError("g(x) degree mismatch")
    _F2_G_CACHE[key] = g_poly
    return g_poly


def _get_gp_cached(n_amb: int, zp: set[int]) -> int:
    key = (n_amb, frozenset(zp))
    g_p = _GP_CACHE.get(key)
    if g_p is None:
        g_p = _f2_binary_cyclic_generator_from_z(zp, n_amb)
        _GP_CACHE[key] = g_p
    return g_p


def _f2_rank_masks(rows: list[int]) -> int:
    basis: list[tuple[int, int]] = []
    for v in rows:
        cur = v
        for hb, b in basis:
            if (cur >> hb) & 1:
                cur ^= b
        if cur:
            basis.append((cur.bit_length() - 1, cur))
    return len(basis)


def _f2_cyclic_dual_rank_on_support(z_set: set[int], n_amb: int, w_mask: int) -> int:
    """Exact F_2 rank of (C^perp)_W where C is binary cyclic of length n_amb with defining set z_set."""
    g_poly = _f2_binary_cyclic_generator_from_z(z_set, n_amb)
    xn1 = (1 << n_amb) | 1
    h_poly, rem = _f2_poly_divmod(xn1, g_poly)
    if rem != 0:
        raise ValueError("g(x) does not divide x^N + 1")
    deg_h = n_amb - len(z_set)
    # Reciprocal h^*(x) of degree deg_h generates C^perp (dimension |z_set|)
    h_rec = 0
    for i in range(deg_h + 1):
        if (h_poly >> i) & 1:
            h_rec |= 1 << (deg_h - i)
    rows = [((h_rec << i) & w_mask) for i in range(len(z_set))]
    return _f2_rank_masks(rows)


def _f4_constacyclic_dual_basis(z_set: set[int], n_amb: int, r_tw: int) -> list[list[int]]:
    """Return exact |Z| x n_amb basis matrix over F_4 for Hermitian dual C^{perp_H}."""
    key = (n_amb, r_tw, frozenset(z_set))
    cached = _F4_HDUAL_CACHE.get(key)
    if cached is not None:
        return cached
    n_mod = r_tw * n_amb
    # Order of 4 mod n_mod -> field F_{2^{2*s}}
    s = _mult_order(4, n_mod)
    m_ext = 2 * s
    irred = _first_irred_f2(m_ext)
    prim = _primitive_element_f2m(irred, m_ext)
    ord_ext = (1 << m_ext) - 1
    # Canonical F_4 subfield in F_{2^{2s}}: omega_ext has order 3 (omega^2 + omega + 1 = 0)
    w_ext = _f2m_pow(prim, ord_ext // 3, irred, m_ext)
    w2_ext = _f2m_mul(w_ext, w_ext, irred, m_ext)
    ext_to_f4 = {0: 0, 1: 1, w_ext: 2, w2_ext: 3}
    f4_to_ext = (0, 1, w_ext, w2_ext)
    zeta = _f2m_pow(prim, ord_ext // n_mod, irred, m_ext)
    # Verify exact order n_mod
    if _f2m_pow(zeta, n_mod, irred, m_ext) != 1:
        raise ValueError("zeta^n_mod != 1")
    for pf in _prime_factors(n_mod):
        if _f2m_pow(zeta, n_mod // pf, irred, m_ext) == 1:
            raise ValueError("zeta lacks exact order n_mod")

    # Compute g(x) = prod_{z in z_set} (x - zeta^z) in F_4[x]
    poly_ext = [1]
    for z in sorted(z_set):
        rt = _f2m_pow(zeta, z, irred, m_ext)
        nxt = [0] * (len(poly_ext) + 1)
        for i, cf in enumerate(poly_ext):
            nxt[i + 1] ^= cf
            if cf:
                nxt[i] ^= _f2m_mul(cf, rt, irred, m_ext)
        poly_ext = nxt
    g_f4: list[int] = []
    for cf in poly_ext:
        if cf not in ext_to_f4:
            raise ValueError("g(x) failed to descend to F_4[x]")
        g_f4.append(ext_to_f4[cf])

    # Gamma = zeta^{n_amb} in F_4^* (1 if r_tw == 1, omega or omega^2 if r_tw == 3)
    gamma_ext = _f2m_pow(zeta, n_amb, irred, m_ext)
    if gamma_ext not in ext_to_f4:
        raise ValueError("gamma not in F_4^*")
    gamma = ext_to_f4[gamma_ext]

    # Divide (x^{n_amb} + gamma) by g_f4 in F_4[x]
    rem = [0] * (n_amb + 1)
    rem[0] = gamma
    rem[n_amb] = 1
    deg_g = len(g_f4) - 1
    h_f4 = [0] * (n_amb - deg_g + 1)
    for i in range(n_amb, deg_g - 1, -1):
        c = rem[i]
        if c:
            h_f4[i - deg_g] = c
            sh = i - deg_g
            for j in range(deg_g + 1):
                if g_f4[j]:
                    rem[sh + j] ^= _F4_MUL[c][g_f4[j]]
    if any(rem):
        raise ValueError("g(x) does not divide x^N + gamma over F_4[x]")

    # Hermitian-reciprocal h^{perp_H}(x) = x^{deg_h} * conj(h(1/x)) generates C^{perp_H}
    deg_h = n_amb - deg_g
    h_dual = [_F4_CONJ[h_f4[deg_h - i]] for i in range(deg_h + 1)]
    # Rows of H_dual: x^i * h_dual(x) for i = 0 .. deg_g - 1
    rows: list[list[int]] = []
    for i in range(deg_g):
        row = [0] * n_amb
        for j, cv in enumerate(h_dual):
            row[i + j] = cv
        rows.append(row)
    _F4_HDUAL_CACHE[key] = rows
    return rows


def _f4_rank(mat: list[list[int]]) -> int:
    A = [list(r) for r in mat]
    nr = len(A)
    if nr == 0:
        return 0
    nc = len(A[0])
    rk = 0
    for col in range(nc):
        piv = -1
        for r in range(rk, nr):
            if A[r][col]:
                piv = r
                break
        if piv < 0:
            continue
        if piv != rk:
            A[rk], A[piv] = A[piv], A[rk]
        iv = _F4_INV[A[rk][col]]
        row_rk = A[rk]
        if iv != 1:
            for c in range(col, nc):
                if row_rk[c]:
                    row_rk[c] = _F4_MUL[row_rk[c]][iv]
        for r in range(rk + 1, nr):
            fac = A[r][col]
            if fac:
                row_r = A[r]
                row_r[col] = 0
                for c in range(col + 1, nc):
                    if row_rk[c]:
                        row_r[c] ^= _F4_MUL[fac][row_rk[c]]
        rk += 1
        if rk == nr:
            break
    return rk


def _fp_strip(a: list[int], p: int) -> list[int]:
    out = [c % p for c in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def _fp_poly_mul_mod(a: list[int], b: list[int], mod_poly: list[int], p: int) -> list[int]:
    deg = len(mod_poly) - 1
    prod = [0] * (len(a) + len(b))
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    prod[i + j] = (prod[i + j] + ai * bj) % p
    for i in range(len(prod) - 1, deg - 1, -1):
        c = prod[i]
        if c:
            sh = i - deg
            for j in range(deg + 1):
                if mod_poly[j]:
                    prod[sh + j] = (prod[sh + j] - c * mod_poly[j]) % p
    return _fp_strip(prod[:deg], p)


def _fp_poly_pow_mod(base: list[int], exp: int, mod_poly: list[int], p: int) -> list[int]:
    res = [1]
    cur = _fp_strip(base, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _fp_poly_mul_mod(res, cur, mod_poly, p)
        cur = _fp_poly_mul_mod(cur, cur, mod_poly, p)
        e >>= 1
    return res


def _fp_poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    x = _fp_strip(a, p)
    y = _fp_strip(b, p)
    while y:
        inv_lc = pow(y[-1], -1, p)
        while len(x) >= len(y):
            coef = (x[-1] * inv_lc) % p
            sh = len(x) - len(y)
            for j in range(len(y)):
                x[sh + j] = (x[sh + j] - coef * y[j]) % p
            x = _fp_strip(x, p)
        x, y = y, x
    if x:
        inv_lc = pow(x[-1], -1, p)
        x = [(c * inv_lc) % p for c in x]
    return x


def _fp_poly_inv_mod(a: list[int], mod_poly: list[int], p: int) -> list[int]:
    """Extended Euclidean algorithm for polynomial inverse mod mod_poly over F_p."""
    r0 = _fp_strip(mod_poly, p)
    r1 = _fp_strip(a, p)
    if not r1:
        raise ValueError("Zero has no inverse in F_p[t]/(mod_poly)")
    t0: list[int] = []
    t1: list[int] = [1]
    while r1:
        inv_lc = pow(r1[-1], -1, p)
        q: list[int] = [0] * max(0, len(r0) - len(r1) + 1)
        rem = list(r0)
        while len(rem) >= len(r1):
            coef = (rem[-1] * inv_lc) % p
            sh = len(rem) - len(r1)
            q[sh] = coef
            for j in range(len(r1)):
                rem[sh + j] = (rem[sh + j] - coef * r1[j]) % p
            rem = _fp_strip(rem, p)
        q = _fp_strip(q, p)
        # t2 = t0 - q * t1
        qt1 = [0] * (len(q) + len(t1))
        for i, qi in enumerate(q):
            if qi:
                for j, tj in enumerate(t1):
                    if tj:
                        qt1[i + j] = (qt1[i + j] + qi * tj) % p
        ml = max(len(t0), len(qt1))
        t2 = [((t0[i] if i < len(t0) else 0) - (qt1[i] if i < len(qt1) else 0)) % p for i in range(ml)]
        t2 = _fp_strip(t2, p)
        r0, r1 = r1, rem
        t0, t1 = t1, t2
    if len(r0) != 1:
        raise ValueError("Polynomial not invertible mod mod_poly")
    inv_c = pow(r0[0], -1, p)
    return [(c * inv_c) % p for c in t0]


def _is_irreducible_fp(mod_poly: tuple[int, ...], p: int) -> bool:
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] % p != 1:
        return False
    if deg == 1:
        return True
    mp = list(mod_poly)
    x_poly = [0, 1]
    if _fp_poly_pow_mod(x_poly, p ** deg, mp, p) != x_poly:
        return False
    for pf in _prime_factors(deg):
        xp = _fp_poly_pow_mod(x_poly, p ** (deg // pf), mp, p)
        diff = [((xp[i] if i < len(xp) else 0) - (1 if i == 1 else 0)) % p for i in range(max(len(xp), 2))]
        if len(_fp_poly_gcd(diff, mp, p)) > 1:
            return False
    return True


class SmallExactField:
    """Exact small finite field F_{p^deg} (size <= 1024) with lookup tables."""

    def __init__(self, p: int, mod_poly: tuple[int, ...]) -> None:
        self.p = p
        self.deg = len(mod_poly) - 1
        self.mod_poly = mod_poly
        self.size = p ** self.deg
        if self.size > 1024:
            raise ValueError(f"SmallExactField size {self.size} exceeds 1024")
        mp = list(mod_poly)
        # Integer encoding: sum c_i p^i
        elems: list[list[int]] = []
        for idx in range(self.size):
            x = idx
            coeffs = []
            for _ in range(self.deg):
                coeffs.append(x % p)
                x //= p
            elems.append(coeffs)

        def enc(v: list[int]) -> int:
            acc = 0
            pw = 1
            for c in v:
                acc += c * pw
                pw *= p
            return acc

        self.add_tbl = [[0] * self.size for _ in range(self.size)]
        self.sub_tbl = [[0] * self.size for _ in range(self.size)]
        self.mul_tbl = [[0] * self.size for _ in range(self.size)]
        self.inv_tbl = [0] * self.size

        for a in range(self.size):
            ea = elems[a]
            for b in range(self.size):
                eb = elems[b]
                self.add_tbl[a][b] = enc([(ea[i] + eb[i]) % p for i in range(self.deg)])
                self.sub_tbl[a][b] = enc([(ea[i] - eb[i]) % p for i in range(self.deg)])
                prod = _fp_poly_mul_mod(ea, eb, mp, p)
                self.mul_tbl[a][b] = enc(prod)
        for a in range(1, self.size):
            for b in range(1, self.size):
                if self.mul_tbl[a][b] == 1:
                    self.inv_tbl[a] = b
                    break
            if self.inv_tbl[a] == 0:
                raise ValueError("SmallExactField failed inverse check (mod_poly reducible)")

    def add(self, a: int, b: int) -> int:
        return self.add_tbl[a][b]

    def sub(self, a: int, b: int) -> int:
        return self.sub_tbl[a][b]

    def mul(self, a: int, b: int) -> int:
        return self.mul_tbl[a][b]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Inverse of 0")
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        res = 1
        cur = a
        k = e
        while k > 0:
            if k & 1:
                res = self.mul_tbl[res][cur]
            cur = self.mul_tbl[cur][cur]
            k >>= 1
        return res

    def rank(self, mat: list[list[int]]) -> int:
        A = [list(r) for r in mat]
        nr = len(A)
        if nr == 0:
            return 0
        nc = len(A[0])
        rk = 0
        for col in range(nc):
            piv = -1
            for r in range(rk, nr):
                if A[r][col]:
                    piv = r
                    break
            if piv < 0:
                continue
            if piv != rk:
                A[rk], A[piv] = A[piv], A[rk]
            iv = self.inv_tbl[A[rk][col]]
            row_rk = A[rk]
            if iv != 1:
                for c in range(col, nc):
                    if row_rk[c]:
                        row_rk[c] = self.mul_tbl[row_rk[c]][iv]
            for r in range(rk + 1, nr):
                fac = A[r][col]
                if fac:
                    row_r = A[r]
                    row_r[col] = 0
                    for c in range(col + 1, nc):
                        if row_rk[c]:
                            row_r[c] = self.sub_tbl[row_r[c]][self.mul_tbl[fac][row_rk[c]]]
            rk += 1
            if rk == nr:
                break
        return rk


@functools.lru_cache(maxsize=64)
def _get_small_field(p: int, mod_poly: tuple[int, ...]) -> SmallExactField:
    if not _is_prime(p) or not _is_irreducible_fp(mod_poly, p):
        raise ValueError(f"Invalid irreducible polynomial {mod_poly} over F_{p}")
    return SmallExactField(p, mod_poly)


def _validate_defining_set(
    raw: Any,
    name: str,
    *,
    modulus: int,
    mult: int,
    residue_mod: tuple[int, int] | None = None,
) -> set[int]:
    if not isinstance(raw, list) or not raw:
        raise ValueError(f"{name}: must be a non-empty list of integers")
    out: set[int] = set()
    for i, x in enumerate(raw):
        v = _require_int(x, f"{name}[{i}]")
        if not (0 <= v < modulus):
            raise ValueError(f"{name}[{i}]={v} out of [0, {modulus})")
        if residue_mod is not None and (v % residue_mod[0]) != residue_mod[1]:
            raise ValueError(f"{name}[{i}]={v} violates residue {residue_mod[1]} mod {residue_mod[0]}")
        if v in out:
            raise ValueError(f"{name}: duplicate element {v}")
        out.add(v)
    for v in out:
        if (v * mult) % modulus not in out:
            raise ValueError(f"{name}: not closed under *{mult} mod {modulus} (missing {(v * mult) % modulus})")
    return out


def verify_distance_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    mult: int,
    step: int,
) -> int:
    """Strictly verify an exact HT or Roos cyclic/constacyclic distance certificate (NO vLW)."""
    if not isinstance(cert, dict):
        raise ValueError(f"{name}: cert must be a JSON object")
    n_mod = step * n_len
    keys = set(cert.keys())

    if keys == HT_CERT_KEYS:
        z0 = _require_int(cert["z0"], f"{name}.z0")
        c1 = _require_int(cert["c1"], f"{name}.c1")
        c2 = _require_int(cert["c2"], f"{name}.c2")
        delta = _require_int(cert["delta"], f"{name}.delta")
        s = _require_int(cert["s"], f"{name}.s")
        if delta < 2 or s < 0 or c1 < 1 or c2 < 1:
            raise ValueError(f"{name}: invalid HT params")
        if math.gcd(c1, n_len) != 1 or math.gcd(c2, n_len) != 1:
            raise ValueError(f"{name}: HT requires gcd(c1, n)==1 and gcd(c2, n)==1")
        for i2 in range(s + 1):
            for i1 in range(delta - 1):
                z = (z0 + (i1 * c1 + i2 * c2) * step) % n_mod
                if z not in zeros:
                    raise ValueError(f"{name}: HT missing zero {z}")
        return delta + s

    if keys == ROOS_CERT_KEYS:
        z0 = _require_int(cert["z0"], f"{name}.z0")
        c1 = _require_int(cert["c1"], f"{name}.c1")
        c2 = _require_int(cert["c2"], f"{name}.c2")
        delta = _require_int(cert["delta"], f"{name}.delta")
        raw_J = cert["J"]
        if delta < 2 or c1 < 1 or c2 < 1 or not isinstance(raw_J, list) or not raw_J:
            raise ValueError(f"{name}: invalid Roos params")
        if math.gcd(c1, n_len) != 1 or math.gcd(c2, n_len) != 1:
            raise ValueError(f"{name}: Roos requires gcd(c1, n)==1 and gcd(c2, n)==1")
        J = [_require_int(x, f"{name}.J[{i}]") for i, x in enumerate(raw_J)]
        if sorted(set(J)) != J or J[0] < 0 or J[-1] >= n_len:
            raise ValueError(f"{name}: Roos J must be strictly sorted in [0, {n_len})")
        span = J[-1] - J[0] + 1
        holes = span - len(J)
        if holes > delta - 2:
            raise ValueError(f"{name}: Roos holes={holes} > delta-2={delta - 2}")
        for j in J:
            for i1 in range(delta - 1):
                z = (z0 + (i1 * c1 + j * c2) * step) % n_mod
                if z not in zeros:
                    raise ValueError(f"{name}: Roos missing zero {z}")
        return delta + len(J) - 1

    raise ValueError(f"{name}: unsupported cert schema {sorted(keys)} (only exact HT or Roos allowed)")


def mceliece_weight_divisor_binary(zeros: set[int], n_len: int) -> int:
    """Exact McEliece (1972) binary cyclic weight divisibility 2^{ell - 1} | wt(c)."""
    nonzeros = sorted(set(range(n_len)) - zeros)
    if not nonzeros or 0 in nonzeros:
        return 1
    # Min ell >= 2 such that sum of ell elements of nonzeros (with repetition) == 0 mod n_len
    reach: set[int] = set(nonzeros)
    for ell in range(2, 16):
        nxt: set[int] = set()
        for a in reach:
            for b in nonzeros:
                s = (a + b) % n_len
                if s == 0:
                    return 1 << (ell - 1)
                nxt.add(s)
        reach = nxt
    return 1


def _verify_rains_puncture_steane(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "q", "n", "k", "d", "pure",
        "N_amb", "Z_1", "Z_2", "cert1", "cert2", "w_hex",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"rains_puncture_steane: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    n_amb = _require_int(wit["N_amb"], f"{wid}.N_amb")
    if q != 2 or not pure or n_amb < 3 or n_amb % 2 == 0 or n_amb > 2047 or d < 1:
        raise ValueError(f"{wid}: invalid rains_puncture_steane parameters")
    if not (2 <= n <= min(256, n_amb)) or not (0 <= k <= n):
        raise ValueError(f"{wid}: invalid (n, k)=({n}, {k})")
    Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_amb, mult=2)
    Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_amb, mult=2)
    if not (Z1 < Z2):
        raise ValueError(f"{wid}: Steane requires strict nesting Z_1 < Z_2")
    d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_amb, mult=2, step=1)
    d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_amb, mult=2, step=1)
    div1 = mceliece_weight_divisor_binary(Z1, n_amb)
    div2 = mceliece_weight_divisor_binary(Z2, n_amb)
    d1 = ((d1 + div1 - 1) // div1) * div1
    d2 = ((d2 + div2 - 1) // div2) * div2
    d_steane = min(d2, (3 * d1 + 1) // 2)
    if d > d_steane:
        raise ValueError(f"{wid}: d={d} > Steane bound min({d2}, ceil(3/2*{d1}))={d_steane}")

    # Puncture code P_CSS(Z_2, Z_2) guarantees (C_2^perp)_W is Euclidean self-orthogonal
    zp: set[int] = set()
    z2l = list(Z2)
    for i, a in enumerate(z2l):
        for b in z2l[i:]:
            zp.add((a + b) % n_amb)
    if len(zp) >= n_amb:
        raise ValueError(f"{wid}: puncture code P_CSS(Z_2, Z_2) is trivial")
    g_p = _get_gp_cached(n_amb, zp)
    w_hex = wit["w_hex"]
    if not isinstance(w_hex, str) or not HEX_RE.fullmatch(w_hex):
        raise ValueError(f"{wid}.w_hex: invalid hex")
    w_int = int(w_hex, 16)
    if w_int <= 0 or w_int >= (1 << n_amb):
        raise ValueError(f"{wid}.w_hex: out of range")
    if _popcount(w_int) != n:
        raise ValueError(f"{wid}.w_hex: popcount={_popcount(w_int)} != n={n}")
    if _f2_poly_mod(w_int, g_p) != 0:
        raise ValueError(f"{wid}.w_hex: w(x) not divisible by g_P(x)")

    # Exact F_2 rank of punctured duals (C_1^perp)_W and (C_2^perp)_W -> exact k = n - r1' - r2'
    # Steane enlargement requires k' = r2' - r1' >= 2 (a fixed-point-free M in GL_{k'}(F_2) exists iff k' >= 2);
    # when r2' == r1' it reduces to CSS with distance bound d2.
    r1_eff = _f2_cyclic_dual_rank_on_support(Z1, n_amb, w_int)
    r2_eff = _f2_cyclic_dual_rank_on_support(Z2, n_amb, w_int)
    if r1_eff > r2_eff or n - r1_eff - r2_eff < 0:
        raise ValueError(f"{wid}: invalid effective ranks r1'={r1_eff}, r2'={r2_eff}")
    k_prime = r2_eff - r1_eff
    if k_prime == 1:
        raise ValueError(f"{wid}: Steane enlargement requires r2' - r1' >= 2 (got k'=1)")
    if k_prime == 0 and d > d2:
        raise ValueError(f"{wid}: degenerate k'=0 CSS bound violated (d={d} > d2={d2})")
    k_exact = n - r1_eff - r2_eff
    if k != k_exact:
        raise ValueError(f"{wid}: claimed k={k} != exact n - r1' - r2' = {k_exact}")
    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq_linear_stabilizer", "parents": [],
    }


def _verify_rains_puncture_hermitian(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "N_amb", "r", "Z", "cert", "w_hex"}
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"rains_puncture_hermitian: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    n_amb = _require_int(wit["N_amb"], f"{wid}.N_amb")
    r_tw = _require_int(wit["r"], f"{wid}.r")
    if q != 2 or not pure or r_tw not in (1, 3) or n_amb < 3 or n_amb % 2 == 0 or n_amb > 2047 or d < 1:
        raise ValueError(f"{wid}: invalid rains_puncture_hermitian parameters")
    if not (2 <= n <= min(256, n_amb)) or not (0 <= k <= n) or (n - k) % 2 != 0:
        raise ValueError(f"{wid}: invalid (n, k)=({n}, {k})")
    n_mod = r_tw * n_amb
    Z = _validate_defining_set(wit["Z"], f"{wid}.Z", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
    d_cert = verify_distance_cert(wit["cert"], f"{wid}.cert", zeros=Z, n_len=n_amb, mult=4, step=r_tw)
    if d > d_cert:
        raise ValueError(f"{wid}: d={d} > certified d(C)={d_cert}")

    zp: set[int] = set()
    zl = list(Z)
    if r_tw == 1:
        for a in zl:
            a2 = (2 * a) % n_amb
            for b in zl:
                zp.add((a2 + b) % n_amb)
    else:
        for a in zl:
            a2 = (2 * a) % n_mod
            for b in zl:
                s_ab = (a2 + b) % n_mod
                if s_ab % 3 != 0:
                    raise ValueError(f"{wid}: constacyclic sum {s_ab} not divisible by 3")
                zp.add((s_ab // 3) % n_amb)
    todo = list(zp)
    while todo:
        nxt = (2 * todo.pop()) % n_amb
        if nxt not in zp:
            zp.add(nxt)
            todo.append(nxt)
    if len(zp) >= n_amb:
        raise ValueError(f"{wid}: puncture code P(S) is trivial")

    g_p = _get_gp_cached(n_amb, zp)
    w_hex = wit["w_hex"]
    if not isinstance(w_hex, str) or not HEX_RE.fullmatch(w_hex):
        raise ValueError(f"{wid}.w_hex: must be non-empty lowercase hex string")
    w_int = int(w_hex, 16)
    if w_int <= 0 or w_int >= (1 << n_amb):
        raise ValueError(f"{wid}.w_hex: out of range")
    if _popcount(w_int) != n:
        raise ValueError(f"{wid}.w_hex: popcount={_popcount(w_int)} != n={n}")
    if _f2_poly_mod(w_int, g_p) != 0:
        raise ValueError(f"{wid}.w_hex: w(x) not divisible by g_P(x)")

    # Explicit F_4 rank and Hermitian self-orthogonality H_W H_W^dagger == 0
    H_full = _f4_constacyclic_dual_basis(Z, n_amb, r_tw)
    supp = [j for j in range(n_amb) if (w_int >> j) & 1]
    H_w = [[row[j] for j in supp] for row in H_full]
    for i in range(len(H_w)):
        ri = H_w[i]
        for j in range(i, len(H_w)):
            rj = H_w[j]
            acc = 0
            for c in range(n):
                if ri[c] and rj[c]:
                    acc ^= _F4_MUL[ri[c]][_F4_CONJ[rj[c]]]
            if acc != 0:
                raise ValueError(f"{wid}: explicit H_W H_W^dagger != 0 at ({i},{j})")
    r_eff = _f4_rank(H_w)
    if k != n - 2 * r_eff:
        raise ValueError(f"{wid}: claimed k={k} != exact n - 2*rank(H_W) = {n - 2 * r_eff}")
    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_rains_puncture_fq_hermitian(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify general q-ary F_{q^2}-constacyclic Hermitian Rains Puncture via exact Vandermonde Gram & rank."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "N_amb", "r_tw", "Z", "cert", "ext_mod_poly", "zeta_ext", "fq_gen_ext", "u_sparse",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"rains_puncture_fq_hermitian: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    n_amb = _require_int(wit["N_amb"], f"{wid}.N_amb")
    r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
    if q not in TARGET_HORIZON_BY_Q or not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid (q,p,m)")
    if not pure or d < 1 or n_amb < 3 or math.gcd(n_amb, p) != 1 or r_tw < 1 or (q * q - 1) % r_tw != 0:
        raise ValueError(f"{wid}: invalid N_amb={n_amb}, r_tw={r_tw}")
    if not (2 <= n <= min(TARGET_HORIZON_BY_Q[q], n_amb)) or not (0 <= k <= n) or (n - k) % 2 != 0:
        raise ValueError(f"{wid}: invalid (n,k)=({n},{k})")

    Q = q * q
    n_mod = r_tw * n_amb
    Z = _validate_defining_set(
        wit["Z"], f"{wid}.Z", modulus=n_mod, mult=Q,
        residue_mod=(r_tw, 1 % r_tw) if r_tw > 1 else None,
    )
    d_cert = verify_distance_cert(wit["cert"], f"{wid}.cert", zeros=Z, n_len=n_amb, mult=Q, step=r_tw)
    if d > d_cert:
        raise ValueError(f"{wid}: d={d} > certified d(C)={d_cert}")

    raw_mp = wit["ext_mod_poly"]
    if not isinstance(raw_mp, list) or len(raw_mp) < 2:
        raise ValueError(f"{wid}.ext_mod_poly: invalid")
    mp = tuple(_require_int(c, f"{wid}.ext_mod_poly[{i}]") % p for i, c in enumerate(raw_mp))
    deg_ext = len(mp) - 1
    if deg_ext % (2 * m) != 0 or not _is_irreducible_fp(mp, p):
        raise ValueError(f"{wid}: ext_mod_poly must be irreducible over F_{p} of degree divisible by {2 * m}")
    mp_list = list(mp)

    raw_zeta = wit["zeta_ext"]
    if not isinstance(raw_zeta, list) or not raw_zeta or len(raw_zeta) > deg_ext:
        raise ValueError(f"{wid}.zeta_ext: invalid")
    zeta = _fp_strip([_require_int(c, f"{wid}.zeta_ext[{i}]") for i, c in enumerate(raw_zeta)], p)
    if _fp_poly_pow_mod(zeta, n_mod, mp_list, p) != [1]:
        raise ValueError(f"{wid}: zeta_ext^{n_mod} != 1")
    for pf in _prime_factors(n_mod):
        if _fp_poly_pow_mod(zeta, n_mod // pf, mp_list, p) == [1]:
            raise ValueError(f"{wid}: zeta_ext lacks exact order {n_mod}")
    # Also verify constacyclic twist gamma = zeta^{n_amb} satisfies gamma^{q+1} == 1?
    # Wait: for general r_tw | (q^2-1), C^{perp_H} is gamma^{-q}-constacyclic; Hermitian self-orthogonality
    # in the Vandermonde basis ONLY requires sum_j u_j * zeta^{(a + q*b)*j} == 0 for all a, b in Z!
    # Check: if u_j in F_q^*, then u_j = v_j * v_j^q for some v_j in F_{q^2}^*. Rescaling column j of C^perp
    # by v_j gives a code whose Hermitian Gram matrix is sum_j u_j * h_j * h_j^q, which is a linear combo
    # of sum_j u_j * zeta^{(a + q*b)*j} = 0! (Works for EVERY r_tw | (q^2 - 1), no gamma^{q+1}=1 needed!)

    # Validate F_q subfield generator fq_gen_ext (for m==1, unused / [1]; for m>1, generates F_q^* in ext field)
    raw_fg = wit["fq_gen_ext"]
    if not isinstance(raw_fg, list) or not raw_fg or len(raw_fg) > deg_ext:
        raise ValueError(f"{wid}.fq_gen_ext: invalid")
    fg = _fp_strip([_require_int(c, f"{wid}.fq_gen_ext[{i}]") for i, c in enumerate(raw_fg)], p)
    if m == 1:
        fq_table: dict[int, list[int]] = {v: [v] for v in range(1, p)}
    else:
        if _fp_poly_pow_mod(fg, q - 1, mp_list, p) != [1]:
            raise ValueError(f"{wid}: fq_gen_ext^(q-1) != 1")
        for pf in _prime_factors(q - 1):
            if _fp_poly_pow_mod(fg, (q - 1) // pf, mp_list, p) == [1]:
                raise ValueError(f"{wid}: fq_gen_ext lacks exact order {q - 1}")
        fq_table = {}
        cur_p = [1]
        for e in range(q - 1):
            fq_table[e + 1] = cur_p
            cur_p = _fp_poly_mul_mod(cur_p, fg, mp_list, p)

    raw_u = wit["u_sparse"]
    if not isinstance(raw_u, list) or len(raw_u) != n:
        raise ValueError(f"{wid}.u_sparse: expected {n} entries")
    seen_j: set[int] = set()
    u_entries: list[tuple[int, list[int]]] = []
    for idx, pair in enumerate(raw_u):
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError(f"{wid}.u_sparse[{idx}]: expected [j, u_code]")
        j = _require_int(pair[0], f"{wid}.u_sparse[{idx}][0]")
        uc = _require_int(pair[1], f"{wid}.u_sparse[{idx}][1]")
        if not (0 <= j < n_amb) or j in seen_j:
            raise ValueError(f"{wid}.u_sparse[{idx}]: invalid/duplicate coordinate {j}")
        if uc not in fq_table:
            raise ValueError(f"{wid}.u_sparse[{idx}]: invalid F_q^* code {uc}")
        seen_j.add(j)
        u_entries.append((j, fq_table[uc]))

    # Precompute powers of zeta mod mp
    zeta_pows: list[list[int]] = [[1]]
    for _ in range(n_mod - 1):
        zeta_pows.append(_fp_poly_mul_mod(zeta_pows[-1], zeta, mp_list, p))

    # 1. Exact Vandermonde Hermitian Gram check: sum_j u_j * zeta^{(a + q*b)*j} == 0 for ALL a, b in Z!
    # Collect distinct exponents e = (a + q*b) % n_mod; by Frobenius x -> x^q (fixing u_j in F_q!),
    # checking one representative per q-cyclotomic coset of E_gram is mathematically equivalent to checking all!
    e_set = {(a + q * b) % n_mod for a in Z for b in Z}
    visited_e: set[int] = set()
    for e0 in sorted(e_set):
        if e0 in visited_e:
            continue
        cur = e0
        while cur not in visited_e:
            visited_e.add(cur)
            cur = (cur * q) % n_mod
        # Compute sum_{(j, u_poly)} u_poly * zeta^{(e0 * j) % n_mod}
        acc = [0] * deg_ext
        for j, u_poly in u_entries:
            zp_j = zeta_pows[(e0 * j) % n_mod]
            term = _fp_poly_mul_mod(u_poly, zp_j, mp_list, p)
            for idx_c, cv in enumerate(term):
                acc[idx_c] = (acc[idx_c] + cv) % p
        if any(acc):
            raise ValueError(f"{wid}: Hermitian Vandermonde orthogonality failed at exp={e0}")

    # 2. Exact rank of |Z| x n Vandermonde matrix V_{a, j} = zeta^{a*j} over F_p[t]/(mp)!
    z_sorted = sorted(Z)
    V: list[list[list[int]]] = [[zeta_pows[(a * j) % n_mod] for j, _ in u_entries] for a in z_sorted]
    nr = len(V)
    rk = 0
    for col in range(n):
        piv = -1
        for r in range(rk, nr):
            if V[r][col]:
                piv = r
                break
        if piv < 0:
            continue
        if piv != rk:
            V[rk], V[piv] = V[piv], V[rk]
        inv_p = _fp_poly_inv_mod(V[rk][col], mp_list, p)
        row_rk = V[rk]
        for c in range(col, n):
            if row_rk[c]:
                row_rk[c] = _fp_poly_mul_mod(row_rk[c], inv_p, mp_list, p)
        for r in range(rk + 1, nr):
            fac = V[r][col]
            if fac:
                row_r = V[r]
                row_r[col] = []
                for c in range(col + 1, n):
                    if row_rk[c]:
                        prod = _fp_poly_mul_mod(fac, row_rk[c], mp_list, p)
                        cur_c = row_r[c]
                        ml = max(len(cur_c), len(prod))
                        sub_c = [((cur_c[i] if i < len(cur_c) else 0) - (prod[i] if i < len(prod) else 0)) % p for i in range(ml)]
                        row_r[c] = _fp_strip(sub_c, p)
        rk += 1
        if rk == nr:
            break
    if k != n - 2 * rk:
        raise ValueError(f"{wid}: claimed k={k} != exact n - 2*rank(V) = {n - 2 * rk}")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _qt_parent_verify_and_matrix(parent: dict[str, Any], wid: str) -> tuple[int, list[list[int]]]:
    """Verify exact QT/constacyclic Hermitian parent distance d_parent (cached by full canonical content)."""
    if not isinstance(parent, dict):
        raise ValueError(f"{wid}: qt parent must be a JSON object")
    pid = parent.get("parent_id")
    if not isinstance(pid, str) or not pid:
        raise ValueError(f"{wid}: invalid qt parent_id")
    q = _require_int(parent["q"], f"{pid}.q")
    p = _require_int(parent["p"], f"{pid}.p")
    m = _require_int(parent["m"], f"{pid}.m")
    t = _require_int(parent["t"], f"{pid}.t")
    m_blk = _require_int(parent["m_blk"], f"{pid}.m_blk")
    ell = _require_int(parent["ell"], f"{pid}.ell")
    lam = _require_int(parent["lam"], f"{pid}.lam")
    d_req = _require_int(parent["d"], f"{pid}.d")
    if q not in TARGET_HORIZON_BY_Q or not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid parent field params (q={q}, p={p}, m={m})")
    if t < 1 or m_blk < 1 or ell < 1 or t > m_blk * ell:
        raise ValueError(f"{wid}: invalid parent dimensions (t={t}, m_blk={m_blk}, ell={ell})")
    if d_req not in (4, 5):
        raise ValueError(f"{wid}: qt_parent only supports d in {{4, 5}}, got {d_req}")
    raw_mp = parent["mod_poly"]
    if not isinstance(raw_mp, list) or len(raw_mp) - 1 != 2 * m:
        raise ValueError(f"{pid}: mod_poly degree mismatch")
    mp = tuple(_require_int(c, f"{pid}.mod_poly[{i}]") % p for i, c in enumerate(raw_mp))
    gens = parent["gens"]
    if not isinstance(gens, list) or len(gens) != m_blk:
        raise ValueError(f"{pid}: gens must have {m_blk} blocks")
    norm_gens: list[tuple[int, ...]] = []
    for b, poly in enumerate(gens):
        if not isinstance(poly, list) or len(poly) > ell:
            raise ValueError(f"{pid}: invalid block {b}")
        bp = tuple([_require_int(c, f"{pid}.gens[{b}]") for c in poly] + [0] * (ell - len(poly)))
        norm_gens.append(bp)

    cache_key = (pid, q, p, m, t, m_blk, ell, lam, d_req, mp, tuple(norm_gens))
    if cache_key in _QT_PARENT_D_CACHE:
        return _QT_PARENT_D_CACHE[cache_key]

    F = _get_small_field(p, mp)
    if not (1 <= lam < F.size):
        raise ValueError(f"{pid}: invalid lam={lam}")
    cur_b: list[list[int]] = []
    for b, bp in enumerate(norm_gens):
        if any(not (0 <= c < F.size) for c in bp):
            raise ValueError(f"{pid}: coeff out of range in block {b}")
        cur_b.append(list(bp))
    n_p = m_blk * ell
    H: list[list[int]] = []
    for _ in range(t):
        row: list[int] = []
        for b in range(m_blk):
            row.extend(cur_b[b])
            top = cur_b[b][ell - 1]
            cur_b[b] = [F.mul(top, lam)] + cur_b[b][:ell - 1]
        H.append(row)
    # Next shifted row h_t = S_lam(h_{t-1}) MUST lie in rowspace(H) for QT shift-invariance!
    row_next: list[int] = []
    for b in range(m_blk):
        row_next.extend(cur_b[b])
    if F.rank(H) != t:
        raise ValueError(f"{pid}: parent matrix rank < t={t}")
    if F.rank(H + [row_next]) != t:
        raise ValueError(f"{pid}: parent matrix is not lambda-QT shift-invariant (rank grows on shift)")

    # Exact QT-orbit MITM distance check for d_req in {4, 5}!
    cols = [tuple(H[r][j] for r in range(t)) for j in range(n_p)]
    inv_t = F.inv_tbl
    mul_t = F.mul_tbl
    add_t = F.add_tbl
    sz = F.size

    def norm_c(v: tuple[int, ...]) -> tuple[int, ...] | None:
        for x in v:
            if x:
                iv = inv_t[x]
                return tuple(mul_t[iv][y] for y in v)
        return None

    wt1: set[tuple[int, ...]] = set()
    for c in cols:
        nc = norm_c(c)
        if nc is None or nc in wt1:
            raise ValueError(f"{pid}: parent d < 3")
        wt1.add(nc)

    for u in range(m_blk):
        c0 = cols[u * ell]
        for j in range(u * ell + 1, n_p):
            cj = cols[j]
            for a in range(1, sz):
                nc = norm_c(tuple(add_t[c0[r]][mul_t[a][cj[r]]] for r in range(t)))
                if nc is None or nc in wt1:
                    raise ValueError(f"{pid}: parent d < 4")

    if d_req >= 5:
        for u in range(m_blk):
            i0 = u * ell
            c0 = cols[i0]
            lhs: dict[tuple[int, ...], int] = {}
            for j1 in range(i0 + 1, n_p):
                c1 = cols[j1]
                for a in range(1, sz):
                    nc = norm_c(tuple(add_t[c0[r]][mul_t[a][c1[r]]] for r in range(t)))
                    if nc is None or nc in lhs:
                        raise ValueError(f"{pid}: parent d < 5 (lhs collision)")
                    lhs[nc] = j1
            for j2 in range(i0 + 1, n_p):
                c2 = cols[j2]
                for j3 in range(j2 + 1, n_p):
                    c3 = cols[j3]
                    for a in range(1, sz):
                        nc = norm_c(tuple(add_t[c2[r]][mul_t[a][c3[r]]] for r in range(t)))
                        if nc is not None:
                            j1 = lhs.get(nc)
                            if j1 is not None and j1 != j2 and j1 != j3:
                                raise ValueError(f"{pid}: parent d < 5 (weight 4 found)")

    _QT_PARENT_D_CACHE[cache_key] = (d_req, H)
    return d_req, H


def _verify_qt_hermitian_subset(wit: dict[str, Any], qt_parents: dict[str, dict[str, Any]]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "parent_id", "u_sparse",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"qt_hermitian_subset: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    if q not in TARGET_HORIZON_BY_Q or not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid (q={q}, p={p}, m={m})")
    if not pure or not (2 <= n <= TARGET_HORIZON_BY_Q[q]) or not (0 <= k <= n) or d < 1:
        raise ValueError(f"{wid}: invalid (n={n}, k={k}, d={d}, pure={pure})")
    pid = wit["parent_id"]
    if not isinstance(pid, str) or pid not in qt_parents:
        raise ValueError(f"{wid}: unknown qt parent_id={pid!r}")
    parent = qt_parents[pid]
    if (parent["q"], parent["p"], parent["m"]) != (q, p, m):
        raise ValueError(f"{wid}: parent field mismatch")
    d_parent, H_p = _qt_parent_verify_and_matrix(parent, wid)
    if d > d_parent:
        raise ValueError(f"{wid}: claimed d={d} > verified parent d={d_parent}")
    t = len(H_p)
    n_p = len(H_p[0])
    mp = tuple(_require_int(c, f"{pid}.mod_poly") % p for c in parent["mod_poly"])
    F = _get_small_field(p, mp)
    conj = [F.pow(x, q) for x in range(F.size)]
    # Subfield F_q^* elements are nonzero x with x^q == x (equivalently x = v*v^q for some v in F_{q^2}^*)
    fq_nonzero = {x for x in range(1, F.size) if conj[x] == x}

    raw_u = wit["u_sparse"]
    if not isinstance(raw_u, list) or len(raw_u) != n:
        raise ValueError(f"{wid}.u_sparse: expected {n} entries")
    seen_j: set[int] = set()
    supp: list[int] = []
    u_vals: list[int] = []
    for idx, pair in enumerate(raw_u):
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError(f"{wid}.u_sparse[{idx}]: invalid entry")
        j = _require_int(pair[0], f"{wid}.u_sparse[{idx}][0]")
        uv = _require_int(pair[1], f"{wid}.u_sparse[{idx}][1]")
        if not (0 <= j < n_p) or j in seen_j or uv not in fq_nonzero:
            raise ValueError(f"{wid}.u_sparse[{idx}]: invalid (j={j}, u={uv})")
        seen_j.add(j)
        supp.append(j)
        u_vals.append(uv)

    # Verify exact weighted Hermitian orthogonality H_W diag(u) H_W^dagger == 0 over F_{q^2}
    H_w = [[H_p[r][j] for j in supp] for r in range(t)]
    for i in range(t):
        hi = H_w[i]
        for j in range(i, t):
            hj = H_w[j]
            s = 0
            for c in range(n):
                if hi[c] and hj[c]:
                    s = F.add(s, F.mul(u_vals[c], F.mul(hi[c], conj[hj[c]])))
            if s != 0:
                raise ValueError(f"{wid}: weighted Hermitian orthogonality failed at ({i},{j})")
    rk = F.rank(H_w)
    if k != n - 2 * rk:
        raise ValueError(f"{wid}: claimed k={k} != n - 2*rank(H_W) = {n - 2 * rk}")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_exact_qc_distance(
    cols3: list[tuple[int, int, int]],
    *,
    ell: int,
    n_blocks: int,
    d: int,
    f4_linear: bool,
    wid: str,
) -> None:
    n = len(cols3)
    if n != n_blocks * ell:
        raise ValueError(f"{wid}: column count mismatch")
    wt1: set[int] = set()
    for c in cols3:
        for v in c:
            if v == 0 or v in wt1:
                raise ValueError(f"{wid}: dual codeword of weight <= 2 found")
            wt1.add(v)
    if d == 3:
        return
    if d == 4:
        for u in range(n_blocks):
            c0 = u * ell
            p0s = (cols3[c0][0],) if f4_linear else cols3[c0]
            for s0 in p0s:
                for c1 in range(c0 + 1, n):
                    p10, p11, p12 = cols3[c1]
                    if (s0 ^ p10) in wt1 or (s0 ^ p11) in wt1 or (s0 ^ p12) in wt1:
                        raise ValueError(f"{wid}: weight-3 dual codeword found")
        return
    wt2: set[int] = set()
    for i in range(n):
        p0, p1, p2 = cols3[i]
        for j in range(i + 1, n):
            q0, q1, q2 = cols3[j]
            for vi in (p0, p1, p2):
                s0 = vi ^ q0
                s1 = vi ^ q1
                s2 = vi ^ q2
                if s0 in wt1 or s1 in wt1 or s2 in wt1 or s0 in wt2 or s1 in wt2 or s2 in wt2:
                    raise ValueError(f"{wid}: dual codeword of weight <= 4 found")
                wt2.add(s0)
                wt2.add(s1)
                wt2.add(s2)
    if d == 5:
        return
    for u in range(n_blocks):
        c0 = u * ell
        p0s = (cols3[c0][0],) if f4_linear else cols3[c0]
        for s0 in p0s:
            for c1 in range(c0 + 1, n):
                for s1 in cols3[c1]:
                    s01 = s0 ^ s1
                    for c2 in range(c1 + 1, n):
                        q0, q1, q2 = cols3[c2]
                        if (s01 ^ q0) in wt2 or (s01 ^ q1) in wt2 or (s01 ^ q2) in wt2:
                            raise ValueError(f"{wid}: weight-5 dual codeword found")
    if d == 6:
        return
    if d == 7:
        if n > 90:
            raise ValueError(f"{wid}: d=7 MITM capped at n <= 90, got {n}")
        for u in range(n_blocks):
            c0 = u * ell
            p0s = (cols3[c0][0],) if f4_linear else cols3[c0]
            for s0 in p0s:
                for c1 in range(c0 + 1, n):
                    for s1 in cols3[c1]:
                        s01 = s0 ^ s1
                        for c2 in range(c1 + 1, n):
                            for s2 in cols3[c2]:
                                s012 = s01 ^ s2
                                for c3 in range(c2 + 1, n):
                                    q0, q1, q2 = cols3[c3]
                                    if (s012 ^ q0) in wt2 or (s012 ^ q1) in wt2 or (s012 ^ q2) in wt2:
                                        raise ValueError(f"{wid}: weight-6 dual codeword found")
        return
    raise ValueError(f"{wid}: exact QC MITM supports d in 3..7, got {d}")


def _rev_mask(m: int, ell: int) -> int:
    r = 0
    for i in range(ell):
        if (m >> i) & 1:
            r |= 1 << ((ell - i) % ell)
    return r


def _verify_exact_qc_symplectic(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "ell", "blocks"}
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"exact_qc_symplectic: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    ell = _require_int(wit["ell"], f"{wid}.ell")
    if q != 2 or not pure or not (3 <= ell <= 63) or not (3 <= d <= 7):
        raise ValueError(f"{wid}: invalid exact_qc_symplectic params")
    raw_blocks = wit["blocks"]
    if not isinstance(raw_blocks, list) or not raw_blocks:
        raise ValueError(f"{wid}.blocks: invalid")
    mask_all = (1 << ell) - 1
    x_rows = [0] * ell
    z_rows = [0] * ell
    n_blocks = 0

    def append_circ(ax: int, az: int, bpos: int) -> None:
        base = bpos * ell
        for r in range(ell):
            for j in range(ell):
                sh = (j - r) % ell
                if (ax >> sh) & 1:
                    x_rows[r] |= 1 << (base + j)
                if (az >> sh) & 1:
                    z_rows[r] |= 1 << (base + j)

    for bi, blk in enumerate(raw_blocks):
        if not isinstance(blk, list) or len(blk) != 3:
            raise ValueError(f"{wid}.blocks[{bi}]: expected [type, a, b]")
        bt = _require_int(blk[0], f"{wid}.blocks[{bi}][0]")
        a = _require_int(blk[1], f"{wid}.blocks[{bi}][1]")
        b = _require_int(blk[2], f"{wid}.blocks[{bi}][2]")
        if not (0 <= a <= mask_all) or not (0 <= b <= mask_all):
            raise ValueError(f"{wid}.blocks[{bi}]: mask out of range")
        if bt == 1:
            append_circ(a, b, n_blocks)
            n_blocks += 1
        elif bt == 2:
            append_circ(a, b, n_blocks)
            append_circ(_rev_mask(b, ell), _rev_mask(a, ell), n_blocks + 1)
            n_blocks += 2
        else:
            raise ValueError(f"{wid}.blocks[{bi}]: unsupported block type {bt}")

    if n != n_blocks * ell:
        raise ValueError(f"{wid}: n={n} != {n_blocks * ell}")
    # Verify exact symplectic orthogonality X Z^T + Z X^T == 0
    for r1 in range(ell):
        for r2 in range(r1 + 1, ell):
            ip = (_popcount(x_rows[r1] & z_rows[r2]) ^ _popcount(z_rows[r1] & x_rows[r2])) & 1
            if ip != 0:
                raise ValueError(f"{wid}: symplectic orthogonality violated at ({r1},{r2})")
    # Exact F_2 rank of [X | Z]
    full_rows = [x_rows[r] | (z_rows[r] << n) for r in range(ell)]
    rk = _f2_rank_masks(full_rows)
    if k != n - rk:
        raise ValueError(f"{wid}: claimed k={k} != n - rank = {n - rk}")
    # Build per-qubit syndrome triples
    cols3: list[tuple[int, int, int]] = []
    for c in range(n):
        bit = 1 << c
        sx = 0
        sz = 0
        for r in range(ell):
            if z_rows[r] & bit:
                sx |= 1 << r
            if x_rows[r] & bit:
                sz |= 1 << r
        cols3.append((sx, sz, sx ^ sz))
    _verify_exact_qc_distance(cols3, ell=ell, n_blocks=n_blocks, d=d, f4_linear=False, wid=wid)
    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq_linear_stabilizer", "parents": [],
    }


def _verify_cx_lab_aux(wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]) -> dict[str, Any]:
    wid = wit["id"]
    submode = wit.get("submode")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
    aux_cid = wit["aux_cell_id"]
    if q != 2 or mode != "degenerate" or pt != 1 or n_0 < 3 or n_0 % 2 == 0 or k < 1 or d < 1:
        raise ValueError(f"{wid}: invalid cx_lab_aux params")
    if aux_cid not in available_cells:
        raise ValueError(f"{wid}: unknown aux_cell_id {aux_cid!r}")
    aux = available_cells[aux_cid]
    if int(aux["q"]) != 2:
        raise ValueError(f"{wid}: aux cell must be q=2")
    na, ka, da = int(aux["n"]), int(aux["k"]), int(aux["d_lo"])
    if n != n_0 + na:
        raise ValueError(f"{wid}: n={n} != n_0 + na = {n_0 + na}")

    if submode == "hermitian":
        exp_keys = {
            "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
            "n_0", "r", "Z_0", "cert0", "cert_clean", "aux_cell_id",
        }
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch")
        r_tw = _require_int(wit["r"], f"{wid}.r")
        if r_tw not in (1, 3):
            raise ValueError(f"{wid}: invalid r={r_tw}")
        n_mod = r_tw * n_0
        Z0 = _validate_defining_set(wit["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
        ov = {z for z in Z0 if (-2 * z) % n_mod in Z0}
        e = len(ov)
        if e < 1 or ka < e:
            raise ValueError(f"{wid}: defect e={e}, aux k={ka}")
        if k != n_0 - 2 * len(Z0) + e:
            raise ValueError(f"{wid}: k mismatch")
        d0 = verify_distance_cert(wit["cert0"], f"{wid}.cert0", zeros=Z0, n_len=n_0, mult=4, step=r_tw)
        Z_clean = Z0 - ov
        if Z_clean:
            dc = verify_distance_cert(wit["cert_clean"], f"{wid}.cert_clean", zeros=Z_clean, n_len=n_0, mult=4, step=r_tw)
        else:
            dc = 1
        if d > min(d0, dc + da):
            raise ValueError(f"{wid}: d={d} > min({d0}, {dc} + {da})")
    elif submode == "css":
        exp_keys = {
            "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
            "n_0", "Z_1", "Z_2", "cert1", "cert2", "cert1_clean", "cert2_clean", "aux_cell_id",
        }
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch")
        Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_0, mult=2)
        Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_0, mult=2)
        ov1 = {z for z in Z1 if (-z) % n_0 in Z2}
        ov2 = {z for z in Z2 if (-z) % n_0 in Z1}
        e = len(ov1)
        if e != len(ov2) or e < 1 or ka < e:
            raise ValueError(f"{wid}: CSS CX defect mismatch e={e}, aux k={ka}")
        if k != n_0 - len(Z1) - len(Z2) + e:
            raise ValueError(f"{wid}: k mismatch")
        d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_0, mult=2, step=1)
        d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_0, mult=2, step=1)
        dv1 = mceliece_weight_divisor_binary(Z1, n_0)
        dv2 = mceliece_weight_divisor_binary(Z2, n_0)
        d1 = ((d1 + dv1 - 1) // dv1) * dv1
        d2 = ((d2 + dv2 - 1) // dv2) * dv2
        Z1c = Z1 - ov1
        Z2c = Z2 - ov2
        if Z1c:
            d1c = verify_distance_cert(wit["cert1_clean"], f"{wid}.cert1_clean", zeros=Z1c, n_len=n_0, mult=2, step=1)
            dv1c = mceliece_weight_divisor_binary(Z1c, n_0)
            d1c = ((d1c + dv1c - 1) // dv1c) * dv1c
        else:
            d1c = 1
        if Z2c:
            d2c = verify_distance_cert(wit["cert2_clean"], f"{wid}.cert2_clean", zeros=Z2c, n_len=n_0, mult=2, step=1)
            dv2c = mceliece_weight_divisor_binary(Z2c, n_0)
            d2c = ((d2c + dv2c - 1) // dv2c) * dv2c
        else:
            d2c = 1
        if d > min(d1, d2, min(d1c, d2c) + da):
            raise ValueError(f"{wid}: d={d} exceeds CSS CX bound")
    else:
        raise ValueError(f"{wid}: unsupported cx_lab_aux submode {submode!r}")

    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
        "family": "fq_linear_stabilizer", "parents": [aux_cid],
    }


def _verify_cx4_lab_aux(wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
        "n_0", "r", "Z_0", "E_1", "cert0", "cert1", "cert2", "cert_clean",
        "aux1_cell_id", "aux2_cell_id",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys or wit["submode"] != "hermitian":
        raise ValueError(f"{wid}: invalid cx4_lab_aux schema")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
    r_tw = _require_int(wit["r"], f"{wid}.r")
    cid1, cid2 = wit["aux1_cell_id"], wit["aux2_cell_id"]
    if q != 2 or wit["mode"] != "degenerate" or pt != 1 or r_tw not in (1, 3) or n_0 < 3 or n_0 % 2 == 0 or k < 1 or d < 1:
        raise ValueError(f"{wid}: invalid cx4_lab_aux params")
    if cid1 not in available_cells or cid2 not in available_cells:
        raise ValueError(f"{wid}: unknown aux cell(s)")
    a1, a2 = available_cells[cid1], available_cells[cid2]
    if int(a1["q"]) != 2 or int(a2["q"]) != 2:
        raise ValueError(f"{wid}: aux cells must be q=2")
    na1, ka1, da1 = int(a1["n"]), int(a1["k"]), int(a1["d_lo"])
    na2, ka2, da2 = int(a2["n"]), int(a2["k"]), int(a2["d_lo"])
    if n != n_0 + na1 + na2:
        raise ValueError(f"{wid}: n mismatch")
    n_mod = r_tw * n_0
    Z0 = _validate_defining_set(wit["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
    ov = {z for z in Z0 if (-2 * z) % n_mod in Z0}
    E1 = _validate_defining_set(wit["E_1"], f"{wid}.E_1", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
    if not E1 or not (E1 < ov):
        raise ValueError(f"{wid}: E_1 must be strict non-empty subset of overlap")
    if any((-2 * z) % n_mod not in E1 for z in E1):
        raise ValueError(f"{wid}: E_1 must be -2-closed")
    E2 = ov - E1
    e1, e2 = len(E1), len(E2)
    if ka1 < e1 or ka2 < e2 or k != n_0 - 2 * len(Z0) + e1 + e2:
        raise ValueError(f"{wid}: X4 dimension mismatch")
    d0 = verify_distance_cert(wit["cert0"], f"{wid}.cert0", zeros=Z0, n_len=n_0, mult=4, step=r_tw)
    Z1 = Z0 - E1
    Z2 = Z0 - E2
    Zc = Z0 - ov
    d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_0, mult=4, step=r_tw) if Z1 else 1
    d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_0, mult=4, step=r_tw) if Z2 else 1
    dc = verify_distance_cert(wit["cert_clean"], f"{wid}.cert_clean", zeros=Zc, n_len=n_0, mult=4, step=r_tw) if Zc else 1
    if d > min(d0, d1 + da1, d2 + da2, dc + da1 + da2):
        raise ValueError(f"{wid}: d={d} exceeds X4 bound")
    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
        "family": "fq_linear_stabilizer", "parents": [cid1, cid2],
    }


def _verify_qmds_concat(wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode",
        "outer_kind", "s", "N", "K_out", "r_bundle", "inner_cell_id",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys or wit["outer_kind"] != "grs_char2":
        raise ValueError(f"{wid}: invalid qmds_concat schema")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    s = _require_int(wit["s"], f"{wid}.s")
    N = _require_int(wit["N"], f"{wid}.N")
    K_out = _require_int(wit["K_out"], f"{wid}.K_out")
    r_bundle = _require_int(wit["r_bundle"], f"{wid}.r_bundle")
    inner_cid = wit["inner_cell_id"]
    if q != 2 or wit["mode"] != "degenerate" or not (1 <= s <= 16) or r_bundle < 1:
        raise ValueError(f"{wid}: invalid qmds_concat params")
    if inner_cid not in available_cells:
        raise ValueError(f"{wid}: unknown inner_cell_id {inner_cid!r}")
    inn = available_cells[inner_cid]
    if int(inn["q"]) != 2:
        raise ValueError(f"{wid}: inner cell must be q=2")
    in_n, in_k, in_d, in_pt = int(inn["n"]), int(inn["k"]), int(inn["d_lo"]), int(inn["lo_pure_to"])
    if in_k != r_bundle * s or N % r_bundle != 0:
        raise ValueError(f"{wid}: bundle mismatch")
    blocks = N // r_bundle
    if blocks < 2 or N > (1 << s) or not (1 <= K_out < N):
        raise ValueError(f"{wid}: GRS QMDS outer bounds violated")
    D_out = (N - K_out) // 2 + 1
    d_blk = (D_out + r_bundle - 1) // r_bundle
    if n != blocks * in_n or k != K_out * s or d > d_blk * in_d or pt > min(in_pt, d):
        raise ValueError(f"{wid}: qmds_concat parameter mismatch")
    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": pt, "mode": "degenerate",
        "family": "fq_linear_stabilizer", "parents": [inner_cid],
    }


def verify_witness_record(
    wit: dict[str, Any],
    *,
    available_cells: dict[str, dict[str, Any]],
    qt_parents: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid witness id {wid!r}")
    kind = wit.get("kind")
    if kind == "rains_puncture_steane":
        return _verify_rains_puncture_steane(wit)
    if kind == "rains_puncture_hermitian":
        return _verify_rains_puncture_hermitian(wit)
    if kind == "rains_puncture_fq_hermitian":
        return _verify_rains_puncture_fq_hermitian(wit)
    if kind == "qt_hermitian_subset":
        return _verify_qt_hermitian_subset(wit, qt_parents)
    if kind == "exact_qc_symplectic":
        return _verify_exact_qc_symplectic(wit)
    if kind == "cx_lab_aux":
        return _verify_cx_lab_aux(wit, available_cells)
    if kind == "cx4_lab_aux":
        return _verify_cx4_lab_aux(wit, available_cells)
    if kind == "qmds_concat":
        return _verify_qmds_concat(wit, available_cells)
    raise ValueError(f"{wid}: unsupported witness kind {kind!r}")
