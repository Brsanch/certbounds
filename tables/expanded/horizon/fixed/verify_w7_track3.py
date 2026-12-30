"""Exact stabilizer construction checks for w7 track3."""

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

MAX_FIELD_SIZE = 4096

MAX_OFFGRID_PARENT_N = 1025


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


def _fp_strip(poly: list[int], p: int) -> list[int]:
    out = [c % p for c in poly]
    while out and out[-1] == 0:
        out.pop()
    return out


def _fp_poly_add(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] = (out[i] + a[i]) % p
    for i in range(len(b)):
        out[i] = (out[i] + b[i]) % p
    return _fp_strip(out, p)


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
        b = _fp_poly_mul_mod(b, b, mod_poly, p)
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


@functools.lru_cache(maxsize=512)
def _is_irreducible_fp(mod_poly: tuple[int, ...], p: int) -> bool:
    """Rabin irreducibility test for a monic polynomial over F_p."""
    if not _is_prime(p):
        return False
    mp = list(mod_poly)
    deg = len(mp) - 1
    if deg < 1 or mp[-1] != 1:
        return False
    if any(not _is_strict_int(c) or not (0 <= c < p) for c in mp):
        return False
    if deg == 1:
        return True
    x_poly = [0, 1]
    cur = x_poly
    pfs = _prime_factors(deg)
    check_ks = {deg // pf for pf in pfs}
    for k in range(1, deg + 1):
        cur = _fp_poly_pow_mod(cur, p, mp, p)
        if k in check_ks:
            diff = _fp_poly_sub(cur, x_poly, p)
            if _fp_poly_gcd(mp, diff, p) != [1]:
                return False
    return cur == x_poly


@functools.lru_cache(maxsize=128)
def _get_zeta_powers(
    p: int,
    mod_poly: tuple[int, ...],
    zeta: tuple[int, ...],
    order_N: int,
) -> tuple[tuple[int, ...], ...]:
    """Return cached table of (zeta^j mod mod_poly) for j = 0..order_N-1 (exact)."""
    mp = list(mod_poly)
    z = list(zeta)
    deg = len(mp) - 1
    out: list[tuple[int, ...]] = [tuple([1] + [0] * (deg - 1))]
    cur = [1]
    for _ in range(1, order_N):
        cur = _fp_poly_mul_mod(cur, z, mp, p)
        padded = [cur[i] if i < len(cur) else 0 for i in range(deg)]
        out.append(tuple(padded))
    return tuple(out)


@functools.lru_cache(maxsize=512)
def _verify_ext_root_of_order(
    p: int,
    mod_poly: tuple[int, ...],
    zeta: tuple[int, ...],
    order_N: int,
) -> bool:
    """Verify zeta has exact multiplicative order order_N in F_p[t]/(mod_poly)."""
    if not _is_irreducible_fp(mod_poly, p):
        return False
    deg = len(mod_poly) - 1
    if order_N < 1:
        return False
    if (p ** deg - 1) % order_N != 0:
        return False
    mp = list(mod_poly)
    z = _fp_strip(list(zeta), p)
    if not z or len(z) > deg:
        return False
    if _fp_poly_pow_mod(z, order_N, mp, p) != [1]:
        return False
    for pf in _prime_factors(order_N):
        if _fp_poly_pow_mod(z, order_N // pf, mp, p) == [1]:
            return False
    return True


class ExactFiniteField:
    """Exact log/exp-backed finite field F_{p^deg} (pure Python 3.9+ stdlib)."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None) -> None:
        if not _is_prime(p):
            raise ValueError(f"Characteristic p={p} must be prime")
        self.p = p
        if mod_poly is None:
            self.deg = 1
            self.mod_poly: tuple[int, ...] | None = None
            self.size = p
        else:
            if not _is_irreducible_fp(mod_poly, p):
                raise ValueError(f"mod_poly {mod_poly} is not monic irreducible over F_{p}")
            self.deg = len(mod_poly) - 1
            self.mod_poly = mod_poly
            self.size = p ** self.deg
        if self.size > MAX_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}")

        Q = self.size
        order = Q - 1
        d = self.deg

        # Decode/encode polynomial digits base p
        self._pows_p = [p ** i for i in range(d)]

        def dec(x: int) -> list[int]:
            co = [0] * d
            tmp = x
            for i in range(d):
                co[i] = tmp % p
                tmp //= p
            return co

        def enc(co: list[int]) -> int:
            acc = 0
            pw = 1
            for i in range(min(d, len(co))):
                acc += (co[i] % p) * pw
                pw *= p
            return acc

        self._enc = enc
        self._dec = dec

        # Build neg_tbl in O(Q)
        self.neg_tbl = [0] * Q
        if p == 2:
            self.neg_tbl = list(range(Q))
        elif d == 1:
            self.neg_tbl = [(-a) % p for a in range(Q)]
        else:
            for a in range(Q):
                pa = dec(a)
                self.neg_tbl[a] = enc([(-c) % p for c in pa])

        # Find primitive element g in F_Q^* and build O(Q) exp/log/inv tables
        pfs = _prime_factors(order) if order > 1 else []
        mp_list = list(mod_poly) if mod_poly is not None else None
        prim = 1
        if order > 1:
            for cand in range(2, Q):
                if d == 1:
                    ok = all(pow(cand, order // pf, p) != 1 for pf in pfs)
                else:
                    pc = _fp_strip(dec(cand), p)
                    ok = all(_fp_poly_pow_mod(pc, order // pf, mp_list, p) != [1] for pf in pfs)  # type: ignore[arg-type]
                if ok:
                    prim = cand
                    break

        self.exp_tbl = [0] * (2 * order + 1) if order > 0 else [1]
        self.log_tbl = [-1] * Q
        if d == 1:
            cur_i = 1
            for e in range(order):
                self.exp_tbl[e] = cur_i
                self.exp_tbl[e + order] = cur_i
                self.log_tbl[cur_i] = e
                cur_i = (cur_i * prim) % p
            self.exp_tbl[2 * order] = 1
        else:
            p_prim = _fp_strip(dec(prim), p)
            cur_p = [1]
            for e in range(order):
                v = enc(cur_p)
                self.exp_tbl[e] = v
                self.exp_tbl[e + order] = v
                self.log_tbl[v] = e
                cur_p = _fp_poly_mul_mod(cur_p, p_prim, mp_list, p)  # type: ignore[arg-type]
            self.exp_tbl[2 * order] = 1

        self.inv_tbl = [0] * Q
        for a in range(1, Q):
            self.inv_tbl[a] = self.exp_tbl[order - self.log_tbl[a]]

    def add(self, a: int, b: int) -> int:
        p = self.p
        if p == 2:
            return a ^ b
        d = self.deg
        if d == 1:
            return (a + b) % p
        if d == 2:
            return ((a % p) + (b % p)) % p + p * (((a // p) + (b // p)) % p)
        acc = 0
        pw = 1
        ta, tb = a, b
        for _ in range(d):
            acc += ((ta % p) + (tb % p)) % p * pw
            ta //= p
            tb //= p
            pw *= p
        return acc

    def sub(self, a: int, b: int) -> int:
        p = self.p
        if p == 2:
            return a ^ b
        return self.add(a, self.neg_tbl[b])

    def mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]]

    def neg(self, a: int) -> int:
        return self.neg_tbl[a]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Zero inversion in ExactFiniteField")
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        order = self.size - 1
        return self.exp_tbl[(self.log_tbl[a] * (e % order)) % order]

    def rank(self, rows: list[list[int]]) -> int:
        if not rows:
            return 0
        A = [list(r) for r in rows]
        nr = len(A)
        nc = len(A[0])
        rk = 0
        for col in range(nc):
            piv = -1
            for r in range(rk, nr):
                if A[r][col] != 0:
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
                        row_rk[c] = self.mul(row_rk[c], iv)
            for r in range(rk + 1, nr):
                fac = A[r][col]
                if fac:
                    row_r = A[r]
                    row_r[col] = 0
                    for c in range(col + 1, nc):
                        if row_rk[c]:
                            row_r[c] = self.sub(row_r[c], self.mul(fac, row_rk[c]))
            rk += 1
            if rk == nr:
                break
        return rk


@functools.lru_cache(maxsize=64)
def _get_field(p: int, mod_poly: tuple[int, ...] | None) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


def _validate_mod_poly_field(raw_mp: Any, p: int, exp_deg: int, wid: str) -> ExactFiniteField:
    if not isinstance(raw_mp, list) or len(raw_mp) != exp_deg + 1:
        raise ValueError(f"{wid}: mod_poly must have length {exp_deg + 1}")
    mp = tuple(_require_int(c, f"{wid}.mod_poly[{i}]") for i, c in enumerate(raw_mp))
    if not _is_irreducible_fp(mp, p):
        raise ValueError(f"{wid}: mod_poly {mp} is not monic irreducible over F_{p}")
    return _get_field(p, mp)


def _validate_defining_set(
    raw_Z: Any,
    name: str,
    *,
    modulus: int,
    mult: int,
    residue_mod: tuple[int, int] | None = None,
) -> set[int]:
    if not isinstance(raw_Z, list):
        raise ValueError(f"{name}: expected list of ints")
    Z: set[int] = set()
    for i, x in enumerate(raw_Z):
        v = _require_int(x, f"{name}[{i}]")
        if not (0 <= v < modulus):
            raise ValueError(f"{name}[{i}]={v} out of [0, {modulus})")
        if v in Z:
            raise ValueError(f"{name}: duplicate element {v}")
        if residue_mod is not None:
            r_mod, rem = residue_mod
            if v % r_mod != rem:
                raise ValueError(f"{name}: element {v} fails == {rem} mod {r_mod}")
        Z.add(v)
    for z in Z:
        if (z * mult) % modulus not in Z:
            raise ValueError(f"{name}: not closed under *{mult} mod {modulus} at {z}")
    return Z


def verify_distance_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    mult: int,
    step: int,
) -> int:
    """Verify exact Hartmann-Tzeng or Roos distance certificate on defining set ``zeros``."""
    _ = mult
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
        if not (0 <= z0 < n_mod) or delta < 2 or s < 0 or delta + s > n_len:
            raise ValueError(f"{name}: invalid HT parameters")
        if math.gcd(c1, n_len) != 1 or math.gcd(c2, n_len) != 1:
            raise ValueError(f"{name}: HT steps must be coprime to n={n_len}")
        if s >= 1 and (c1 % n_len) == (c2 % n_len):
            raise ValueError(f"{name}: HT c1 == c2 mod n with s >= 1")
        for i in range(delta - 1):
            for j in range(s + 1):
                z = (z0 + (i * c1 + j * c2) * step) % n_mod
                if z not in zeros:
                    raise ValueError(f"{name}: HT missing root {z} at (i={i}, j={j})")
        return delta + s

    if keys == ROOS_CERT_KEYS:
        z0 = _require_int(cert["z0"], f"{name}.z0")
        c1 = _require_int(cert["c1"], f"{name}.c1")
        c2 = _require_int(cert["c2"], f"{name}.c2")
        delta = _require_int(cert["delta"], f"{name}.delta")
        raw_J = cert["J"]
        if not isinstance(raw_J, list) or len(raw_J) < 1:
            raise ValueError(f"{name}.J: expected non-empty list")
        J = [_require_int(x, f"{name}.J[{i}]") for i, x in enumerate(raw_J)]
        if len(set(J)) != len(J) or J != sorted(J):
            raise ValueError(f"{name}.J: must be strictly increasing")
        if not (0 <= z0 < n_mod) or delta < 2:
            raise ValueError(f"{name}: invalid Roos parameters")
        if math.gcd(c1, n_len) != 1 or math.gcd(c2, n_len) != 1:
            raise ValueError(f"{name}: Roos steps must be coprime to n={n_len}")
        span = J[-1] - J[0] + 1
        if span > n_len:
            raise ValueError(f"{name}: Roos span {span} > n={n_len}")
        if span - len(J) > delta - 2:
            raise ValueError(f"{name}: Roos hole count {span - len(J)} > delta - 2 = {delta - 2}")
        d_roos = delta + len(J) - 1
        if d_roos > n_len:
            raise ValueError(f"{name}: Roos bound {d_roos} > n={n_len}")
        for i in range(delta - 1):
            for j in J:
                z = (z0 + (i * c1 + j * c2) * step) % n_mod
                if z not in zeros:
                    raise ValueError(f"{name}: Roos missing root {z} at (i={i}, j={j})")
        return d_roos

    raise ValueError(f"{name}: unrecognized distance cert keys {sorted(keys)}")


def _ec_discriminant(F: ExactFiniteField, curve: tuple[int, int, int, int, int]) -> int:
    a1, a2, a3, a4, a6 = curve
    p = F.p
    add, sub, mul = F.add, F.sub, F.mul
    c2, c3, c4, c8, c9, c27 = 2 % p, 3 % p, 4 % p, 8 % p, 9 % p, 27 % p
    b2 = add(mul(a1, a1), mul(c4, a2))
    b4 = add(mul(c2, a4), mul(a1, a3))
    b6 = add(mul(a3, a3), mul(c4, a6))
    b8 = sub(
        add(add(mul(mul(a1, a1), a6), mul(c4, mul(a2, a6))), mul(a2, mul(a3, a3))),
        add(mul(a1, mul(a3, a4)), mul(a4, a4)),
    )
    t1 = mul(mul(b2, b2), b8)
    t2 = mul(c8, mul(b4, mul(b4, b4)))
    t3 = mul(c27, mul(b6, b6))
    t4 = mul(c9, mul(b2, mul(b4, b6)))
    return sub(t4, add(t1, add(t2, t3)))


def _ec_on_curve(F: ExactFiniteField, curve: tuple[int, int, int, int, int], pt: tuple[int, int]) -> bool:
    a1, a2, a3, a4, a6 = curve
    x, y = pt
    lhs = F.add(F.mul(y, y), F.add(F.mul(a1, F.mul(x, y)), F.mul(a3, y)))
    x2 = F.mul(x, x)
    rhs = F.add(F.add(F.mul(x2, x), F.mul(a2, x2)), F.add(F.mul(a4, x), a6))
    return lhs == rhs


def _ec_neg(
    F: ExactFiniteField,
    curve: tuple[int, int, int, int, int],
    P: tuple[int, int] | None,
) -> tuple[int, int] | None:
    if P is None:
        return None
    a1, _, a3, _, _ = curve
    x, y = P
    return (x, F.neg(F.add(y, F.add(F.mul(a1, x), a3))))


def _ec_add(
    F: ExactFiniteField,
    curve: tuple[int, int, int, int, int],
    P: tuple[int, int] | None,
    Q: tuple[int, int] | None,
) -> tuple[int, int] | None:
    if P is None:
        return Q
    if Q is None:
        return P
    a1, a2, a3, a4, _ = curve
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if F.add(F.add(y1, y2), F.add(F.mul(a1, x1), a3)) == 0:
            return None
        den = F.add(F.add(y1, y1), F.add(F.mul(a1, x1), a3))
        if den == 0:
            return None
        p = F.p
        x1_2 = F.mul(x1, x1)
        num = F.sub(
            F.add(F.add(F.mul(3 % p, x1_2), F.mul(2 % p, F.mul(a2, x1))), a4),
            F.mul(a1, y1),
        )
        lam = F.mul(num, F.inv(den))
    else:
        lam = F.mul(F.sub(y2, y1), F.inv(F.sub(x2, x1)))
    x3 = F.sub(F.sub(F.add(F.mul(lam, lam), F.mul(a1, lam)), a2), F.add(x1, x2))
    y3 = F.sub(F.sub(F.mul(lam, F.sub(x1, x3)), y1), F.add(F.mul(a1, x3), a3))
    return (x3, y3)


def _ec_mul(
    F: ExactFiniteField,
    curve: tuple[int, int, int, int, int],
    P: tuple[int, int] | None,
    k: int,
) -> tuple[int, int] | None:
    res: tuple[int, int] | None = None
    cur = P
    e = k
    while e > 0:
        if e & 1:
            res = _ec_add(F, curve, res, cur)
        cur = _ec_add(F, curve, cur, cur)
        e >>= 1
    return res


def _verify_constacyclic_hermitian_vlw(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "r_tw", "Z", "cert"}
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p, _ = _prime_power_factors(q)
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
    if not pure or n < 2 or math.gcd(n, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
        raise ValueError(f"{wid}: invalid constacyclic_hermitian_vlw params")
    n_mod = r_tw * n
    Z = _validate_defining_set(
        wit["Z"], f"{wid}.Z", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw)
    )
    if Z & {(-q * z) % n_mod for z in Z}:
        raise ValueError(f"{wid}: Z violates Hermitian dual containment")
    exp_k = n - 2 * len(Z)
    if exp_k < 0 or k != exp_k:
        raise ValueError(f"{wid}: k={k} != {exp_k}")
    d_cert = verify_distance_cert(wit["cert"], f"{wid}.cert", zeros=Z, n_len=n, mult=q * q, step=r_tw)
    if d > d_cert:
        raise ValueError(f"{wid}: d={d} > certified {d_cert}")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_rains_puncture_qary(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify generalized q-ary Rains Puncture Code P(S) = (S * S^q)^perp cap F_q^N."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "N", "r_tw", "Z", "cert", "mod_poly_ext", "zeta_ext", "w_nonzero",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    if not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid (q,p,m)=({q},{p},{m})")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    N = _require_int(wit["N"], f"{wid}.N")
    r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
    if not pure or N < 2 or math.gcd(N, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
        raise ValueError(f"{wid}: invalid rains_puncture_qary header")
    if not (1 <= n <= N):
        raise ValueError(f"{wid}: n={n} outside [1, N={N}]")

    n_mod = r_tw * N
    Z = _validate_defining_set(
        wit["Z"], f"{wid}.Z", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw)
    )
    t = len(Z)
    if t == 0 or 2 * t > n or k != n - 2 * t:
        raise ValueError(f"{wid}: invalid t={t}, n={n}, k={k}")
    d_cert = verify_distance_cert(wit["cert"], f"{wid}.cert", zeros=Z, n_len=N, mult=q * q, step=r_tw)
    if d > d_cert:
        raise ValueError(f"{wid}: d={d} > certified {d_cert}")

    ep_raw: set[int] = set()
    z_list = sorted(Z)
    for z1 in z_list:
        for z2 in z_list:
            s_val = (z1 + q * z2) % n_mod
            if s_val % r_tw != 0:
                raise ValueError(f"{wid}: internal invariant violated (z1+q*z2 not div by r_tw)")
            ep_raw.add((s_val // r_tw) % N)
    coset_reps: list[int] = []
    covered: set[int] = set()
    for e in sorted(ep_raw):
        if e in covered:
            continue
        coset_reps.append(e)
        cur = e
        while cur not in covered:
            covered.add(cur)
            cur = (cur * q) % N

    s_ord = _mult_order(q, N)
    exp_deg = m * s_ord
    raw_mp = wit["mod_poly_ext"]
    if not isinstance(raw_mp, list) or len(raw_mp) != exp_deg + 1:
        raise ValueError(f"{wid}: mod_poly_ext must have length {exp_deg + 1}")
    mp_tup = tuple(_require_int(c, f"{wid}.mod_poly_ext[{i}]") for i, c in enumerate(raw_mp))
    raw_zeta = wit["zeta_ext"]
    if not isinstance(raw_zeta, list) or not (1 <= len(raw_zeta) <= exp_deg):
        raise ValueError(f"{wid}: invalid zeta_ext")
    zeta_tup = tuple(_require_int(c, f"{wid}.zeta_ext[{i}]") for i, c in enumerate(raw_zeta))
    if any(not (0 <= c < p) for c in zeta_tup):
        raise ValueError(f"{wid}: zeta_ext coeff out of [0, {p})")
    if not _verify_ext_root_of_order(p, mp_tup, zeta_tup, N):
        raise ValueError(f"{wid}: zeta_ext is not a primitive {N}-th root in F_p[t]/(mod_poly_ext)")

    raw_w = wit["w_nonzero"]
    if not isinstance(raw_w, list) or len(raw_w) != n:
        raise ValueError(f"{wid}: w_nonzero must have exact length n={n}")
    mp_list = list(mp_tup)
    w_pairs: list[tuple[int, list[int]]] = []
    prev_idx = -1
    fq_cache: dict[tuple[int, ...], bool] = {}
    for idx_i, entry in enumerate(raw_w):
        if not isinstance(entry, list) or len(entry) != 2:
            raise ValueError(f"{wid}: w_nonzero[{idx_i}] must be [idx, coeff]")
        pos = _require_int(entry[0], f"{wid}.w_nonzero[{idx_i}][0]")
        if not (0 <= pos < N) or pos <= prev_idx:
            raise ValueError(f"{wid}: w_nonzero indices must be strictly increasing in [0, {N})")
        prev_idx = pos
        coeff_raw = entry[1]
        if m == 1:
            cv = _require_int(coeff_raw, f"{wid}.w_nonzero[{idx_i}][1]")
            if not (1 <= cv < p):
                raise ValueError(f"{wid}: prime-field weight {cv} outside 1..{p - 1}")
            w_pairs.append((pos, [cv]))
        else:
            if not isinstance(coeff_raw, list) or not (1 <= len(coeff_raw) <= exp_deg):
                raise ValueError(f"{wid}: composite-field weight must be poly list")
            raw_coeffs = [_require_int(c, f"{wid}.w[{idx_i}]") for c in coeff_raw]
            if any(not (0 <= c < p) for c in raw_coeffs):
                raise ValueError(f"{wid}: composite-field weight coeff out of [0, {p})")
            cp = _fp_strip(raw_coeffs, p)
            if not cp:
                raise ValueError(f"{wid}: zero composite-field weight")
            ct = tuple(cp)
            if ct not in fq_cache:
                fq_cache[ct] = (_fp_poly_pow_mod(cp, q, mp_list, p) == cp)
            if not fq_cache[ct]:
                raise ValueError(f"{wid}: weight at pos {pos} does not lie in F_{q}^*")
            w_pairs.append((pos, cp))

    z_pows = _get_zeta_powers(p, mp_tup, zeta_tup, N)
    if m == 1:
        w_int_pairs = [(pos, w_poly[0]) for pos, w_poly in w_pairs]
        for e in coset_reps:
            acc_v = [0] * exp_deg
            for pos, wj in w_int_pairs:
                zp = z_pows[(e * pos) % N]
                for ri in range(exp_deg):
                    if zp[ri]:
                        acc_v[ri] = (acc_v[ri] + wj * zp[ri]) % p
            if any(acc_v):
                raise ValueError(f"{wid}: Rains puncture check w(zeta^{e}) != 0")
    else:
        for e in coset_reps:
            acc: list[int] = []
            for pos, w_poly in w_pairs:
                zp = list(z_pows[(e * pos) % N])
                term = _fp_poly_mul_mod(w_poly, zp, mp_list, p)
                acc = _fp_poly_add(acc, term, p)
            if acc:
                raise ValueError(f"{wid}: Rains puncture check w(zeta^{e}) != 0")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_rains_puncture_css(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify generalized q-ary CSS Rains Puncture Code P_CSS(S1, S2) = (S1 * S2)^perp cap F_q^N.

    Theorem (Generalized CSS Puncture + Euclidean Extension):
      Let S1 <= F_q^N be lambda-constacyclic (dual defining set Z_1, z == 1 mod r_tw, r_tw | q-1)
      and S2 <= F_q^N be lambda^{-1}-constacyclic (dual defining set Z_2, z == -1 mod r_tw)
      with certified dual distances d(S1^perp) >= d1, d(S2^perp) >= d2.
      Then S1 * S2 is cyclic of length N with exponents
          E_P = { ((z1 + z2) mod (r_tw * N)) // r_tw mod N : z1 in Z_1, z2 in Z_2 }.
      For any w in F_q^N with w(zeta^e) == 0 for all e in E_P, letting W = supp(w) of size n = wt(w):
        1. C1 = S1|_W and C2 = S2|_W * diag(w) satisfy C1 perp_E C2 (exact Euclidean orthogonality).
        2. dim C1 = t1' <= t1 = |Z_1|, dim C2 = t2' <= t2 = |Z_2|, and d(C1^perp) >= d1, d(C2^perp) >= d2.
        3. Whenever n >= t1 + t2, dim(C2^perp / C1) = n - t1' - t2' >= (t1 - t1') + (t2 - t2'),
           so C1 extends inside C2^perp to C1' of exact dim t1, and C2 extends inside (C1')^perp to
           C2' of exact dim t2, with (C1')^perp <= C1^perp and (C2')^perp <= C2^perp, yielding an
           exact pure CSS code [[n, n - t1 - t2, >= min(d1, d2)]]_q!
    """
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "N", "r_tw", "Z_1", "Z_2", "cert1", "cert2", "mod_poly_ext", "zeta_ext", "w_nonzero",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    if not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid (q,p,m)=({q},{p},{m})")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    N = _require_int(wit["N"], f"{wid}.N")
    r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
    if not pure or N < 2 or math.gcd(N, p) != 1 or r_tw < 1 or (q - 1) % r_tw != 0:
        raise ValueError(f"{wid}: invalid rains_puncture_css header")
    if not (1 <= n <= N):
        raise ValueError(f"{wid}: n={n} outside [1, N={N}]")

    n_mod = r_tw * N
    Z1 = _validate_defining_set(
        wit["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q, residue_mod=(r_tw, 1 % r_tw)
    )
    Z2 = _validate_defining_set(
        wit["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=q, residue_mod=(r_tw, (-1) % r_tw)
    )
    t1, t2 = len(Z1), len(Z2)
    if t1 == 0 or t2 == 0 or t1 + t2 > n or k != n - t1 - t2:
        raise ValueError(f"{wid}: invalid t1={t1}, t2={t2}, n={n}, k={k}")
    d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=N, mult=q, step=r_tw)
    d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=N, mult=q, step=r_tw)
    if d > min(d1, d2):
        raise ValueError(f"{wid}: d={d} > min(d1={d1}, d2={d2})")

    ep_raw: set[int] = set()
    for z1 in Z1:
        for z2 in Z2:
            s_val = (z1 + z2) % n_mod
            if s_val % r_tw != 0:
                raise ValueError(f"{wid}: internal invariant violated (z1+z2 not div by r_tw)")
            ep_raw.add((s_val // r_tw) % N)
    coset_reps: list[int] = []
    covered: set[int] = set()
    for e in sorted(ep_raw):
        if e in covered:
            continue
        coset_reps.append(e)
        cur = e
        while cur not in covered:
            covered.add(cur)
            cur = (cur * q) % N

    s_ord = _mult_order(q, N)
    exp_deg = m * s_ord
    raw_mp = wit["mod_poly_ext"]
    if not isinstance(raw_mp, list) or len(raw_mp) != exp_deg + 1:
        raise ValueError(f"{wid}: mod_poly_ext must have length {exp_deg + 1}")
    mp_tup = tuple(_require_int(c, f"{wid}.mod_poly_ext[{i}]") for i, c in enumerate(raw_mp))
    raw_zeta = wit["zeta_ext"]
    if not isinstance(raw_zeta, list) or not (1 <= len(raw_zeta) <= exp_deg):
        raise ValueError(f"{wid}: invalid zeta_ext")
    zeta_tup = tuple(_require_int(c, f"{wid}.zeta_ext[{i}]") for i, c in enumerate(raw_zeta))
    if any(not (0 <= c < p) for c in zeta_tup):
        raise ValueError(f"{wid}: zeta_ext coeff out of [0, {p})")
    if not _verify_ext_root_of_order(p, mp_tup, zeta_tup, N):
        raise ValueError(f"{wid}: zeta_ext is not a primitive {N}-th root in F_p[t]/(mod_poly_ext)")

    raw_w = wit["w_nonzero"]
    if not isinstance(raw_w, list) or len(raw_w) != n:
        raise ValueError(f"{wid}: w_nonzero must have exact length n={n}")
    mp_list = list(mp_tup)
    w_pairs: list[tuple[int, list[int]]] = []
    prev_idx = -1
    fq_cache: dict[tuple[int, ...], bool] = {}
    for idx_i, entry in enumerate(raw_w):
        if not isinstance(entry, list) or len(entry) != 2:
            raise ValueError(f"{wid}: w_nonzero[{idx_i}] must be [idx, coeff]")
        pos = _require_int(entry[0], f"{wid}.w_nonzero[{idx_i}][0]")
        if not (0 <= pos < N) or pos <= prev_idx:
            raise ValueError(f"{wid}: w_nonzero indices must be strictly increasing in [0, {N})")
        prev_idx = pos
        coeff_raw = entry[1]
        if m == 1:
            cv = _require_int(coeff_raw, f"{wid}.w_nonzero[{idx_i}][1]")
            if not (1 <= cv < p):
                raise ValueError(f"{wid}: prime-field weight {cv} outside 1..{p - 1}")
            w_pairs.append((pos, [cv]))
        else:
            if not isinstance(coeff_raw, list) or not (1 <= len(coeff_raw) <= exp_deg):
                raise ValueError(f"{wid}: composite-field weight must be poly list")
            raw_coeffs = [_require_int(c, f"{wid}.w[{idx_i}]") for c in coeff_raw]
            if any(not (0 <= c < p) for c in raw_coeffs):
                raise ValueError(f"{wid}: composite-field weight coeff out of [0, {p})")
            cp = _fp_strip(raw_coeffs, p)
            if not cp:
                raise ValueError(f"{wid}: zero composite-field weight")
            ct = tuple(cp)
            if ct not in fq_cache:
                fq_cache[ct] = (_fp_poly_pow_mod(cp, q, mp_list, p) == cp)
            if not fq_cache[ct]:
                raise ValueError(f"{wid}: weight at pos {pos} does not lie in F_{q}^*")
            w_pairs.append((pos, cp))

    z_pows = _get_zeta_powers(p, mp_tup, zeta_tup, N)
    if m == 1:
        w_int_pairs = [(pos, w_poly[0]) for pos, w_poly in w_pairs]
        for e in coset_reps:
            acc_v = [0] * exp_deg
            for pos, wj in w_int_pairs:
                zp = z_pows[(e * pos) % N]
                for ri in range(exp_deg):
                    if zp[ri]:
                        acc_v[ri] = (acc_v[ri] + wj * zp[ri]) % p
            if any(acc_v):
                raise ValueError(f"{wid}: CSS Rains puncture check w(zeta^{e}) != 0")
    else:
        for e in coset_reps:
            acc: list[int] = []
            for pos, w_poly in w_pairs:
                zp = list(z_pows[(e * pos) % N])
                term = _fp_poly_mul_mod(w_poly, zp, mp_list, p)
                acc = _fp_poly_add(acc, term, p)
            if acc:
                raise ValueError(f"{wid}: CSS Rains puncture check w(zeta^{e}) != 0")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "css", "parents": [],
    }


def _verify_rains_puncture_grs(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify exact q-ary Rains Puncture Code P(GRS_t(S)) over F_{q^2} -> pure [[n, n-2t, t+1]]_q."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "t", "mod_poly", "S", "w",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    if not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid (q,p,m)")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    t = _require_int(wit["t"], f"{wid}.t")
    if not pure or t < 1 or 2 * t > n or n > q * q + 1 or k != n - 2 * t or d > t + 1:
        raise ValueError(f"{wid}: invalid GRS puncture params")
    F2 = _validate_mod_poly_field(wit["mod_poly"], p, 2 * m, wid)
    raw_S = wit["S"]
    raw_w = wit["w"]
    if not isinstance(raw_S, list) or len(raw_S) != n or not isinstance(raw_w, list) or len(raw_w) != n:
        raise ValueError(f"{wid}: S and w must have length n={n}")
    seen_pts: set[Any] = set()
    pts: list[int | str] = []
    for idx, x in enumerate(raw_S):
        if x == "inf":
            val: int | str = "inf"
        else:
            xi = _require_int(x, f"{wid}.S[{idx}]")
            if not (0 <= xi < F2.size):
                raise ValueError(f"{wid}.S[{idx}]={xi} out of F_{F2.size}")
            val = xi
        if val in seen_pts:
            raise ValueError(f"{wid}: duplicate evaluation point {val!r}")
        seen_pts.add(val)
        pts.append(val)
    w_vec: list[int] = []
    for idx, wj in enumerate(raw_w):
        wi = _require_int(wj, f"{wid}.w[{idx}]")
        if not (1 <= wi < F2.size) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}.w[{idx}]={wi} is not in F_{q}^*")
        w_vec.append(wi)

    rows: list[list[int]] = []
    for a in range(t):
        row = []
        for x in pts:
            if x == "inf":
                row.append(1 if a == t - 1 else 0)
            else:
                row.append(F2.pow(int(x), a))
        rows.append(row)
    conj = [F2.pow(x, q) for x in range(F2.size)]
    for a in range(t):
        ra = rows[a]
        for b in range(a, t):
            rb = rows[b]
            acc = 0
            for j in range(n):
                if ra[j] and rb[j]:
                    acc = F2.add(acc, F2.mul(w_vec[j], F2.mul(ra[j], conj[rb[j]])))
            if acc != 0:
                raise ValueError(f"{wid}: Hermitian GRS orthogonality failed at ({a}, {b})")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_elliptic_hermitian_mds(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify exact Hermitian-SO elliptic-curve MDS code with group-coset obstruction."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "t", "mod_poly", "curve", "Q_pt", "g_pt", "h_gens", "pts", "w",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    if not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid (q,p,m)")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    t = _require_int(wit["t"], f"{wid}.t")
    if not pure or t < 2 or 2 * t > n or k != n - 2 * t or d > t + 1:
        raise ValueError(f"{wid}: invalid elliptic MDS parameters")
    F2 = _validate_mod_poly_field(wit["mod_poly"], p, 2 * m, wid)
    Q = F2.size

    raw_curve = wit["curve"]
    if not isinstance(raw_curve, list) or len(raw_curve) != 5:
        raise ValueError(f"{wid}.curve: expected [a1, a2, a3, a4, a6]")
    curve = tuple(_require_int(v, f"{wid}.curve[{i}]") for i, v in enumerate(raw_curve))
    if any(not (0 <= v < Q) for v in curve):
        raise ValueError(f"{wid}.curve: coefficients outside [0, {Q - 1}]")
    if _ec_discriminant(F2, curve) == 0:
        raise ValueError(f"{wid}: singular elliptic curve (Delta == 0)")

    def _parse_pt(raw: Any, name: str) -> tuple[int, int]:
        if not isinstance(raw, list) or len(raw) != 2:
            raise ValueError(f"{name}: expected [x, y]")
        x = _require_int(raw[0], f"{name}[0]")
        y = _require_int(raw[1], f"{name}[1]")
        if not (0 <= x < Q) or not (0 <= y < Q):
            raise ValueError(f"{name}: coordinates out of range")
        pt = (x, y)
        if not _ec_on_curve(F2, curve, pt):
            raise ValueError(f"{name}: point {pt} not on curve")
        return pt

    Q_pt_raw = wit["Q_pt"]
    Q_pt: tuple[int, int] | None = None
    if Q_pt_raw is not None:
        Q_pt = _parse_pt(Q_pt_raw, f"{wid}.Q_pt")
        if _ec_neg(F2, curve, Q_pt) == Q_pt:
            raise ValueError(f"{wid}.Q_pt: 2-torsion Q_pt not supported")

    g_pt = _parse_pt(wit["g_pt"], f"{wid}.g_pt")
    raw_gens = wit["h_gens"]
    if not isinstance(raw_gens, list) or len(raw_gens) > 8:
        raise ValueError(f"{wid}.h_gens: expected list of <= 8 subgroup generators")
    h_gens = [_parse_pt(gp, f"{wid}.h_gens[{i}]") for i, gp in enumerate(raw_gens)]

    hasse_max = (q + 1) ** 2
    H_grp: set[tuple[int, int] | None] = {None}
    frontier: list[tuple[int, int] | None] = [None]
    while frontier:
        cur = frontier.pop()
        for gen in h_gens:
            nxt = _ec_add(F2, curve, cur, gen)
            if nxt not in H_grp:
                H_grp.add(nxt)
                if len(H_grp) > hasse_max:
                    raise ValueError(f"{wid}: subgroup exceeded Hasse bound {hasse_max}")
                frontier.append(nxt)

    tg = _ec_mul(F2, curve, g_pt, t)
    diff_tg = _ec_add(F2, curve, tg, _ec_neg(F2, curve, Q_pt))
    if diff_tg in H_grp:
        raise ValueError(f"{wid}: coset obstruction failed (t*g - target in H)")

    pts_raw, w_raw = wit["pts"], wit["w"]
    if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: pts and w must have length n={n}")
    neg_g = _ec_neg(F2, curve, g_pt)
    pts: list[tuple[int, int]] = []
    seen_pts: set[tuple[int, int]] = set()
    for i, pr in enumerate(pts_raw):
        pt = _parse_pt(pr, f"{wid}.pts[{i}]")
        if pt in seen_pts:
            raise ValueError(f"{wid}: duplicate point pts[{i}]={pt}")
        if Q_pt is not None and pt == Q_pt:
            raise ValueError(f"{wid}: evaluation point equals pole Q_pt")
        if _ec_add(F2, curve, pt, neg_g) not in H_grp:
            raise ValueError(f"{wid}: point pts[{i}] not in g + H")
        seen_pts.add(pt)
        pts.append(pt)

    w_vec: list[int] = []
    for i, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{i}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}: w[{i}]={wi} not in F_{q}^*")
        w_vec.append(wi)

    n_base = t if Q_pt is None else (t - 1)
    H_ev: list[list[int]] = []
    for idx in range(n_base):
        if idx == 0:
            H_ev.append([1] * n)
        elif idx % 2 == 1:
            pw = (idx + 1) // 2
            H_ev.append([F2.pow(pt[0], pw) for pt in pts])
        else:
            pw = (idx - 2) // 2
            H_ev.append([F2.mul(F2.pow(pt[0], pw), pt[1]) for pt in pts])

    if Q_pt is not None:
        a1, a2, a3, a4, _ = curve
        xQ, yQ = Q_pt
        neg_Q = _ec_neg(F2, curve, Q_pt)
        if not (neg_Q is not None):
            raise ValueError("invalid certificate invariant")
        _, y_negQ = neg_Q
        den_lim = F2.add(F2.add(yQ, yQ), F2.add(F2.mul(a1, xQ), a3))
        if den_lim == 0:
            raise ValueError(f"{wid}: degenerate denominator at Q_pt")
        xQ2 = F2.mul(xQ, xQ)
        num_lim = F2.sub(
            F2.add(F2.add(F2.mul(3 % p, xQ2), F2.mul(2 % p, F2.mul(a2, xQ))), a4),
            F2.mul(a1, y_negQ),
        )
        val_negQ = F2.neg(F2.mul(num_lim, F2.inv(den_lim)))
        row_q: list[int] = []
        for x, y in pts:
            if x == xQ:
                if (x, y) != neg_Q:
                    raise ValueError(f"{wid}: unexpected point with x == xQ")
                row_q.append(val_negQ)
            else:
                row_q.append(F2.mul(F2.sub(y, y_negQ), F2.inv(F2.sub(x, xQ))))
        H_ev.append(row_q)

    if F2.rank(H_ev) != t:
        raise ValueError(f"{wid}: evaluation matrix rank != t={t}")

    conj = [F2.pow(x, q) for x in range(Q)]
    for a in range(t):
        ha = H_ev[a]
        for b in range(a, t):
            hb = H_ev[b]
            acc = 0
            for j in range(n):
                if ha[j] and hb[j]:
                    acc = F2.add(acc, F2.mul(w_vec[j], F2.mul(ha[j], conj[hb[j]])))
            if acc != 0:
                raise ValueError(f"{wid}: elliptic Hermitian orthogonality failed at ({a}, {b})")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_elliptic_rains_ag(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify exact Hermitian-SO Rains Puncture of elliptic AG L(t*O) -> pure [[n, n-2t, >= t]]_q.

    By Riemann-Roch on a smooth elliptic curve (g = 1), for any t >= 2 and n > t distinct
    affine points D = P_1 + ... + P_n (disjoint from O):
      dim C_L(D, t*O) = t and d(C_L(D, t*O)^perp) >= t (Near-MDS).
    If w in (F_q^*)^n satisfies H_E diag(w) H_E^dagger = 0, then picking v_j in F_{q^2}^*
    with v_j^{q+1} = w_j gives a pure [[n, n - 2t, >= t]]_q F_{q^2}-Hermitian stabilizer code.
    """
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "t", "mod_poly", "curve", "pts", "w",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    if not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid (q,p,m)")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    t = _require_int(wit["t"], f"{wid}.t")
    if not pure or t < 2 or 2 * t > n or k != n - 2 * t or d > t:
        raise ValueError(f"{wid}: invalid elliptic_rains_ag params")
    F2 = _validate_mod_poly_field(wit["mod_poly"], p, 2 * m, wid)
    Q = F2.size

    raw_curve = wit["curve"]
    if not isinstance(raw_curve, list) or len(raw_curve) != 5:
        raise ValueError(f"{wid}.curve: expected [a1, a2, a3, a4, a6]")
    curve = tuple(_require_int(v, f"{wid}.curve[{i}]") for i, v in enumerate(raw_curve))
    if any(not (0 <= v < Q) for v in curve):
        raise ValueError(f"{wid}.curve: coefficients outside [0, {Q - 1}]")
    if _ec_discriminant(F2, curve) == 0:
        raise ValueError(f"{wid}: singular elliptic curve (Delta == 0)")

    pts_raw, w_raw = wit["pts"], wit["w"]
    if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: pts and w must have length n={n}")
    pts: list[tuple[int, int]] = []
    seen_pts: set[tuple[int, int]] = set()
    for i, pr in enumerate(pts_raw):
        if not isinstance(pr, list) or len(pr) != 2:
            raise ValueError(f"{wid}.pts[{i}]: expected [x, y]")
        x = _require_int(pr[0], f"{wid}.pts[{i}][0]")
        y = _require_int(pr[1], f"{wid}.pts[{i}][1]")
        if not (0 <= x < Q) or not (0 <= y < Q) or not _ec_on_curve(F2, curve, (x, y)):
            raise ValueError(f"{wid}.pts[{i}]: invalid curve point")
        if (x, y) in seen_pts:
            raise ValueError(f"{wid}: duplicate point pts[{i}]")
        seen_pts.add((x, y))
        pts.append((x, y))

    w_vec: list[int] = []
    for i, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{i}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}: w[{i}]={wi} not in F_{q}^*")
        w_vec.append(wi)

    H_ev: list[list[int]] = []
    for idx in range(t):
        if idx == 0:
            H_ev.append([1] * n)
        elif idx % 2 == 1:
            pw = (idx + 1) // 2
            H_ev.append([F2.pow(pt[0], pw) for pt in pts])
        else:
            pw = (idx - 2) // 2
            H_ev.append([F2.mul(F2.pow(pt[0], pw), pt[1]) for pt in pts])

    if F2.rank(H_ev) != t:
        raise ValueError(f"{wid}: evaluation matrix rank != t={t}")

    conj = [F2.pow(x, q) for x in range(Q)]
    for a in range(t):
        ha = H_ev[a]
        for b in range(a, t):
            hb = H_ev[b]
            acc = 0
            for j in range(n):
                if ha[j] and hb[j]:
                    acc = F2.add(acc, F2.mul(w_vec[j], F2.mul(ha[j], conj[hb[j]])))
            if acc != 0:
                raise ValueError(f"{wid}: elliptic AG Hermitian orthogonality failed at ({a}, {b})")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_pure_shorten_stage1(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify exact off-grid pure shortening of an embedded Stage 1 pure witness."""
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "steps", "parent"}
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    steps = _require_int(wit["steps"], f"{wid}.steps")
    if not pure or steps < 1:
        raise ValueError(f"{wid}: pure_shorten_stage1 requires pure=true and steps >= 1")
    parent = wit["parent"]
    if not isinstance(parent, dict):
        raise ValueError(f"{wid}.parent: expected JSON object")
    pkind = parent.get("kind")
    if pkind not in ("rains_puncture_grs", "elliptic_hermitian_mds", "elliptic_rains_ag", "rains_puncture_qary", "rains_puncture_css"):
        raise ValueError(f"{wid}.parent: unsupported embedded kind {pkind!r}")
    if parent.get("id") != "parent" or _require_int(parent.get("stage"), f"{wid}.parent.stage") != 1:
        raise ValueError(f"{wid}.parent: must have id='parent' and stage=1")
    pn = _require_int(parent.get("n"), f"{wid}.parent.n")
    if not (1 <= pn <= MAX_OFFGRID_PARENT_N):
        raise ValueError(f"{wid}.parent.n={pn} out of range")
    if pkind == "rains_puncture_grs":
        pres = _verify_rains_puncture_grs(parent)
    elif pkind == "elliptic_hermitian_mds":
        pres = _verify_elliptic_hermitian_mds(parent)
    elif pkind == "elliptic_rains_ag":
        pres = _verify_elliptic_rains_ag(parent)
    elif pkind == "rains_puncture_css":
        pres = _verify_rains_puncture_css(parent)
    else:
        pres = _verify_rains_puncture_qary(parent)

    if pres["q"] != q or pres["mode"] != "pure" or pres["pure_to"] < pres["d"]:
        raise ValueError(f"{wid}: embedded parent is not pure over q={q}")
    if pres["n"] - steps != n or pres["k"] + steps != k:
        raise ValueError(f"{wid}: shortened (n,k)=({n},{k}) != ({pres['n']-steps},{pres['k']+steps})")
    if pres["d"] - steps < 1 or d > pres["d"] - steps:
        raise ValueError(f"{wid}: d={d} > shortened pure bound {pres['d'] - steps}")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq_linear_stabilizer", "parents": [],
    }


def _exact_min_wt_coset_fq2(
    F2: ExactFiniteField,
    S0_rows: list[list[int]],
    extra_rows: list[list[int]],
    n_in: int,
) -> int:
    """Exact minimum Hamming weight in (S0 + span(extra)) \\ S0 over F_{q^2}."""
    Q = F2.size
    s0 = len(S0_rows)
    e = len(extra_rows)
    if e == 0:
        return n_in + 1
    total_states = Q ** (s0 + e)
    if total_states > 200000:
        raise ValueError(f"GQCC exact inner chain enumeration {total_states} > 200000")

    def span_all(rows: list[list[int]]) -> list[list[int]]:
        vecs: list[list[int]] = [[0] * n_in]
        for r in rows:
            nxt: list[list[int]] = []
            for v in vecs:
                nxt.append(v)
                for c in range(1, Q):
                    nxt.append([F2.add(v[j], F2.mul(c, r[j])) for j in range(n_in)])
            vecs = nxt
        return vecs

    s0_vecs = span_all(S0_rows) if s0 > 0 else [[0] * n_in]
    ex_vecs = span_all(extra_rows)[1:]
    best = n_in + 1
    for ev in ex_vecs:
        for sv in s0_vecs:
            wt = 0
            for j in range(n_in):
                if F2.add(ev[j], sv[j]) != 0:
                    wt += 1
                    if wt >= best:
                        break
            if wt < best:
                best = wt
                if best == 1:
                    return 1
    return best


def verify_gqcc_hermitian_chain(chain: Any) -> dict[str, Any]:
    """Verify explicit F_{q^2}-Hermitian-orthonormal GQCC inner chain with s_0 >= 0."""
    exp_keys = {"chain_id", "q", "p", "m", "n_in", "mod_poly", "s0", "deltas", "basis", "ds", "d_s0"}
    if not isinstance(chain, dict) or set(chain.keys()) != exp_keys:
        raise ValueError("Invalid GQCC chain object keys")
    cid = chain["chain_id"]
    if not isinstance(cid, str) or not WITNESS_ID_RE.fullmatch(cid):
        raise ValueError(f"Invalid chain_id: {cid!r}")
    q = _require_int(chain["q"], f"{cid}.q")
    p = _require_int(chain["p"], f"{cid}.p")
    m = _require_int(chain["m"], f"{cid}.m")
    if not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{cid}: invalid (q,p,m)")
    n_in = _require_int(chain["n_in"], f"{cid}.n_in")
    s0 = _require_int(chain["s0"], f"{cid}.s0")
    raw_deltas = chain["deltas"]
    raw_ds = chain["ds"]
    d_s0_claim = _require_int(chain["d_s0"], f"{cid}.d_s0")
    if not isinstance(raw_deltas, list) or not (1 <= len(raw_deltas) <= 4):
        raise ValueError(f"{cid}: deltas must have 1..4 levels")
    deltas = [_require_int(x, f"{cid}.deltas[{i}]") for i, x in enumerate(raw_deltas)]
    if any(x < 1 for x in deltas) or s0 < 0 or 2 * s0 + sum(deltas) != n_in:
        raise ValueError(f"{cid}: invalid s0={s0}, deltas={deltas}, n_in={n_in}")
    if not isinstance(raw_ds, list) or len(raw_ds) != len(deltas):
        raise ValueError(f"{cid}: ds length mismatch")
    ds_claim = [_require_int(x, f"{cid}.ds[{i}]") for i, x in enumerate(raw_ds)]

    F2 = _validate_mod_poly_field(chain["mod_poly"], p, 2 * m, cid)
    Q = F2.size
    conj = [F2.pow(x, q) for x in range(Q)]

    raw_basis = chain["basis"]
    exp_rows = s0 + sum(deltas)
    if not isinstance(raw_basis, list) or len(raw_basis) != exp_rows:
        raise ValueError(f"{cid}: basis must have {exp_rows} rows")
    B: list[list[int]] = []
    for ri, row in enumerate(raw_basis):
        if not isinstance(row, list) or len(row) != n_in:
            raise ValueError(f"{cid}: basis[{ri}] length != {n_in}")
        vec = [_require_int(v, f"{cid}.basis[{ri}][{ci}]") for ci, v in enumerate(row)]
        if any(not (0 <= v < Q) for v in vec):
            raise ValueError(f"{cid}: basis entry out of F_{Q}")
        B.append(vec)

    if F2.rank(B) != exp_rows:
        raise ValueError(f"{cid}: basis rows not linearly independent")

    for i in range(exp_rows):
        bi = B[i]
        for j in range(i, exp_rows):
            bj = B[j]
            acc = 0
            for c in range(n_in):
                if bi[c] and bj[c]:
                    acc = F2.add(acc, F2.mul(bi[c], conj[bj[c]]))
            if i == j and i >= s0:
                if acc != 1:
                    raise ValueError(f"{cid}: non-unit Hermitian norm at row {i}: {acc}")
            else:
                if acc != 0:
                    raise ValueError(f"{cid}: non-zero Hermitian product at ({i}, {j}): {acc}")

    S0_rows = B[:s0]
    d_s0_exact = n_in + 1 if s0 == 0 else _exact_min_wt_coset_fq2(F2, [], S0_rows, n_in)
    if d_s0_claim < 1 or d_s0_claim > d_s0_exact:
        raise ValueError(f"{cid}: claimed d_s0={d_s0_claim} outside [1, {d_s0_exact}]")

    offsets: list[int] = [s0]
    for dlt in deltas:
        offsets.append(offsets[-1] + dlt)
    exact_ds: list[int] = []
    for lv in range(len(deltas)):
        extra = B[offsets[lv]:]
        d_lv = _exact_min_wt_coset_fq2(F2, S0_rows, extra, n_in)
        if ds_claim[lv] < 1 or ds_claim[lv] > d_lv:
            raise ValueError(f"{cid}: claimed ds[{lv}]={ds_claim[lv]} outside [1, {d_lv}]")
        exact_ds.append(d_lv)

    return {
        "chain_id": cid, "q": q, "n_in": n_in, "s0": s0,
        "deltas": deltas, "ds": exact_ds, "d_s0": d_s0_exact,
    }


def _cell_pure_to_int(cell: dict[str, Any]) -> int:
    raw = cell.get("lo_pure_to")
    if _is_strict_int(raw):
        return int(raw)
    return int(cell["d_lo"]) if cell.get("lo_mode") == "pure" else 1


def _verify_parent_cell(
    cid: Any,
    available_cells: dict[str, dict[str, Any]],
    label: str,
) -> tuple[int, int, int, int, int, str]:
    if not isinstance(cid, str) or cid not in available_cells:
        raise ValueError(f"{label}: parent cell {cid!r} has no verified premise")
    c = available_cells[cid]
    q = int(c["q"])
    n = int(c["n"])
    k = int(c["k"])
    d_lo = int(c["d_lo"])
    pt = _cell_pure_to_int(c)
    fam = str(c.get("lo_fam", "additive_stabilizer"))
    if fam not in VALID_STABILIZER_FAMILIES:
        raise ValueError(f"{label}: parent {cid} has invalid family {fam!r}")
    return q, n, k, d_lo, pt, fam


def _verify_cx_lab_aux(wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]) -> dict[str, Any]:
    wid = wit["id"]
    submode = wit.get("submode")
    q = _require_int(wit["q"], f"{wid}.q")
    p, _ = _prime_power_factors(q)
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit.get("mode")
    if mode_claim not in ("pure", "degenerate"):
        raise ValueError(f"{wid}: invalid mode {mode_claim!r}")
    n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
    r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
    aux_cid = wit.get("aux_cell_id")
    if n_0 < 2 or math.gcd(n_0, p) != 1:
        raise ValueError(f"{wid}: invalid n_0={n_0}")

    if submode == "hermitian":
        exp_keys = {
            "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
            "n_0", "r_tw", "Z_0", "cert0", "cert_clean", "aux_cell_id",
        }
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch")
        if r_tw < 1 or (q + 1) % r_tw != 0:
            raise ValueError(f"{wid}: invalid r_tw={r_tw}")
        n_mod = r_tw * n_0
        Z_0 = _validate_defining_set(
            wit["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw)
        )
        ov = Z_0 & {(-q * z) % n_mod for z in Z_0}
        e = len(ov)
        if e < 1:
            raise ValueError(f"{wid}: CX requires overlap e >= 1")
        exp_k = n_0 - 2 * len(Z_0) + e
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        d0 = verify_distance_cert(wit["cert0"], f"{wid}.cert0", zeros=Z_0, n_len=n_0, mult=q * q, step=r_tw)
        Z_clean = Z_0 - ov
        if not Z_clean:
            if wit["cert_clean"] is not None:
                raise ValueError(f"{wid}: cert_clean must be null when Z_clean is empty")
            d_clean = 1
        else:
            d_clean = verify_distance_cert(
                wit["cert_clean"], f"{wid}.cert_clean", zeros=Z_clean, n_len=n_0, mult=q * q, step=r_tw
            )
    elif submode == "css":
        exp_keys = {
            "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
            "n_0", "r_tw", "Z_1", "Z_2", "cert1", "cert2", "cert1_clean", "cert2_clean", "aux_cell_id",
        }
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch")
        if r_tw not in (1, 2) or (q - 1) % r_tw != 0:
            raise ValueError(f"{wid}: CSS CX requires r_tw in {{1,2}} dividing q-1")
        n_mod = r_tw * n_0
        Z_1 = _validate_defining_set(
            wit["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q, residue_mod=(r_tw, 1 % r_tw)
        )
        Z_2 = _validate_defining_set(
            wit["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=q, residue_mod=(r_tw, (-1) % r_tw)
        )
        ov1 = Z_1 & {(-z) % n_mod for z in Z_2}
        ov2 = Z_2 & {(-z) % n_mod for z in Z_1}
        e = len(ov1)
        if e < 1 or len(ov2) != e:
            raise ValueError(f"{wid}: CSS CX overlap mismatch")
        exp_k = n_0 - len(Z_1) - len(Z_2) + e
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z_1, n_len=n_0, mult=q, step=r_tw)
        d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z_2, n_len=n_0, mult=q, step=r_tw)
        d0 = min(d1, d2)
        Z1c, Z2c = Z_1 - ov1, Z_2 - ov2
        d1c = 1 if not Z1c else verify_distance_cert(wit["cert1_clean"], f"{wid}.cert1_clean", zeros=Z1c, n_len=n_0, mult=q, step=r_tw)
        d2c = 1 if not Z2c else verify_distance_cert(wit["cert2_clean"], f"{wid}.cert2_clean", zeros=Z2c, n_len=n_0, mult=q, step=r_tw)
        if not Z1c and wit["cert1_clean"] is not None:
            raise ValueError(f"{wid}: cert1_clean must be null")
        if not Z2c and wit["cert2_clean"] is not None:
            raise ValueError(f"{wid}: cert2_clean must be null")
        d_clean = min(d1c, d2c)
    else:
        raise ValueError(f"{wid}: unknown cx_lab_aux submode {submode!r}")

    if aux_cid == "identity":
        if n != n_0 + e:
            raise ValueError(f"{wid}: identity CX n={n} != {n_0 + e}")
        d_bound = min(d0, d_clean + 1)
        if d > d_bound or pt_claim > d or mode_claim != "pure" or pt_claim != d:
            raise ValueError(f"{wid}: identity CX bound/purity mismatch")
        return {
            "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
            "family": "fq_linear_stabilizer", "parents": [],
        }

    aq, na, ka, da, _, afam = _verify_parent_cell(aux_cid, available_cells, f"{wid}.aux")
    if aq != q or ka < e or n != n_0 + na or k < 1:
        raise ValueError(f"{wid}: incompatible auxiliary {aux_cid}")
    d_bound = min(d0, d_clean + da)
    if d > d_bound:
        raise ValueError(f"{wid}: d={d} > CX bound {d_bound}")
    if mode_claim != "degenerate" or pt_claim != 1:
        raise ValueError(f"{wid}: non-identity CX must have mode='degenerate' and pure_to=1")
    fam = "fq_linear_stabilizer" if (_is_prime(q) or afam in FQ_LINEAR_FAMILIES) else "additive_stabilizer"
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
        "family": fam, "parents": [aux_cid],
    }


def _verify_cx4_lab_aux(wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
        "n_0", "r_tw", "Z_0", "E_1", "cert0", "cert1", "cert2", "cert_clean",
        "aux1_cell_id", "aux2_cell_id",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys or wit["submode"] != "hermitian":
        raise ValueError(f"{wid}: invalid cx4_lab_aux schema")
    q = _require_int(wit["q"], f"{wid}.q")
    p, _ = _prime_power_factors(q)
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
    r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
    if n_0 < 2 or math.gcd(n_0, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
        raise ValueError(f"{wid}: invalid n_0/r_tw")
    n_mod = r_tw * n_0
    Z_0 = _validate_defining_set(
        wit["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw)
    )
    ov = Z_0 & {(-q * z) % n_mod for z in Z_0}
    E_1 = _validate_defining_set(
        wit["E_1"], f"{wid}.E_1", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw)
    )
    if not E_1 or not (E_1 < ov) or {(-q * z) % n_mod for z in E_1} != E_1:
        raise ValueError(f"{wid}: E_1 must be a non-empty proper self-conjugate subset of overlap")
    E_2 = ov - E_1
    e1, e2 = len(E_1), len(E_2)
    exp_k = n_0 - 2 * len(Z_0) + e1 + e2
    if exp_k < 1 or k != exp_k:
        raise ValueError(f"{wid}: X4 requires k={exp_k} >= 1")
    d0 = verify_distance_cert(wit["cert0"], f"{wid}.cert0", zeros=Z_0, n_len=n_0, mult=q * q, step=r_tw)
    Z_1, Z_2, Z_clean = Z_0 - E_1, Z_0 - E_2, Z_0 - ov
    d1 = 1 if not Z_1 else verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z_1, n_len=n_0, mult=q * q, step=r_tw)
    if not Z_1 and wit["cert1"] is not None:
        raise ValueError(f"{wid}: cert1 must be null")
    d2 = 1 if not Z_2 else verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z_2, n_len=n_0, mult=q * q, step=r_tw)
    if not Z_2 and wit["cert2"] is not None:
        raise ValueError(f"{wid}: cert2 must be null")
    d_clean = 1 if not Z_clean else verify_distance_cert(wit["cert_clean"], f"{wid}.cert_clean", zeros=Z_clean, n_len=n_0, mult=q * q, step=r_tw)
    if not Z_clean and wit["cert_clean"] is not None:
        raise ValueError(f"{wid}: cert_clean must be null")

    parents: list[str] = []
    all_fq_lin = True

    def resolve_aux(aux_id: Any, e_req: int, tag: str) -> tuple[int, int]:
        nonlocal all_fq_lin
        if aux_id == "identity":
            return e_req, 1
        aq, na, ka, da, _, afam = _verify_parent_cell(aux_id, available_cells, f"{wid}.{tag}")
        if aq != q or ka < e_req:
            raise ValueError(f"{wid}.{tag}: aux {aux_id} incompatible")
        if afam not in FQ_LINEAR_FAMILIES and not _is_prime(q):
            all_fq_lin = False
        parents.append(aux_id)
        return na, da

    na1, da1 = resolve_aux(wit["aux1_cell_id"], e1, "aux1")
    na2, da2 = resolve_aux(wit["aux2_cell_id"], e2, "aux2")
    if n != n_0 + na1 + na2:
        raise ValueError(f"{wid}: n mismatch")
    d_bound = min(d0, d1 + da1, d2 + da2, d_clean + da1 + da2)
    if d > d_bound:
        raise ValueError(f"{wid}: d={d} > X4 bound {d_bound}")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    if wit["mode"] != "degenerate" or pt_claim != 1:
        raise ValueError(f"{wid}: cx4_lab_aux must have mode='degenerate', pure_to=1")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
        "family": "fq_linear_stabilizer" if (_is_prime(q) or all_fq_lin) else "additive_stabilizer",
        "parents": parents,
    }


def _verify_gqcc_hermitian_chain(
    wit: dict[str, Any],
    verified_chains: dict[str, dict[str, Any]],
    available_cells: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode", "chain_id", "outer_parents"}
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    if mode_claim not in ("pure", "degenerate"):
        raise ValueError(f"{wid}: invalid mode {mode_claim!r}")
    chain_id = wit["chain_id"]
    if not isinstance(chain_id, str) or chain_id not in verified_chains:
        raise ValueError(f"{wid}: unknown chain_id {chain_id!r}")
    ch = verified_chains[chain_id]
    if ch["q"] != q:
        raise ValueError(f"{wid}: chain q={ch['q']} != {q}")
    n_in = ch["n_in"]
    s0 = ch["s0"]
    deltas = ch["deltas"]
    ds = ch["ds"]
    d_s0 = ch["d_s0"]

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
        terms = [p_outs[j] * ds[j] for j in range(len(deltas))]
        if s0 >= 1:
            terms.append(d_s0)
        d_bound = min(terms)
        pt_bound = d_bound
    else:
        max_j = max(j_pos)
        terms = [d_outs[j] * ds[j] for j in j_pos]
        for ell_i in range(max_j):
            if ks[ell_i] < N_val:
                terms.append(p_outs[ell_i] * ds[ell_i])
        d_bound = min(terms)
        pt_terms = [d_bound] + [p_outs[j] * ds[j] for j in range(len(deltas)) if ks[j] < N_val]
        if s0 >= 1:
            pt_terms.append(d_s0)
        pt_bound = min(pt_terms)

    if d > d_bound or d_bound > _quantum_singleton(nt, kt):
        raise ValueError(f"{wid}: d={d} > derived GQCC bound {d_bound}")
    if not (1 <= pt_claim <= min(pt_bound, d)):
        raise ValueError(f"{wid}: pure_to={pt_claim} > {min(pt_bound, d)}")
    if mode_claim == "pure" and kt >= 1 and pt_claim < d:
        raise ValueError(f"{wid}: mode='pure' inconsistent with pure_to={pt_claim} < d={d}")
    if kt == 0 and (mode_claim != "pure" or pt_claim != d):
        raise ValueError(f"{wid}: k=0 requires mode='pure' and pure_to == d")
    fam = "fq_linear_stabilizer" if (_is_prime(q) or all_fq_lin) else "additive_stabilizer"
    return {
        "q": q, "n": nt, "k": kt, "d": d, "pure_to": pt_claim, "mode": mode_claim,
        "family": fam, "parents": list(outer_cids),
    }


def _verify_bundled_concat_stage2(
    wit: dict[str, Any],
    available_cells: dict[str, dict[str, Any]],
) -> dict[str, Any]:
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
        raise ValueError(f"{wid}: invalid m_tower={m_tower}, r_bundle={r_bundle}")
    outer_cid = wit["outer_cell_id"]
    inner_cid = wit["inner_cell_id"]
    oq, on, ok, od, _, ofam = _verify_parent_cell(outer_cid, available_cells, f"{wid}.outer")
    iq, in_n, in_k, in_d, in_pt, ifam = _verify_parent_cell(inner_cid, available_cells, f"{wid}.inner")
    if iq != q or oq != q ** m_tower:
        raise ValueError(f"{wid}: alphabet mismatch outer q={oq}, inner q={iq}, m={m_tower}")
    if ok < 1 or on % r_bundle != 0 or in_k != r_bundle * m_tower or in_n <= in_k or in_d < 2:
        raise ValueError(f"{wid}: invalid concat parameters")
    blocks = on // r_bundle
    d_blk = (od + r_bundle - 1) // r_bundle
    d_bound = d_blk * in_d
    if n != blocks * in_n or k != ok * m_tower or d > d_bound:
        raise ValueError(f"{wid}: derived parameter mismatch")
    if mode_claim != "degenerate":
        raise ValueError(f"{wid}: bundled_concat_stage2 must have mode='degenerate'")
    pt_max = min(in_pt, in_d, d) if r_bundle == 1 else 1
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
    verified_chains: dict[str, dict[str, Any]] | None = None,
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
        if kind == "rains_puncture_qary":
            return _verify_rains_puncture_qary(wit)
        if kind == "rains_puncture_css":
            return _verify_rains_puncture_css(wit)
        if kind == "rains_puncture_grs":
            return _verify_rains_puncture_grs(wit)
        if kind == "elliptic_hermitian_mds":
            return _verify_elliptic_hermitian_mds(wit)
        if kind == "elliptic_rains_ag":
            return _verify_elliptic_rains_ag(wit)
        if kind == "pure_shorten_stage1":
            return _verify_pure_shorten_stage1(wit)
        if kind == "constacyclic_hermitian_vlw":
            return _verify_constacyclic_hermitian_vlw(wit)
        raise ValueError(f"{wid}: unknown Stage 1 witness kind {kind!r}")

    avail = available_cells or {}
    if kind == "cx_lab_aux":
        return _verify_cx_lab_aux(wit, avail)
    if kind == "cx4_lab_aux":
        return _verify_cx4_lab_aux(wit, avail)
    if kind == "gqcc_hermitian_chain":
        return _verify_gqcc_hermitian_chain(wit, verified_chains or {}, avail)
    if kind == "bundled_concat_stage2":
        return _verify_bundled_concat_stage2(wit, avail)
    raise ValueError(f"{wid}: unknown Stage 2 witness kind {kind!r}")
