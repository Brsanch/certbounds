"""Exact stabilizer construction checks for w6 track4."""

from __future__ import annotations
import functools
from itertools import combinations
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


def _ceil_steane_factor(q: int, d1: int) -> int:
    """Exact integer ceiling ceil(((q + 1) / q) * d1) from Hamada (2008) / Steane (1999)."""
    return ((q + 1) * d1 + q - 1) // q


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
    # Check gcd(x^{p^k} - x, f) == 1 for all maximal proper divisors k of deg,
    # and x^{p^deg} == x mod f.
    pfs = _prime_factors(deg)
    check_ks = {deg // pf for pf in pfs}
    for k in range(1, deg + 1):
        cur = _fp_poly_pow_mod(cur, p, mp, p)
        if k in check_ks:
            diff = _fp_poly_sub(cur, x_poly, p)
            if _fp_poly_gcd(mp, diff, p) != [1]:
                return False
    return cur == x_poly


@functools.lru_cache(maxsize=64)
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
    """Exact table-backed finite field F_{p^deg} (pure Python 3.9+ stdlib)."""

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
        if self.deg == 1:
            self.add_tbl = [[(a + b) % p for b in range(p)] for a in range(p)]
            self.sub_tbl = [[(a - b) % p for b in range(p)] for a in range(p)]
            self.mul_tbl = [[(a * b) % p for b in range(p)] for a in range(p)]
            self.neg_tbl = [(-a) % p for a in range(p)]
            self.inv_tbl = [0] + [pow(a, p - 2, p) for a in range(1, p)]
        else:
            mp = list(mod_poly)  # type: ignore[arg-type]
            d = self.deg
            polys: list[list[int]] = []
            for x in range(Q):
                tmp = x
                co = [0] * d
                for i in range(d):
                    co[i] = tmp % p
                    tmp //= p
                polys.append(co)

            def enc(co: list[int]) -> int:
                acc = 0
                pw = 1
                for i in range(min(d, len(co))):
                    acc += (co[i] % p) * pw
                    pw *= p
                return acc

            self.add_tbl = [[0] * Q for _ in range(Q)]
            self.sub_tbl = [[0] * Q for _ in range(Q)]
            self.mul_tbl = [[0] * Q for _ in range(Q)]
            for a in range(Q):
                pa = polys[a]
                for b in range(Q):
                    pb = polys[b]
                    self.add_tbl[a][b] = enc([(pa[i] + pb[i]) % p for i in range(d)])
                    self.sub_tbl[a][b] = enc([(pa[i] - pb[i]) % p for i in range(d)])
                    self.mul_tbl[a][b] = enc(_fp_poly_mul_mod(pa, pb, mp, p))
            self.neg_tbl = [self.sub_tbl[0][a] for a in range(Q)]
            self.inv_tbl = [0] * Q
            for a in range(1, Q):
                for b in range(1, Q):
                    if self.mul_tbl[a][b] == 1:
                        self.inv_tbl[a] = b
                        break

    def add(self, a: int, b: int) -> int:
        return self.add_tbl[a][b]

    def sub(self, a: int, b: int) -> int:
        return self.sub_tbl[a][b]

    def mul(self, a: int, b: int) -> int:
        return self.mul_tbl[a][b]

    def neg(self, a: int) -> int:
        return self.neg_tbl[a]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Zero inversion in finite field")
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        e %= (self.size - 1)
        res = 1
        base = a
        while e > 0:
            if e & 1:
                res = self.mul_tbl[res][base]
            base = self.mul_tbl[base][base]
            e >>= 1
        return res

    def rank(self, rows: list[list[int]]) -> int:
        if not rows:
            return 0
        ncols = len(rows[0])
        A = [list(r) for r in rows]
        nrows = len(A)
        rk = 0
        mul_t = self.mul_tbl
        sub_t = self.sub_tbl
        inv_t = self.inv_tbl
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
            inv_p = inv_t[A[rk][col]]
            row_rk = A[rk]
            if inv_p != 1:
                for c in range(col, ncols):
                    if row_rk[c]:
                        row_rk[c] = mul_t[row_rk[c]][inv_p]
            for r in range(rk + 1, nrows):
                fac = A[r][col]
                if fac:
                    row_r = A[r]
                    row_r[col] = 0
                    for c in range(col + 1, ncols):
                        if row_rk[c]:
                            row_r[c] = sub_t[row_r[c]][mul_t[fac][row_rk[c]]]
            rk += 1
            if rk == nrows:
                break
        return rk


@functools.lru_cache(maxsize=64)
def _get_field(p: int, mod_poly: tuple[int, ...] | None) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


def _validate_mod_poly_field(
    raw_mp: Any, p: int, expected_deg: int, ctx: str
) -> ExactFiniteField:
    if expected_deg == 1:
        if raw_mp is not None:
            raise ValueError(f"{ctx}: mod_poly must be null for prime field F_{p}")
        return _get_field(p, None)
    if not isinstance(raw_mp, list) or len(raw_mp) != expected_deg + 1:
        raise ValueError(f"{ctx}: mod_poly must be a list of length {expected_deg + 1}")
    mp = tuple(_require_int(c, f"{ctx}.mod_poly[{i}]") for i, c in enumerate(raw_mp))
    return _get_field(p, mp)


def _validate_defining_set(
    raw: Any,
    ctx: str,
    *,
    modulus: int,
    mult: int,
    residue_mod: tuple[int, int] | None = None,
) -> set[int]:
    if not isinstance(raw, list):
        raise ValueError(f"{ctx}: defining set must be a list")
    seen: set[int] = set()
    prev = -1
    for idx, x in enumerate(raw):
        v = _require_int(x, f"{ctx}[{idx}]")
        if not (0 <= v < modulus):
            raise ValueError(f"{ctx}[{idx}]={v} out of range [0, {modulus})")
        if v <= prev:
            raise ValueError(f"{ctx}: defining set must be strictly sorted unique")
        prev = v
        if residue_mod is not None:
            rmod, rval = residue_mod
            if v % rmod != rval:
                raise ValueError(f"{ctx}[{idx}]={v} fails residue == {rval} (mod {rmod})")
        seen.add(v)
    for z in seen:
        if (z * mult) % modulus not in seen:
            raise ValueError(f"{ctx}: not closed under *{mult} mod {modulus} at {z}")
    return seen


def _verify_ht_cert(
    cert: dict[str, Any],
    ctx: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int,
) -> int:
    if set(cert.keys()) != HT_CERT_KEYS:
        raise ValueError(f"{ctx}: HT cert keys mismatch {sorted(cert.keys())}")
    z0 = _require_int(cert["z0"], f"{ctx}.z0")
    c1 = _require_int(cert["c1"], f"{ctx}.c1")
    c2 = _require_int(cert["c2"], f"{ctx}.c2")
    delta = _require_int(cert["delta"], f"{ctx}.delta")
    s = _require_int(cert["s"], f"{ctx}.s")
    n_mod = step * n_len
    if not (0 <= z0 < n_mod) or delta < 2 or s < 0 or delta + s > n_len:
        raise ValueError(f"{ctx}: invalid HT params (z0={z0}, delta={delta}, s={s})")
    if c1 < 1 or math.gcd(c1, n_len) != 1:
        raise ValueError(f"{ctx}: gcd(c1={c1}, n={n_len}) != 1")
    if s > 0 and (c2 < 1 or math.gcd(c2, n_len) != 1):
        raise ValueError(f"{ctx}: gcd(c2={c2}, n={n_len}) != 1")
    for j in range(s + 1):
        for i in range(delta - 1):
            el = (z0 + (i * c1 + j * c2) * step) % n_mod
            if el not in zeros:
                raise ValueError(f"{ctx}: HT zero {el} missing at (i={i}, j={j})")
    return delta + s


def _verify_roos_cert(
    cert: dict[str, Any],
    ctx: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int,
) -> int:
    if set(cert.keys()) != ROOS_CERT_KEYS:
        raise ValueError(f"{ctx}: Roos cert keys mismatch {sorted(cert.keys())}")
    z0 = _require_int(cert["z0"], f"{ctx}.z0")
    c1 = _require_int(cert["c1"], f"{ctx}.c1")
    c2 = _require_int(cert["c2"], f"{ctx}.c2")
    delta = _require_int(cert["delta"], f"{ctx}.delta")
    raw_J = cert["J"]
    if not isinstance(raw_J, list) or not raw_J:
        raise ValueError(f"{ctx}.J must be a non-empty list")
    J = [_require_int(x, f"{ctx}.J[{i}]") for i, x in enumerate(raw_J)]
    if any(J[i] >= J[i + 1] for i in range(len(J) - 1)) or J[0] < 0:
        raise ValueError(f"{ctx}.J must be strictly increasing non-negative ints")
    n_mod = step * n_len
    if not (0 <= z0 < n_mod) or delta < 2:
        raise ValueError(f"{ctx}: invalid Roos params")
    if c1 < 1 or math.gcd(c1, n_len) != 1 or c2 < 1 or math.gcd(c2, n_len) != 1:
        raise ValueError(f"{ctx}: Roos requires gcd(c1, n) == gcd(c2, n) == 1")
    span = J[-1] - J[0] + 1
    holes = span - len(J)
    if span > n_len or holes > delta - 2:
        raise ValueError(f"{ctx}: Roos hole condition failed (holes={holes}, delta={delta})")
    d_bound = delta + len(J) - 1
    if d_bound > n_len:
        raise ValueError(f"{ctx}: Roos bound {d_bound} > n={n_len}")
    for j in J:
        for i in range(delta - 1):
            el = (z0 + (i * c1 + j * c2) * step) % n_mod
            if el not in zeros:
                raise ValueError(f"{ctx}: Roos zero {el} missing at (i={i}, j={j})")
    return d_bound


def verify_distance_cert(
    cert: Any,
    ctx: str,
    *,
    zeros: set[int],
    n_len: int,
    mult: int,
    step: int,
) -> int:
    """Verify an exact Hartmann-Tzeng or Roos distance certificate (fail-closed)."""
    _ = mult  # reserved for future branching extensions; HT/Roos are exact on defining set zeros
    if not isinstance(cert, dict):
        raise ValueError(f"{ctx}: cert must be a JSON object")
    keys = set(cert.keys())
    if keys == HT_CERT_KEYS:
        return _verify_ht_cert(cert, ctx, zeros=zeros, n_len=n_len, step=step)
    if keys == ROOS_CERT_KEYS:
        return _verify_roos_cert(cert, ctx, zeros=zeros, n_len=n_len, step=step)
    raise ValueError(f"{ctx}: unrecognized distance cert keys {sorted(keys)}")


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
        raise ValueError(f"{wid}: invalid constacyclic Hermitian params")
    n_mod = r_tw * n
    Z = _validate_defining_set(
        wit["Z"], f"{wid}.Z", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw)
    )
    if Z & {(-q * z) % n_mod for z in Z}:
        raise ValueError(f"{wid}: Hermitian dual containment violated")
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


def _verify_constacyclic_css_vlw(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "r_tw", "Z_1", "Z_2", "cert1", "cert2"}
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
    if not pure or n < 2 or math.gcd(n, p) != 1 or r_tw < 1 or (q - 1) % r_tw != 0:
        raise ValueError(f"{wid}: invalid constacyclic CSS params")
    n_mod = r_tw * n
    # C_1 is lambda-constacyclic (z == 1 mod r_tw); C_2 is lambda^{-1}-constacyclic (z == -1 mod r_tw).
    # Then C_2^perp is lambda-constacyclic with non-zeros {-z : z in Z_2} == 1 mod r_tw,
    # so C_2^perp <= C_1 iff Z_1 intersect (-Z_2 mod n_mod) == empty!
    Z1 = _validate_defining_set(
        wit["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q, residue_mod=(r_tw, 1 % r_tw)
    )
    Z2 = _validate_defining_set(
        wit["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=q, residue_mod=(r_tw, (-1) % r_tw)
    )
    if Z1 & {(-z) % n_mod for z in Z2}:
        raise ValueError(f"{wid}: CSS orthogonality violated")
    exp_k = n - len(Z1) - len(Z2)
    if exp_k < 0 or k != exp_k:
        raise ValueError(f"{wid}: k={k} != {exp_k}")
    d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n, mult=q, step=r_tw)
    d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n, mult=q, step=r_tw)
    if d > min(d1, d2):
        raise ValueError(f"{wid}: d={d} > min({d1}, {d2})")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "css", "parents": [],
    }


def _verify_steane_constacyclic_vlw(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "r_tw", "Z_2", "Z_1", "cert2", "cert1"}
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
    if not pure or n < 2 or math.gcd(n, p) != 1 or r_tw not in (1, 2) or (q - 1) % r_tw != 0:
        raise ValueError(f"{wid}: invalid steane_constacyclic_vlw params")
    n_mod = r_tw * n
    Z2 = _validate_defining_set(
        wit["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=q, residue_mod=(r_tw, 1 % r_tw)
    )
    Z1 = _validate_defining_set(
        wit["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q, residue_mod=(r_tw, 1 % r_tw)
    )
    if not (Z1 < Z2) or len(Z2) - len(Z1) < 2:
        raise ValueError(f"{wid}: Steane enlargement requires Z_1 < Z_2 and |Z_2|-|Z_1| >= 2")
    if Z2 & {(-z) % n_mod for z in Z2}:
        raise ValueError(f"{wid}: Z_2 violates Euclidean dual containment")
    exp_k = n - len(Z1) - len(Z2)
    if exp_k < 0 or k != exp_k:
        raise ValueError(f"{wid}: k={k} != {exp_k}")
    d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n, mult=q, step=r_tw)
    d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n, mult=q, step=r_tw)
    d_bound = min(d2, _ceil_steane_factor(q, d1))
    if d > d_bound:
        raise ValueError(f"{wid}: d={d} > Steane bound {d_bound}")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq_linear_stabilizer", "parents": [],
    }


def _verify_rains_puncture_qary(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify generalized q-ary Rains Puncture Code P(S) = (S * S^q)^perp cap F_q^N.

    Theorem (Rains 1999 + Witt-index extension over F_{q^2}):
      Let S <= F_{q^2}^N be the lambda-constacyclic code of dim t = |Z| whose dual S^perp
      has defining set Z (z == 1 mod r_tw, r_tw | q+1) and certified distance d(S^perp) >= d.
      Then S * S^q is cyclic of length N with exponents
          E_P = { ((z1 + q*z2) mod (r_tw * N)) // r_tw mod N : z1, z2 in Z }.
      For any w in F_q^N satisfying w(zeta^e) == 0 for all e in E_P (one rep per q-coset
      mod N suffices since w has entries in F_q), letting W = supp(w) of size n = wt(w):
        1. Since norm x -> x^{q+1} maps F_{q^2}^* onto F_q^*, there exist v_j in F_{q^2}^*
           with v_j^{q+1} = w_j for all j in W.
        2. C_W = S|_W * diag(v) is F_{q^2}-Hermitian self-orthogonal of dim t' <= t, with
           d(C_W^{perp_H}) = d((S|_W)^perp) >= d(S^perp) >= d (shortening never drops d).
        3. Whenever n >= 2t, the non-degenerate Hermitian space C_W^{perp_H} / C_W of dim
           n - 2t' >= 2(t - t') has Witt index floor((n - 2t')/2) >= t - t', so C_W extends
           to a Hermitian-SO code C' of exact dim t with (C')^{perp_H} <= C_W^{perp_H},
           yielding an exact pure [[n, n - 2t, >= d]]_q F_{q^2}-Hermitian stabilizer code!
    """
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

    # Compute exact q-coset representatives of E_P mod N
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

    # Validate extension field F_{q^s} = F_p[t]/(mod_poly_ext) and exact N-th root zeta_ext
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

    # Validate sparse nonzero support w_nonzero = [[idx, coeff], ...] of length n,
    # with every coeff in F_q^* (for m==1: int in 1..p-1; for m>1: poly in F_p[t] with c^q == c mod mp)!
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

    # Evaluate w(zeta^e) == 0 mod mod_poly_ext for every q-coset representative e in E_P!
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
    if not pure or t < 1 or 2 * t > n or k != n - 2 * t or d > t + 1:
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
    # Build t x n Vandermonde evaluation matrix (at "inf", monomial x^a evaluates to 1 if a == t-1 else 0)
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


def _verify_qt_hermitian_exact(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify exact m-block lambda-QT Hermitian-SO code via exact QT-orbit MITM."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "t", "m_blk", "ell", "r_tw", "lam", "mod_poly", "gens",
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
    m_blk = _require_int(wit["m_blk"], f"{wid}.m_blk")
    ell = _require_int(wit["ell"], f"{wid}.ell")
    r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
    lam = _require_int(wit["lam"], f"{wid}.lam")
    if not pure or m_blk < 1 or ell < 2 or n != m_blk * ell or t < 1 or 2 * t > n or k != n - 2 * t:
        raise ValueError(f"{wid}: invalid qt_hermitian_exact params")
    if d < 1 or d > MAX_QT_EXACT_D:
        raise ValueError(f"{wid}: d={d} outside [1, {MAX_QT_EXACT_D}]")
    if r_tw < 1 or (q + 1) % r_tw != 0:
        raise ValueError(f"{wid}: r_tw={r_tw} does not divide q+1={q + 1}")

    F2 = _validate_mod_poly_field(wit["mod_poly"], p, 2 * m, wid)
    if not (1 <= lam < F2.size) or F2.pow(lam, q + 1) != 1:
        raise ValueError(f"{wid}: lam={lam} fails lam^(q+1) == 1")

    raw_gens = wit["gens"]
    if not isinstance(raw_gens, list) or not (1 <= len(raw_gens) <= 4):
        raise ValueError(f"{wid}: gens must have 1..4 generator rows")
    raw_rows: list[list[int]] = []
    for gi, grow in enumerate(raw_gens):
        if not isinstance(grow, list) or len(grow) != m_blk:
            raise ValueError(f"{wid}: gens[{gi}] must have {m_blk} blocks")
        cur_blocks: list[list[int]] = []
        for b, poly in enumerate(grow):
            if not isinstance(poly, list) or len(poly) > ell:
                raise ValueError(f"{wid}: gens[{gi}][{b}] invalid length")
            bp = [0] * ell
            for ci, cv in enumerate(poly):
                v = _require_int(cv, f"{wid}.gens[{gi}][{b}][{ci}]")
                if not (0 <= v < F2.size):
                    raise ValueError(f"{wid}: coeff out of F_{F2.size}")
                bp[ci] = v
            cur_blocks.append(bp)
        for _ in range(ell):
            row = [0] * n
            for b in range(m_blk):
                base = b * ell
                for j in range(ell):
                    row[base + j] = cur_blocks[b][j]
            raw_rows.append(row)
            # lambda-constacyclic shift on each block
            for b in range(m_blk):
                top = cur_blocks[b][ell - 1]
                cur_blocks[b] = [F2.mul(top, lam)] + cur_blocks[b][:ell - 1]

    # RREF to get exact basis H of dimension t
    A = [list(r) for r in raw_rows]
    nr = len(A)
    rk = 0
    for col in range(n):
        piv = -1
        for r in range(rk, nr):
            if A[r][col] != 0:
                piv = r
                break
        if piv < 0:
            continue
        if piv != rk:
            A[rk], A[piv] = A[piv], A[rk]
        inv_p = F2.inv(A[rk][col])
        row_rk = A[rk]
        if inv_p != 1:
            for c in range(col, n):
                if row_rk[c]:
                    row_rk[c] = F2.mul(row_rk[c], inv_p)
        for r in range(nr):
            if r != rk and A[r][col]:
                fac = A[r][col]
                row_r = A[r]
                row_r[col] = 0
                for c in range(col + 1, n):
                    if row_rk[c]:
                        row_r[c] = F2.sub(row_r[c], F2.mul(fac, row_rk[c]))
        rk += 1
        if rk == nr:
            break
    if rk != t:
        raise ValueError(f"{wid}: QT code rank={rk} != claimed t={t}")
    H = A[:t]

    # Verify exact Hermitian self-orthogonality H H^dagger == 0
    conj = [F2.pow(x, q) for x in range(F2.size)]
    for i in range(t):
        hi = H[i]
        for j in range(i, t):
            hj = H[j]
            s = 0
            for c in range(n):
                if hi[c] and hj[c]:
                    s = F2.add(s, F2.mul(hi[c], conj[hj[c]]))
            if s != 0:
                raise ValueError(f"{wid}: Hermitian self-orthogonality failed at ({i}, {j})")

    # Exact QT-orbit-reduced projective distance check up to d!
    Q = F2.size
    add_t = F2.add_tbl
    mul_t = F2.mul_tbl
    inv_t = F2.inv_tbl
    cols = [[H[r][j] for r in range(t)] for j in range(n)]

    def proj_key(vec: list[int]) -> tuple[int, ...] | None:
        for v in vec:
            if v:
                iv = inv_t[v]
                if iv == 1:
                    return tuple(vec)
                return tuple(mul_t[x][iv] if x else 0 for x in vec)
        return None

    if d <= 1:
        return {"q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq2_hermitian", "parents": []}

    # d >= 2 & d >= 3
    s1: set[tuple[int, ...]] = set()
    for j in range(n):
        pk = proj_key(cols[j])
        if pk is None:
            raise ValueError(f"{wid}: zero column at {j} (d=1)")
        if d >= 3 and pk in s1:
            raise ValueError(f"{wid}: duplicate projective column at {j} (d<=2)")
        s1.add(pk)
    if d <= 3:
        return {"q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq2_hermitian", "parents": []}

    # Anchors b * ell for b in 0..m_blk-1 (exact by lambda-QT shift symmetry!)
    anchors = [b * ell for b in range(m_blk)]
    anc_map: dict[tuple[int, ...], tuple[int, int]] = {}
    for a in anchors:
        ca = cols[a]
        for j in range(n):
            if j == a:
                continue
            cj = cols[j]
            pid = (a, j) if a < j else (j, a)
            for sc in range(1, Q):
                comb = [add_t[ca[r]][mul_t[sc][cj[r]]] for r in range(t)]
                pk = proj_key(comb)
                if pk is None:
                    raise ValueError(f"{wid}: weight-2 dep found")
                if pk in s1:
                    raise ValueError(f"{wid}: weight-3 dep found (d=3 < {d})")
                if d >= 5:
                    prev = anc_map.get(pk)
                    if prev is not None and prev != pid:
                        raise ValueError(f"{wid}: weight-4 dep among anchors (d=4 < {d})")
                    anc_map[pk] = pid
    if d == 4:
        return {"q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq2_hermitian", "parents": []}

    # d >= 5: check all pairs against anc_map
    all_pairs: set[tuple[int, ...]] = set()
    for u in range(n):
        cu = cols[u]
        for v in range(u + 1, n):
            cv = cols[v]
            pid = (u, v)
            for sc in range(1, Q):
                comb = [add_t[cu[r]][mul_t[sc][cv[r]]] for r in range(t)]
                pk = proj_key(comb)
                if not (pk is not None):
                    raise ValueError("invalid certificate invariant")
                prev = anc_map.get(pk)
                if prev is not None and prev != pid:
                    raise ValueError(f"{wid}: weight-4 dep found (d=4 < {d})")
                if d >= 6:
                    all_pairs.add(pk)
    if d == 5:
        return {"q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq2_hermitian", "parents": []}

    # d >= 6: check anchor triples against all_pairs (and collect keyed by canonical sorted triple for d == 7)
    anc_triples: dict[tuple[int, ...], tuple[int, int, int]] = {}
    for a in anchors:
        ca = cols[a]
        for j1 in range(n):
            if j1 == a:
                continue
            c1 = cols[j1]
            for s1_c in range(1, Q):
                base = [add_t[ca[r]][mul_t[s1_c][c1[r]]] for r in range(t)]
                for j2 in range(j1 + 1, n):
                    if j2 == a:
                        continue
                    c2 = cols[j2]
                    tid = tuple(sorted((a, j1, j2)))
                    for s2_c in range(1, Q):
                        comb = [add_t[base[r]][mul_t[s2_c][c2[r]]] for r in range(t)]
                        pk = proj_key(comb)
                        if pk is None:
                            raise ValueError(f"{wid}: weight-3 dep found")
                        if pk in all_pairs:
                            raise ValueError(f"{wid}: weight-5 dep found (d=5 < {d})")
                        if d >= 7:
                            prev = anc_triples.get(pk)
                            if prev is not None and prev != tid:
                                raise ValueError(f"{wid}: weight-6 dep among anchor triples (d=6 < {d})")
                            anc_triples[pk] = tid
    if d == 6:
        return {"q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq2_hermitian", "parents": []}

    # d == 7: check anchor-free triples against anc_triples
    for i in range(n):
        if i % ell == 0:
            continue
        ci = cols[i]
        for j in range(i + 1, n):
            if j % ell == 0:
                continue
            cj = cols[j]
            for s1_c in range(1, Q):
                base = [add_t[ci[r]][mul_t[s1_c][cj[r]]] for r in range(t)]
                for kk in range(j + 1, n):
                    if kk % ell == 0:
                        continue
                    ck = cols[kk]
                    for s2_c in range(1, Q):
                        comb = [add_t[base[r]][mul_t[s2_c][ck[r]]] for r in range(t)]
                        pk = proj_key(comb)
                        if pk is None or pk in anc_triples:
                            raise ValueError(f"{wid}: weight-6 dep found (d=6 < 7)")
    return {"q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq2_hermitian", "parents": []}


def _exact_min_dist_parity(F2: ExactFiniteField, H: list[list[int]], target_d: int) -> bool:
    """Exact check that parity-check matrix H over F2 has dual distance >= target_d."""
    if target_d <= 1:
        return True
    r = len(H)
    n = len(H[0]) if r else 0
    t = target_d - 1
    if t > r or t > n:
        return False
    cols = [[H[i][j] for i in range(r)] for j in range(n)]
    for comb in combinations(range(n), t):
        if F2.rank([cols[c] for c in comb]) < t:
            return False
    return True


def _exact_min_weight_generator(F2: ExactFiniteField, G: list[list[int]], min_d: int) -> bool:
    """Verify minimum nonzero weight of rowspace(G) is >= min_d (small dim <= 4)."""
    k = len(G)
    if k == 0:
        return True
    if k > 4 or F2.size ** k > 65536:
        raise ValueError(f"S_0 generator enumeration too large (Q={F2.size}, k={k})")
    n = len(G[0])
    Q = F2.size
    add_t = F2.add_tbl
    mul_t = F2.mul_tbl
    # Iterate over all nonzero tuples (c_0, ..., c_{k-1}) with first nonzero == 1 (projective!)
    for lead in range(k):
        n_tail = k - 1 - lead
        for code in range(Q ** n_tail):
            coeffs = [0] * k
            coeffs[lead] = 1
            tmp = code
            for j in range(lead + 1, k):
                coeffs[j] = tmp % Q
                tmp //= Q
            wt = 0
            for col in range(n):
                s = 0
                for r in range(lead, k):
                    cr = coeffs[r]
                    if cr and G[r][col]:
                        s = add_t[s][mul_t[cr][G[r][col]]]
                if s != 0:
                    wt += 1
            if wt < min_d:
                return False
    return True


def verify_gqcc_hermitian_chain(obj: Any) -> dict[str, Any]:
    """Independently verify an explicit F_{q^2}-Hermitian-orthogonal inner chain [B_0; U_0; ...; U_{L-1}].

    Checks:
      1. B_0 B_0^dagger == 0 (dim s_0), B_0 U_j^dagger == 0, U_i U_j^dagger == 0 (i != j),
         rank(U_j U_j^dagger) == delta_j (non-degenerate pairwise-orthogonal Hermitian blocks!).
      2. V_j = S_0 + U_j + ... + U_{L-1} has exact Hermitian dual H_j = [B_0; U_0; ...; U_{j-1}]
         (for j == 0: H_0 = B_0), and exact parity-check distance d(V_j) >= ds[j]!
      3. When s_0 >= 1: exact minimum weight d(S_0) >= d_s0!
    """
    exp_keys = {
        "chain_id", "q", "p", "m", "n_in", "s0", "deltas", "ds", "d_s0",
        "mod_poly", "B0", "blocks",
    }
    if not isinstance(obj, dict) or set(obj.keys()) != exp_keys:
        raise ValueError(f"gqcc_chain: keys mismatch {sorted(obj.keys()) if isinstance(obj, dict) else type(obj)}")
    cid = obj["chain_id"]
    if not isinstance(cid, str) or not WITNESS_ID_RE.fullmatch(cid):
        raise ValueError(f"gqcc_chain: invalid chain_id {cid!r}")
    q = _require_int(obj["q"], f"{cid}.q")
    p = _require_int(obj["p"], f"{cid}.p")
    m = _require_int(obj["m"], f"{cid}.m")
    if not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{cid}: invalid (q,p,m)")
    n_in = _require_int(obj["n_in"], f"{cid}.n_in")
    s0 = _require_int(obj["s0"], f"{cid}.s0")
    d_s0 = _require_int(obj["d_s0"], f"{cid}.d_s0")
    raw_deltas = obj["deltas"]
    raw_ds = obj["ds"]
    if not isinstance(raw_deltas, list) or len(raw_deltas) < 2:
        raise ValueError(f"{cid}: deltas must have length >= 2")
    if not isinstance(raw_ds, list) or len(raw_ds) != len(raw_deltas):
        raise ValueError(f"{cid}: ds length mismatch")
    deltas = [_require_int(x, f"{cid}.deltas[{i}]") for i, x in enumerate(raw_deltas)]
    ds = [_require_int(x, f"{cid}.ds[{i}]") for i, x in enumerate(raw_ds)]
    if s0 < 0 or any(x < 1 for x in deltas) or sum(deltas) != n_in - 2 * s0:
        raise ValueError(f"{cid}: invalid s0={s0}, deltas={deltas} for n_in={n_in}")
    if any(not (1 <= x <= n_in) for x in ds):
        raise ValueError(f"{cid}: invalid ds={ds}")
    if s0 == 0 and d_s0 != 0:
        raise ValueError(f"{cid}: d_s0 must be 0 when s0 == 0")
    if s0 >= 1 and not (1 <= d_s0 <= n_in):
        raise ValueError(f"{cid}: invalid d_s0={d_s0}")

    F2 = _validate_mod_poly_field(obj["mod_poly"], p, 2 * m, cid)
    conj = [F2.pow(x, q) for x in range(F2.size)]

    def parse_mat(raw: Any, exp_r: int, tag: str) -> list[list[int]]:
        if not isinstance(raw, list) or len(raw) != exp_r:
            raise ValueError(f"{cid}.{tag}: expected {exp_r} rows")
        mat: list[list[int]] = []
        for ri, row in enumerate(raw):
            if not isinstance(row, list) or len(row) != n_in:
                raise ValueError(f"{cid}.{tag}[{ri}]: expected length {n_in}")
            prow = [_require_int(x, f"{cid}.{tag}[{ri}][{ci}]") for ci, x in enumerate(row)]
            if any(not (0 <= x < F2.size) for x in prow):
                raise ValueError(f"{cid}.{tag}[{ri}]: entry out of F_{F2.size}")
            mat.append(prow)
        return mat

    B0 = parse_mat(obj["B0"], s0, "B0")
    raw_blocks = obj["blocks"]
    if not isinstance(raw_blocks, list) or len(raw_blocks) != len(deltas):
        raise ValueError(f"{cid}: blocks length mismatch")
    blocks = [parse_mat(raw_blocks[j], deltas[j], f"blocks[{j}]") for j in range(len(deltas))]

    def hdot(u: list[int], v: list[int]) -> int:
        acc = 0
        for a, b in zip(u, v):
            if a and b:
                acc = F2.add(acc, F2.mul(a, conj[b]))
        return acc

    # 1. Rank of B0 and B0 B0^dagger == 0
    if s0 > 0:
        if F2.rank(B0) != s0:
            raise ValueError(f"{cid}: B0 is rank-deficient")
        for i in range(s0):
            for j in range(i, s0):
                if hdot(B0[i], B0[j]) != 0:
                    raise ValueError(f"{cid}: B0 not Hermitian-SO at ({i},{j})")

    # 2. Pairwise orthogonality & non-degeneracy of each block U_j
    for j, Uj in enumerate(blocks):
        for r0 in B0:
            for r1 in Uj:
                if hdot(r0, r1) != 0:
                    raise ValueError(f"{cid}: B0 not orthogonal to blocks[{j}]")
        for j2 in range(j + 1, len(blocks)):
            for r1 in Uj:
                for r2 in blocks[j2]:
                    if hdot(r1, r2) != 0:
                        raise ValueError(f"{cid}: blocks[{j}] not orthogonal to blocks[{j2}]")
        # Gram matrix G_j = U_j U_j^dagger must be full rank delta_j!
        Gj = [[hdot(Uj[a], Uj[b]) for b in range(deltas[j])] for a in range(deltas[j])]
        if F2.rank(Gj) != deltas[j]:
            raise ValueError(f"{cid}: blocks[{j}] Gram matrix is singular")

    # 3. Verify total rank s0 + sum(deltas) == n_in - s0
    all_rows = list(B0)
    for Uj in blocks:
        all_rows.extend(Uj)
    if F2.rank(all_rows) != n_in - s0:
        raise ValueError(f"{cid}: total inner basis rank != {n_in - s0}")

    # 4. Verify exact parity-check distance of V_j = S_0 + U_j + ... + U_{L-1}
    #    Note: V_j^{perp_H} = S_0 + U_0 + ... + U_{j-1}, so conjugate of H_j = [B0; U_0; ...; U_{j-1}]
    #    is an exact parity-check matrix for V_j! (Conjugation preserves column linear independence!)
    prefix_rows = list(B0)
    for j in range(len(deltas)):
        if ds[j] > 1:
            if not prefix_rows:
                raise ValueError(f"{cid}: ds[{j}]={ds[j]} > 1 impossible with empty parity-check")
            if not _exact_min_dist_parity(F2, prefix_rows, ds[j]):
                raise ValueError(f"{cid}: V_{j} failed exact distance check d >= {ds[j]}")
        prefix_rows.extend(blocks[j])

    # 5. Verify exact minimum weight of S_0 (when s0 >= 1)
    if s0 >= 1:
        if d_s0 > ds[0]:
            if not _exact_min_weight_generator(F2, B0, d_s0):
                raise ValueError(f"{cid}: S_0 failed exact min weight >= {d_s0}")

    return {
        "chain_id": cid,
        "q": q,
        "n_in": n_in,
        "s0": s0,
        "deltas": deltas,
        "ds": ds,
        "d_s0": d_s0,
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


def _verify_cx_lab_aux(wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]) -> dict[str, Any]:
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p, _ = _prime_power_factors(q)
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    sub = wit.get("submode")
    if sub == "hermitian":
        exp_keys = {
            "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
            "n_0", "r_tw", "Z_0", "cert0", "cert_clean", "aux_cell_id",
        }
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
        r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
        if n_0 < 2 or math.gcd(n_0, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
            raise ValueError(f"{wid}: invalid n_0/r_tw")
        n_mod = r_tw * n_0
        Z_0 = _validate_defining_set(
            wit["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw)
        )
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
            d_clean = verify_distance_cert(
                wit["cert_clean"], f"{wid}.cert_clean", zeros=Z_clean, n_len=n_0, mult=q * q, step=r_tw
            )
        exp_k = n_0 - 2 * len(Z_0) + e
    elif sub == "css":
        exp_keys = {
            "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
            "n_0", "r_tw", "Z_1", "Z_2", "cert1", "cert2", "cert1_clean", "cert2_clean", "aux_cell_id",
        }
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
        r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
        if n_0 < 2 or math.gcd(n_0, p) != 1 or r_tw < 1 or (q - 1) % r_tw != 0:
            raise ValueError(f"{wid}: invalid CSS CX n_0/r_tw")
        n_mod = r_tw * n_0
        Z1 = _validate_defining_set(
            wit["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q, residue_mod=(r_tw, 1 % r_tw)
        )
        Z2 = _validate_defining_set(
            wit["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=q, residue_mod=(r_tw, (-1) % r_tw)
        )
        neg_Z2 = {(-z) % n_mod for z in Z2}
        neg_Z1 = {(-z) % n_mod for z in Z1}
        ov1 = Z1 & neg_Z2
        e = len(ov1)
        if e < 1:
            raise ValueError(f"{wid}: CSS CX requires defect e >= 1")
        d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_0, mult=q, step=r_tw)
        d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_0, mult=q, step=r_tw)
        d0 = min(d1, d2)
        Z1c = Z1 - neg_Z2
        Z2c = Z2 - neg_Z1
        if not Z1c:
            if wit["cert1_clean"] is not None:
                raise ValueError(f"{wid}: cert1_clean must be null")
            d1c = 1
        else:
            d1c = verify_distance_cert(wit["cert1_clean"], f"{wid}.cert1_clean", zeros=Z1c, n_len=n_0, mult=q, step=r_tw)
        if not Z2c:
            if wit["cert2_clean"] is not None:
                raise ValueError(f"{wid}: cert2_clean must be null")
            d2c = 1
        else:
            d2c = verify_distance_cert(wit["cert2_clean"], f"{wid}.cert2_clean", zeros=Z2c, n_len=n_0, mult=q, step=r_tw)
        d_clean = min(d1c, d2c)
        exp_k = n_0 - len(Z1) - len(Z2) + e
    else:
        raise ValueError(f"{wid}: unsupported cx_lab_aux submode {sub!r}")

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
        raise ValueError(f"{wid}: aux {aux_id} incompatible (aq={aq}, ka={ka}, e={e})")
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


def _verify_cx4_lab_aux(wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]) -> dict[str, Any]:
    wid = wit["id"]
    if wit.get("submode") != "hermitian":
        raise ValueError(f"{wid}: unsupported cx4_lab_aux submode {wit.get('submode')!r}")
    exp_keys = {
        "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
        "n_0", "r_tw", "Z_0", "E_1", "cert0", "cert1", "cert2", "cert_clean",
        "aux1_cell_id", "aux2_cell_id",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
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
    """Verify exact vertical tower / same-q single or bundled concatenation."""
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
        if kind == "constacyclic_hermitian_vlw":
            return _verify_constacyclic_hermitian_vlw(wit)
        if kind == "constacyclic_css_vlw":
            return _verify_constacyclic_css_vlw(wit)
        if kind == "steane_constacyclic_vlw":
            return _verify_steane_constacyclic_vlw(wit)
        if kind == "rains_puncture_qary":
            return _verify_rains_puncture_qary(wit)
        if kind == "rains_puncture_grs":
            return _verify_rains_puncture_grs(wit)
        if kind == "qt_hermitian_exact":
            return _verify_qt_hermitian_exact(wit)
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
