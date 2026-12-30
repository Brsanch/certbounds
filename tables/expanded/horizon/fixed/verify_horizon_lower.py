"""Exact stabilizer construction checks for horizon lower."""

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

WITNESS_ID_RE = re.compile(r"^[a-z]{1,4}-[0-9]{4,}$")

HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})

ROOS_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "J"})

CSS_CYCLIC_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "n_cyc", "extended", "Z_1", "Z_2", "ht1", "ht2",
})

HERMITIAN_CONSTACYCLIC_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "r", "Z", "ht",
})

STEANE_CYCLIC_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "Z_1", "Z_2", "ht1", "ht2",
})

REED_MULLER_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "s", "r1", "r2",
})

HERMITIAN_CURVE_FULL_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure", "t",
})

HERMITIAN_CURVE_WEIGHTED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "pts", "w",
})

QMDS_SIMPLE_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure", "r",
})

QMDS_COSET_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "r", "s", "include_zero",
})

QMDS_WEIGHTED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "r", "mod_poly", "pts", "w",
})

ELLIPTIC_CURVE_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "curve", "pts", "w",
})

ELLIPTIC_COEFF_KEYS: frozenset[str] = frozenset({"a1", "a2", "a3", "a4", "a6"})

PUNCTURED_HERMITIAN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "n_orig", "r", "Z", "ht", "mod_poly", "omega", "support", "w_vals",
})

PUNCTURED_CSS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "n_orig", "Z_1", "Z_2", "ht1", "ht2", "mod_poly", "omega", "support", "w_vals", "steane",
})

CATALYTIC_CX_HERMITIAN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "mode", "q", "p", "m", "n", "k", "d", "pure",
    "n_0", "r", "Z_0", "ht0", "ht_clean", "aux",
})

CATALYTIC_CX_CSS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "mode", "q", "p", "m", "n", "k", "d", "pure",
    "n_0", "Z_1", "Z_2", "ht1", "ht2", "ht1_clean", "ht2_clean", "aux",
})

PLOTKIN_NESTED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "n_base", "r", "Z_1", "Z_2", "ht1", "ht2",
})

QR_EXT_SELFDUAL_KEYS: frozenset[str] = frozenset({
    "id", "kind", "mode", "q", "p", "m", "n", "k", "d", "pure", "n_0",
})

SYMPLECTIC_D3_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "r", "mod_poly", "hx", "hz",
})

HERMITIAN_D3_D4_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "H",
})

CSS_D4_MATRIX_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "mod_poly", "hx", "hz",
})

FROB_R1_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "S", "c",
})

PURE_SHORTEN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "steps", "parent",
})

MAX_WEIGHTED_AG_Q = 64

MAX_FIELD_EXT_SIZE = 16384


def _require_int(val: Any, name: str) -> int:
    if not isinstance(val, int) or isinstance(val, bool):
        raise ValueError(f"{name}: expected int (not bool/float), got {type(val).__name__}")
    return val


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


def _validate_header(
    rec: Any,
    expected_kind: str,
    expected_keys: frozenset[str],
    *,
    allow_embedded_id: bool = False,
) -> tuple[str, int, int, int, int, int, int, bool]:
    if not isinstance(rec, dict):
        raise ValueError(f"{expected_kind}: witness must be a JSON object")
    if rec.get("kind") != expected_kind:
        raise ValueError(f"Expected kind={expected_kind!r}, got {rec.get('kind')!r}")
    if set(rec.keys()) != expected_keys:
        raise ValueError(
            f"{expected_kind}: keys mismatch: got {sorted(rec.keys())}, "
            f"expected {sorted(expected_keys)}"
        )
    wid = rec["id"]
    if allow_embedded_id:
        if not isinstance(wid, str) or not (WITNESS_ID_RE.fullmatch(wid) or wid in ("aux", "parent")):
            raise ValueError(f"Invalid embedded witness id: {wid!r}")
    else:
        if not isinstance(wid, str) or not WITNESS_ID_RE.fullmatch(wid):
            raise ValueError(f"Invalid witness id: {wid!r}")

    q = _require_int(rec["q"], f"{wid}.q")
    p = _require_int(rec["p"], f"{wid}.p")
    m = _require_int(rec["m"], f"{wid}.m")
    n = _require_int(rec["n"], f"{wid}.n")
    k = _require_int(rec["k"], f"{wid}.k")
    d = _require_int(rec["d"], f"{wid}.d")
    pure = _require_bool(rec["pure"], f"{wid}.pure")

    if not _is_prime(p):
        raise ValueError(f"{wid}: p={p} is not prime")
    if q < 2 or m < 1 or m > q.bit_length() or q != p ** m:
        raise ValueError(f"{wid}: expected q == p**m with m >= 1, got q={q}, p={p}, m={m}")
    if n < 1:
        raise ValueError(f"{wid}: n must be >= 1, got {n}")
    if not (0 <= k <= n):
        raise ValueError(f"{wid}: k={k} out of range [0, {n}]")
    d_sing = _quantum_singleton(n, k)
    if not (2 <= d <= d_sing):
        raise ValueError(f"{wid}: d={d} out of range [2, {d_sing}] (quantum Singleton)")
    if k == 0 and not pure:
        raise ValueError(f"{wid}: self-dual code (k=0) must have pure=true")
    return wid, q, p, m, n, k, d, pure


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
            raise ValueError(f"{name}[{idx}]={z} out of range [0, {modulus})")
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
            raise ValueError(
                f"{name}: not closed under multiplication by {mult} mod {modulus}: "
                f"{z} -> {mate} missing"
            )
    return zset


def _verify_ht_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int = 1,
) -> int:
    if not isinstance(cert, dict):
        raise ValueError(f"{name}: distance certificate must be a JSON object")
    if not zeros:
        raise ValueError(f"{name}: cannot certify distance >= 2 on empty defining set")
    if n_len < 2 or step < 1:
        raise ValueError(f"{name}: invalid length n_len={n_len}, step={step}")

    keys = set(cert.keys())
    if keys != HT_CERT_KEYS and keys != ROOS_CERT_KEYS:
        raise ValueError(
            f"{name}: certificate keys mismatch: got {sorted(keys)}, "
            f"expected {sorted(HT_CERT_KEYS)} or {sorted(ROOS_CERT_KEYS)}"
        )

    n_mod = step * n_len
    z0 = _require_int(cert["z0"], f"{name}.z0")
    c1 = _require_int(cert["c1"], f"{name}.c1")
    c2 = _require_int(cert["c2"], f"{name}.c2")
    delta = _require_int(cert["delta"], f"{name}.delta")

    if not (0 <= z0 < n_mod):
        raise ValueError(f"{name}.z0={z0} out of range [0, {n_mod})")
    if z0 % step != 1 % step:
        raise ValueError(f"{name}.z0={z0} violates z0 % {step} == {1 % step}")
    if not (1 <= c1 < n_len) or math.gcd(c1, n_len) != 1:
        raise ValueError(f"{name}.c1={c1} must satisfy 1 <= c1 < {n_len} and gcd(c1, {n_len}) == 1")
    if not (1 <= c2 < n_len) or math.gcd(c2, n_len) != 1:
        raise ValueError(f"{name}.c2={c2} must satisfy 1 <= c2 < {n_len} and gcd(c2, {n_len}) == 1")
    if delta < 2:
        raise ValueError(f"{name}: require delta >= 2, got delta={delta}")

    if keys == HT_CERT_KEYS:
        s = _require_int(cert["s"], f"{name}.s")
        if s < 0:
            raise ValueError(f"{name}: require s >= 0, got s={s}")
        bound = delta + s
        if bound > n_len or bound > len(zeros) + 1:
            raise ValueError(
                f"{name}: HT bound delta+s={bound} exceeds cap "
                f"min(n_len={n_len}, |Z|+1={len(zeros) + 1})"
            )
        j_list = list(range(s + 1))
    else:
        raw_j = cert["J"]
        if not isinstance(raw_j, list) or len(raw_j) < 2:
            raise ValueError(f"{name}.J: must be a list of >= 2 strictly increasing ints")
        j_list = [_require_int(v, f"{name}.J[{idx}]") for idx, v in enumerate(raw_j)]
        if j_list[0] != 0:
            raise ValueError(f"{name}.J[0] must be 0, got {j_list[0]}")
        for idx in range(1, len(j_list)):
            if j_list[idx] <= j_list[idx - 1]:
                raise ValueError(f"{name}.J must be strictly increasing: {j_list}")
        if j_list[-1] >= n_len:
            raise ValueError(f"{name}.J[-1]={j_list[-1]} must be < n_len={n_len}")
        gaps = (j_list[-1] + 1) - len(j_list)
        if gaps > delta - 2:
            raise ValueError(
                f"{name}: Roos gap count {gaps} exceeds delta - 2 = {delta - 2}"
            )
        bound = delta + len(j_list) - 1
        if bound > n_len or bound > len(zeros) + 1:
            raise ValueError(
                f"{name}: Roos bound delta+|J|-1={bound} exceeds cap "
                f"min(n_len={n_len}, |Z|+1={len(zeros) + 1})"
            )

    for j in j_list:
        base_j = (z0 + j * c2 * step) % n_mod
        for i in range(delta - 1):
            idx = (base_j + i * c1 * step) % n_mod
            if idx not in zeros:
                raise ValueError(
                    f"{name}: root missing at (i={i}, j={j}): "
                    f"({z0} + ({i}*{c1} + {j}*{c2})*{step}) mod {n_mod} = {idx} not in defining set"
                )
    return bound


def _poly_trim(a: list[int], p: int) -> list[int]:
    out = [c % p for c in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _poly_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] = (out[i] + a[i]) % p
    for i in range(len(b)):
        out[i] = (out[i] - b[i]) % p
    return _poly_trim(out, p)


def _poly_mul_mod(a: list[int], b: list[int], mod_poly: list[int], p: int) -> list[int]:
    deg_m = len(mod_poly) - 1
    prod = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    prod[i + j] = (prod[i + j] + ai * bj) % p
    prod = _poly_trim(prod, p)
    while len(prod) - 1 >= deg_m and not (len(prod) == 1 and prod[0] == 0):
        coef = prod[-1]
        shift = len(prod) - 1 - deg_m
        for j in range(deg_m + 1):
            prod[shift + j] = (prod[shift + j] - coef * mod_poly[j]) % p
        prod = _poly_trim(prod, p)
    return prod


def _poly_pow_mod(base: list[int], exp: int, mod_poly: list[int], p: int) -> list[int]:
    res = [1]
    cur = _poly_mul_mod(base, [1], mod_poly, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _poly_mul_mod(res, cur, mod_poly, p)
        e >>= 1
        if e:
            cur = _poly_mul_mod(cur, cur, mod_poly, p)
    return res


def _poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    x = _poly_trim(a, p)
    y = _poly_trim(b, p)
    while not (len(y) == 1 and y[0] == 0):
        rem = list(x)
        dy = len(y) - 1
        lead_inv = pow(y[-1], p - 2, p)
        while len(rem) - 1 >= dy and not (len(rem) == 1 and rem[0] == 0):
            shift = len(rem) - 1 - dy
            coef = (rem[-1] * lead_inv) % p
            for j in range(dy + 1):
                rem[shift + j] = (rem[shift + j] - coef * y[j]) % p
            rem = _poly_trim(rem, p)
        x, y = y, rem
    if not (len(x) == 1 and x[0] == 0):
        lead_inv = pow(x[-1], p - 2, p)
        x = [(c * lead_inv) % p for c in x]
    return x


def _is_irreducible_monic_fp(mod_poly: list[int], p: int) -> bool:
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] != 1:
        return False
    if deg == 1:
        return True
    x_poly = [0, 1]
    cur = x_poly
    div_targets = {deg // ell for ell in _prime_factors(deg)}
    for k in range(1, deg + 1):
        cur = _poly_pow_mod(cur, p, mod_poly, p)
        if k in div_targets:
            diff = _poly_sub(cur, x_poly, p)
            g = _poly_gcd(diff, mod_poly, p)
            if len(g) != 1 or g[0] != 1:
                return False
    return cur == x_poly


class FiniteFieldExt:
    """Exact finite field F_{p^deg} = F_p[x]/(mod_poly) using exp/log tables."""

    def __init__(self, p: int, mod_poly: tuple[int, ...]) -> None:
        self.p = p
        self.deg = len(mod_poly) - 1
        self.mod_poly = list(mod_poly)
        self.size = p ** self.deg
        self.order = self.size - 1
        self._pows_p = [p ** i for i in range(self.deg)]

        if self.deg == 1:
            prim = 1
            if self.order > 1:
                prime_divs = _prime_factors(self.order)
                for cand in range(2, p):
                    if all(pow(cand, self.order // ell, p) != 1 for ell in prime_divs):
                        prim = cand
                        break
            exp_tbl = [0] * (2 * self.order)
            log_tbl = [-1] * self.size
            cur = 1
            for i in range(self.order):
                exp_tbl[i] = cur
                exp_tbl[i + self.order] = cur
                log_tbl[cur] = i
                cur = (cur * prim) % p
            self.exp_tbl = exp_tbl
            self.log_tbl = log_tbl
            return

        def raw_mul(a: int, b: int) -> int:
            if a == 0 or b == 0:
                return 0
            pa = self._int_to_poly(a)
            pb = self._int_to_poly(b)
            pr = _poly_mul_mod(pa, pb, self.mod_poly, self.p)
            return self._poly_to_int(pr)

        def raw_pow(a: int, e: int) -> int:
            res = 1
            cur = a
            while e > 0:
                if e & 1:
                    res = raw_mul(res, cur)
                e >>= 1
                if e:
                    cur = raw_mul(cur, cur)
            return res

        prime_divs = _prime_factors(self.order)
        prim = -1
        for cand in range(2, self.size):
            if all(raw_pow(cand, self.order // ell) != 1 for ell in prime_divs):
                prim = cand
                break
        if prim < 0:
            raise ValueError("Failed to locate primitive element (modulus not irreducible)")

        exp_tbl = [0] * (2 * self.order)
        log_tbl = [-1] * self.size
        cur = 1
        for i in range(self.order):
            exp_tbl[i] = cur
            exp_tbl[i + self.order] = cur
            log_tbl[cur] = i
            cur = raw_mul(cur, prim)
        if cur != 1 or any(log_tbl[a] < 0 for a in range(1, self.size)):
            raise ValueError("Primitive element failed to generate full multiplicative group")
        self.exp_tbl = exp_tbl
        self.log_tbl = log_tbl

    def _int_to_poly(self, a: int) -> list[int]:
        if a == 0:
            return [0]
        coeffs: list[int] = []
        v = a
        p = self.p
        while v:
            coeffs.append(v % p)
            v //= p
        return coeffs

    def _poly_to_int(self, poly: list[int]) -> int:
        acc = 0
        for i, c in enumerate(poly):
            if c:
                acc += c * self._pows_p[i]
        return acc

    def add(self, a: int, b: int) -> int:
        if self.p == 2:
            return a ^ b
        if self.deg == 1:
            s = a + b
            return s - self.p if s >= self.p else s
        p = self.p
        acc = 0
        mult = 1
        va, vb = a, b
        for _ in range(self.deg):
            da = va % p
            db = vb % p
            s = da + db
            if s >= p:
                s -= p
            acc += s * mult
            mult *= p
            va //= p
            vb //= p
        return acc

    def sub(self, a: int, b: int) -> int:
        if self.p == 2:
            return a ^ b
        if self.deg == 1:
            d = a - b
            return d + self.p if d < 0 else d
        p = self.p
        acc = 0
        mult = 1
        va, vb = a, b
        for _ in range(self.deg):
            da = va % p
            db = vb % p
            d = da - db
            if d < 0:
                d += p
            acc += d * mult
            mult *= p
            va //= p
            vb //= p
        return acc

    def neg(self, a: int) -> int:
        return self.sub(0, a)

    def scale_int(self, k: int, a: int) -> int:
        c = k % self.p
        if c == 0 or a == 0:
            return 0
        return self.mul(c, a)

    def mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Inverse of zero in finite field")
        la = self.log_tbl[a]
        return 1 if la == 0 else self.exp_tbl[self.order - la]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.exp_tbl[(self.log_tbl[a] * e) % self.order]

    def trace_fp(self, a: int) -> int:
        acc = 0
        cur = a
        for _ in range(self.deg):
            acc = self.add(acc, cur)
            cur = self.pow(cur, self.p)
        if not (0 <= acc < self.p):
            raise RuntimeError(f"Trace failed to land in F_{self.p}: got {acc}")
        return acc

    def rank(self, rows: list[list[int]]) -> int:
        if not rows:
            return 0
        mat = [list(r) for r in rows]
        nrows = len(mat)
        ncols = len(mat[0])
        rk = 0
        for c in range(ncols):
            if rk >= nrows:
                break
            piv = -1
            for i in range(rk, nrows):
                if mat[i][c] != 0:
                    piv = i
                    break
            if piv < 0:
                continue
            if piv != rk:
                mat[rk], mat[piv] = mat[piv], mat[rk]
            piv_val = mat[rk][c]
            prow = mat[rk]
            if piv_val != 1:
                inv_p = self.inv(piv_val)
                for j in range(c, ncols):
                    if prow[j]:
                        prow[j] = self.mul(prow[j], inv_p)
            for i in range(rk + 1, nrows):
                fac = mat[i][c]
                if fac != 0:
                    irow = mat[i]
                    for j in range(c, ncols):
                        if prow[j]:
                            irow[j] = self.sub(irow[j], self.mul(fac, prow[j]))
            rk += 1
        return rk


def _rank_fp(rows: list[list[int]], p: int) -> int:
    if not rows:
        return 0
    mat = [[v % p for v in r] for r in rows]
    nrows = len(mat)
    ncols = len(mat[0])
    rk = 0
    for c in range(ncols):
        if rk >= nrows:
            break
        piv = -1
        for i in range(rk, nrows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        if piv != rk:
            mat[rk], mat[piv] = mat[piv], mat[rk]
        inv_p = pow(mat[rk][c], p - 2, p)
        prow = mat[rk]
        if inv_p != 1:
            for j in range(c, ncols):
                if prow[j]:
                    prow[j] = (prow[j] * inv_p) % p
        for i in range(rk + 1, nrows):
            fac = mat[i][c]
            if fac:
                irow = mat[i]
                for j in range(c, ncols):
                    if prow[j]:
                        irow[j] = (irow[j] - fac * prow[j]) % p
        rk += 1
    return rk


@functools.lru_cache(maxsize=256)
def _get_field_ext(p: int, mod_poly: tuple[int, ...]) -> FiniteFieldExt:
    if not _is_irreducible_monic_fp(list(mod_poly), p):
        raise ValueError(f"mod_poly={list(mod_poly)} is not monic irreducible over F_{p}")
    return FiniteFieldExt(p, mod_poly)


@functools.lru_cache(maxsize=64)
def _frob_r1_rank_table(p: int, m: int, mod_poly: tuple[int, ...]) -> tuple[int, ...]:
    F2 = _get_field_ext(p, mod_poly)
    two_m = 2 * m
    basis_elems = [p ** j for j in range(two_m)]
    xp = [F2.pow(x, p) for x in basis_elems]
    diff = [
        [F2.sub(F2.mul(basis_elems[i], xp[j]), F2.mul(xp[i], basis_elems[j])) for j in range(two_m)]
        for i in range(two_m)
    ]
    tr_tbl = [F2.trace_fp(x) for x in range(F2.size)]
    ranks = [0] * F2.size
    for c in range(1, F2.size):
        mat = [[tr_tbl[F2.mul(c, diff[i][j])] for j in range(two_m)] for i in range(two_m)]
        ranks[c] = _rank_fp(mat, p)
    return tuple(ranks)


def _validate_mod_poly(raw_mod: Any, p: int, expected_deg: int, name: str) -> tuple[int, ...]:
    if not isinstance(raw_mod, list) or len(raw_mod) != expected_deg + 1:
        raise ValueError(f"{name}: must be a list of length {expected_deg + 1}")
    mod_poly = tuple(_require_int(c, f"{name}[{i}]") for i, c in enumerate(raw_mod))
    if any(not (0 <= c < p) for c in mod_poly) or mod_poly[-1] != 1:
        raise ValueError(f"{name}: must be monic over F_{p} with coefficients in [0, {p - 1}]")
    return mod_poly


def _get_fq(p: int, m: int, raw_mod: Any, name: str) -> FiniteFieldExt:
    if m == 1:
        if raw_mod is not None:
            mp = _validate_mod_poly(raw_mod, p, 1, name)
            return _get_field_ext(p, mp)
        return _get_field_ext(p, (0, 1))
    mp = _validate_mod_poly(raw_mod, p, m, name)
    return _get_field_ext(p, mp)


def _validate_splitting_field_and_omega(
    wid: str, p: int, m: int, q: int, n_orig: int, raw_mod: Any, raw_omega: Any
) -> tuple[FiniteFieldExt, int]:
    if not isinstance(raw_mod, list) or len(raw_mod) < m + 1:
        raise ValueError(f"{wid}.mod_poly: invalid polynomial list")
    deg = len(raw_mod) - 1
    if deg % m != 0:
        raise ValueError(f"{wid}.mod_poly: degree {deg} must be a multiple of m={m}")
    if p ** deg > MAX_FIELD_EXT_SIZE:
        raise ValueError(f"{wid}.mod_poly: splitting field size {p ** deg} exceeds cap {MAX_FIELD_EXT_SIZE}")
    mod_poly = _validate_mod_poly(raw_mod, p, deg, f"{wid}.mod_poly")
    F = _get_field_ext(p, mod_poly)
    if F.order % n_orig != 0:
        raise ValueError(f"{wid}: n_orig={n_orig} does not divide |F^*|={F.order}")
    omega = _require_int(raw_omega, f"{wid}.omega")
    if not (1 <= omega < F.size):
        raise ValueError(f"{wid}.omega={omega} out of range [1, {F.size - 1}]")
    if F.pow(omega, n_orig) != 1:
        raise ValueError(f"{wid}.omega: omega^{n_orig} != 1 in F_{F.size}")
    for ell in _prime_factors(n_orig):
        if F.pow(omega, n_orig // ell) == 1:
            raise ValueError(f"{wid}.omega: not a primitive {n_orig}-th root of unity")
    return F, omega


def _validate_puncture_support_and_weights(
    wid: str, F: FiniteFieldExt, q: int, n: int, n_orig: int, raw_support: Any, raw_w_vals: Any
) -> tuple[list[int], list[int]]:
    if not isinstance(raw_support, list) or len(raw_support) != n:
        raise ValueError(f"{wid}.support: must be a list of length n={n}")
    support: list[int] = []
    prev = -1
    for idx, v in enumerate(raw_support):
        s_i = _require_int(v, f"{wid}.support[{idx}]")
        if not (0 <= s_i < n_orig):
            raise ValueError(f"{wid}.support[{idx}]={s_i} out of range [0, {n_orig})")
        if s_i <= prev:
            raise ValueError(f"{wid}.support must be strictly increasing at index {idx}")
        prev = s_i
        support.append(s_i)

    if q == 2:
        if raw_w_vals is not None:
            raise ValueError(f"{wid}.w_vals: must be null when q == 2")
        w_vals = [1] * n
    else:
        if not isinstance(raw_w_vals, list) or len(raw_w_vals) != n:
            raise ValueError(f"{wid}.w_vals: must be a list of length n={n} for q={q} > 2")
        w_vals = []
        for idx, v in enumerate(raw_w_vals):
            w_i = _require_int(v, f"{wid}.w_vals[{idx}]")
            if not (1 <= w_i < F.size):
                raise ValueError(f"{wid}.w_vals[{idx}]={w_i} out of range [1, {F.size - 1}]")
            if F.pow(w_i, q) != w_i:
                raise ValueError(f"{wid}.w_vals[{idx}]={w_i} not in F_{q}^* (w^q != w)")
            w_vals.append(w_i)
    return support, w_vals


def _cyclotomic_reps(u_set: set[int], modulus: int, mult: int) -> list[int]:
    seen: set[int] = set()
    reps: list[int] = []
    for u in sorted(u_set):
        if u in seen:
            continue
        reps.append(u)
        cur = u
        while cur not in seen:
            seen.add(cur)
            cur = (cur * mult) % modulus
    return reps


def _canon_projective(vec: list[int], F: FiniteFieldExt) -> tuple[int, ...]:
    for x in vec:
        if x != 0:
            if x == 1:
                return tuple(vec)
            inv_x = F.inv(x)
            return tuple(F.mul(v, inv_x) if v else 0 for v in vec)
    raise ValueError("Zero vector cannot be projectively normalized")


def _validate_matrix(raw: Any, nrows: int, ncols: int, size: int, name: str) -> list[list[int]]:
    if not isinstance(raw, list) or len(raw) != nrows:
        raise ValueError(f"{name}: expected {nrows} rows")
    mat: list[list[int]] = []
    for i, row in enumerate(raw):
        if not isinstance(row, list) or len(row) != ncols:
            raise ValueError(f"{name}[{i}]: expected {ncols} cols")
        r_vals = []
        for j, v in enumerate(row):
            iv = _require_int(v, f"{name}[{i}][{j}]")
            if not (0 <= iv < size):
                raise ValueError(f"{name}[{i}][{j}]={iv} out of range [0, {size})")
            r_vals.append(iv)
        mat.append(r_vals)
    return mat


def _check_columns_d3_d4(
    F: FiniteFieldExt, mat: list[list[int]], d: int, name: str
) -> None:
    """Verify exact minimum distance >= d (d in {3, 4}) of ker(mat) over F."""
    nrows = len(mat)
    ncols = len(mat[0])
    cols = [[mat[r][c] for r in range(nrows)] for c in range(ncols)]
    canon_set: dict[tuple[int, ...], int] = {}
    canon_cols: list[tuple[int, ...]] = []
    for j, col in enumerate(cols):
        if all(v == 0 for v in col):
            raise ValueError(f"{name}: column {j} is zero (weight-1 dual codeword)")
        cc = _canon_projective(col, F)
        if cc in canon_set:
            raise ValueError(f"{name}: columns {canon_set[cc]} and {j} are proportional (weight-2 dual codeword)")
        canon_set[cc] = j
        canon_cols.append(cc)

    if d == 3:
        return

    # Exact d >= 4 check in O(ncols^2 * nrows) independent of |F|:
    # For each pivot column c_i (normalized so first nonzero c_i[p_row] == 1),
    # project every c_j (j > i) modulo span(c_i): proj_j = c_j - c_j[p_row] * c_i.
    # Columns (c_i, c_j, c_k) (i < j < k) are linearly dependent iff proj_j and proj_k are proportional.
    for i in range(ncols - 2):
        ci = canon_cols[i]
        p_row = 0
        while ci[p_row] == 0:
            p_row += 1
        seen_proj: dict[tuple[int, ...], int] = {}
        for j in range(i + 1, ncols):
            cj = canon_cols[j]
            fac = cj[p_row]
            if fac == 0:
                proj = list(cj)
            else:
                proj = [F.sub(cj[r], F.mul(fac, ci[r])) if ci[r] else cj[r] for r in range(nrows)]
            pc = _canon_projective(proj, F)
            k_prev = seen_proj.get(pc)
            if k_prev is not None:
                raise ValueError(
                    f"{name}: columns ({i}, {k_prev}, {j}) are linearly dependent (weight-3 dual codeword)"
                )
            seen_proj[pc] = j


def verify_css_cyclic_bch(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "css_cyclic_bch", CSS_CYCLIC_KEYS, allow_embedded_id=_allow_embedded_id
    )
    n_cyc = _require_int(rec["n_cyc"], f"{wid}.n_cyc")
    extended = _require_bool(rec["extended"], f"{wid}.extended")
    if n_cyc < 2 or math.gcd(n_cyc, p) != 1:
        raise ValueError(f"{wid}: invalid n_cyc={n_cyc} for p={p}")
    if extended:
        if q != 2 or n != n_cyc + 1:
            raise ValueError(f"{wid}: extended=true requires q=2 and n == n_cyc + 1")
    elif n != n_cyc:
        raise ValueError(f"{wid}: extended=false requires n == n_cyc")

    Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n_cyc, mult=q, allow_empty=False)
    Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n_cyc, mult=q, allow_empty=False)
    if extended and (0 in Z_1 or 0 in Z_2):
        raise ValueError(f"{wid}: extended=true requires 0 not in Z_1 and 0 not in Z_2")
    neg_Z2 = {(-z) % n_cyc for z in Z_2}
    if Z_1 & neg_Z2:
        raise ValueError(f"{wid}: CSS dual containment Z_1 cap (-Z_2) == empty violated")

    expected_k = n_cyc - len(Z_1) - len(Z_2) - (1 if extended else 0)
    if expected_k < 0 or k != expected_k:
        raise ValueError(f"{wid}: k={k} != expected {expected_k}")
    d1_ht = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n_cyc, step=1)
    d2_ht = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n_cyc, step=1)
    d1_eff = d1_ht + (d1_ht & 1) if extended else d1_ht
    d2_eff = d2_ht + (d2_ht & 1) if extended else d2_ht
    if d > min(d1_eff, d2_eff):
        raise ValueError(f"{wid}: claimed d={d} > verified CSS bound {min(d1_eff, d2_eff)}")
    return {"id": wid, "kind": "css_cyclic_bch", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": "css"}


def verify_hermitian_constacyclic_bch(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "hermitian_constacyclic_bch", HERMITIAN_CONSTACYCLIC_KEYS, allow_embedded_id=_allow_embedded_id
    )
    r = _require_int(rec["r"], f"{wid}.r")
    if n < 2 or math.gcd(n, p) != 1:
        raise ValueError(f"{wid}: invalid n={n} for p={p}")
    if r < 1 or (q + 1) % r != 0:
        raise ValueError(f"{wid}: twist order r={r} must divide q + 1 = {q + 1}")
    n_mod = r * n
    Z = _validate_defining_set(
        rec["Z"], f"{wid}.Z", modulus=n_mod, mult=q * q, allow_empty=False, residue_mod=(r, 1 % r)
    )
    neg_qZ = {(-q * z) % n_mod for z in Z}
    if Z & neg_qZ:
        raise ValueError(f"{wid}: Hermitian dual containment Z cap (-q*Z) == empty violated")
    expected_k = n - 2 * len(Z)
    if expected_k < 0 or k != expected_k:
        raise ValueError(f"{wid}: k={k} != n - 2*|Z| = {expected_k}")
    d_ht = _verify_ht_cert(rec["ht"], f"{wid}.ht", zeros=Z, n_len=n, step=r)
    if d > d_ht:
        raise ValueError(f"{wid}: claimed d={d} > verified Hermitian bound {d_ht}")
    return {"id": wid, "kind": "hermitian_constacyclic_bch", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": "fq2_hermitian"}


def _ceil_steane_factor(q: int, d1: int) -> int:
    return ((q + 1) * d1 + q - 1) // q


def verify_steane_enlargement_cyclic(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "steane_enlargement_cyclic", STEANE_CYCLIC_KEYS, allow_embedded_id=_allow_embedded_id
    )
    if n < 3 or math.gcd(n, p) != 1:
        raise ValueError(f"{wid}: invalid n={n} for p={p}")
    Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n, mult=q, allow_empty=False)
    Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n, mult=q, allow_empty=True)
    if not (Z_1 < Z_2) or (len(Z_2) - len(Z_1)) < 2:
        raise ValueError(f"{wid}: require Z_1 < Z_2 with |Z_2| - |Z_1| >= 2")
    neg_Z2 = {(-z) % n for z in Z_2}
    if Z_2 & neg_Z2:
        raise ValueError(f"{wid}: Euclidean dual containment Z_2 cap (-Z_2) == empty violated")
    expected_k = (n - len(Z_1)) + (n - len(Z_2)) - n
    if expected_k < 2 or k != expected_k:
        raise ValueError(f"{wid}: k={k} != expected {expected_k}")
    d2_lb = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n, step=1)
    if not Z_1:
        if rec["ht1"] is not None:
            raise ValueError(f"{wid}: ht1 must be null when Z_1 is empty")
        d1_lb = 1
    else:
        d1_lb = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n, step=1)
    d_bound = min(d2_lb, _ceil_steane_factor(q, d1_lb))
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > Hamada Steane bound {d_bound}")
    return {"id": wid, "kind": "steane_enlargement_cyclic", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": "fq_linear_stabilizer"}


def _rm_dim(q: int, s: int, r: int) -> int:
    dp = [0] * (r + 1)
    dp[0] = 1
    for _ in range(s):
        nxt = [0] * (r + 1)
        window = 0
        for deg in range(r + 1):
            window += dp[deg]
            if deg >= q:
                window -= dp[deg - q]
            nxt[deg] = window
        dp = nxt
    return sum(dp)


def _rm_klp_distance(q: int, s: int, r: int) -> int:
    a_div, b_rem = divmod(r, q - 1)
    return (q - b_rem) * (q ** (s - 1 - a_div))


def verify_reed_muller_css(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "reed_muller_css", REED_MULLER_KEYS, allow_embedded_id=_allow_embedded_id
    )
    s = _require_int(rec["s"], f"{wid}.s")
    r1 = _require_int(rec["r1"], f"{wid}.r1")
    r2 = _require_int(rec["r2"], f"{wid}.r2")
    if s < 1 or s > n.bit_length() or n != q ** s:
        raise ValueError(f"{wid}: n={n} != q^{s}")
    max_deg = s * (q - 1)
    if not (0 <= r1 < max_deg) or not (0 <= r2 < max_deg) or r1 + r2 < max_deg - 1:
        raise ValueError(f"{wid}: invalid r1={r1}, r2={r2} for max_deg={max_deg}")
    expected_k = _rm_dim(q, s, r1) + _rm_dim(q, s, r2) - n
    if expected_k < 0 or k != expected_k:
        raise ValueError(f"{wid}: k={k} != expected {expected_k}")
    d_bound = min(_rm_klp_distance(q, s, r1), _rm_klp_distance(q, s, r2))
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > KLP bound {d_bound}")
    return {"id": wid, "kind": "reed_muller_css", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": "css"}


def _hermitian_weierstrass_monomials(q: int, t: int) -> list[tuple[int, int, int]]:
    g = q * (q - 1) // 2
    max_i = (t - 1 + g) // q
    mons = sorted((q * i + (q + 1) * j, i, j) for i in range(max_i + 1) for j in range(q))
    return mons[:t]


def verify_hermitian_curve_ag(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("hermitian_curve_ag: witness must be a JSON object")
    submode = rec.get("submode")
    if submode == "full_unweighted":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "hermitian_curve_ag", HERMITIAN_CURVE_FULL_KEYS, allow_embedded_id=_allow_embedded_id
        )
        t = _require_int(rec["t"], f"{wid}.t")
        if n != q ** 3 or t < 1 or 2 * t > n or k != n - 2 * t:
            raise ValueError(f"{wid}: invalid full_unweighted parameters")
        g = q * (q - 1) // 2
        if t > q * q - 1:
            raise ValueError(f"{wid}: t={t} exceeds q^2 - 1")
        m_deg = _hermitian_weierstrass_monomials(q, t)[-1][0]
        if m_deg > q * q - 2:
            raise ValueError(f"{wid}: m_deg={m_deg} > q^2 - 2")
        d_goppa = m_deg - (2 * g - 2)
        if d_goppa < 2 or d > d_goppa:
            raise ValueError(f"{wid}: claimed d={d} > Goppa bound {d_goppa}")
        return {"id": wid, "kind": "hermitian_curve_ag", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
                "pure_certified": True, "family_default": "fq2_hermitian"}

    if submode == "weighted_points":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "hermitian_curve_ag", HERMITIAN_CURVE_WEIGHTED_KEYS, allow_embedded_id=_allow_embedded_id
        )
        if q > MAX_WEIGHTED_AG_Q or n > q ** 3:
            raise ValueError(f"{wid}: q={q} or n={n} out of Hermitian curve range")
        t = _require_int(rec["t"], f"{wid}.t")
        if t < 1 or 2 * t > n or k != n - 2 * t:
            raise ValueError(f"{wid}: invalid t={t} for n={n}, k={k}")
        mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
        F2 = _get_field_ext(p, mod_poly)
        Q = F2.size
        g = q * (q - 1) // 2
        basis_mons = _hermitian_weierstrass_monomials(q, t)
        m_deg = basis_mons[-1][0]
        if m_deg >= n:
            raise ValueError(f"{wid}: m_deg={m_deg} >= n={n}")
        d_goppa = m_deg - (2 * g - 2)
        if d_goppa < 2 or d > d_goppa:
            raise ValueError(f"{wid}: claimed d={d} > Goppa bound {d_goppa}")

        pts_raw, w_raw = rec["pts"], rec["w"]
        if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(w_raw, list) or len(w_raw) != n:
            raise ValueError(f"{wid}: pts and w must have length {n}")
        pt_tuples: list[tuple[int, int]] = []
        seen_pts: set[tuple[int, int]] = set()
        for idx, pt in enumerate(pts_raw):
            if not isinstance(pt, list) or len(pt) != 2:
                raise ValueError(f"{wid}: pts[{idx}] must be [x, y]")
            x = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
            y = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
            if not (0 <= x < Q and 0 <= y < Q) or (x, y) in seen_pts:
                raise ValueError(f"{wid}: invalid/duplicate point at pts[{idx}]")
            seen_pts.add((x, y))
            if F2.add(F2.pow(y, q), y) != F2.pow(x, q + 1):
                raise ValueError(f"{wid}: pts[{idx}] not on Hermitian curve")
            pt_tuples.append((x, y))
        w_vec = []
        for idx, wi_raw in enumerate(w_raw):
            wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
            if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
                raise ValueError(f"{wid}: w[{idx}]={wi} not in F_{q}^*")
            w_vec.append(wi)

        H = [[F2.mul(F2.pow(x, i), F2.pow(y, j)) for x, y in pt_tuples] for (_, i, j) in basis_mons]
        if F2.rank(H) != t:
            raise ValueError(f"{wid}: rank(H) != t={t}")
        H_conj = [[F2.pow(val, q) for val in row] for row in H]
        for a in range(t):
            ha = H[a]
            for b in range(a, t):
                hb_q = H_conj[b]
                acc = 0
                for j in range(n):
                    term = F2.mul(w_vec[j], F2.mul(ha[j], hb_q[j]))
                    if term:
                        acc = F2.add(acc, term)
                if acc != 0:
                    raise ValueError(f"{wid}: weighted Hermitian orthogonality failed at ({a}, {b})")
        return {"id": wid, "kind": "hermitian_curve_ag", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
                "pure_certified": True, "family_default": "fq2_hermitian"}

    raise ValueError(f"hermitian_curve_ag: unsupported submode {submode!r}")


def verify_quantum_mds_grs(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("quantum_mds_grs: witness must be a JSON object")
    submode = rec.get("submode")
    if submode in ("euclidean_affine", "euclidean_projective_odd", "hermitian_full", "parity_d2"):
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "quantum_mds_grs", QMDS_SIMPLE_KEYS, allow_embedded_id=_allow_embedded_id
        )
        r = _require_int(rec["r"], f"{wid}.r")
        if r < 1 or 2 * r > n or k != n - 2 * r or d > r + 1:
            raise ValueError(f"{wid}: invalid QMDS parameters r={r}, n={n}, k={k}, d={d}")
        if submode == "euclidean_affine":
            if not (2 <= n <= q):
                raise ValueError(f"{wid}: euclidean_affine requires 2 <= n <= q={q}")
            fam = "css"
        elif submode == "euclidean_projective_odd":
            if q % 2 != 1 or n != q + 1 or r != (q + 1) // 2:
                raise ValueError(f"{wid}: euclidean_projective_odd requires odd q, n=q+1, r=(q+1)//2")
            fam = "css"
        elif submode == "hermitian_full":
            if n == q * q:
                if not (1 <= r <= q - 1):
                    raise ValueError(f"{wid}: hermitian_full at n=q^2 requires 1 <= r <= q-1")
            elif n == q * q + 1:
                if r != q:
                    raise ValueError(f"{wid}: hermitian_full at n=q^2+1 requires r == q")
            else:
                raise ValueError(f"{wid}: hermitian_full requires n in {{q^2, q^2+1}}")
            fam = "fq2_hermitian"
        else:
            if r != 1 or d != 2 or n < 2 or (q == 2 and n % 2 != 0):
                raise ValueError(f"{wid}: invalid parity_d2 parameters")
            fam = "fq2_hermitian"
        return {"id": wid, "kind": "quantum_mds_grs", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
                "pure_certified": True, "family_default": fam}

    if submode == "hermitian_norm_cosets":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "quantum_mds_grs", QMDS_COSET_KEYS, allow_embedded_id=_allow_embedded_id
        )
        r = _require_int(rec["r"], f"{wid}.r")
        s = _require_int(rec["s"], f"{wid}.s")
        include_zero = _require_bool(rec["include_zero"], f"{wid}.include_zero")
        if not (2 <= s <= q - 1):
            raise ValueError(f"{wid}: require 2 <= s <= q - 1")
        expected_n = s * (q + 1) + (1 if include_zero else 0)
        max_r = s if include_zero else (s - 1)
        if n != expected_n or not (1 <= r <= min(max_r, n // 2)) or k != n - 2 * r or d > r + 1:
            raise ValueError(f"{wid}: invalid hermitian_norm_cosets parameters")
        return {"id": wid, "kind": "quantum_mds_grs", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
                "pure_certified": True, "family_default": "fq2_hermitian"}

    if submode == "hermitian_weighted":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "quantum_mds_grs", QMDS_WEIGHTED_KEYS, allow_embedded_id=_allow_embedded_id
        )
        if q > MAX_WEIGHTED_AG_Q or n > q * q + 1:
            raise ValueError(f"{wid}: q={q} or n={n} out of range")
        r = _require_int(rec["r"], f"{wid}.r")
        if r < 1 or 2 * r > n or k != n - 2 * r or d > r + 1:
            raise ValueError(f"{wid}: invalid hermitian_weighted parameters")
        mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
        F2 = _get_field_ext(p, mod_poly)
        Q = F2.size
        pts_raw, w_raw = rec["pts"], rec["w"]
        if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(w_raw, list) or len(w_raw) != n:
            raise ValueError(f"{wid}: pts and w must have length {n}")
        seen_pts: set[int | str] = set()
        cols: list[list[int]] = []
        for idx, pt in enumerate(pts_raw):
            if pt == "inf":
                if "inf" in seen_pts:
                    raise ValueError(f"{wid}: duplicate point 'inf'")
                seen_pts.add("inf")
                cols.append([0] * (r - 1) + [1])
            else:
                x = _require_int(pt, f"{wid}.pts[{idx}]")
                if not (0 <= x < Q) or x in seen_pts:
                    raise ValueError(f"{wid}: invalid/duplicate point {x}")
                seen_pts.add(x)
                row_c = [1] * r
                pw = 1
                for a in range(1, r):
                    pw = F2.mul(pw, x)
                    row_c[a] = pw
                cols.append(row_c)
        w_vec = []
        for idx, wi_raw in enumerate(w_raw):
            wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
            if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
                raise ValueError(f"{wid}: w[{idx}]={wi} not in F_{q}^*")
            w_vec.append(wi)
        H = [[cols[j][a] for j in range(n)] for a in range(r)]
        H_conj = [[F2.pow(val, q) for val in row] for row in H]
        for a in range(r):
            ha = H[a]
            for b in range(a, r):
                hb_q = H_conj[b]
                acc = 0
                for j in range(n):
                    term = F2.mul(w_vec[j], F2.mul(ha[j], hb_q[j]))
                    if term:
                        acc = F2.add(acc, term)
                if acc != 0:
                    raise ValueError(f"{wid}: weighted Hermitian GRS orthogonality failed at ({a}, {b})")
        return {"id": wid, "kind": "quantum_mds_grs", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
                "pure_certified": True, "family_default": "fq2_hermitian"}

    raise ValueError(f"quantum_mds_grs: unsupported submode {submode!r}")


def _elliptic_weierstrass_monomials(t: int) -> list[tuple[int, int, int]]:
    mons = sorted((2 * i + 3 * j, i, j) for i in range(t // 2 + 2) for j in (0, 1))
    return mons[:t]


def _elliptic_discriminant(F2: FiniteFieldExt, a1: int, a2: int, a3: int, a4: int, a6: int) -> int:
    a1_2, a3_2, a4_2 = F2.mul(a1, a1), F2.mul(a3, a3), F2.mul(a4, a4)
    b2 = F2.add(a1_2, F2.scale_int(4, a2))
    b4 = F2.add(F2.scale_int(2, a4), F2.mul(a1, a3))
    b6 = F2.add(a3_2, F2.scale_int(4, a6))
    b8 = F2.sub(
        F2.add(F2.sub(F2.add(F2.mul(a1_2, a6), F2.scale_int(4, F2.mul(a2, a6))), F2.mul(F2.mul(a1, a3), a4)), F2.mul(a2, a3_2)),
        a4_2,
    )
    term1 = F2.neg(F2.mul(F2.mul(b2, b2), b8))
    term2 = F2.neg(F2.scale_int(8, F2.pow(b4, 3)))
    term3 = F2.neg(F2.scale_int(27, F2.mul(b6, b6)))
    term4 = F2.scale_int(9, F2.mul(F2.mul(b2, b4), b6))
    return F2.add(F2.add(term1, term2), F2.add(term3, term4))


def verify_elliptic_curve_ag(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "elliptic_curve_ag", ELLIPTIC_CURVE_KEYS, allow_embedded_id=_allow_embedded_id
    )
    if q > MAX_WEIGHTED_AG_Q:
        raise ValueError(f"{wid}: q={q} exceeds MAX_WEIGHTED_AG_Q")
    t = _require_int(rec["t"], f"{wid}.t")
    if t < 2 or 2 * t > n or t >= n or k != n - 2 * t or d > t:
        raise ValueError(f"{wid}: invalid elliptic_curve_ag parameters")
    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field_ext(p, mod_poly)
    Q = F2.size
    curve = rec["curve"]
    if not isinstance(curve, dict) or set(curve.keys()) != ELLIPTIC_COEFF_KEYS:
        raise ValueError(f"{wid}.curve: keys mismatch")
    coeffs = {ck: _require_int(curve[ck], f"{wid}.curve.{ck}") for ck in ("a1", "a2", "a3", "a4", "a6")}
    if any(not (0 <= val < Q) for val in coeffs.values()):
        raise ValueError(f"{wid}.curve: coefficient out of range")
    a1, a2, a3, a4, a6 = coeffs["a1"], coeffs["a2"], coeffs["a3"], coeffs["a4"], coeffs["a6"]
    if _elliptic_discriminant(F2, a1, a2, a3, a4, a6) == 0:
        raise ValueError(f"{wid}: Weierstrass curve is singular (Delta == 0)")

    pts_raw, w_raw = rec["pts"], rec["w"]
    if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: pts and w must have length {n}")
    pt_tuples: list[tuple[int, int]] = []
    seen_pts: set[tuple[int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 2:
            raise ValueError(f"{wid}: pts[{idx}] must be [x, y]")
        x = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
        y = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
        if not (0 <= x < Q and 0 <= y < Q) or (x, y) in seen_pts:
            raise ValueError(f"{wid}: invalid/duplicate point at pts[{idx}]")
        seen_pts.add((x, y))
        lhs = F2.add(F2.add(F2.mul(y, y), F2.mul(a1, F2.mul(x, y))), F2.mul(a3, y))
        x2 = F2.mul(x, x)
        rhs = F2.add(F2.add(F2.mul(x2, x), F2.mul(a2, x2)), F2.add(F2.mul(a4, x), a6))
        if lhs != rhs:
            raise ValueError(f"{wid}: pts[{idx}] not on elliptic curve")
        pt_tuples.append((x, y))
    w_vec = []
    for idx, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}: w[{idx}]={wi} not in F_{q}^*")
        w_vec.append(wi)
    basis_mons = _elliptic_weierstrass_monomials(t)
    H = [[F2.mul(F2.pow(x, i), F2.pow(y, j)) for x, y in pt_tuples] for (_, i, j) in basis_mons]
    if F2.rank(H) != t:
        raise ValueError(f"{wid}: rank(H) != t={t}")
    H_conj = [[F2.pow(val, q) for val in row] for row in H]
    for a in range(t):
        ha = H[a]
        for b in range(a, t):
            hb_q = H_conj[b]
            acc = 0
            for j in range(n):
                term = F2.mul(w_vec[j], F2.mul(ha[j], hb_q[j]))
                if term:
                    acc = F2.add(acc, term)
            if acc != 0:
                raise ValueError(f"{wid}: weighted Hermitian orthogonality failed at ({a}, {b})")
    return {"id": wid, "kind": "elliptic_curve_ag", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": "fq2_hermitian"}


def verify_punctured_hermitian_bch(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "punctured_hermitian_bch", PUNCTURED_HERMITIAN_KEYS, allow_embedded_id=_allow_embedded_id
    )
    n_orig = _require_int(rec["n_orig"], f"{wid}.n_orig")
    r = _require_int(rec["r"], f"{wid}.r")
    if n_orig < 2 or n > n_orig or math.gcd(n_orig, p) != 1 or r < 1 or (q + 1) % r != 0:
        raise ValueError(f"{wid}: invalid n_orig={n_orig} or r={r}")
    n_mod = r * n_orig
    Z = _validate_defining_set(
        rec["Z"], f"{wid}.Z", modulus=n_mod, mult=q * q, allow_empty=False, residue_mod=(r, 1 % r)
    )
    d_orig = _verify_ht_cert(rec["ht"], f"{wid}.ht", zeros=Z, n_len=n_orig, step=r)
    if d > d_orig or k != n - 2 * len(Z):
        raise ValueError(f"{wid}: claimed (k={k}, d={d}) violates punctured Hermitian bounds")
    F, omega = _validate_splitting_field_and_omega(wid, p, m, q, n_orig, rec["mod_poly"], rec["omega"])
    support, w_vals = _validate_puncture_support_and_weights(wid, F, q, n, n_orig, rec["support"], rec["w_vals"])
    u_punc = {((a + q * b) % n_mod) // r for a in Z for b in Z}
    for u in _cyclotomic_reps(u_punc, n_orig, q):
        acc = 0
        for s_j, w_j in zip(support, w_vals):
            term = F.mul(w_j, F.pow(omega, (u * s_j) % n_orig))
            if term:
                acc = F.add(acc, term)
        if acc != 0:
            raise ValueError(f"{wid}: puncture orthogonality failed at u={u}")
    return {"id": wid, "kind": "punctured_hermitian_bch", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": "fq2_hermitian"}


def verify_punctured_css_bch(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "punctured_css_bch", PUNCTURED_CSS_KEYS, allow_embedded_id=_allow_embedded_id
    )
    n_orig = _require_int(rec["n_orig"], f"{wid}.n_orig")
    steane = _require_bool(rec["steane"], f"{wid}.steane")
    if n_orig < 2 or n > n_orig or math.gcd(n_orig, p) != 1:
        raise ValueError(f"{wid}: invalid n_orig={n_orig}")
    Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n_orig, mult=q, allow_empty=False)
    Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n_orig, mult=q, allow_empty=steane)
    d2 = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n_orig, step=1)
    if not Z_1:
        if rec["ht1"] is not None:
            raise ValueError(f"{wid}: ht1 must be null when Z_1 is empty")
        d1 = 1
    else:
        d1 = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n_orig, step=1)
    expected_k = n - len(Z_1) - len(Z_2)
    if steane:
        if p != 2 or not (Z_1 < Z_2) or (len(Z_2) - len(Z_1)) < 2 or expected_k < 2 or k != expected_k:
            raise ValueError(f"{wid}: invalid punctured Steane parameters")
        d_bound = min(d2, _ceil_steane_factor(q, d1))
        u_punc = {(a + b) % n_orig for a in Z_2 for b in Z_2}
    else:
        if expected_k < 0 or k != expected_k:
            raise ValueError(f"{wid}: k={k} != {expected_k}")
        d_bound = min(d1, d2)
        u_punc = {(a + b) % n_orig for a in Z_1 for b in Z_2}
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > punctured CSS bound {d_bound}")
    F, omega = _validate_splitting_field_and_omega(wid, p, m, q, n_orig, rec["mod_poly"], rec["omega"])
    support, w_vals = _validate_puncture_support_and_weights(wid, F, q, n, n_orig, rec["support"], rec["w_vals"])
    for u in _cyclotomic_reps(u_punc, n_orig, q):
        acc = 0
        for s_j, w_j in zip(support, w_vals):
            term = F.mul(w_j, F.pow(omega, (u * s_j) % n_orig))
            if term:
                acc = F.add(acc, term)
        if acc != 0:
            raise ValueError(f"{wid}: CSS puncture orthogonality failed at u={u}")
    if steane:
        H2_S = [[F.pow(omega, (z * s_j) % n_orig) for s_j in support] for z in sorted(Z_2)]
        if F.rank(H2_S) != len(Z_2):
            raise ValueError(f"{wid}: steane=true requires full rank of H_2|_S")
    return {"id": wid, "kind": "punctured_css_bch", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": "fq_linear_stabilizer" if steane else "css"}


def _verify_aux_part(part: Any, q: int, name: str) -> tuple[int, int, int, bool, bool]:
    if not isinstance(part, dict) or set(part.keys()) != {"witness", "op", "steps"}:
        raise ValueError(f"{name}: invalid aux part keys")
    wit = part["witness"]
    if not isinstance(wit, dict) or wit.get("kind") in ("catalytic_cx", "pure_shorten"):
        raise ValueError(f"{name}.witness: nested catalytic_cx/pure_shorten forbidden")
    op = part["op"]
    steps = _require_int(part["steps"], f"{name}.steps")
    if op not in ("none", "puncture", "shorten"):
        raise ValueError(f"{name}.op: unsupported op {op!r}")
    if steps < 0 or (op == "none" and steps != 0) or (op != "none" and steps < 1):
        raise ValueError(f"{name}: invalid op={op!r} with steps={steps}")
    res = _verify_witness_internal(wit, allow_embedded_id=True, allow_compound=False)
    if res["q"] != q:
        raise ValueError(f"{name}: aux alphabet mismatch")
    na, ka, da, pa = res["n"], res["k"], res["d"], res["pure"] and res["pure_certified"]
    fq_lin = (res["family_default"] in FQ_LINEAR_FAMILIES) or _is_prime(q)
    if op == "puncture":
        if not pa or steps >= na or da - steps < 2:
            raise ValueError(f"{name}: invalid puncture")
        na, ka, da = na - steps, ka + steps, da - steps
        if ka > na or da > _quantum_singleton(na, ka):
            raise ValueError(f"{name}: invalid punctured aux params")
    elif op == "shorten":
        if not pa or na - steps < max(1, ka) or da - steps < 2:
            raise ValueError(f"{name}: invalid shorten")
        na, da = na - steps, da - steps
    return na, ka, da, pa, fq_lin


def _verify_aux_spec(aux: Any, q: int, e: int, name: str) -> tuple[int, int, int, bool, bool, bool]:
    if not isinstance(aux, dict):
        raise ValueError(f"{name}: aux must be a JSON object")
    ak = aux.get("aux_kind")
    if ak == "identity":
        if set(aux.keys()) != {"aux_kind", "e"} or _require_int(aux["e"], f"{name}.e") != e:
            raise ValueError(f"{name}: invalid identity aux")
        return e, e, 1, True, True, True
    if ak == "algebraic":
        if set(aux.keys()) != {"aux_kind", "witness", "op", "steps"}:
            raise ValueError(f"{name}: algebraic aux keys mismatch")
        na, ka, da, pa, fq_lin = _verify_aux_part(
            {"witness": aux["witness"], "op": aux["op"], "steps": aux["steps"]}, q, name
        )
        if ka < e:
            raise ValueError(f"{name}: k_a={ka} < e={e}")
        return na, ka, da, pa, False, fq_lin
    if ak == "direct_sum":
        if set(aux.keys()) != {"aux_kind", "parts"}:
            raise ValueError(f"{name}: direct_sum aux keys mismatch")
        parts = aux["parts"]
        if not isinstance(parts, list) or not (1 <= len(parts) <= 16):
            raise ValueError(f"{name}.parts: must have 1..16 parts")
        tot_n = tot_k = 0
        min_d = 10**9
        all_pure = True
        all_fq_lin = True
        for idx, pt in enumerate(parts):
            na, ka, da, pa, fq_lin = _verify_aux_part(pt, q, f"{name}.parts[{idx}]")
            tot_n += na
            tot_k += ka
            min_d = min(min_d, da)
            all_pure = all_pure and pa
            all_fq_lin = all_fq_lin and fq_lin
        if tot_k < e:
            raise ValueError(f"{name}: direct_sum total k_a={tot_k} < e={e}")
        return tot_n, tot_k, min_d, all_pure, False, all_fq_lin
    raise ValueError(f"{name}: unsupported aux_kind={ak!r}")


def verify_catalytic_cx(rec: Any) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("catalytic_cx: witness must be a JSON object")
    mode = rec.get("mode")
    if mode == "hermitian_constacyclic":
        wid, q, p, m, n, k, d, pure = _validate_header(rec, "catalytic_cx", CATALYTIC_CX_HERMITIAN_KEYS)
        n_0 = _require_int(rec["n_0"], f"{wid}.n_0")
        r = _require_int(rec["r"], f"{wid}.r")
        if n_0 < 2 or math.gcd(n_0, p) != 1 or r < 1 or (q + 1) % r != 0:
            raise ValueError(f"{wid}: invalid n_0/r")
        n_mod = r * n_0
        Z_0 = _validate_defining_set(
            rec["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=q * q, allow_empty=False, residue_mod=(r, 1 % r)
        )
        S_ov = Z_0 & {(-q * z) % n_mod for z in Z_0}
        e = len(S_ov)
        if e < 1:
            raise ValueError(f"{wid}: require defect e >= 1")
        Z_clean = Z_0 - S_ov
        d0 = _verify_ht_cert(rec["ht0"], f"{wid}.ht0", zeros=Z_0, n_len=n_0, step=r)
        if not Z_clean:
            if rec["ht_clean"] is not None:
                raise ValueError(f"{wid}: ht_clean must be null when Z_clean is empty")
            d_clean = 1
        else:
            d_clean = _verify_ht_cert(rec["ht_clean"], f"{wid}.ht_clean", zeros=Z_clean, n_len=n_0, step=r)
        expected_k = n_0 - 2 * len(Z_0) + e
    elif mode == "css_cyclic":
        wid, q, p, m, n, k, d, pure = _validate_header(rec, "catalytic_cx", CATALYTIC_CX_CSS_KEYS)
        n_0 = _require_int(rec["n_0"], f"{wid}.n_0")
        if n_0 < 2 or math.gcd(n_0, p) != 1:
            raise ValueError(f"{wid}: invalid n_0")
        Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n_0, mult=q, allow_empty=False)
        Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n_0, mult=q, allow_empty=False)
        neg_Z2 = {(-z) % n_0 for z in Z_2}
        neg_Z1 = {(-z) % n_0 for z in Z_1}
        e = len(Z_1 & neg_Z2)
        if e < 1:
            raise ValueError(f"{wid}: require defect e >= 1")
        d0 = min(
            _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n_0, step=1),
            _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n_0, step=1),
        )
        Z1_clean, Z2_clean = Z_1 - neg_Z2, Z_2 - neg_Z1
        d1_c = 1 if not Z1_clean else _verify_ht_cert(rec["ht1_clean"], f"{wid}.ht1_clean", zeros=Z1_clean, n_len=n_0, step=1)
        if not Z1_clean and rec["ht1_clean"] is not None:
            raise ValueError(f"{wid}: ht1_clean must be null")
        d2_c = 1 if not Z2_clean else _verify_ht_cert(rec["ht2_clean"], f"{wid}.ht2_clean", zeros=Z2_clean, n_len=n_0, step=1)
        if not Z2_clean and rec["ht2_clean"] is not None:
            raise ValueError(f"{wid}: ht2_clean must be null")
        d_clean = min(d1_c, d2_c)
        expected_k = n_0 - len(Z_1) - len(Z_2) + e
    else:
        raise ValueError(f"catalytic_cx: unsupported mode {mode!r}")

    n_a, k_a, d_a, aux_pure, is_identity, aux_fq_linear = _verify_aux_spec(rec["aux"], q, e, f"{wid}.aux")
    if n != n_0 + n_a or expected_k < 0 or k != expected_k:
        raise ValueError(f"{wid}: n/k mismatch")
    if is_identity:
        d_bound, pure_cert = min(d0, d_clean + 1), True
    elif k >= 1 and not pure:
        d_bound, pure_cert = min(d0, d_clean + d_a), False
    else:
        if not aux_pure:
            raise ValueError(f"{wid}: pure/k=0 catalytic_cx requires pure aux")
        d_bound, pure_cert = min(d0, d_a), True
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > catalytic_cx bound {d_bound}")
    fam_out = "fq_linear_stabilizer" if (aux_fq_linear or _is_prime(q)) else "additive_stabilizer"
    return {"id": wid, "kind": "catalytic_cx", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": pure_cert, "family_default": fam_out}


def verify_plotkin_nested_cyclic(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "plotkin_nested_cyclic", PLOTKIN_NESTED_KEYS, allow_embedded_id=_allow_embedded_id
    )
    n_base = _require_int(rec["n_base"], f"{wid}.n_base")
    r = _require_int(rec["r"], f"{wid}.r")
    if n_base < 2 or n != 2 * n_base or math.gcd(n_base, p) != 1 or r < 1 or (q + 1) % r != 0:
        raise ValueError(f"{wid}: invalid n_base/r")
    n_mod = r * n_base
    Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q * q, allow_empty=False, residue_mod=(r, 1 % r))
    Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=q * q, allow_empty=False, residue_mod=(r, 1 % r))
    if not (Z_1 <= Z_2) or (Z_2 & {(-q * z) % n_mod for z in Z_1}):
        raise ValueError(f"{wid}: Hermitian Plotkin nesting/orthogonality violated")
    expected_k = 2 * n_base - 2 * len(Z_1) - 2 * len(Z_2)
    if expected_k < 0 or k != expected_k:
        raise ValueError(f"{wid}: k={k} != {expected_k}")
    d1 = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n_base, step=r)
    d2 = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n_base, step=r)
    if d > min(2 * d1, d2):
        raise ValueError(f"{wid}: claimed d={d} > Plotkin bound {min(2 * d1, d2)}")
    return {"id": wid, "kind": "plotkin_nested_cyclic", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": "fq2_hermitian"}


def verify_qr_extended_selfdual(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "qr_extended_selfdual", QR_EXT_SELFDUAL_KEYS, allow_embedded_id=_allow_embedded_id
    )
    mode = rec["mode"]
    n_0 = _require_int(rec["n_0"], f"{wid}.n_0")
    if q != 2 or k != 0 or not pure or n != n_0 + 1 or n_0 < 5 or n_0 > 10**7 or not _is_prime(n_0):
        raise ValueError(f"{wid}: invalid qr_extended_selfdual header")
    if mode == "binary_ext_qr":
        if n_0 % 8 != 7:
            raise ValueError(f"{wid}: binary_ext_qr requires n_0 == 7 mod 8")
        w_odd = 1
        while w_odd * w_odd - w_odd + 1 < n_0:
            w_odd += 2
        d_bound = ((w_odd + 1 + 3) // 4) * 4
        fam = "css"
    elif mode == "f4_hermitian_ext_qr":
        if n_0 % 8 != 5:
            raise ValueError(f"{wid}: f4_hermitian_ext_qr requires n_0 == 5 mod 8")
        w_odd = 1
        while w_odd * w_odd < n_0:
            w_odd += 2
        d_bound = w_odd + 1
        fam = "fq2_hermitian"
    else:
        raise ValueError(f"{wid}: unsupported mode {mode!r}")
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > QR bound {d_bound}")
    return {"id": wid, "kind": "qr_extended_selfdual", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": fam}


def verify_symplectic_d3(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify an exact F_q-linear symplectic stabilizer matrix H = [H_X | H_Z] with pure d = 3."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "symplectic_d3", SYMPLECTIC_D3_KEYS, allow_embedded_id=_allow_embedded_id
    )
    r = _require_int(rec["r"], f"{wid}.r")
    if d != 3 or not pure:
        raise ValueError(f"{wid}: symplectic_d3 requires d=3 and pure=true")
    if r < 4 or k != n - r:
        raise ValueError(f"{wid}: invalid r={r} for n={n}, k={k}")

    Fq = _get_fq(p, m, rec["mod_poly"], f"{wid}.mod_poly")
    hx = _validate_matrix(rec["hx"], r, n, q, f"{wid}.hx")
    hz = _validate_matrix(rec["hz"], r, n, q, f"{wid}.hz")

    # 1. Exact symplectic isotropy: H_X H_Z^T - H_Z H_X^T == 0 over F_q
    for a in range(r):
        hxa, hza = hx[a], hz[a]
        for b in range(a + 1, r):
            hxb, hzb = hx[b], hz[b]
            acc = 0
            for j in range(n):
                t1 = Fq.mul(hxa[j], hzb[j])
                t2 = Fq.mul(hza[j], hxb[j])
                diff = Fq.sub(t1, t2)
                if diff:
                    acc = Fq.add(acc, diff)
            if acc != 0:
                raise ValueError(f"{wid}: symplectic isotropy failed at rows ({a}, {b}) (val={acc})")

    # 2. Full row rank over F_q
    comb_mat = [hx[a] + hz[a] for a in range(r)]
    rk = Fq.rank(comb_mat)
    if rk != r:
        raise ValueError(f"{wid}: rank([H_X | H_Z])={rk} != r={r}")

    # 3. Exact pure d >= 3: every 2-space L_j = span(x_j, z_j) has dim 2 and all n lines are
    #    pairwise disjoint in PG(r-1, q) iff all n*(q+1) canonical projective points are distinct.
    seen_pts: set[tuple[int, ...]] = set()
    for j in range(n):
        xj = [hx[a][j] for a in range(r)]
        zj = [hz[a][j] for a in range(r)]
        if all(v == 0 for v in xj) or all(v == 0 for v in zj):
            raise ValueError(f"{wid}: qudit {j} has zero x or z column (weight-1 dual)")
        px = _canon_projective(xj, Fq)
        if px in seen_pts:
            raise ValueError(f"{wid}: projective collision at qudit {j} (x_j)")
        seen_pts.add(px)
        for c in range(q):
            vec = [Fq.add(zj[a], Fq.mul(c, xj[a])) for a in range(r)]
            if all(v == 0 for v in vec):
                raise ValueError(f"{wid}: qudit {j} columns (x_j, z_j) dependent (weight-1 dual)")
            pv = _canon_projective(vec, Fq)
            if pv in seen_pts:
                raise ValueError(f"{wid}: lines intersect at qudit {j}, c={c} (weight-2 dual)")
            seen_pts.add(pv)

    if len(seen_pts) != n * (q + 1):
        raise ValueError(f"{wid}: projective point count {len(seen_pts)} != {n * (q + 1)}")

    return {"id": wid, "kind": "symplectic_d3", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": "fq_linear_stabilizer"}


def verify_hermitian_d3_d4(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify an exact Hermitian parity-check matrix H in F_{q^2}^{t x n} with pure d in {3, 4}."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "hermitian_d3_d4", HERMITIAN_D3_D4_KEYS, allow_embedded_id=_allow_embedded_id
    )
    t = _require_int(rec["t"], f"{wid}.t")
    if d not in (3, 4) or not pure:
        raise ValueError(f"{wid}: hermitian_d3_d4 requires d in {{3, 4}} and pure=true")
    if t < 2 or k != n - 2 * t:
        raise ValueError(f"{wid}: invalid t={t} for n={n}, k={k}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field_ext(p, mod_poly)
    H = _validate_matrix(rec["H"], t, n, F2.size, f"{wid}.H")

    # 1. Exact Hermitian isotropy H * H^{(q)T} == 0
    H_conj = [[F2.pow(v, q) for v in row] for row in H]
    for a in range(t):
        ha = H[a]
        for b in range(a, t):
            hb_q = H_conj[b]
            acc = 0
            for j in range(n):
                term = F2.mul(ha[j], hb_q[j])
                if term:
                    acc = F2.add(acc, term)
            if acc != 0:
                raise ValueError(f"{wid}: Hermitian isotropy failed at rows ({a}, {b})")

    # 2. Full row rank
    if F2.rank(H) != t:
        raise ValueError(f"{wid}: rank(H) != t={t}")

    # 3. Exact distance >= d check (no 1..d-1 dependent columns)
    _check_columns_d3_d4(F2, H, d, wid)

    return {"id": wid, "kind": "hermitian_d3_d4", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": "fq2_hermitian"}


def verify_css_d4_matrix(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify exact CSS parity-check matrices (H_X, H_Z) over F_q with pure d in {3, 4}."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "css_d4_matrix", CSS_D4_MATRIX_KEYS, allow_embedded_id=_allow_embedded_id
    )
    if d not in (3, 4) or not pure:
        raise ValueError(f"{wid}: css_d4_matrix requires d in {{3, 4}} and pure=true")
    Fq = _get_fq(p, m, rec["mod_poly"], f"{wid}.mod_poly")
    raw_hx, raw_hz = rec["hx"], rec["hz"]
    if not isinstance(raw_hx, list) or not isinstance(raw_hz, list) or not raw_hx or not raw_hz:
        raise ValueError(f"{wid}: hx and hz must be non-empty lists")
    rx, rz = len(raw_hx), len(raw_hz)
    if k != n - rx - rz:
        raise ValueError(f"{wid}: k={k} != n - rx - rz = {n - rx - rz}")
    hx = _validate_matrix(raw_hx, rx, n, q, f"{wid}.hx")
    hz = _validate_matrix(raw_hz, rz, n, q, f"{wid}.hz")

    # 1. Exact CSS orthogonality H_X H_Z^T == 0
    for a in range(rx):
        hxa = hx[a]
        for b in range(rz):
            hzb = hz[b]
            acc = 0
            for j in range(n):
                term = Fq.mul(hxa[j], hzb[j])
                if term:
                    acc = Fq.add(acc, term)
            if acc != 0:
                raise ValueError(f"{wid}: CSS orthogonality failed at ({a}, {b})")

    # 2. Full row ranks
    if Fq.rank(hx) != rx:
        raise ValueError(f"{wid}: rank(H_X) != {rx}")
    if Fq.rank(hz) != rz:
        raise ValueError(f"{wid}: rank(H_Z) != {rz}")

    # 3. Exact distance >= d on both ker(H_X) and ker(H_Z)
    _check_columns_d3_d4(Fq, hx, d, f"{wid}.hx")
    if hz != hx:
        _check_columns_d3_d4(Fq, hz, d, f"{wid}.hz")

    return {"id": wid, "kind": "css_d4_matrix", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": "css"}


def verify_frob_r1(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify composite-q Frobenius-twist Pfaffian (pure even-r) or Hybrid RS (degenerate odd-r, k>=1)."""
    if not isinstance(rec, dict):
        raise ValueError("frob_r1: witness must be a JSON object")
    kind = rec.get("kind")
    if kind not in ("frob_pfaffian_r1", "frob_hybrid_r1"):
        raise ValueError(f"Expected frob_pfaffian_r1 or frob_hybrid_r1, got {kind!r}")
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, kind, FROB_R1_KEYS, allow_embedded_id=_allow_embedded_id
    )
    if m < 2:
        raise ValueError(f"{wid}: {kind} requires composite q = p^m with m >= 2, got m={m}")
    t = _require_int(rec["t"], f"{wid}.t")
    if t < 1 or d > t + 1:
        raise ValueError(f"{wid}: invalid t={t}, d={d}")
    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field_ext(p, mod_poly)
    Q = F2.size
    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m

    S_raw, c_raw = rec["S"], rec["c"]
    if not isinstance(S_raw, list) or len(S_raw) != n or not isinstance(c_raw, list) or len(c_raw) != n:
        raise ValueError(f"{wid}: S and c must be lists of length {n}")
    S_pts: list[int | str] = []
    seen_s: set[int | str] = set()
    for idx, x in enumerate(S_raw):
        if x == "inf":
            if "inf" in seen_s:
                raise ValueError(f"{wid}: duplicate 'inf' in S")
            seen_s.add("inf")
            S_pts.append("inf")
        else:
            xi = _require_int(x, f"{wid}.S[{idx}]")
            if not (0 <= xi < Q) or xi in seen_s:
                raise ValueError(f"{wid}: invalid/duplicate S[{idx}]={xi}")
            seen_s.add(xi)
            S_pts.append(xi)

    c_vec: list[int] = []
    for idx, ci_raw in enumerate(c_raw):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q):
            raise ValueError(f"{wid}: c[{idx}]={ci} out of range [1, {Q - 1}]")
        c_vec.append(ci)

    if kind == "frob_pfaffian_r1":
        if k != n - 2 * t or not pure:
            raise ValueError(f"{wid}: frob_pfaffian_r1 requires k = n - 2*t and pure=true")
        for idx, ci in enumerate(c_vec):
            if rank_tbl[ci] != full_rk:
                raise ValueError(f"{wid}: site {idx} rank={rank_tbl[ci]} != {full_rk}")
        pure_cert = True
    else:
        if k != n - 2 * t - 1 or k < 1 or pure:
            raise ValueError(f"{wid}: frob_hybrid_r1 strictly requires k = n - 2*t - 1 >= 1 and pure=false")
        defect_sum = 0
        for idx, ci in enumerate(c_vec):
            rk = rank_tbl[ci]
            if rk < 2 or rk > full_rk or rk % 2 != 0:
                raise ValueError(f"{wid}: site {idx} invalid rank={rk}")
            defect_sum += (full_rk - rk) // 2
        if defect_sum != m:
            raise ValueError(f"{wid}: half-rank defect sum={defect_sum} != m={m}")
        pure_cert = False

    exps = sorted({a + p * b for a in range(t) for b in range(t)})
    inf_exp = (p + 1) * (t - 1)
    for mom in exps:
        acc = 0
        for x, ci in zip(S_pts, c_vec):
            if x == "inf":
                pw = 1 if mom == inf_exp else 0
            else:
                pw = F2.pow(x, mom)
            term = F2.mul(ci, pw)
            if term:
                acc = F2.add(acc, term)
        if acc != 0:
            raise ValueError(f"{wid}: Frobenius moment {mom} != 0 (got {acc})")

    return {"id": wid, "kind": kind, "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": pure_cert, "family_default": "additive_stabilizer"}


def verify_pure_shorten(rec: Any) -> dict[str, Any]:
    """Verify s sound quantum shortening steps applied to a verified pure stabilizer witness."""
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "pure_shorten", PURE_SHORTEN_KEYS)
    steps = _require_int(rec["steps"], f"{wid}.steps")
    if steps < 1 or not pure:
        raise ValueError(f"{wid}: pure_shorten requires steps >= 1 and pure=true")
    parent = rec["parent"]
    if not isinstance(parent, dict) or parent.get("kind") in ("pure_shorten", "catalytic_cx"):
        raise ValueError(f"{wid}: invalid parent witness kind")
    pres = _verify_witness_internal(parent, allow_embedded_id=True, allow_compound=False)
    if pres["q"] != q or not (pres["pure"] and pres["pure_certified"]):
        raise ValueError(f"{wid}: pure_shorten requires pure parent on same alphabet q={q}")
    pn, pk, pd = pres["n"], pres["k"], pres["d"]
    if steps > pd - 2 or n != pn - steps or k != pk + steps or d > pd - steps:
        raise ValueError(
            f"{wid}: shortening {steps} steps from [[{pn},{pk},{pd}]] gives [[{pn-steps},{pk+steps},{pd-steps}]], "
            f"cannot certify [[{n},{k},{d}]]"
        )
    fam = "fq_linear_stabilizer" if pres["family_default"] in FQ_LINEAR_FAMILIES else "additive_stabilizer"
    return {"id": wid, "kind": "pure_shorten", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "pure_certified": True, "family_default": fam}


def _verify_witness_internal(
    rec: Any, *, allow_embedded_id: bool = False, allow_compound: bool = True
) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError(f"Witness must be a JSON object, got {type(rec).__name__}")
    kind = rec.get("kind")
    if kind == "css_cyclic_bch":
        return verify_css_cyclic_bch(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "hermitian_constacyclic_bch":
        return verify_hermitian_constacyclic_bch(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "steane_enlargement_cyclic":
        return verify_steane_enlargement_cyclic(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "reed_muller_css":
        return verify_reed_muller_css(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "hermitian_curve_ag":
        return verify_hermitian_curve_ag(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "quantum_mds_grs":
        return verify_quantum_mds_grs(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "elliptic_curve_ag":
        return verify_elliptic_curve_ag(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "punctured_hermitian_bch":
        return verify_punctured_hermitian_bch(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "punctured_css_bch":
        return verify_punctured_css_bch(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "plotkin_nested_cyclic":
        return verify_plotkin_nested_cyclic(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "qr_extended_selfdual":
        return verify_qr_extended_selfdual(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "symplectic_d3":
        return verify_symplectic_d3(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "hermitian_d3_d4":
        return verify_hermitian_d3_d4(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "css_d4_matrix":
        return verify_css_d4_matrix(rec, _allow_embedded_id=allow_embedded_id)
    if kind in ("frob_pfaffian_r1", "frob_hybrid_r1"):
        return verify_frob_r1(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "catalytic_cx":
        if not allow_compound:
            raise ValueError("Nested catalytic_cx is forbidden")
        return verify_catalytic_cx(rec)
    if kind == "pure_shorten":
        if not allow_compound:
            raise ValueError("Nested pure_shorten is forbidden")
        return verify_pure_shorten(rec)
    raise ValueError(f"Unsupported witness kind {kind!r}")


def verify_witness_record(rec: Any) -> dict[str, Any]:
    """Verify any single standalone horizon lower-bound witness record fail-closed."""
    return _verify_witness_internal(rec, allow_embedded_id=False, allow_compound=True)
