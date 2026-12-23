#!/usr/bin/env python3
"""Standalone pure-Python-stdlib fail-closed verifier for algebraic quantum stabilizer witnesses.

Zero external packages, zero local imports, zero trust in witness discovery.
Supports five textbook-sound algebraic stabilizer constructions, producing verified
additive stabilizer bounds (q, n, k, d, pure) compatible with tables/extended/verify.py:

  1. ``css_cyclic_bch``:
       Symmetric or asymmetric CSS cyclic codes over F_q (gcd(n_cyc, p) == 1) with
       Hartmann-Tzeng / BCH lower bounds, plus exact binary overall-parity extension
       (q == 2, 0 not in Z_1, 0 not in Z_2, odd-distance +1 parity lift).
  2. ``hermitian_constacyclic_bch``:
       Hermitian dual-containing lambda-constacyclic codes over F_{q^2} of length n
       (gcd(n, p) == 1, twist order r | (q + 1)) with Hartmann-Tzeng / BCH lower bounds.
  3. ``steane_enlargement_cyclic``:
       Hamada (2008) / Steane (1999) exact q-ary Steane enlargement from nested cyclic
       codes C_2^perp <= C_2 < C_1 (Z_1 < Z_2, |Z_2| - |Z_1| >= 2, Z_2 cap (-Z_2) == empty)
       with exact factor ceil(((q + 1) / q) * d_1).
  4. ``reed_muller_css``:
       Symmetric or asymmetric q-ary Generalized Quantum Reed-Muller CSS codes
       QRM_q(r1, r2, s) of length n = q^s with exact dimension and Kasami-Lin-Peterson
       minimum distance.
  5. ``hermitian_curve_ag``:
       One-point Hermitian curve AG codes over F_{q^2} (y^q + y = x^{q+1}, genus
       g = q(q - 1)/2) in two submodes:
         - ``full_unweighted``: n = q^3, m_deg <= q^2 - 2 (Stichtenoth 1988 exact dual).
         - ``weighted_points``: n <= q^3 with explicit irreducible modulus for F_{q^2},
           distinct curve points, F_q^* norm weights, exact rank, and weighted Hermitian
           orthogonality.
"""

from __future__ import annotations

import argparse
import functools
import json
import math
from pathlib import Path
import re
import sys
from typing import Any

ALGEBRAIC_KINDS: frozenset[str] = frozenset({
    "css_cyclic_bch",
    "hermitian_constacyclic_bch",
    "steane_enlargement_cyclic",
    "reed_muller_css",
    "hermitian_curve_ag",
})

ALGEBRAIC_ID_RE = re.compile(r"^a-[0-9]{4,}$")

HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})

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
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "t",
})

HERMITIAN_CURVE_WEIGHTED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "pts", "w",
})

MAX_WEIGHTED_AG_Q = 64  # Q = q^2 <= 4096 for fast exact finite-field verification


# ---------------------------------------------------------------------------
# Strict JSON loading and exact primitive validators
# ---------------------------------------------------------------------------

def _reject_float_constant(tok: str) -> None:
    raise ValueError(f"Non-finite JSON constant forbidden: {tok}")


def _reject_float(s: str) -> Any:
    raise ValueError(f"Floating-point literal forbidden in exact verification payload: {s}")


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        obj[k] = v
    return obj


def load_strict_json(text: str) -> Any:
    """Parse JSON rejecting floats, NaN/Infinity, and duplicate object keys."""
    return json.loads(
        text,
        object_pairs_hook=_reject_duplicate_keys,
        parse_float=_reject_float,
        parse_constant=_reject_float_constant,
    )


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
    if not isinstance(wid, str) or not ALGEBRAIC_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid algebraic witness id: {wid!r}")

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


# ---------------------------------------------------------------------------
# Cyclotomic defining sets & exact Hartmann-Tzeng / BCH bound verifier
# ---------------------------------------------------------------------------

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
    """Verify an exact Hartmann-Tzeng / BCH lower bound certificate on defining set ``zeros``.

    For a lambda-constacyclic code of length ``n_len`` (gcd(n_len, q) == 1) with twist
    order ``step = r`` (r == 1 for cyclic) and defining set ``zeros subset {1 + r*j mod r*n_len}``,
    verifies that:
      - ``gcd(c1, n_len) == 1`` and ``gcd(c2, n_len) == 1``
      - ``delta >= 2``, ``s >= 0``, ``delta + s <= len(zeros) + 1``, ``delta + s <= n_len``
      - For all ``0 <= i < delta - 1`` and ``0 <= j <= s``:
          ``(z0 + (i * c1 + j * c2) * step) % (step * n_len) in zeros``
    By the Hartmann-Tzeng theorem (Sylvester rank inequality on Vandermonde matrices
    for distinct n_len-th roots of unity), every nonzero codeword has weight >= delta + s.
    """
    if not isinstance(cert, dict):
        raise ValueError(f"{name}: HT certificate must be a JSON object")
    if set(cert.keys()) != HT_CERT_KEYS:
        raise ValueError(
            f"{name}: HT certificate keys mismatch: got {sorted(cert.keys())}, "
            f"expected {sorted(HT_CERT_KEYS)}"
        )
    if not zeros:
        raise ValueError(f"{name}: cannot certify HT distance >= 2 on empty defining set")
    if n_len < 2 or step < 1:
        raise ValueError(f"{name}: invalid HT length n_len={n_len}, step={step}")

    n_mod = step * n_len
    z0 = _require_int(cert["z0"], f"{name}.z0")
    c1 = _require_int(cert["c1"], f"{name}.c1")
    c2 = _require_int(cert["c2"], f"{name}.c2")
    delta = _require_int(cert["delta"], f"{name}.delta")
    s = _require_int(cert["s"], f"{name}.s")

    if not (0 <= z0 < n_mod):
        raise ValueError(f"{name}.z0={z0} out of range [0, {n_mod})")
    if z0 % step != 1 % step:
        raise ValueError(f"{name}.z0={z0} violates z0 % {step} == {1 % step}")
    if not (1 <= c1 < n_len) or math.gcd(c1, n_len) != 1:
        raise ValueError(f"{name}.c1={c1} must satisfy 1 <= c1 < {n_len} and gcd(c1, {n_len}) == 1")
    if not (1 <= c2 < n_len) or math.gcd(c2, n_len) != 1:
        raise ValueError(f"{name}.c2={c2} must satisfy 1 <= c2 < {n_len} and gcd(c2, {n_len}) == 1")
    if delta < 2 or s < 0:
        raise ValueError(f"{name}: require delta >= 2 and s >= 0, got delta={delta}, s={s}")
    bound = delta + s
    if bound > n_len or bound > len(zeros) + 1:
        raise ValueError(
            f"{name}: HT bound delta+s={bound} exceeds cap min(n_len={n_len}, |Z|+1={len(zeros) + 1})"
        )

    for j in range(s + 1):
        base_j = (z0 + j * c2 * step) % n_mod
        for i in range(delta - 1):
            idx = (base_j + i * c1 * step) % n_mod
            if idx not in zeros:
                raise ValueError(
                    f"{name}: HT root missing at (i={i}, j={j}): "
                    f"({z0} + ({i}*{c1} + {j}*{c2})*{step}) mod {n_mod} = {idx} not in defining set"
                )
    return bound


# ---------------------------------------------------------------------------
# Pure-stdlib exact finite field F_{p^deg} & polynomial irreducibility
# ---------------------------------------------------------------------------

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
    """Exact Rabin irreducibility test for a monic polynomial over F_p."""
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] != 1:
        return False
    if deg == 1:
        return True
    # Check x^{p^deg} == x (mod f) and gcd(x^{p^{deg/ell}} - x, f) == 1 for prime ell | deg.
    x_poly = [0, 1]
    # Compute x^{p^k} mod f incrementally for k = 1 .. deg.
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

        # Polynomial multiplication mod mod_poly on integer-encoded elements.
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

        # Find a primitive element g of F_Q^*.
        prime_divs = _prime_factors(self.order)
        prim = -1
        for cand in range(2, self.size):
            if all(raw_pow(cand, self.order // ell) != 1 for ell in prime_divs):
                prim = cand
                break
        if prim < 0:
            raise ValueError("Failed to locate primitive element (modulus not irreducible)")

        # Build exp and log tables (exp doubled for branchless modular index).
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


@functools.lru_cache(maxsize=64)
def _get_field_ext(p: int, mod_poly: tuple[int, ...]) -> FiniteFieldExt:
    if not _is_irreducible_monic_fp(list(mod_poly), p):
        raise ValueError(f"mod_poly={list(mod_poly)} is not monic irreducible over F_{p}")
    return FiniteFieldExt(p, mod_poly)


# ---------------------------------------------------------------------------
# Kind 1: css_cyclic_bch
# ---------------------------------------------------------------------------

def verify_css_cyclic_bch(rec: Any) -> dict[str, Any]:
    """Verify a CSS cyclic (or binary overall-parity-extended) BCH/HT stabilizer witness."""
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "css_cyclic_bch", CSS_CYCLIC_KEYS)
    n_cyc = _require_int(rec["n_cyc"], f"{wid}.n_cyc")
    extended = _require_bool(rec["extended"], f"{wid}.extended")

    if n_cyc < 2:
        raise ValueError(f"{wid}: n_cyc must be >= 2, got {n_cyc}")
    if math.gcd(n_cyc, p) != 1:
        raise ValueError(f"{wid}: require gcd(n_cyc={n_cyc}, p={p}) == 1")

    if extended:
        if q != 2:
            raise ValueError(f"{wid}: extended=true is only supported for binary q=2, got q={q}")
        if n != n_cyc + 1:
            raise ValueError(f"{wid}: extended=true requires n == n_cyc + 1 ({n_cyc + 1}), got {n}")
    else:
        if n != n_cyc:
            raise ValueError(f"{wid}: extended=false requires n == n_cyc ({n_cyc}), got {n}")

    Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n_cyc, mult=q, allow_empty=False)
    Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n_cyc, mult=q, allow_empty=False)

    if extended and (0 in Z_1 or 0 in Z_2):
        raise ValueError(f"{wid}: extended=true requires 0 not in Z_1 and 0 not in Z_2")

    # Exact CSS dual containment: C_2^perp <= C_1 iff Z_1 cap (-Z_2 mod n_cyc) == empty.
    neg_Z2 = {(-z) % n_cyc for z in Z_2}
    overlap = sorted(Z_1 & neg_Z2)
    if overlap:
        raise ValueError(
            f"{wid}: CSS dual containment Z_1 cap (-Z_2) == empty violated at {overlap[:5]}"
        )

    expected_k = n_cyc - len(Z_1) - len(Z_2) - (1 if extended else 0)
    if expected_k < 0 or k != expected_k:
        raise ValueError(
            f"{wid}: k={k} != expected {expected_k} "
            f"(n_cyc={n_cyc}, |Z_1|={len(Z_1)}, |Z_2|={len(Z_2)}, extended={extended})"
        )

    d1_ht = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n_cyc, step=1)
    d2_ht = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n_cyc, step=1)

    if extended:
        # For q=2, overall parity check forces all codeword weights even -> odd d_ht lifts by +1.
        d1_eff = d1_ht + (d1_ht & 1)
        d2_eff = d2_ht + (d2_ht & 1)
    else:
        d1_eff = d1_ht
        d2_eff = d2_ht

    d_bound = min(d1_eff, d2_eff)
    if d > d_bound:
        raise ValueError(
            f"{wid}: claimed d={d} exceeds verified CSS HT bound "
            f"min(d1={d1_eff}, d2={d2_eff})={d_bound}"
        )

    # Every nonzero stabilizer in S = C_2^perp x C_1^perp (or extended duals) lies in
    # C_1 x C_2 (or extended C_1 x C_2), so weight >= min(d(C_1), d(C_2)) >= d_bound >= d.
    return {
        "id": wid,
        "kind": "css_cyclic_bch",
        "q": q,
        "p": p,
        "m": m,
        "n": n,
        "k": k,
        "d": d,
        "pure": pure,
        "derived": {
            "n_cyc": n_cyc,
            "extended": extended,
            "d1_ht": d1_ht,
            "d2_ht": d2_ht,
            "d1_eff": d1_eff,
            "d2_eff": d2_eff,
            "d_bound": d_bound,
            "pure_certified": True,
        },
    }


# ---------------------------------------------------------------------------
# Kind 2: hermitian_constacyclic_bch
# ---------------------------------------------------------------------------

def verify_hermitian_constacyclic_bch(rec: Any) -> dict[str, Any]:
    """Verify a Hermitian dual-containing constacyclic BCH/HT witness over F_{q^2}."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "hermitian_constacyclic_bch", HERMITIAN_CONSTACYCLIC_KEYS
    )
    r = _require_int(rec["r"], f"{wid}.r")

    if n < 2:
        raise ValueError(f"{wid}: n must be >= 2, got {n}")
    if math.gcd(n, p) != 1:
        raise ValueError(f"{wid}: require gcd(n={n}, p={p}) == 1")
    if r < 1 or (q + 1) % r != 0:
        raise ValueError(f"{wid}: twist order r={r} must be >= 1 and divide q + 1 = {q + 1}")

    n_mod = r * n
    Z = _validate_defining_set(
        rec["Z"],
        f"{wid}.Z",
        modulus=n_mod,
        mult=q * q,
        allow_empty=False,
        residue_mod=(r, 1 % r),
    )

    # Exact Hermitian dual containment: C^{perp_H} <= C iff Z cap (-q * Z mod r*n) == empty.
    neg_qZ = {(-q * z) % n_mod for z in Z}
    overlap = sorted(Z & neg_qZ)
    if overlap:
        raise ValueError(
            f"{wid}: Hermitian dual containment Z cap (-q*Z) == empty violated at {overlap[:5]}"
        )

    expected_k = n - 2 * len(Z)
    if expected_k < 0 or k != expected_k:
        raise ValueError(f"{wid}: k={k} != n - 2*|Z| = {expected_k}")

    d_ht = _verify_ht_cert(rec["ht"], f"{wid}.ht", zeros=Z, n_len=n, step=r)
    if d > d_ht:
        raise ValueError(f"{wid}: claimed d={d} exceeds verified Hermitian HT bound {d_ht}")

    # Since C^{perp_H} <= C, every nonzero stabilizer is a codeword of C with weight >= d_ht >= d.
    return {
        "id": wid,
        "kind": "hermitian_constacyclic_bch",
        "q": q,
        "p": p,
        "m": m,
        "n": n,
        "k": k,
        "d": d,
        "pure": pure,
        "derived": {
            "r": r,
            "n_mod": n_mod,
            "d_ht": d_ht,
            "pure_certified": True,
        },
    }


# ---------------------------------------------------------------------------
# Kind 3: steane_enlargement_cyclic
# ---------------------------------------------------------------------------

def _ceil_steane_factor(q: int, d1: int) -> int:
    """Exact Hamada (2008) q-ary Steane enlargement factor ceil(((q + 1) / q) * d1)."""
    return ((q + 1) * d1 + q - 1) // q


def verify_steane_enlargement_cyclic(rec: Any) -> dict[str, Any]:
    """Verify a Hamada (2008) / Steane (1999) q-ary cyclic Steane enlargement witness."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "steane_enlargement_cyclic", STEANE_CYCLIC_KEYS
    )
    if n < 3:
        raise ValueError(f"{wid}: Steane enlargement requires n >= 3, got {n}")
    if math.gcd(n, p) != 1:
        raise ValueError(f"{wid}: require gcd(n={n}, p={p}) == 1")

    Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n, mult=q, allow_empty=False)
    Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n, mult=q, allow_empty=True)

    # Strict nesting C_2 < C_1 iff Z_1 < Z_2, with enlargement gap k_1 - k_2 = |Z_2| - |Z_1| >= 2.
    if not (Z_1 < Z_2):
        raise ValueError(f"{wid}: require Z_1 to be a strict subset of Z_2 (C_2 < C_1)")
    gap = len(Z_2) - len(Z_1)
    if gap < 2:
        raise ValueError(f"{wid}: Steane enlargement requires |Z_2| - |Z_1| >= 2, got {gap}")

    # Euclidean dual containment C_2^perp <= C_2 iff Z_2 cap (-Z_2 mod n) == empty.
    neg_Z2 = {(-z) % n for z in Z_2}
    overlap = sorted(Z_2 & neg_Z2)
    if overlap:
        raise ValueError(
            f"{wid}: Euclidean dual containment Z_2 cap (-Z_2) == empty violated at {overlap[:5]}"
        )

    k_2 = n - len(Z_2)
    k_1 = n - len(Z_1)
    expected_k = k_1 + k_2 - n
    if expected_k < 2 or k != expected_k:
        raise ValueError(
            f"{wid}: k={k} != k_1 + k_2 - n = {expected_k} (k_1={k_1}, k_2={k_2})"
        )

    d2_lb = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n, step=1)
    if not Z_1:
        if rec["ht1"] is not None:
            raise ValueError(f"{wid}: ht1 must be null when Z_1 is empty")
        d1_lb = 1
    else:
        d1_lb = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n, step=1)

    d_enlarged = _ceil_steane_factor(q, d1_lb)
    d_bound = min(d2_lb, d_enlarged)
    if d > d_bound:
        raise ValueError(
            f"{wid}: claimed d={d} exceeds exact Hamada q-ary Steane bound "
            f"min(d2={d2_lb}, ceil(({q}+1)/{q}*{d1_lb})={d_enlarged})={d_bound}"
        )

    # Every stabilizer lies in C_2^perp x C_2^perp <= C_2 x C_2, so every nonzero
    # stabilizer has symplectic weight >= d(C_2) >= d2_lb >= d_bound >= d.
    return {
        "id": wid,
        "kind": "steane_enlargement_cyclic",
        "q": q,
        "p": p,
        "m": m,
        "n": n,
        "k": k,
        "d": d,
        "pure": pure,
        "derived": {
            "k_1": k_1,
            "k_2": k_2,
            "gap": gap,
            "d1_lb": d1_lb,
            "d2_lb": d2_lb,
            "d_enlarged": d_enlarged,
            "d_bound": d_bound,
            "pure_certified": True,
        },
    }


# ---------------------------------------------------------------------------
# Kind 4: reed_muller_css
# ---------------------------------------------------------------------------

def _rm_dim(q: int, s: int, r: int) -> int:
    """Exact dimension of RM_q(r, s) = |{e in {0..q-1}^s : sum(e) <= r}|."""
    # Exact DP over degree 0..r with sliding-window sum of width q.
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
    """Exact Kasami-Lin-Peterson (1968) minimum distance of RM_q(r, s) for 0 <= r < s*(q-1)."""
    a_div, b_rem = divmod(r, q - 1)
    return (q - b_rem) * (q ** (s - 1 - a_div))


def verify_reed_muller_css(rec: Any) -> dict[str, Any]:
    """Verify a symmetric or asymmetric q-ary Quantum Reed-Muller CSS witness QRM_q(r1, r2, s)."""
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "reed_muller_css", REED_MULLER_KEYS)
    s = _require_int(rec["s"], f"{wid}.s")
    r1 = _require_int(rec["r1"], f"{wid}.r1")
    r2 = _require_int(rec["r2"], f"{wid}.r2")

    if s < 1:
        raise ValueError(f"{wid}: s must be >= 1, got {s}")
    if s > n.bit_length() or n != q ** s:
        raise ValueError(f"{wid}: n={n} != q^{s} (q={q})")

    max_deg = s * (q - 1)
    if not (0 <= r1 < max_deg) or not (0 <= r2 < max_deg):
        raise ValueError(f"{wid}: r1={r1}, r2={r2} must lie in [0, {max_deg - 1}]")
    # Exact dual of RM_q(r2, s) is RM_q(max_deg - 1 - r2, s); CSS requires C_2^perp <= C_1.
    if r1 + r2 < max_deg - 1:
        raise ValueError(
            f"{wid}: CSS dual containment requires r1 + r2 >= s*(q-1) - 1 = {max_deg - 1}, "
            f"got {r1} + {r2} = {r1 + r2}"
        )

    k1 = _rm_dim(q, s, r1)
    k2 = _rm_dim(q, s, r2)
    expected_k = k1 + k2 - n
    if expected_k < 0 or k != expected_k:
        raise ValueError(
            f"{wid}: k={k} != dim(RM_q({r1},{s})) + dim(RM_q({r2},{s})) - n = "
            f"{k1} + {k2} - {n} = {expected_k}"
        )

    d1 = _rm_klp_distance(q, s, r1)
    d2 = _rm_klp_distance(q, s, r2)
    d_bound = min(d1, d2)
    if d > d_bound:
        raise ValueError(
            f"{wid}: claimed d={d} exceeds exact Kasami-Lin-Peterson CSS bound "
            f"min(d1={d1}, d2={d2})={d_bound}"
        )

    return {
        "id": wid,
        "kind": "reed_muller_css",
        "q": q,
        "p": p,
        "m": m,
        "n": n,
        "k": k,
        "d": d,
        "pure": pure,
        "derived": {
            "s": s,
            "r1": r1,
            "r2": r2,
            "k1": k1,
            "k2": k2,
            "d1": d1,
            "d2": d2,
            "d_bound": d_bound,
            "pure_certified": True,
        },
    }


# ---------------------------------------------------------------------------
# Kind 5: hermitian_curve_ag
# ---------------------------------------------------------------------------

def _hermitian_weierstrass_monomials(q: int, t: int) -> list[tuple[int, int, int]]:
    """Return the exact first ``t`` Weierstrass monomials (pole_order, i, j) for y^q + y = x^{q+1}."""
    g = q * (q - 1) // 2
    max_i = (t - 1 + g) // q
    mons = sorted((q * i + (q + 1) * j, i, j) for i in range(max_i + 1) for j in range(q))
    return mons[:t]


def verify_hermitian_curve_ag(rec: Any) -> dict[str, Any]:
    """Verify a one-point Hermitian curve AG stabilizer witness over F_{q^2}."""
    if not isinstance(rec, dict):
        raise ValueError("hermitian_curve_ag: witness must be a JSON object")
    submode = rec.get("submode")
    if submode == "full_unweighted":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "hermitian_curve_ag", HERMITIAN_CURVE_FULL_KEYS
        )
        t = _require_int(rec["t"], f"{wid}.t")
        if n != q ** 3:
            raise ValueError(f"{wid}: full_unweighted requires n == q^3 ({q ** 3}), got {n}")
        if t < 1 or 2 * t > n:
            raise ValueError(f"{wid}: invalid t={t} for n={n} (require 1 <= t <= n//2)")
        expected_k = n - 2 * t
        if k != expected_k:
            raise ValueError(f"{wid}: k={k} != n - 2*t = {expected_k}")

        g = q * (q - 1) // 2
        if t > q * q - 1:
            raise ValueError(
                f"{wid}: full_unweighted Hermitian self-orthogonality requires "
                f"m_deg <= q^2 - 2 = {q * q - 2} (impossible for t={t} >= q^2)"
            )
        basis_mons = _hermitian_weierstrass_monomials(q, t)
        m_deg = basis_mons[-1][0]
        # Exact sharp Stichtenoth (1988) Hermitian self-orthogonality condition on full curve:
        # (q + 1) * m_deg <= q^3 + 2g - 2 = q^3 + q^2 - q - 2  <==>  m_deg <= q^2 - 2.
        if m_deg > q * q - 2:
            raise ValueError(
                f"{wid}: full_unweighted Hermitian self-orthogonality requires "
                f"m_deg <= q^2 - 2 = {q * q - 2}, got m_deg={m_deg} (t={t})"
            )
        d_goppa = m_deg - (2 * g - 2)
        if d_goppa < 2 or d > d_goppa:
            raise ValueError(
                f"{wid}: claimed d={d} exceeds Goppa distance bound "
                f"m_deg - (2g - 2) = {m_deg} - {2 * g - 2} = {d_goppa}"
            )
        return {
            "id": wid,
            "kind": "hermitian_curve_ag",
            "q": q,
            "p": p,
            "m": m,
            "n": n,
            "k": k,
            "d": d,
            "pure": pure,
            "derived": {
                "submode": "full_unweighted",
                "t": t,
                "genus": g,
                "m_deg": m_deg,
                "d_goppa": d_goppa,
                "pure_certified": True,
            },
        }

    if submode == "weighted_points":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "hermitian_curve_ag", HERMITIAN_CURVE_WEIGHTED_KEYS
        )
        if q > MAX_WEIGHTED_AG_Q:
            raise ValueError(
                f"{wid}: weighted_points supports q <= {MAX_WEIGHTED_AG_Q}, got q={q}"
            )
        if n > q ** 3:
            raise ValueError(
                f"{wid}: Hermitian curve over F_{q * q} has only q^3={q ** 3} affine points, got n={n}"
            )
        t = _require_int(rec["t"], f"{wid}.t")
        if t < 1 or 2 * t > n:
            raise ValueError(f"{wid}: invalid t={t} for n={n} (require 1 <= t <= n//2)")
        expected_k = n - 2 * t
        if k != expected_k:
            raise ValueError(f"{wid}: k={k} != n - 2*t = {expected_k}")

        raw_mod = rec["mod_poly"]
        if not isinstance(raw_mod, list) or len(raw_mod) != 2 * m + 1:
            raise ValueError(
                f"{wid}: mod_poly must be a list of length 2*m + 1 = {2 * m + 1}"
            )
        mod_poly = tuple(_require_int(c, f"{wid}.mod_poly[{i}]") for i, c in enumerate(raw_mod))
        if any(not (0 <= c < p) for c in mod_poly) or mod_poly[-1] != 1:
            raise ValueError(
                f"{wid}: mod_poly must be monic over F_{p} with coefficients in [0, {p - 1}]"
            )
        F2 = _get_field_ext(p, mod_poly)
        Q = F2.size  # == q^2

        g = q * (q - 1) // 2
        basis_mons = _hermitian_weierstrass_monomials(q, t)
        m_deg = basis_mons[-1][0]
        if m_deg >= n:
            raise ValueError(
                f"{wid}: m_deg={m_deg} >= n={n} (evaluation map not guaranteed injective)"
            )
        d_goppa = m_deg - (2 * g - 2)
        if d_goppa < 2 or d > d_goppa:
            raise ValueError(
                f"{wid}: claimed d={d} exceeds Goppa distance bound "
                f"m_deg - (2g - 2) = {m_deg} - {2 * g - 2} = {d_goppa}"
            )

        pts_raw = rec["pts"]
        w_raw = rec["w"]
        if not isinstance(pts_raw, list) or len(pts_raw) != n:
            raise ValueError(f"{wid}: pts must be a list of length {n}")
        if not isinstance(w_raw, list) or len(w_raw) != n:
            raise ValueError(f"{wid}: w must be a list of length {n}")

        pt_tuples: list[tuple[int, int]] = []
        seen_pts: set[tuple[int, int]] = set()
        for idx, pt in enumerate(pts_raw):
            if not isinstance(pt, list) or len(pt) != 2:
                raise ValueError(f"{wid}: pts[{idx}] must be [x, y]")
            x = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
            y = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
            if not (0 <= x < Q and 0 <= y < Q):
                raise ValueError(f"{wid}: pts[{idx}]={[x, y]} out of range [0, {Q})")
            if (x, y) in seen_pts:
                raise ValueError(f"{wid}: duplicate point {[x, y]} at pts[{idx}]")
            seen_pts.add((x, y))
            lhs = F2.add(F2.pow(y, q), y)
            rhs = F2.pow(x, q + 1)
            if lhs != rhs:
                raise ValueError(
                    f"{wid}: pts[{idx}]={[x, y]} not on Hermitian curve y^{q} + y = x^{q + 1}"
                )
            pt_tuples.append((x, y))

        # Every w_j in F_q^* is a norm v_j^{q+1} for some v_j in F_{q^2}^* since N is surjective.
        w_vec: list[int] = []
        for idx, wi_raw in enumerate(w_raw):
            wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
            if not (1 <= wi < Q):
                raise ValueError(f"{wid}: w[{idx}]={wi} out of range [1, {Q - 1}]")
            if F2.pow(wi, q) != wi:
                raise ValueError(f"{wid}: w[{idx}]={wi} is not in F_{q}^* (w^q != w)")
            w_vec.append(wi)

        H: list[list[int]] = [
            [F2.mul(F2.pow(x, i), F2.pow(y, j)) for x, y in pt_tuples]
            for (_, i, j) in basis_mons
        ]
        rk = F2.rank(H)
        if rk != t:
            raise ValueError(f"{wid}: rank(H)={rk} != t={t} over F_{Q}")

        # Precompute Frobenius conjugates of H rows for fast weighted Hermitian check.
        H_conj: list[list[int]] = [[F2.pow(val, q) for val in row] for row in H]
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
                    raise ValueError(
                        f"{wid}: weighted Hermitian orthogonality failed at rows ({a}, {b}) "
                        f"(inner_product={acc})"
                    )

        return {
            "id": wid,
            "kind": "hermitian_curve_ag",
            "q": q,
            "p": p,
            "m": m,
            "n": n,
            "k": k,
            "d": d,
            "pure": pure,
            "derived": {
                "submode": "weighted_points",
                "t": t,
                "genus": g,
                "m_deg": m_deg,
                "d_goppa": d_goppa,
                "pure_certified": True,
            },
        }

    raise ValueError(
        f"hermitian_curve_ag: unsupported submode {submode!r}; "
        f"expected 'full_unweighted' or 'weighted_points'"
    )


# ---------------------------------------------------------------------------
# Unified dispatch & JSONL verification
# ---------------------------------------------------------------------------

def verify_algebraic_record(rec: Any) -> dict[str, Any]:
    """Verify any supported algebraic stabilizer witness record fail-closed."""
    if not isinstance(rec, dict):
        raise ValueError(f"Algebraic witness must be a JSON object, got {type(rec).__name__}")
    kind = rec.get("kind")
    if kind == "css_cyclic_bch":
        return verify_css_cyclic_bch(rec)
    if kind == "hermitian_constacyclic_bch":
        return verify_hermitian_constacyclic_bch(rec)
    if kind == "steane_enlargement_cyclic":
        return verify_steane_enlargement_cyclic(rec)
    if kind == "reed_muller_css":
        return verify_reed_muller_css(rec)
    if kind == "hermitian_curve_ag":
        return verify_hermitian_curve_ag(rec)
    raise ValueError(
        f"Unsupported algebraic witness kind {kind!r}; expected one of {sorted(ALGEBRAIC_KINDS)}"
    )


def verify_algebraic_jsonl(path: Path) -> list[dict[str, Any]]:
    """Verify every record in an algebraic witnesses JSONL file (rejecting duplicate IDs)."""
    results: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for line_no, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        if not raw.strip():
            continue
        try:
            obj = load_strict_json(raw)
            res = verify_algebraic_record(obj)
        except Exception as exc:
            raise ValueError(f"{path.name}:{line_no}: {exc}") from exc
        wid = res["id"]
        if wid in seen_ids:
            raise ValueError(f"{path.name}:{line_no}: duplicate algebraic witness id {wid}")
        seen_ids.add(wid)
        results.append(res)
    return results


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Verify algebraic quantum stabilizer witness JSON / JSONL payloads.",
        allow_abbrev=False,
    )
    ap.add_argument("--verify-json", type=Path, default=None)
    ap.add_argument("--verify-jsonl", type=Path, default=None)
    args = ap.parse_args()
    try:
        if (args.verify_json is None) == (args.verify_jsonl is None):
            raise ValueError("Specify exactly one of --verify-json or --verify-jsonl")
        if args.verify_json is not None:
            res = verify_algebraic_record(load_strict_json(args.verify_json.read_text(encoding="utf-8")))
            print(json.dumps({"ok": True, **res}))
            return 0
        assert args.verify_jsonl is not None
        items = verify_algebraic_jsonl(args.verify_jsonl)
        print(json.dumps({"ok": True, "count": len(items), "ids": [r["id"] for r in items]}))
        return 0
    except Exception as exc:
        print(f"ALGEBRAIC VERIFICATION FAILED: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
