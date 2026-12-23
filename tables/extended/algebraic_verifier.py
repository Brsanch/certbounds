#!/usr/bin/env python3
"""Standalone pure-Python-stdlib fail-closed verifier for algebraic quantum stabilizer witnesses (v2).

Zero external packages, zero local imports, zero trust in witness discovery.
100% backward-compatible with all 5 Phase 2 kinds (a-0001..a-0450) and adds 6
textbook-sound Phase 3 algebraic stabilizer families plus Roos bound certificates:

  1. ``css_cyclic_bch``:
       Symmetric or asymmetric CSS cyclic codes over F_q (gcd(n_cyc, p) == 1) with
       Hartmann-Tzeng / BCH or Roos lower bounds, plus exact binary overall-parity
       extension (q == 2, 0 not in Z_1, 0 not in Z_2, odd-distance +1 parity lift).
  2. ``hermitian_constacyclic_bch``:
       Hermitian dual-containing lambda-constacyclic codes over F_{q^2} of length n
       (gcd(n, p) == 1, twist order r | (q + 1)) with HT / BCH or Roos lower bounds.
  3. ``steane_enlargement_cyclic``:
       Hamada (2008) / Steane (1999) exact q-ary Steane enlargement from nested cyclic
       codes C_2^perp <= C_2 < C_1 (Z_1 < Z_2, |Z_2| - |Z_1| >= 2, Z_2 cap (-Z_2) == empty)
       with HT / BCH or Roos lower bounds and exact factor ceil(((q + 1) / q) * d_1).
  4. ``reed_muller_css``:
       Symmetric or asymmetric q-ary Generalized Quantum Reed-Muller CSS codes
       QRM_q(r1, r2, s) of length n = q^s with exact dimension and Kasami-Lin-Peterson
       minimum distance.
  5. ``hermitian_curve_ag``:
       One-point Hermitian curve AG codes over F_{q^2} (y^q + y = x^{q+1}, genus
       g = q(q - 1)/2) in ``full_unweighted`` and ``weighted_points`` submodes.
  6. ``quantum_mds_grs``:
       Pure Quantum MDS Generalized Reed-Solomon codes (euclidean_affine,
       euclidean_projective_odd, hermitian_full, hermitian_norm_cosets,
       hermitian_weighted, and parity_d2).
  7. ``elliptic_curve_ag``:
       One-point weighted elliptic curve AG codes over F_{q^2} (genus g = 1, exact
       smooth Weierstrass discriminant Delta != 0, Goppa distance d >= t, pure).
  8. ``punctured_hermitian_bch``:
       Quantum Puncture Code (Rains 1999 Thm 20) applied to Hermitian constacyclic
       codes over F_{q^2}, verified via exact F_q puncture-code root vanishing over
       splitting field F_{q^s} (zero distance loss, pure).
  9. ``punctured_css_bch``:
       Quantum Puncture Code applied to CSS cyclic codes (and characteristic-2
       punctured Steane enlargement) over F_q, verified via exact F_q root vanishing.
 10. ``catalytic_cx``:
       Symplectic Catalytic Construction X (Lisonek-Singh 2014 / Brun-Devetak-Hsieh)
       on Hermitian constacyclic or CSS cyclic codes with self-contained auxiliary
       quantum code (identity, embedded depth-1 algebraic witness with optional pure
       puncture/shorten, or direct sum of algebraic witnesses).
 11. ``plotkin_nested_cyclic``:
       Twisted Hermitian (u | alpha*u + v) Plotkin doubling (alpha^{q+1} = -1, works
       for ALL prime powers q) on nested constacyclic codes C_1^{perp_H} <= C_2 <= C_1.
 12. ``qr_extended_selfdual``:
       Exact binary doubly-even extended Quadratic Residue codes (n_0 = 7 mod 8 prime)
       and F_4 Hermitian self-dual extended QR codes (n_0 = 5 mod 8 prime, -2Q = N) via
       Gleason-Prange PSL_2(n_0) transitivity + square-root bound.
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
    "quantum_mds_grs",
    "elliptic_curve_ag",
    "punctured_hermitian_bch",
    "punctured_css_bch",
    "catalytic_cx",
    "plotkin_nested_cyclic",
    "qr_extended_selfdual",
})

ALGEBRAIC_ID_RE = re.compile(r"^a-[0-9]{4,}$")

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
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "t",
})

HERMITIAN_CURVE_WEIGHTED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "pts", "w",
})

QMDS_SIMPLE_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "r",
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
    "id", "kind", "mode", "q", "p", "m", "n", "k", "d", "pure",
    "n_0",
})

MAX_WEIGHTED_AG_Q = 64  # Q = q^2 <= 4096 for fast exact finite-field verification
MAX_FIELD_EXT_SIZE = 16384  # Splitting field F_{q^s} cap for puncture verification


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
        if not isinstance(wid, str) or not (ALGEBRAIC_ID_RE.fullmatch(wid) or wid == "aux"):
            raise ValueError(f"Invalid embedded algebraic witness id: {wid!r}")
    else:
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
# Cyclotomic defining sets & exact Hartmann-Tzeng / BCH / Roos bound verifier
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
    """Verify an exact Hartmann-Tzeng / BCH OR Roos lower bound certificate on ``zeros``.

    Accepts either:
      - HT/BCH certificate: ``{"z0", "c1", "c2", "delta", "s"}`` (certifies ``delta + s``), OR
      - Roos (1983) certificate: ``{"z0", "c1", "c2", "delta", "J"}`` where ``J`` is a
        strictly increasing list of ints with ``J[0] == 0``, ``J[-1] < n_len``,
        ``len(J) >= 2``, and gap count ``(J[-1] + 1) - len(J) <= delta - 2``
        (certifies ``delta + len(J) - 1``).
    """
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
            # Prime field F_p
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


@functools.lru_cache(maxsize=128)
def _get_field_ext(p: int, mod_poly: tuple[int, ...]) -> FiniteFieldExt:
    if not _is_irreducible_monic_fp(list(mod_poly), p):
        raise ValueError(f"mod_poly={list(mod_poly)} is not monic irreducible over F_{p}")
    return FiniteFieldExt(p, mod_poly)


def _validate_mod_poly(raw_mod: Any, p: int, expected_deg: int, name: str) -> tuple[int, ...]:
    if not isinstance(raw_mod, list) or len(raw_mod) != expected_deg + 1:
        raise ValueError(f"{name}: must be a list of length {expected_deg + 1}")
    mod_poly = tuple(_require_int(c, f"{name}[{i}]") for i, c in enumerate(raw_mod))
    if any(not (0 <= c < p) for c in mod_poly) or mod_poly[-1] != 1:
        raise ValueError(f"{name}: must be monic over F_{p} with coefficients in [0, {p - 1}]")
    return mod_poly


def _validate_splitting_field_and_omega(
    wid: str,
    p: int,
    m: int,
    q: int,
    n_orig: int,
    raw_mod: Any,
    raw_omega: Any,
) -> tuple[FiniteFieldExt, int]:
    """Validate F_{q^s} splitting field and primitive n_orig-th root of unity omega."""
    if not isinstance(raw_mod, list) or len(raw_mod) < m + 1:
        raise ValueError(f"{wid}.mod_poly: invalid polynomial list")
    deg = len(raw_mod) - 1
    if deg % m != 0:
        raise ValueError(f"{wid}.mod_poly: degree {deg} must be a multiple of m={m}")
    if p ** deg > MAX_FIELD_EXT_SIZE:
        raise ValueError(
            f"{wid}.mod_poly: splitting field size {p ** deg} exceeds cap {MAX_FIELD_EXT_SIZE}"
        )
    mod_poly = _validate_mod_poly(raw_mod, p, deg, f"{wid}.mod_poly")
    F = _get_field_ext(p, mod_poly)
    if F.order % n_orig != 0:
        raise ValueError(
            f"{wid}: n_orig={n_orig} does not divide |F^*|={F.order} (field size {F.size})"
        )
    omega = _require_int(raw_omega, f"{wid}.omega")
    if not (1 <= omega < F.size):
        raise ValueError(f"{wid}.omega={omega} out of range [1, {F.size - 1}]")
    if F.pow(omega, n_orig) != 1:
        raise ValueError(f"{wid}.omega: omega^{n_orig} != 1 in F_{F.size}")
    for ell in _prime_factors(n_orig):
        if F.pow(omega, n_orig // ell) == 1:
            raise ValueError(
                f"{wid}.omega: not a primitive {n_orig}-th root of unity "
                f"(omega^{n_orig // ell} == 1)"
            )
    return F, omega


def _validate_puncture_support_and_weights(
    wid: str,
    F: FiniteFieldExt,
    q: int,
    n: int,
    n_orig: int,
    raw_support: Any,
    raw_w_vals: Any,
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
    """Return canonical minimal representatives of all mult-cyclotomic cosets covering u_set."""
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


# ---------------------------------------------------------------------------
# Kind 1: css_cyclic_bch
# ---------------------------------------------------------------------------

def verify_css_cyclic_bch(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a CSS cyclic (or binary overall-parity-extended) BCH/HT/Roos stabilizer witness."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "css_cyclic_bch", CSS_CYCLIC_KEYS, allow_embedded_id=_allow_embedded_id
    )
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
        d1_eff = d1_ht + (d1_ht & 1)
        d2_eff = d2_ht + (d2_ht & 1)
    else:
        d1_eff = d1_ht
        d2_eff = d2_ht

    d_bound = min(d1_eff, d2_eff)
    if d > d_bound:
        raise ValueError(
            f"{wid}: claimed d={d} exceeds verified CSS bound "
            f"min(d1={d1_eff}, d2={d2_eff})={d_bound}"
        )

    return {
        "id": wid,
        "kind": "css_cyclic_bch",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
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

def verify_hermitian_constacyclic_bch(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a Hermitian dual-containing constacyclic BCH/HT/Roos witness over F_{q^2}."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "hermitian_constacyclic_bch", HERMITIAN_CONSTACYCLIC_KEYS,
        allow_embedded_id=_allow_embedded_id,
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
        raise ValueError(f"{wid}: claimed d={d} exceeds verified Hermitian bound {d_ht}")

    return {
        "id": wid,
        "kind": "hermitian_constacyclic_bch",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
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


def verify_steane_enlargement_cyclic(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a Hamada (2008) / Steane (1999) q-ary cyclic Steane enlargement witness."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "steane_enlargement_cyclic", STEANE_CYCLIC_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    if n < 3:
        raise ValueError(f"{wid}: Steane enlargement requires n >= 3, got {n}")
    if math.gcd(n, p) != 1:
        raise ValueError(f"{wid}: require gcd(n={n}, p={p}) == 1")

    Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n, mult=q, allow_empty=False)
    Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n, mult=q, allow_empty=True)

    if not (Z_1 < Z_2):
        raise ValueError(f"{wid}: require Z_1 to be a strict subset of Z_2 (C_2 < C_1)")
    gap = len(Z_2) - len(Z_1)
    if gap < 2:
        raise ValueError(f"{wid}: Steane enlargement requires |Z_2| - |Z_1| >= 2, got {gap}")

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

    return {
        "id": wid,
        "kind": "steane_enlargement_cyclic",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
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


def verify_reed_muller_css(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a symmetric or asymmetric q-ary Quantum Reed-Muller CSS witness QRM_q(r1, r2, s)."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "reed_muller_css", REED_MULLER_KEYS, allow_embedded_id=_allow_embedded_id
    )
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
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "derived": {
            "s": s, "r1": r1, "r2": r2,
            "k1": k1, "k2": k2, "d1": d1, "d2": d2,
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


def verify_hermitian_curve_ag(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a one-point Hermitian curve AG stabilizer witness over F_{q^2}."""
    if not isinstance(rec, dict):
        raise ValueError("hermitian_curve_ag: witness must be a JSON object")
    submode = rec.get("submode")
    if submode == "full_unweighted":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "hermitian_curve_ag", HERMITIAN_CURVE_FULL_KEYS,
            allow_embedded_id=_allow_embedded_id,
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
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": "full_unweighted",
                "t": t, "genus": g, "m_deg": m_deg, "d_goppa": d_goppa,
                "pure_certified": True,
            },
        }

    if submode == "weighted_points":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "hermitian_curve_ag", HERMITIAN_CURVE_WEIGHTED_KEYS,
            allow_embedded_id=_allow_embedded_id,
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

        mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
        F2 = _get_field_ext(p, mod_poly)
        Q = F2.size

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
            if F2.add(F2.pow(y, q), y) != F2.pow(x, q + 1):
                raise ValueError(
                    f"{wid}: pts[{idx}]={[x, y]} not on Hermitian curve y^{q} + y = x^{q + 1}"
                )
            pt_tuples.append((x, y))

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
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": "weighted_points",
                "t": t, "genus": g, "m_deg": m_deg, "d_goppa": d_goppa,
                "pure_certified": True,
            },
        }

    raise ValueError(
        f"hermitian_curve_ag: unsupported submode {submode!r}; "
        f"expected 'full_unweighted' or 'weighted_points'"
    )


# ---------------------------------------------------------------------------
# Kind 6: quantum_mds_grs
# ---------------------------------------------------------------------------

def verify_quantum_mds_grs(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a pure Quantum MDS Generalized Reed-Solomon stabilizer witness."""
    if not isinstance(rec, dict):
        raise ValueError("quantum_mds_grs: witness must be a JSON object")
    submode = rec.get("submode")

    if submode in ("euclidean_affine", "euclidean_projective_odd", "hermitian_full", "parity_d2"):
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "quantum_mds_grs", QMDS_SIMPLE_KEYS, allow_embedded_id=_allow_embedded_id
        )
        r = _require_int(rec["r"], f"{wid}.r")
        if r < 1 or 2 * r > n:
            raise ValueError(f"{wid}: invalid r={r} for n={n} (require 1 <= r <= n//2)")
        if k != n - 2 * r:
            raise ValueError(f"{wid}: k={k} != n - 2*r = {n - 2 * r}")
        if d > r + 1:
            raise ValueError(f"{wid}: claimed d={d} exceeds QMDS distance r+1={r + 1}")

        if submode == "euclidean_affine":
            # Lagrange interpolation weights w_j = 1 / prod_{i != j} (x_j - x_i) in F_q^*
            # satisfy sum w_j x_j^m = 0 for all 0 <= m <= n - 2, hence CSS GRS_n(r, 1) perp GRS_n(r, w)
            # for all 2 <= n <= q and 1 <= r <= n // 2.
            if not (2 <= n <= q):
                raise ValueError(f"{wid}: euclidean_affine requires 2 <= n <= q={q}, got n={n}")
        elif submode == "euclidean_projective_odd":
            # Doubly-extended RS over F_q (q odd) of length n = q + 1 and r = (q + 1) // 2 is self-dual:
            # sum_{x in F_q} x^{q-1} = -1 cancelled by +1 at infinity.
            if q % 2 != 1 or n != q + 1 or r != (q + 1) // 2:
                raise ValueError(
                    f"{wid}: euclidean_projective_odd requires odd q, n=q+1, r=(q+1)//2"
                )
        elif submode == "hermitian_full":
            # Full affine F_{q^2} (n = q^2, 1 <= r <= q - 1): max(a + b*q) = (r-1)(q+1) < q^2 - 1.
            # Full projective P^1(F_{q^2}) (n = q^2 + 1, r = q): (q-1)(q+1) = q^2 - 1 cancelled by inf.
            if n == q * q:
                if not (1 <= r <= q - 1):
                    raise ValueError(f"{wid}: hermitian_full at n=q^2 requires 1 <= r <= q-1")
            elif n == q * q + 1:
                if r != q:
                    raise ValueError(f"{wid}: hermitian_full at n=q^2+1 requires r == q")
            else:
                raise ValueError(
                    f"{wid}: hermitian_full requires n in {{q^2, q^2+1}}, got n={n} for q={q}"
                )
        elif submode == "parity_d2":
            # Single-parity-check Hermitian code span(v) with sum v_j^{q+1} = 0 in F_q:
            # exists iff (q >= 3 and n >= 2) or (q == 2 and n >= 2 and n % 2 == 0).
            if r != 1 or d != 2:
                raise ValueError(f"{wid}: parity_d2 requires r=1 and d=2, got r={r}, d={d}")
            if q == 2 and n % 2 != 0:
                raise ValueError(f"{wid}: binary parity_d2 requires even n >= 2, got n={n}")
            if n < 2:
                raise ValueError(f"{wid}: parity_d2 requires n >= 2, got n={n}")

        return {
            "id": wid,
            "kind": "quantum_mds_grs",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {"submode": submode, "r": r, "d_mds": r + 1, "pure_certified": True},
        }

    if submode == "hermitian_norm_cosets":
        # Jin-Ling-Luo-Xing (2010): s distinct cosets of norm-1 subgroup H <= F_{q^2}^* (|H| = q+1)
        # with coset-constant weights w_i in F_q^* (Lagrange on norms beta_i = alpha_i^{q+1} in F_q^*).
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "quantum_mds_grs", QMDS_COSET_KEYS, allow_embedded_id=_allow_embedded_id
        )
        r = _require_int(rec["r"], f"{wid}.r")
        s = _require_int(rec["s"], f"{wid}.s")
        include_zero = _require_bool(rec["include_zero"], f"{wid}.include_zero")
        if not (2 <= s <= q - 1):
            raise ValueError(f"{wid}: require 2 <= s <= q - 1 = {q - 1}, got s={s}")
        expected_n = s * (q + 1) + (1 if include_zero else 0)
        if n != expected_n:
            raise ValueError(f"{wid}: n={n} != s*(q+1)+include_zero = {expected_n}")
        max_r = s if include_zero else (s - 1)
        if not (1 <= r <= min(max_r, n // 2)):
            raise ValueError(f"{wid}: r={r} out of valid range [1, {min(max_r, n // 2)}]")
        if k != n - 2 * r:
            raise ValueError(f"{wid}: k={k} != n - 2*r = {n - 2 * r}")
        if d > r + 1:
            raise ValueError(f"{wid}: claimed d={d} exceeds QMDS distance r+1={r + 1}")
        return {
            "id": wid,
            "kind": "quantum_mds_grs",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": submode, "r": r, "s": s, "include_zero": include_zero,
                "d_mds": r + 1, "pure_certified": True,
            },
        }

    if submode == "hermitian_weighted":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "quantum_mds_grs", QMDS_WEIGHTED_KEYS, allow_embedded_id=_allow_embedded_id
        )
        if q > MAX_WEIGHTED_AG_Q:
            raise ValueError(f"{wid}: hermitian_weighted supports q <= {MAX_WEIGHTED_AG_Q}")
        r = _require_int(rec["r"], f"{wid}.r")
        if r < 1 or 2 * r > n:
            raise ValueError(f"{wid}: invalid r={r} for n={n}")
        if k != n - 2 * r:
            raise ValueError(f"{wid}: k={k} != n - 2*r = {n - 2 * r}")
        if d > r + 1:
            raise ValueError(f"{wid}: claimed d={d} exceeds QMDS distance r+1={r + 1}")
        if n > q * q + 1:
            raise ValueError(f"{wid}: P^1(F_{q*q}) has at most {q*q+1} points, got n={n}")

        mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
        F2 = _get_field_ext(p, mod_poly)
        Q = F2.size

        pts_raw = rec["pts"]
        w_raw = rec["w"]
        if not isinstance(pts_raw, list) or len(pts_raw) != n:
            raise ValueError(f"{wid}: pts must be a list of length {n}")
        if not isinstance(w_raw, list) or len(w_raw) != n:
            raise ValueError(f"{wid}: w must be a list of length {n}")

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
                if not (0 <= x < Q):
                    raise ValueError(f"{wid}: pts[{idx}]={x} out of range [0, {Q})")
                if x in seen_pts:
                    raise ValueError(f"{wid}: duplicate point {x}")
                seen_pts.add(x)
                cols.append([F2.pow(x, a) for a in range(r)])

        w_vec: list[int] = []
        for idx, wi_raw in enumerate(w_raw):
            wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
            if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
                raise ValueError(f"{wid}: w[{idx}]={wi} is not in F_{q}^*")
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
                    raise ValueError(
                        f"{wid}: weighted Hermitian GRS orthogonality failed at ({a}, {b})"
                    )
        # Every r columns of a Vandermonde matrix on distinct points of P^1(F_{q^2}) are
        # linearly independent (exact MDS property), so rank(H) == r and d(C^{perp_H}) == r + 1.
        return {
            "id": wid,
            "kind": "quantum_mds_grs",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {"submode": submode, "r": r, "d_mds": r + 1, "pure_certified": True},
        }

    raise ValueError(f"quantum_mds_grs: unsupported submode {submode!r}")


# ---------------------------------------------------------------------------
# Kind 7: elliptic_curve_ag (genus g = 1)
# ---------------------------------------------------------------------------

def _elliptic_weierstrass_monomials(t: int) -> list[tuple[int, int, int]]:
    """Return the exact first ``t`` Weierstrass monomials (pole_order, i, j) for genus g=1."""
    mons = sorted((2 * i + 3 * j, i, j) for i in range(t // 2 + 2) for j in (0, 1))
    return mons[:t]


def _elliptic_discriminant(F2: FiniteFieldExt, a1: int, a2: int, a3: int, a4: int, a6: int) -> int:
    """Exact Tate discriminant Delta of y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6 in F2."""
    a1_2 = F2.mul(a1, a1)
    a3_2 = F2.mul(a3, a3)
    a4_2 = F2.mul(a4, a4)
    b2 = F2.add(a1_2, F2.scale_int(4, a2))
    b4 = F2.add(F2.scale_int(2, a4), F2.mul(a1, a3))
    b6 = F2.add(a3_2, F2.scale_int(4, a6))
    b8 = F2.mul(a1_2, a6)
    b8 = F2.add(b8, F2.scale_int(4, F2.mul(a2, a6)))
    b8 = F2.sub(b8, F2.mul(F2.mul(a1, a3), a4))
    b8 = F2.add(b8, F2.mul(a2, a3_2))
    b8 = F2.sub(b8, a4_2)

    b2_2 = F2.mul(b2, b2)
    b4_3 = F2.pow(b4, 3)
    b6_2 = F2.mul(b6, b6)
    term1 = F2.neg(F2.mul(b2_2, b8))
    term2 = F2.neg(F2.scale_int(8, b4_3))
    term3 = F2.neg(F2.scale_int(27, b6_2))
    term4 = F2.scale_int(9, F2.mul(F2.mul(b2, b4), b6))
    return F2.add(F2.add(term1, term2), F2.add(term3, term4))


def verify_elliptic_curve_ag(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a one-point weighted elliptic curve AG stabilizer witness over F_{q^2} (g = 1)."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "elliptic_curve_ag", ELLIPTIC_CURVE_KEYS, allow_embedded_id=_allow_embedded_id
    )
    if q > MAX_WEIGHTED_AG_Q:
        raise ValueError(f"{wid}: elliptic_curve_ag supports q <= {MAX_WEIGHTED_AG_Q}, got q={q}")
    t = _require_int(rec["t"], f"{wid}.t")
    if t < 2 or 2 * t > n or t >= n:
        raise ValueError(f"{wid}: invalid t={t} for n={n} (require 2 <= t <= n//2 and t < n)")
    if k != n - 2 * t:
        raise ValueError(f"{wid}: k={k} != n - 2*t = {n - 2 * t}")
    # For genus g = 1, L(t P_inf) has dim = t (for t >= 2), m_deg = t, d_goppa = t - (2g - 2) = t.
    if d > t:
        raise ValueError(f"{wid}: claimed d={d} exceeds elliptic Goppa bound t={t}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field_ext(p, mod_poly)
    Q = F2.size

    curve = rec["curve"]
    if not isinstance(curve, dict) or set(curve.keys()) != ELLIPTIC_COEFF_KEYS:
        raise ValueError(f"{wid}.curve: must be object with keys {sorted(ELLIPTIC_COEFF_KEYS)}")
    coeffs = {ck: _require_int(curve[ck], f"{wid}.curve.{ck}") for ck in ("a1", "a2", "a3", "a4", "a6")}
    for ck, val in coeffs.items():
        if not (0 <= val < Q):
            raise ValueError(f"{wid}.curve.{ck}={val} out of range [0, {Q})")
    a1, a2, a3, a4, a6 = coeffs["a1"], coeffs["a2"], coeffs["a3"], coeffs["a4"], coeffs["a6"]

    delta_disc = _elliptic_discriminant(F2, a1, a2, a3, a4, a6)
    if delta_disc == 0:
        raise ValueError(f"{wid}: Weierstrass curve is singular (discriminant Delta == 0)")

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
        lhs = F2.add(F2.add(F2.mul(y, y), F2.mul(a1, F2.mul(x, y))), F2.mul(a3, y))
        x2 = F2.mul(x, x)
        rhs = F2.add(F2.add(F2.mul(x2, x), F2.mul(a2, x2)), F2.add(F2.mul(a4, x), a6))
        if lhs != rhs:
            raise ValueError(f"{wid}: pts[{idx}]={[x, y]} not on elliptic curve")
        pt_tuples.append((x, y))

    w_vec: list[int] = []
    for idx, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}: w[{idx}]={wi} is not in F_{q}^*")
        w_vec.append(wi)

    basis_mons = _elliptic_weierstrass_monomials(t)
    assert basis_mons[-1][0] == t
    H: list[list[int]] = [
        [F2.mul(F2.pow(x, i), F2.pow(y, j)) for x, y in pt_tuples]
        for (_, i, j) in basis_mons
    ]
    rk = F2.rank(H)
    if rk != t:
        raise ValueError(f"{wid}: rank(H)={rk} != t={t} over F_{Q}")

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
                    f"{wid}: weighted Hermitian orthogonality failed at ({a}, {b}) (ip={acc})"
                )

    return {
        "id": wid,
        "kind": "elliptic_curve_ag",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "derived": {
            "t": t, "genus": 1, "m_deg": t, "d_goppa": t, "discriminant": delta_disc,
            "pure_certified": True,
        },
    }


# ---------------------------------------------------------------------------
# Kind 8: punctured_hermitian_bch (Rains 1999 Thm 20 Quantum Puncture Code)
# ---------------------------------------------------------------------------

def verify_punctured_hermitian_bch(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a Quantum Puncture Code applied to a Hermitian constacyclic code over F_{q^2}."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "punctured_hermitian_bch", PUNCTURED_HERMITIAN_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    n_orig = _require_int(rec["n_orig"], f"{wid}.n_orig")
    r = _require_int(rec["r"], f"{wid}.r")

    if n_orig < 2 or n > n_orig:
        raise ValueError(f"{wid}: invalid n_orig={n_orig} for n={n}")
    if math.gcd(n_orig, p) != 1:
        raise ValueError(f"{wid}: require gcd(n_orig={n_orig}, p={p}) == 1")
    if r < 1 or (q + 1) % r != 0:
        raise ValueError(f"{wid}: twist order r={r} must divide q + 1 = {q + 1}")

    n_mod = r * n_orig
    Z = _validate_defining_set(
        rec["Z"],
        f"{wid}.Z",
        modulus=n_mod,
        mult=q * q,
        allow_empty=False,
        residue_mod=(r, 1 % r),
    )

    d_orig = _verify_ht_cert(rec["ht"], f"{wid}.ht", zeros=Z, n_len=n_orig, step=r)
    if d > d_orig:
        raise ValueError(f"{wid}: claimed d={d} exceeds original constacyclic bound {d_orig}")

    expected_k = n - 2 * len(Z)
    if expected_k < 0 or k != expected_k:
        raise ValueError(f"{wid}: k={k} != n - 2*|Z| = {expected_k}")

    F, omega = _validate_splitting_field_and_omega(
        wid, p, m, q, n_orig, rec["mod_poly"], rec["omega"]
    )
    support, w_vals = _validate_puncture_support_and_weights(
        wid, F, q, n, n_orig, rec["support"], rec["w_vals"]
    )

    # Exact puncture defining set U_punc = {((a + q*b) mod r*n_orig) // r : a, b in Z}.
    u_punc: set[int] = set()
    z_sorted = sorted(Z)
    for a in z_sorted:
        for b in z_sorted:
            s_ab = (a + q * b) % n_mod
            assert s_ab % r == 0
            u_punc.add(s_ab // r)

    # Since w_j in F_q, w(omega^{q*u}) = w(omega^u)^q, so checking one rep per q-coset suffices.
    reps = _cyclotomic_reps(u_punc, n_orig, q)
    for u in reps:
        acc = 0
        for s_j, w_j in zip(support, w_vals):
            term = F.mul(w_j, F.pow(omega, (u * s_j) % n_orig))
            if term:
                acc = F.add(acc, term)
        if acc != 0:
            raise ValueError(
                f"{wid}: puncture orthogonality failed at u={u} (sum={acc} != 0 in F_{F.size})"
            )

    return {
        "id": wid,
        "kind": "punctured_hermitian_bch",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "derived": {
            "n_orig": n_orig,
            "r": r,
            "d_orig": d_orig,
            "u_punc_size": len(u_punc),
            "reps_checked": len(reps),
            "pure_certified": True,
        },
    }


# ---------------------------------------------------------------------------
# Kind 9: punctured_css_bch (CSS Puncture + char-2 Punctured Steane)
# ---------------------------------------------------------------------------

def verify_punctured_css_bch(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a Quantum Puncture Code applied to CSS cyclic (or char-2 Steane) codes over F_q."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "punctured_css_bch", PUNCTURED_CSS_KEYS, allow_embedded_id=_allow_embedded_id
    )
    n_orig = _require_int(rec["n_orig"], f"{wid}.n_orig")
    steane = _require_bool(rec["steane"], f"{wid}.steane")

    if n_orig < 2 or n > n_orig:
        raise ValueError(f"{wid}: invalid n_orig={n_orig} for n={n}")
    if math.gcd(n_orig, p) != 1:
        raise ValueError(f"{wid}: require gcd(n_orig={n_orig}, p={p}) == 1")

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
        if p != 2:
            raise ValueError(f"{wid}: steane=true requires char p=2 (so all w_j in F_q^* are squares)")
        if not (Z_1 < Z_2) or (len(Z_2) - len(Z_1)) < 2:
            raise ValueError(f"{wid}: steane=true requires Z_1 < Z_2 with |Z_2| - |Z_1| >= 2")
        if expected_k < 2 or k != expected_k:
            raise ValueError(f"{wid}: steane k={k} != n - |Z_1| - |Z_2| = {expected_k} (require >= 2)")
        d_bound = min(d2, _ceil_steane_factor(q, d1))
        u_punc = {(a + b) % n_orig for a in Z_2 for b in Z_2}
    else:
        if expected_k < 0 or k != expected_k:
            raise ValueError(f"{wid}: k={k} != n - |Z_1| - |Z_2| = {expected_k}")
        d_bound = min(d1, d2)
        u_punc = {(a + b) % n_orig for a in Z_1 for b in Z_2}

    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} exceeds verified punctured CSS bound {d_bound}")

    F, omega = _validate_splitting_field_and_omega(
        wid, p, m, q, n_orig, rec["mod_poly"], rec["omega"]
    )
    support, w_vals = _validate_puncture_support_and_weights(
        wid, F, q, n, n_orig, rec["support"], rec["w_vals"]
    )

    reps = _cyclotomic_reps(u_punc, n_orig, q)
    for u in reps:
        acc = 0
        for s_j, w_j in zip(support, w_vals):
            term = F.mul(w_j, F.pow(omega, (u * s_j) % n_orig))
            if term:
                acc = F.add(acc, term)
        if acc != 0:
            raise ValueError(
                f"{wid}: CSS puncture orthogonality failed at u={u} (sum={acc} != 0)"
            )

    if steane:
        # Verify exact full rank of H_2|_S over F so dim(C_1') - dim(C_2') == |Z_2| - |Z_1| >= 2!
        H2_S = [[F.pow(omega, (z * s_j) % n_orig) for s_j in support] for z in sorted(Z_2)]
        rk2 = F.rank(H2_S)
        if rk2 != len(Z_2):
            raise ValueError(
                f"{wid}: steane=true requires rank(H_2|_S)={rk2} == |Z_2|={len(Z_2)}"
            )

    return {
        "id": wid,
        "kind": "punctured_css_bch",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "derived": {
            "n_orig": n_orig,
            "steane": steane,
            "d1": d1,
            "d2": d2,
            "d_bound": d_bound,
            "u_punc_size": len(u_punc),
            "pure_certified": True,
        },
    }


# ---------------------------------------------------------------------------
# Kind 10: catalytic_cx (Symplectic Catalytic Construction X)
# ---------------------------------------------------------------------------

def _verify_aux_part(part: Any, q: int, name: str) -> tuple[int, int, int, bool]:
    """Verify a single non-CX algebraic auxiliary witness with optional pure puncture/shorten."""
    if not isinstance(part, dict):
        raise ValueError(f"{name}: must be a JSON object")
    expected = {"witness", "op", "steps"}
    if set(part.keys()) != expected:
        raise ValueError(f"{name}: keys mismatch: got {sorted(part.keys())}, expected {sorted(expected)}")
    wit = part["witness"]
    if not isinstance(wit, dict) or wit.get("kind") == "catalytic_cx":
        raise ValueError(f"{name}.witness: nested catalytic_cx is forbidden")
    op = part["op"]
    steps = _require_int(part["steps"], f"{name}.steps")
    if op not in ("none", "puncture", "shorten"):
        raise ValueError(f"{name}.op: unsupported op {op!r}")
    if steps < 0 or (op == "none" and steps != 0) or (op != "none" and steps < 1):
        raise ValueError(f"{name}: invalid op={op!r} with steps={steps}")

    res = _verify_algebraic_record_internal(wit, allow_embedded_id=True, allow_cx=False)
    if res["q"] != q:
        raise ValueError(f"{name}: auxiliary alphabet q={res['q']} != primary q={q}")
    na, ka, da, pa = res["n"], res["k"], res["d"], res["pure"]

    if op == "puncture":
        # Pure puncturing: [[n, k, d]]_q pure -> [[n - s, k + s, d - s]]_q pure (requires d - s >= 2).
        if not pa:
            raise ValueError(f"{name}: op='puncture' requires pure auxiliary witness")
        if steps >= na or da - steps < 2:
            raise ValueError(f"{name}: puncture steps={steps} invalid for [[{na},{ka},{da}]]")
        na -= steps
        ka += steps
        da -= steps
        if ka > na or da > _quantum_singleton(na, ka):
            raise ValueError(f"{name}: punctured aux [[{na},{ka},{da}]] invalid")
    elif op == "shorten":
        # Pure shortening (Rains / Grassl): [[n, k, d]]_q pure -> [[n - s, k, d - s]]_q (pure if d - s >= 2).
        if not pa:
            raise ValueError(f"{name}: op='shorten' requires pure auxiliary witness")
        if na - steps < max(1, ka) or da - steps < 2:
            raise ValueError(f"{name}: shorten steps={steps} invalid for [[{na},{ka},{da}]]")
        na -= steps
        da -= steps
    return na, ka, da, pa


def _verify_aux_spec(aux: Any, q: int, e: int, name: str) -> tuple[int, int, int, bool, bool]:
    """Verify catalytic_cx auxiliary code specification.

    Returns ``(n_a, k_a, d_a, aux_pure, is_identity)``.
    """
    if not isinstance(aux, dict):
        raise ValueError(f"{name}: aux must be a JSON object")
    ak = aux.get("aux_kind")
    if ak == "identity":
        if set(aux.keys()) != {"aux_kind", "e"}:
            raise ValueError(f"{name}: identity aux keys must be ['aux_kind', 'e']")
        ae = _require_int(aux["e"], f"{name}.e")
        if ae != e:
            raise ValueError(f"{name}: identity aux e={ae} != required defect e={e}")
        return e, e, 1, True, True

    if ak == "algebraic":
        if set(aux.keys()) != {"aux_kind", "witness", "op", "steps"}:
            raise ValueError(f"{name}: algebraic aux keys mismatch")
        na, ka, da, pa = _verify_aux_part(
            {"witness": aux["witness"], "op": aux["op"], "steps": aux["steps"]},
            q, f"{name}",
        )
        if ka < e:
            raise ValueError(f"{name}: auxiliary k_a={ka} < required defect e={e}")
        return na, ka, da, pa, False

    if ak == "direct_sum":
        if set(aux.keys()) != {"aux_kind", "parts"}:
            raise ValueError(f"{name}: direct_sum aux keys mismatch")
        parts = aux["parts"]
        if not isinstance(parts, list) or not (1 <= len(parts) <= 16):
            raise ValueError(f"{name}.parts: must be a list of 1..16 auxiliary parts")
        tot_n = 0
        tot_k = 0
        min_d = 10**9
        all_pure = True
        for idx, pt in enumerate(parts):
            na, ka, da, pa = _verify_aux_part(pt, q, f"{name}.parts[{idx}]")
            tot_n += na
            tot_k += ka
            min_d = min(min_d, da)
            all_pure = all_pure and pa
        if tot_k < e:
            raise ValueError(f"{name}: direct_sum total k_a={tot_k} < required defect e={e}")
        return tot_n, tot_k, min_d, all_pure, False

    raise ValueError(f"{name}: unsupported aux_kind={ak!r}")


def verify_catalytic_cx(rec: Any) -> dict[str, Any]:
    """Verify a Symplectic Catalytic Construction X stabilizer witness."""
    if not isinstance(rec, dict):
        raise ValueError("catalytic_cx: witness must be a JSON object")
    mode = rec.get("mode")

    if mode == "hermitian_constacyclic":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "catalytic_cx", CATALYTIC_CX_HERMITIAN_KEYS
        )
        n_0 = _require_int(rec["n_0"], f"{wid}.n_0")
        r = _require_int(rec["r"], f"{wid}.r")
        if n_0 < 2 or math.gcd(n_0, p) != 1:
            raise ValueError(f"{wid}: invalid n_0={n_0} for p={p}")
        if r < 1 or (q + 1) % r != 0:
            raise ValueError(f"{wid}: r={r} must divide q + 1 = {q + 1}")
        n_mod = r * n_0
        Z_0 = _validate_defining_set(
            rec["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=q * q,
            allow_empty=False, residue_mod=(r, 1 % r),
        )
        neg_qZ0 = {(-q * z) % n_mod for z in Z_0}
        S_ov = Z_0 & neg_qZ0
        e = len(S_ov)
        if e < 1:
            raise ValueError(f"{wid}: catalytic_cx requires defect e = |Z_0 cap (-q*Z_0)| >= 1")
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
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "catalytic_cx", CATALYTIC_CX_CSS_KEYS
        )
        n_0 = _require_int(rec["n_0"], f"{wid}.n_0")
        if n_0 < 2 or math.gcd(n_0, p) != 1:
            raise ValueError(f"{wid}: invalid n_0={n_0} for p={p}")
        Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n_0, mult=q, allow_empty=False)
        Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n_0, mult=q, allow_empty=False)
        neg_Z2 = {(-z) % n_0 for z in Z_2}
        neg_Z1 = {(-z) % n_0 for z in Z_1}
        S_ov = Z_1 & neg_Z2
        e = len(S_ov)
        if e < 1:
            raise ValueError(f"{wid}: catalytic_cx requires defect e = |Z_1 cap (-Z_2)| >= 1")
        Z1_clean = Z_1 - neg_Z2
        Z2_clean = Z_2 - neg_Z1

        d1 = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n_0, step=1)
        d2 = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n_0, step=1)
        d0 = min(d1, d2)

        if not Z1_clean:
            if rec["ht1_clean"] is not None:
                raise ValueError(f"{wid}: ht1_clean must be null when Z1_clean is empty")
            d1_c = 1
        else:
            d1_c = _verify_ht_cert(rec["ht1_clean"], f"{wid}.ht1_clean", zeros=Z1_clean, n_len=n_0, step=1)
        if not Z2_clean:
            if rec["ht2_clean"] is not None:
                raise ValueError(f"{wid}: ht2_clean must be null when Z2_clean is empty")
            d2_c = 1
        else:
            d2_c = _verify_ht_cert(rec["ht2_clean"], f"{wid}.ht2_clean", zeros=Z2_clean, n_len=n_0, step=1)
        d_clean = min(d1_c, d2_c)
        expected_k = n_0 - len(Z_1) - len(Z_2) + e
    else:
        raise ValueError(f"catalytic_cx: unsupported mode {mode!r}")

    n_a, k_a, d_a, aux_pure, is_identity = _verify_aux_spec(rec["aux"], q, e, f"{wid}.aux")
    if n != n_0 + n_a:
        raise ValueError(f"{wid}: n={n} != n_0 + n_a = {n_0} + {n_a}")
    if expected_k < 0 or k != expected_k:
        raise ValueError(f"{wid}: k={k} != expected {expected_k}")

    if is_identity:
        d_bound = min(d0, d_clean + 1)
        pure_cert = True
    elif k >= 1 and not pure:
        # Symplectic Catalytic CX for K >= 1: (0 | y_0) in S_A' are degenerate stabilizers,
        # so every logical operator in P \ P^{perp_s} has weight >= min(d0, d_clean + d_a).
        d_bound = min(d0, d_clean + d_a)
        pure_cert = False
    else:
        # For k == 0 or pure == True, nonzero stabilizers (0 | y_0) in S_A' <= S_A^{perp_s}
        # must also have weight >= d, certified conservatively when aux is pure with d_a >= d.
        if not aux_pure:
            raise ValueError(f"{wid}: pure/k=0 catalytic_cx requires pure auxiliary code")
        d_bound = min(d0, d_a)
        pure_cert = True

    if d > d_bound:
        raise ValueError(
            f"{wid}: claimed d={d} exceeds catalytic_cx bound {d_bound} "
            f"(d0={d0}, d_clean={d_clean}, d_a={d_a}, pure={pure}, is_identity={is_identity})"
        )

    return {
        "id": wid,
        "kind": "catalytic_cx",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "derived": {
            "mode": mode, "n_0": n_0, "e": e, "n_a": n_a, "k_a": k_a, "d_a": d_a,
            "d0": d0, "d_clean": d_clean, "d_bound": d_bound,
            "pure_certified": pure_cert,
        },
    }


# ---------------------------------------------------------------------------
# Kind 11: plotkin_nested_cyclic (Twisted Hermitian Plotkin, ALL prime powers q)
# ---------------------------------------------------------------------------

def verify_plotkin_nested_cyclic(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify Twisted Hermitian Plotkin P_alpha = {(u | alpha*u + v) : u in C_1, v in C_2}.

    For ANY prime power q, norm surjectivity F_{q^2}^* -> F_q^* guarantees alpha in F_{q^2}^*
    with alpha^{q+1} = -1, giving P_alpha^{perp_H} <= P_alpha iff C_1^{perp_H} <= C_2 <= C_1
    iff Z_1 <= Z_2 and Z_2 cap (-q*Z_1) == empty.
    """
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "plotkin_nested_cyclic", PLOTKIN_NESTED_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    n_base = _require_int(rec["n_base"], f"{wid}.n_base")
    r = _require_int(rec["r"], f"{wid}.r")

    if n_base < 2 or n != 2 * n_base:
        raise ValueError(f"{wid}: require n_base >= 2 and n == 2*n_base, got n={n}, n_base={n_base}")
    if math.gcd(n_base, p) != 1:
        raise ValueError(f"{wid}: require gcd(n_base={n_base}, p={p}) == 1")
    if r < 1 or (q + 1) % r != 0:
        raise ValueError(f"{wid}: r={r} must divide q + 1 = {q + 1}")

    n_mod = r * n_base
    Z_1 = _validate_defining_set(
        rec["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q * q,
        allow_empty=False, residue_mod=(r, 1 % r),
    )
    Z_2 = _validate_defining_set(
        rec["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=q * q,
        allow_empty=False, residue_mod=(r, 1 % r),
    )

    if not (Z_1 <= Z_2):
        raise ValueError(f"{wid}: require Z_1 <= Z_2 (C_2 <= C_1)")
    neg_qZ1 = {(-q * z) % n_mod for z in Z_1}
    overlap = sorted(Z_2 & neg_qZ1)
    if overlap:
        raise ValueError(
            f"{wid}: Hermitian Plotkin condition Z_2 cap (-q*Z_1) == empty violated at {overlap[:5]}"
        )

    expected_k = 2 * n_base - 2 * len(Z_1) - 2 * len(Z_2)
    if expected_k < 0 or k != expected_k:
        raise ValueError(
            f"{wid}: k={k} != 2*n_base - 2*|Z_1| - 2*|Z_2| = {expected_k}"
        )

    d1 = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n_base, step=r)
    d2 = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n_base, step=r)
    d_bound = min(2 * d1, d2)
    if d > d_bound:
        raise ValueError(
            f"{wid}: claimed d={d} exceeds Plotkin bound min(2*d1={2 * d1}, d2={d2})={d_bound}"
        )

    return {
        "id": wid,
        "kind": "plotkin_nested_cyclic",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "derived": {
            "n_base": n_base, "r": r, "d1": d1, "d2": d2, "d_bound": d_bound,
            "pure_certified": True,
        },
    }


# ---------------------------------------------------------------------------
# Kind 12: qr_extended_selfdual
# ---------------------------------------------------------------------------

def verify_qr_extended_selfdual(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify an extended Quadratic Residue self-dual stabilizer code (q = 2, k = 0, pure)."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "qr_extended_selfdual", QR_EXT_SELFDUAL_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    mode = rec["mode"]
    n_0 = _require_int(rec["n_0"], f"{wid}.n_0")
    if q != 2:
        raise ValueError(f"{wid}: qr_extended_selfdual currently supports q=2, got q={q}")
    if k != 0 or not pure:
        raise ValueError(f"{wid}: qr_extended_selfdual requires k=0 and pure=true")
    if n != n_0 + 1 or n_0 < 5 or n_0 > 10**7:
        raise ValueError(f"{wid}: require 5 <= n_0 <= 10^7 and n == n_0 + 1, got n_0={n_0}, n={n}")

    if mode == "binary_ext_qr":
        if n_0 % 8 != 7:
            raise ValueError(f"{wid}: binary_ext_qr requires prime n_0 == 7 mod 8, got {n_0}")
        if not _is_prime(n_0):
            raise ValueError(f"{wid}: binary_ext_qr requires prime n_0, got composite {n_0}")
        # By Gleason-Prange (PSL_2(n_0) transitivity on all n_0 + 1 coordinates), puncturing a
        # minimum-weight codeword of the extended binary QR code gives an odd-weight codeword
        # w_odd = w_ext - 1 satisfying w_odd^2 - w_odd + 1 >= n_0 (since -1 is a QNR mod n_0).
        # Doubly-even self-duality enforces 4 | w_ext.
        w_odd = 1
        while w_odd * w_odd - w_odd + 1 < n_0:
            w_odd += 2
        d_bound = ((w_odd + 1 + 3) // 4) * 4
    elif mode == "f4_hermitian_ext_qr":
        if n_0 % 8 != 5:
            raise ValueError(f"{wid}: f4_hermitian_ext_qr requires prime n_0 == 5 mod 8, got {n_0}")
        if not _is_prime(n_0):
            raise ValueError(f"{wid}: f4_hermitian_ext_qr requires prime n_0, got composite {n_0}")
        # Over F_4, n_0 == 5 mod 8 satisfies (-2/n_0) = -1, so -2Q = N and the extended QR code
        # is Hermitian self-dual (all weights even, 2 | w_ext) with PSL_2(n_0) monomial transitivity.
        # Since (-1/n_0) = +1, the exact square-root bound on odd-like codewords is w_odd^2 >= n_0.
        w_odd = 1
        while w_odd * w_odd < n_0:
            w_odd += 2
        d_bound = w_odd + 1
    else:
        raise ValueError(f"{wid}: unsupported mode {mode!r}")

    if d > d_bound:
        raise ValueError(
            f"{wid}: claimed d={d} exceeds exact extended QR square-root bound {d_bound} "
            f"(n_0={n_0}, w_odd>={w_odd})"
        )

    return {
        "id": wid,
        "kind": "qr_extended_selfdual",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "derived": {
            "mode": mode, "n_0": n_0, "w_odd_lb": w_odd, "d_bound": d_bound,
            "pure_certified": True,
        },
    }


# ---------------------------------------------------------------------------
# Unified dispatch & JSONL verification
# ---------------------------------------------------------------------------

def _verify_algebraic_record_internal(
    rec: Any,
    *,
    allow_embedded_id: bool = False,
    allow_cx: bool = True,
) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError(f"Algebraic witness must be a JSON object, got {type(rec).__name__}")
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
    if kind == "catalytic_cx":
        if not allow_cx:
            raise ValueError("Nested catalytic_cx is forbidden")
        return verify_catalytic_cx(rec)
    if kind == "plotkin_nested_cyclic":
        return verify_plotkin_nested_cyclic(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "qr_extended_selfdual":
        return verify_qr_extended_selfdual(rec, _allow_embedded_id=allow_embedded_id)
    raise ValueError(
        f"Unsupported algebraic witness kind {kind!r}; expected one of {sorted(ALGEBRAIC_KINDS)}"
    )


def verify_algebraic_record(rec: Any) -> dict[str, Any]:
    """Verify any supported algebraic stabilizer witness record fail-closed."""
    return _verify_algebraic_record_internal(rec, allow_embedded_id=False, allow_cx=True)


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
        description="Verify algebraic quantum stabilizer witness JSON / JSONL payloads (v2).",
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
