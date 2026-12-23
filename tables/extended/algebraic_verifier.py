#!/usr/bin/env python3
"""Standalone pure-Python-stdlib fail-closed verifier for algebraic quantum stabilizer witnesses.

Zero external packages, zero local imports, zero trust in witness discovery.
Supports eighteen textbook-sound additive-stabilizer algebraic families plus
Hartmann-Tzeng / BCH, Roos, van Lint-Wilson shifting decision-tree, and Feng-Rao
order bounds:

  1. ``css_cyclic_bch``:
       Symmetric or asymmetric CSS cyclic codes over F_q (gcd(n_cyc, p) == 1) with
       Hartmann-Tzeng / BCH, Roos, or van Lint-Wilson bounds, plus exact binary
       overall-parity extension (q == 2, 0 not in Z_1, 0 not in Z_2).
  2. ``css_constacyclic_bch``:
       Symmetric or asymmetric CSS lambda-constacyclic codes over F_q of length
       n_cyc (gcd(n_cyc, p) == 1, twist order r | (q - 1), Z_1 subset {z == 1 mod r},
       Z_2 subset {z == -1 mod r}, Z_1 cap (-Z_2) == empty) with HT / BCH, Roos,
       or VLW bounds.
  3. ``hermitian_constacyclic_bch``:
       Hermitian dual-containing lambda-constacyclic codes over F_{q^2} of length n
       (gcd(n, p) == 1, twist order r | (q + 1)) with HT / BCH, Roos, or VLW bounds.
  4. ``steane_enlargement_cyclic``:
       Hamada (2008) / Steane (1999) exact q-ary Steane enlargement from nested cyclic
       codes C_2^perp <= C_2 < C_1 (Z_1 < Z_2, |Z_2| - |Z_1| >= 2, Z_2 cap (-Z_2) == empty)
       with HT / BCH, Roos, or VLW bounds and exact factor ceil(((q + 1) / q) * d_1).
  5. ``reed_muller_css``:
       Symmetric or asymmetric q-ary Generalized Quantum Reed-Muller CSS codes
       QRM_q(r1, r2, s) of length n = q^s with exact dimension and Kasami-Lin-Peterson
       minimum distance.
  6. ``hermitian_curve_ag``:
       One-point Hermitian curve AG codes over F_{q^2} (y^q + y = x^{q+1}, genus
       g = q(q - 1)/2) in ``full_unweighted`` and ``weighted_points`` submodes with
       exact Feng-Rao order bound (>= Goppa bound).
  7. ``quantum_mds_grs``:
       Pure Quantum MDS Generalized Reed-Solomon codes (euclidean_affine,
       euclidean_projective_odd, hermitian_full, hermitian_norm_cosets,
       hermitian_weighted, frobenius_pfaffian for composite q = p^m, and parity_d2).
  8. ``elliptic_curve_ag``:
       One-point weighted elliptic curve AG codes over F_{q^2} (genus g = 1, exact
       smooth Weierstrass discriminant Delta != 0, Goppa distance d >= t, pure).
  9. ``punctured_hermitian_bch``:
       Quantum Puncture Code (Rains 1999 Thm 20) applied to Hermitian constacyclic
       codes over F_{q^2}, verified via exact F_q puncture-code root vanishing over
       splitting field F_{q^s} (zero distance loss, pure).
 10. ``punctured_css_bch``:
       Quantum Puncture Code applied to CSS cyclic codes (and characteristic-2
       punctured Steane enlargement) over F_q, verified via exact F_q root vanishing.
 11. ``catalytic_cx``:
       Symplectic Catalytic Construction X (Lisonek-Singh 2014 / Brun-Devetak-Hsieh)
       on Hermitian constacyclic or CSS cyclic codes with self-contained auxiliary
       quantum code (identity, embedded depth-1 algebraic witness with optional pure
       puncture/shorten, or direct sum of algebraic witnesses).
 12. ``plotkin_nested_cyclic``:
       Twisted Hermitian (u | alpha*u + v) Plotkin doubling (alpha^{q+1} = -1, works
       for ALL prime powers q) on nested constacyclic codes C_1^{perp_H} <= C_2 <= C_1.
 13. ``qr_extended_selfdual``:
       Exact binary doubly-even extended Quadratic Residue codes (n_0 = 7 mod 8 prime)
       and F_4 Hermitian self-dual extended QR codes (n_0 = 5 mod 8 prime, -2Q = N) via
       Gleason-Prange PSL_2(n_0) transitivity + square-root bound.
 14. ``one_point_ag``:
       Smooth Artin-Schreier (L(y) = f(x)) and Kummer (y^a = f(x)) one-point AG codes
       with exact smoothness (squarefree f), weighted Hermitian orthogonality over
       F_{q^2} or weighted Euclidean CSS orthogonality over F_q (``kummer_css``,
       ``artin_schreier_css``), and exact Feng-Rao order bound.
 15. ``extended_qr_self_dual``:
       General-q extended Quadratic Residue self-dual codes (k == 0, pure == True):
       arbitrary prime-power q Hermitian ((-q/ell) == -1), binary doubly-even CSS
       (ell == 7 mod 8), and ternary self-dual CSS (ell == 11 mod 12), with optional
       cyclic HT / Roos / VLW lift, Gleason-Prange +1, and exact weight divisibility.
 16. ``construction_x_cyclic``:
       Quantum Construction X and orthogonal-split 2-auxiliary Construction X3 on
       Hermitian constacyclic and CSS cyclic codes with inline verified auxiliary
       codes (depth <= 2) and exact degenerate purity tracking.
 17. ``plotkin_cyclic``:
       Quantum Plotkin doubling ((u | u + v) in char 2, (u + v | u - v) in odd char)
       for both Hermitian constacyclic and CSS cyclic codes.
 18. ``gen_concat_cyclic``:
       Two-level generalized quantum concatenation on nested Hermitian constacyclic
       or CSS cyclic inner chains Q_0 > Q_1 with inline verified outer codes and
       exact degenerate purity tracking.
"""

from __future__ import annotations

import argparse
import functools
import heapq
import json
import math
from pathlib import Path
import re
import sys
from typing import Any

ALGEBRAIC_KINDS: frozenset[str] = frozenset({
    "css_cyclic_bch",
    "css_constacyclic_bch",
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
    "one_point_ag",
    "extended_qr_self_dual",
    "construction_x_cyclic",
    "plotkin_cyclic",
    "gen_concat_cyclic",
})

ALGEBRAIC_ID_RE = re.compile(r"^a-[0-9]{4,}$")

HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})
HT_TYPED_CERT_KEYS: frozenset[str] = frozenset({"bound", "z0", "c1", "c2", "delta", "s"})
ROOS_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "J"})
ROOS_TYPED_CERT_KEYS: frozenset[str] = frozenset({"bound", "z0", "c1", "c2", "delta", "b_list"})
ROOS_TYPED_J_CERT_KEYS: frozenset[str] = frozenset({"bound", "z0", "c1", "c2", "delta", "J"})
VLW_CERT_KEYS: frozenset[str] = frozenset({"bound", "d_target", "tree"})

VLW_SHIFT_KEYS: frozenset[str] = frozenset({"op", "c", "next"})
VLW_BRANCH_KEYS: frozenset[str] = frozenset({"op", "a", "nz", "z"})
VLW_LEAF_SIMPLE_KEYS: frozenset[str] = frozenset({"op", "reason"})
VLW_LEAF_CERT_KEYS: frozenset[str] = frozenset({"op", "reason", "cert"})

MAX_VLW_NODES = 4096
MAX_VLW_DEPTH = 128
MAX_NESTED_AUX_DEPTH = 2

CSS_CYCLIC_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "n_cyc", "extended", "Z_1", "Z_2", "ht1", "ht2",
})

CSS_CONSTACYCLIC_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "r", "Z_1", "Z_2", "ht1", "ht2",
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

QMDS_FROB_PFAFFIAN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "pts", "c",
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

ONE_POINT_AG_AS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "L_coeffs", "f_coeffs", "pts", "w",
})

ONE_POINT_AG_KUMMER_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "a", "f_coeffs", "pts", "w",
})

EXTENDED_QR_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "ell", "cyc_cert",
})

CONSTRUCTION_X_HERMITIAN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "n_cyc", "r", "Z", "cert_z", "cert_big", "aux",
})

CONSTRUCTION_X3_HERMITIAN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "n_cyc", "r", "Z", "E_a",
    "cert_z", "cert_no_a", "cert_no_b", "cert_big", "aux_a", "aux_b",
})

CONSTRUCTION_X_CSS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "n_cyc", "Z_1", "Z_2",
    "cert_1", "cert_2", "cert_1_big", "cert_2_big", "aux",
})

CONSTRUCTION_X3_CSS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "n_cyc", "Z_1", "Z_2", "E_a",
    "cert_1", "cert_2",
    "cert_1_no_a", "cert_1_no_b", "cert_1_big",
    "cert_2_no_a", "cert_2_no_b", "cert_2_big",
    "aux_a", "aux_b",
})

PLOTKIN_HERMITIAN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "n_cyc", "r", "Z_1", "Z_2", "cert_1", "cert_2",
})

PLOTKIN_CSS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "n_cyc", "Z_1", "Z_2", "W_1", "W_2",
    "cert_z1", "cert_z2", "cert_w1", "cert_w2",
})

GEN_CONCAT_HERMITIAN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "n_in", "r", "Z_0", "Z_1", "cert_0", "cert_1", "outer_1", "outer_2",
})

GEN_CONCAT_CSS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "submode", "q", "p", "m", "n", "k", "d", "pure",
    "n_in", "Z_0", "Z_1", "W_0", "W_1",
    "cert_z0", "cert_z1", "cert_w0", "cert_w1", "outer_1", "outer_2",
})

MAX_WEIGHTED_AG_Q = 64  # Q = q^2 <= 4096 for fast exact finite-field verification
MAX_FIELD_EXT_SIZE = 16384  # Splitting field F_{q^s} cap for puncture verification
MAX_AG_CURVE_A = 64
MAX_AG_CURVE_B = 128
MAX_AG_MATRIX_ENTRIES = 2_000_000  # t * n cap for weighted AG matrix rank & orthogonality
MAX_AG_WEIERSTRASS_T = 4096  # t cap for Weierstrass semigroup / Feng-Rao evaluation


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


def _verify_ht_only_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int = 1,
) -> int:
    """Verify an exact Hartmann-Tzeng / BCH lower bound certificate on ``zeros``."""
    if not isinstance(cert, dict):
        raise ValueError(f"{name}: HT certificate must be a JSON object")
    keys = set(cert.keys())
    if "bound" in keys:
        if cert.get("bound") != "ht" or keys != HT_TYPED_CERT_KEYS:
            raise ValueError(
                f"{name}: typed HT certificate keys mismatch: got {sorted(keys)}, "
                f"expected {sorted(HT_TYPED_CERT_KEYS)} with bound='ht'"
            )
    elif keys != HT_CERT_KEYS:
        raise ValueError(
            f"{name}: HT certificate keys mismatch: got {sorted(keys)}, "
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
            f"{name}: HT bound delta+s={bound} exceeds cap "
            f"min(n_len={n_len}, |Z|+1={len(zeros) + 1})"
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


def _verify_roos_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int = 1,
) -> int:
    """Verify an exact Roos (1983) lower bound certificate on defining set ``zeros``.

    Accepts either:
      - untyped ``{"z0", "c1", "c2", "delta", "J"}`` (requires ``len(J) >= 2``),
      - typed ``{"bound": "roos", "z0", "c1", "c2", "delta", "b_list"}``, or
      - typed ``{"bound": "roos", "z0", "c1", "c2", "delta", "J"}``.
    """
    if not isinstance(cert, dict):
        raise ValueError(f"{name}: Roos certificate must be a JSON object")
    keys = set(cert.keys())
    if keys == ROOS_CERT_KEYS:
        list_key = "J"
        min_len = 2
    elif cert.get("bound") == "roos" and keys == ROOS_TYPED_CERT_KEYS:
        list_key = "b_list"
        min_len = 1
    elif cert.get("bound") == "roos" and keys == ROOS_TYPED_J_CERT_KEYS:
        list_key = "J"
        min_len = 2
    else:
        raise ValueError(
            f"{name}: Roos certificate keys mismatch: got {sorted(keys)}"
        )
    if not zeros:
        raise ValueError(f"{name}: cannot certify Roos distance >= 2 on empty defining set")
    if n_len < 2 or step < 1:
        raise ValueError(f"{name}: invalid Roos length n_len={n_len}, step={step}")

    n_mod = step * n_len
    z0 = _require_int(cert["z0"], f"{name}.z0")
    c1 = _require_int(cert["c1"], f"{name}.c1")
    c2 = _require_int(cert["c2"], f"{name}.c2")
    delta = _require_int(cert["delta"], f"{name}.delta")
    raw_b = cert[list_key]

    if not (0 <= z0 < n_mod):
        raise ValueError(f"{name}.z0={z0} out of range [0, {n_mod})")
    if z0 % step != 1 % step:
        raise ValueError(f"{name}.z0={z0} violates z0 % {step} == {1 % step}")
    if not (1 <= c1 < n_len) or math.gcd(c1, n_len) != 1:
        raise ValueError(f"{name}.c1={c1} must satisfy 1 <= c1 < {n_len} and gcd(c1, {n_len}) == 1")
    if not (1 <= c2 < n_len) or math.gcd(c2, n_len) != 1:
        raise ValueError(f"{name}.c2={c2} must satisfy 1 <= c2 < {n_len} and gcd(c2, {n_len}) == 1")
    if delta < 2:
        raise ValueError(f"{name}: Roos requires delta >= 2, got {delta}")
    if not isinstance(raw_b, list) or len(raw_b) < min_len:
        raise ValueError(f"{name}.{list_key}: must be a list of >= {min_len} strictly increasing ints")

    b_list: list[int] = []
    for idx, val in enumerate(raw_b):
        bv = _require_int(val, f"{name}.{list_key}[{idx}]")
        if not (0 <= bv < n_len):
            raise ValueError(f"{name}.{list_key}[{idx}]={bv} out of range [0, {n_len})")
        if idx == 0 and bv != 0:
            raise ValueError(f"{name}.{list_key}[0] must be 0, got {bv}")
        if idx > 0 and bv <= b_list[-1]:
            raise ValueError(
                f"{name}.{list_key} must be strictly increasing (got {b_list[-1]} then {bv})"
            )
        b_list.append(bv)

    s = len(b_list) - 1
    if b_list[-1] > s + delta - 2:
        raise ValueError(
            f"{name}: Roos gap condition violated: {list_key}[-1]={b_list[-1]} > s + delta - 2 = {s + delta - 2}"
        )
    bound = delta + s
    if bound > n_len or bound > len(zeros) + 1:
        raise ValueError(
            f"{name}: Roos bound delta+s={bound} exceeds cap "
            f"min(n_len={n_len}, |Z|+1={len(zeros) + 1})"
        )

    for bv in b_list:
        base_b = (z0 + bv * c2 * step) % n_mod
        for i in range(delta - 1):
            idx = (base_b + i * c1 * step) % n_mod
            if idx not in zeros:
                raise ValueError(
                    f"{name}: Roos root missing at (i={i}, b={bv}): "
                    f"({z0} + ({i}*{c1} + {bv}*{c2})*{step}) mod {n_mod} = {idx} not in defining set"
                )
    return bound


def _verify_vlw_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int,
    mult: int,
) -> int:
    """Verify an exact van Lint-Wilson (1986) shifting decision-tree lower bound.

    Certifies that EVERY nonzero codeword c in C(zeros) over F_Q (Q == mult) has
    weight >= d_target. Every internal branch splits on whether c vanishes at
    zeta^{z(a)}:
      - ``nz`` branch: requires I_cur <= J(Z_cur) and a not in J(Z_cur); extends I_cur | {a}.
      - ``z`` branch: adds the full Q-cyclotomic coset of z(a) mod (step*n_len) to Z_cur.
    """
    if not isinstance(cert, dict) or set(cert.keys()) != VLW_CERT_KEYS or cert.get("bound") != "vlw":
        raise ValueError(
            f"{name}: VLW certificate keys mismatch: expected {sorted(VLW_CERT_KEYS)} with bound='vlw'"
        )
    if not zeros:
        raise ValueError(f"{name}: cannot certify VLW distance >= 2 on empty defining set")
    if n_len < 2 or step < 1 or mult < 2:
        raise ValueError(f"{name}: invalid VLW parameters n_len={n_len}, step={step}, mult={mult}")

    d_target = _require_int(cert["d_target"], f"{name}.d_target")
    if not (2 <= d_target <= min(n_len, len(zeros) + 1)):
        raise ValueError(
            f"{name}.d_target={d_target} out of range [2, {min(n_len, len(zeros) + 1)}]"
        )

    n_mod = step * n_len

    def z_of_j(j_idx: int) -> int:
        return j_idx if step == 1 else (1 + step * j_idx)

    def j_of_z(z_val: int) -> int:
        if step == 1:
            return z_val
        if z_val % step != 1:
            raise ValueError(f"{name}: root {z_val} violates z % {step} == 1")
        return (z_val - 1) // step

    def coset_of_j(a_idx: int) -> tuple[frozenset[int], frozenset[int]]:
        z_start = z_of_j(a_idx)
        z_orb: set[int] = set()
        j_orb: set[int] = set()
        cur = z_start
        while cur not in z_orb:
            if cur % step != 1 % step:
                raise ValueError(
                    f"{name}: cyclotomic coset of {z_start} under *{mult} mod {n_mod} "
                    f"left residue class 1 mod {step} at {cur}"
                )
            z_orb.add(cur)
            j_orb.add(j_of_z(cur))
            cur = (cur * mult) % n_mod
        return frozenset(z_orb), frozenset(j_orb)

    init_z = frozenset(zeros)
    init_j = frozenset(j_of_z(z) for z in zeros)
    node_budget = [0]

    def walk(
        node: Any,
        z_cur: frozenset[int],
        j_cur: frozenset[int],
        i_cur: frozenset[int],
        depth: int,
        path: str,
    ) -> None:
        node_budget[0] += 1
        if node_budget[0] > MAX_VLW_NODES:
            raise ValueError(f"{name}: VLW tree exceeds node cap {MAX_VLW_NODES}")
        if depth > MAX_VLW_DEPTH:
            raise ValueError(f"{name}: VLW tree exceeds depth cap {MAX_VLW_DEPTH}")
        if not isinstance(node, dict):
            raise ValueError(f"{path}: VLW node must be a JSON object")

        op = node.get("op")
        nkeys = set(node.keys())
        if op == "shift":
            if nkeys != VLW_SHIFT_KEYS:
                raise ValueError(f"{path}: shift node keys mismatch: {sorted(nkeys)}")
            c = _require_int(node["c"], f"{path}.c")
            if not (0 <= c < n_len):
                raise ValueError(f"{path}.c={c} out of range [0, {n_len})")
            i_next = frozenset((x + c) % n_len for x in i_cur)
            walk(node["next"], z_cur, j_cur, i_next, depth + 1, f"{path}.next")
            return

        if op == "branch":
            if nkeys != VLW_BRANCH_KEYS:
                raise ValueError(f"{path}: branch node keys mismatch: {sorted(nkeys)}")
            a = _require_int(node["a"], f"{path}.a")
            if not (0 <= a < n_len):
                raise ValueError(f"{path}.a={a} out of range [0, {n_len})")
            if not i_cur.issubset(j_cur):
                diff = sorted(i_cur - j_cur)[:5]
                raise ValueError(
                    f"{path}: VLW extension requires I_cur <= J(Z_cur), violated at {diff}"
                )
            if a in j_cur:
                raise ValueError(f"{path}: branch point a={a} already in J(Z_cur)")
            walk(node["nz"], z_cur, j_cur, i_cur | {a}, depth + 1, f"{path}.nz")
            z_add, j_add = coset_of_j(a)
            walk(node["z"], z_cur | z_add, j_cur | j_add, i_cur, depth + 1, f"{path}.z")
            return

        if op == "leaf":
            reason = node.get("reason")
            if reason == "indep":
                if nkeys != VLW_LEAF_SIMPLE_KEYS:
                    raise ValueError(f"{path}: indep leaf keys mismatch: {sorted(nkeys)}")
                if len(i_cur) < d_target:
                    raise ValueError(
                        f"{path}: indep leaf has |I_cur|={len(i_cur)} < d_target={d_target}"
                    )
                return
            if reason == "all_zeros":
                if nkeys != VLW_LEAF_SIMPLE_KEYS:
                    raise ValueError(f"{path}: all_zeros leaf keys mismatch: {sorted(nkeys)}")
                if len(z_cur) != n_len:
                    raise ValueError(
                        f"{path}: all_zeros leaf requires |Z_cur| == {n_len}, got {len(z_cur)}"
                    )
                return
            if reason in ("ht", "roos"):
                if nkeys != VLW_LEAF_CERT_KEYS:
                    raise ValueError(f"{path}: {reason} leaf keys mismatch: {sorted(nkeys)}")
                if len(z_cur) >= n_len:
                    raise ValueError(f"{path}: {reason} leaf cannot run on full zero set (use all_zeros)")
                z_set = set(z_cur)
                if reason == "ht":
                    leaf_d = _verify_ht_only_cert(node["cert"], f"{path}.cert", zeros=z_set, n_len=n_len, step=step)
                else:
                    leaf_d = _verify_roos_cert(node["cert"], f"{path}.cert", zeros=z_set, n_len=n_len, step=step)
                if leaf_d < d_target:
                    raise ValueError(
                        f"{path}: {reason} leaf certifies {leaf_d} < d_target={d_target}"
                    )
                return
            raise ValueError(f"{path}: unsupported VLW leaf reason {reason!r}")

        raise ValueError(f"{path}: unsupported VLW node op {op!r}")

    walk(cert["tree"], init_z, init_j, frozenset(), 0, f"{name}.tree")
    return d_target


def _verify_ht_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int = 1,
    mult: int | None = None,
) -> int:
    """Verify an exact Hartmann-Tzeng / BCH, Roos, or van Lint-Wilson bound certificate."""
    if not isinstance(cert, dict):
        raise ValueError(f"{name}: distance certificate must be a JSON object")
    btype = cert.get("bound")
    keys = set(cert.keys())
    if btype == "vlw":
        if mult is None:
            raise ValueError(f"{name}: VLW certificate requires Frobenius multiplier mult")
        return _verify_vlw_cert(cert, name, zeros=zeros, n_len=n_len, step=step, mult=mult)
    if btype == "roos" or (btype is None and keys == ROOS_CERT_KEYS):
        return _verify_roos_cert(cert, name, zeros=zeros, n_len=n_len, step=step)
    if btype == "ht" or (btype is None and keys == HT_CERT_KEYS):
        return _verify_ht_only_cert(cert, name, zeros=zeros, n_len=n_len, step=step)
    raise ValueError(
        f"{name}: unsupported cyclic bound certificate keys {sorted(keys)} (bound={btype!r})"
    )


def _verify_cyclic_bound_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int,
    mult: int,
) -> int:
    """Dispatch cyclic/constacyclic defining-set bound verifier (HT/BCH, Roos, or VLW)."""
    return _verify_ht_cert(cert, name, zeros=zeros, n_len=n_len, step=step, mult=mult)


def _verify_optional_cyclic_bound(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int,
    mult: int,
) -> int:
    """Verify an optional cyclic bound certificate.

    - When ``zeros`` is empty, ``cert`` MUST be null (non-null is rejected) and the bound is 1.
    - When ``zeros`` is non-empty, ``cert`` may be null to explicitly opt for the conservative
      trivial lower bound 1 (which can only weaken a construction bound), or a valid HT/Roos/VLW
      certificate certifying a distance bound >= 2.
    """
    if not zeros:
        if cert is not None:
            raise ValueError(f"{name}: certificate must be null when defining set is empty")
        return 1
    if cert is None:
        return 1
    return _verify_cyclic_bound_cert(cert, name, zeros=zeros, n_len=n_len, step=step, mult=mult)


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

    def poly_eval(self, coeffs: list[int], x: int) -> int:
        acc = 0
        for c in reversed(coeffs):
            acc = self.add(self.mul(acc, x), c)
        return acc

    def poly_is_squarefree(self, coeffs: list[int]) -> bool:
        """Exact test gcd(f, f') == 1 in F_Q[x] for non-constant polynomial ``coeffs``."""
        def trim(v: list[int]) -> list[int]:
            out = list(v)
            while len(out) > 1 and out[-1] == 0:
                out.pop()
            return out

        f = trim(coeffs)
        if len(f) <= 1:
            return False
        df: list[int] = []
        for i in range(1, len(f)):
            c_mod_p = i % self.p
            if c_mod_p == 0 or f[i] == 0:
                df.append(0)
            else:
                df.append(self.mul(c_mod_p, f[i]))
        df = trim(df)
        if len(df) == 1 and df[0] == 0:
            return False

        x_p, y_p = f, df
        while not (len(y_p) == 1 and y_p[0] == 0):
            rem = list(x_p)
            dy = len(y_p) - 1
            lead_inv = self.inv(y_p[-1])
            while len(rem) - 1 >= dy and not (len(rem) == 1 and rem[0] == 0):
                shift = len(rem) - 1 - dy
                coef = self.mul(rem[-1], lead_inv)
                for j in range(dy + 1):
                    if y_p[j]:
                        rem[shift + j] = self.sub(rem[shift + j], self.mul(coef, y_p[j]))
                rem = trim(rem)
            x_p, y_p = y_p, rem
        return len(x_p) == 1 and x_p[0] != 0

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

    d1_ht = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n_cyc, step=1, mult=q)
    d2_ht = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n_cyc, step=1, mult=q)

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

    d_ht = _verify_ht_cert(rec["ht"], f"{wid}.ht", zeros=Z, n_len=n, step=r, mult=q * q)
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

    d2_lb = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n, step=1, mult=q)
    if not Z_1:
        if rec["ht1"] is not None:
            raise ValueError(f"{wid}: ht1 must be null when Z_1 is empty")
        d1_lb = 1
    else:
        d1_lb = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n, step=1, mult=q)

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

def _weierstrass_semigroup_monomials(a: int, b: int, t: int) -> list[tuple[int, int, int]]:
    """Return the exact first ``t`` Weierstrass monomials (pole_order, i, j) for <a, b> in O(t log t)."""
    if t < 1 or t > MAX_AG_WEIERSTRASS_T:
        raise ValueError(f"Weierstrass monomial count t={t} out of range [1, {MAX_AG_WEIERSTRASS_T}]")
    heap: list[tuple[int, int, int]] = [(0, 0, 0)]
    out: list[tuple[int, int, int]] = []
    while len(out) < t:
        pole, i, j = heapq.heappop(heap)
        out.append((pole, i, j))
        heapq.heappush(heap, (pole + a, i + 1, j))
        if i == 0 and j + 1 < a:
            heapq.heappush(heap, (pole + b, 0, j + 1))
    return out


def _hermitian_weierstrass_monomials(q: int, t: int) -> list[tuple[int, int, int]]:
    """Return the exact first ``t`` Weierstrass monomials (pole_order, i, j) for y^q + y = x^{q+1}."""
    return _weierstrass_semigroup_monomials(q, q + 1, t)


def _feng_rao_order_bound(a: int, b: int, rho_t: int) -> int:
    """Exact Feng-Rao / Andersen-Geil order bound d_FR(t) = min{nu(m) : m in <a, b>, m > rho_t}."""
    g = (a - 1) * (b - 1) // 2
    if g == 0:
        return rho_t + 2
    if rho_t >= 4 * g - 1:
        return rho_t - (2 * g - 2)
    cap = 4 * g
    h_vals: set[int] = set()
    for j in range(a):
        bj = b * j
        if bj > cap:
            break
        val = bj
        while val <= cap:
            h_vals.add(val)
            val += a
    h_sorted = sorted(h_vals)
    best: int | None = None
    for m in h_sorted:
        if m <= rho_t:
            continue
        nu = 0
        for u in h_sorted:
            if u > m:
                break
            if (m - u) in h_vals:
                nu += 1
        if best is None or nu < best:
            best = nu
    assert best is not None
    return best


def _verify_weighted_ag_matrix_and_orthogonality(
    wid: str,
    F2: FiniteFieldExt,
    q: int,
    n: int,
    t: int,
    basis_mons: list[tuple[int, int, int]],
    pt_tuples: list[tuple[int, int]],
    w_raw: Any,
) -> None:
    """Verify F_q^* weights, exact rank(H) == t, and weighted Hermitian orthogonality."""
    Q = F2.size
    if not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: w must be a list of length {n}")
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
    for a_idx in range(t):
        ha = H[a_idx]
        for b_idx in range(a_idx, t):
            hb_q = H_conj[b_idx]
            acc = 0
            for j_idx in range(n):
                term = F2.mul(w_vec[j_idx], F2.mul(ha[j_idx], hb_q[j_idx]))
                if term:
                    acc = F2.add(acc, term)
            if acc != 0:
                raise ValueError(
                    f"{wid}: weighted Hermitian orthogonality failed at rows ({a_idx}, {b_idx}) "
                    f"(inner_product={acc})"
                )


def verify_hermitian_curve_ag(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a one-point Hermitian curve AG stabilizer witness over F_{q^2} (Feng-Rao bound)."""
    if not isinstance(rec, dict):
        raise ValueError("hermitian_curve_ag: witness must be a JSON object")
    submode = rec.get("submode")
    if submode == "full_unweighted":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "hermitian_curve_ag", HERMITIAN_CURVE_FULL_KEYS,
            allow_embedded_id=_allow_embedded_id,
        )
        t = _require_int(rec["t"], f"{wid}.t")
        if q > MAX_WEIGHTED_AG_Q:
            raise ValueError(
                f"{wid}: full_unweighted supports q <= {MAX_WEIGHTED_AG_Q}, got q={q}"
            )
        if n != q ** 3:
            raise ValueError(f"{wid}: full_unweighted requires n == q^3 ({q ** 3}), got {n}")
        if t < 1 or 2 * t > n or t > MAX_AG_WEIERSTRASS_T:
            raise ValueError(
                f"{wid}: invalid t={t} for n={n} (require 1 <= t <= min(n//2, {MAX_AG_WEIERSTRASS_T}))"
            )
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
        d_fr = _feng_rao_order_bound(q, q + 1, m_deg)
        if d_fr < 2 or d > d_fr:
            raise ValueError(
                f"{wid}: claimed d={d} exceeds Feng-Rao order bound d_FR={d_fr} (Goppa={d_goppa})"
            )
        return {
            "id": wid,
            "kind": "hermitian_curve_ag",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": "full_unweighted",
                "t": t, "genus": g, "m_deg": m_deg, "d_goppa": d_goppa,
                "d_fr": d_fr, "d_bound": d_fr, "pure_to": d_fr,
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
        if t < 1 or 2 * t > n or t > MAX_AG_WEIERSTRASS_T:
            raise ValueError(
                f"{wid}: invalid t={t} for n={n} (require 1 <= t <= min(n//2, {MAX_AG_WEIERSTRASS_T}))"
            )
        if t * n > MAX_AG_MATRIX_ENTRIES:
            raise ValueError(
                f"{wid}: AG matrix size t*n={t * n} exceeds budget {MAX_AG_MATRIX_ENTRIES}"
            )
        expected_k = n - 2 * t
        if k != expected_k:
            raise ValueError(f"{wid}: k={k} != n - 2*t = {expected_k}")

        pts_raw = rec["pts"]
        if not isinstance(pts_raw, list) or len(pts_raw) != n:
            raise ValueError(f"{wid}: pts must be a list of length {n}")
        w_raw = rec["w"]
        if not isinstance(w_raw, list) or len(w_raw) != n:
            raise ValueError(f"{wid}: w must be a list of length {n}")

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
        d_fr = _feng_rao_order_bound(q, q + 1, m_deg)
        if d_fr < 2 or d > d_fr:
            raise ValueError(
                f"{wid}: claimed d={d} exceeds Feng-Rao order bound d_FR={d_fr} (Goppa={d_goppa})"
            )

        pts_raw = rec["pts"]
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

        _verify_weighted_ag_matrix_and_orthogonality(wid, F2, q, n, t, basis_mons, pt_tuples, rec["w"])

        return {
            "id": wid,
            "kind": "hermitian_curve_ag",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": "weighted_points",
                "t": t, "genus": g, "m_deg": m_deg, "d_goppa": d_goppa,
                "d_fr": d_fr, "d_bound": d_fr, "pure_to": d_fr,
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

    if submode == "frobenius_pfaffian":
        # Frobenius-Pfaffian rank-1 p-Galois self-orthogonal GRS over F_{q^2} (m >= 2):
        # On each site j with multiplier c_j in F_{q^2}^*, the F_p-alternating form
        #   B_{c_j}(x, y) = Tr_{F_{q^2}/F_p}(c_j * (x*y^p - x^p*y))
        # has exact F_p-rank 2*m (symplectically isometric to one q-ary qudit).
        # Vanishing of sum_j c_j * x_j^{a + p*b} = 0 for all 0 <= a, b < t implies the
        # t-dim F_{q^2}-GRS code C is isotropic under sum_j B_{c_j}; MDS surjectivity
        # on any <= t sites forces every nonzero v in C^{perp_B} to have qudit weight >= t + 1.
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "quantum_mds_grs", QMDS_FROB_PFAFFIAN_KEYS, allow_embedded_id=_allow_embedded_id
        )
        if m < 2:
            raise ValueError(f"{wid}: frobenius_pfaffian requires composite q = p^m with m >= 2, got m={m}")
        if q > MAX_WEIGHTED_AG_Q:
            raise ValueError(f"{wid}: frobenius_pfaffian supports q <= {MAX_WEIGHTED_AG_Q}, got q={q}")
        t = _require_int(rec["t"], f"{wid}.t")
        if t < 1 or 2 * t > n:
            raise ValueError(f"{wid}: invalid t={t} for n={n} (require 1 <= t <= n//2)")
        if k != n - 2 * t:
            raise ValueError(f"{wid}: k={k} != n - 2*t = {n - 2 * t}")
        if d > t + 1:
            raise ValueError(f"{wid}: claimed d={d} exceeds QMDS distance t+1={t + 1}")
        if n > q * q + 1:
            raise ValueError(f"{wid}: P^1(F_{q * q}) has at most {q * q + 1} points, got n={n}")

        mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
        F2 = _get_field_ext(p, mod_poly)
        Fp = _get_field_ext(p, (0, 1))
        Q = F2.size

        pts_raw = rec["pts"]
        c_raw = rec["c"]
        if not isinstance(pts_raw, list) or len(pts_raw) != n:
            raise ValueError(f"{wid}: pts must be a list of length {n}")
        if not isinstance(c_raw, list) or len(c_raw) != n:
            raise ValueError(f"{wid}: c must be a list of length {n}")

        pts_parsed: list[int | str] = []
        seen_pts: set[int | str] = set()
        for idx, pt in enumerate(pts_raw):
            if pt == "inf":
                if "inf" in seen_pts:
                    raise ValueError(f"{wid}: duplicate point 'inf'")
                seen_pts.add("inf")
                pts_parsed.append("inf")
            else:
                x = _require_int(pt, f"{wid}.pts[{idx}]")
                if not (0 <= x < Q):
                    raise ValueError(f"{wid}: pts[{idx}]={x} out of range [0, {Q})")
                if x in seen_pts:
                    raise ValueError(f"{wid}: duplicate point {x}")
                seen_pts.add(x)
                pts_parsed.append(x)

        c_vec: list[int] = []
        for idx, ci_raw in enumerate(c_raw):
            ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
            if not (1 <= ci < Q):
                raise ValueError(f"{wid}: c[{idx}]={ci} out of range [1, {Q - 1}]")
            c_vec.append(ci)

        two_m = 2 * m
        basis = [p ** j for j in range(two_m)]
        xp = [F2.pow(bv, p) for bv in basis]
        diff = [
            [F2.sub(F2.mul(basis[i], xp[j]), F2.mul(xp[i], basis[j])) for j in range(two_m)]
            for i in range(two_m)
        ]

        def trace_fp(z: int) -> int:
            acc = 0
            cur = z
            for _ in range(two_m):
                acc = F2.add(acc, cur)
                cur = F2.pow(cur, p)
            if not (0 <= acc < p):
                raise ValueError(f"{wid}: internal trace error (got {acc} not in F_{p})")
            return acc

        checked_c: set[int] = set()
        for idx, ci in enumerate(c_vec):
            if ci in checked_c:
                continue
            checked_c.add(ci)
            gram = [
                [trace_fp(F2.mul(ci, diff[i][j])) for j in range(two_m)]
                for i in range(two_m)
            ]
            rk = Fp.rank(gram)
            if rk != two_m:
                raise ValueError(
                    f"{wid}: site {idx} multiplier c={ci} has degenerate F_{p} Frobenius-Pfaffian "
                    f"rank {rk} != {two_m}"
                )

        exps = sorted({a + p * b for a in range(t) for b in range(t)})
        inf_exp = (p + 1) * (t - 1)
        for mom in exps:
            acc = 0
            for pt, ci in zip(pts_parsed, c_vec):
                if pt == "inf":
                    pw = 1 if mom == inf_exp else 0
                else:
                    pw = F2.pow(pt, mom)
                term = F2.mul(ci, pw)
                if term:
                    acc = F2.add(acc, term)
            if acc != 0:
                raise ValueError(
                    f"{wid}: Frobenius-Pfaffian moment {mom} failed (sum={acc} != 0 in F_{Q})"
                )

        return {
            "id": wid,
            "kind": "quantum_mds_grs",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": submode, "t": t, "d_mds": t + 1, "pure_to": t + 1,
                "pure_certified": True,
            },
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

    d_orig = _verify_ht_cert(rec["ht"], f"{wid}.ht", zeros=Z, n_len=n_orig, step=r, mult=q * q)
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

    d2 = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n_orig, step=1, mult=q)
    if not Z_1:
        if rec["ht1"] is not None:
            raise ValueError(f"{wid}: ht1 must be null when Z_1 is empty")
        d1 = 1
    else:
        d1 = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n_orig, step=1, mult=q)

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

        d0 = _verify_ht_cert(rec["ht0"], f"{wid}.ht0", zeros=Z_0, n_len=n_0, step=r, mult=q * q)
        if not Z_clean:
            if rec["ht_clean"] is not None:
                raise ValueError(f"{wid}: ht_clean must be null when Z_clean is empty")
            d_clean = 1
        else:
            d_clean = _verify_ht_cert(rec["ht_clean"], f"{wid}.ht_clean", zeros=Z_clean, n_len=n_0, step=r, mult=q * q)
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

        d1 = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n_0, step=1, mult=q)
        d2 = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n_0, step=1, mult=q)
        d0 = min(d1, d2)

        if not Z1_clean:
            if rec["ht1_clean"] is not None:
                raise ValueError(f"{wid}: ht1_clean must be null when Z1_clean is empty")
            d1_c = 1
        else:
            d1_c = _verify_ht_cert(rec["ht1_clean"], f"{wid}.ht1_clean", zeros=Z1_clean, n_len=n_0, step=1, mult=q)
        if not Z2_clean:
            if rec["ht2_clean"] is not None:
                raise ValueError(f"{wid}: ht2_clean must be null when Z2_clean is empty")
            d2_c = 1
        else:
            d2_c = _verify_ht_cert(rec["ht2_clean"], f"{wid}.ht2_clean", zeros=Z2_clean, n_len=n_0, step=1, mult=q)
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

    d1 = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n_base, step=r, mult=q * q)
    d2 = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=Z_2, n_len=n_base, step=r, mult=q * q)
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
# Kind 13: one_point_ag (Smooth Artin-Schreier & Kummer curves, Feng-Rao bound)
# ---------------------------------------------------------------------------

def verify_one_point_ag(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a smooth Artin-Schreier or Kummer one-point AG stabilizer witness.

    Supports both Hermitian self-orthogonal codes over F_{q^2} (``artin_schreier``, ``kummer``)
    and weighted Euclidean CSS self-orthogonal codes over F_q (``artin_schreier_css``, ``kummer_css``),
    both certified by exact smoothness, exact matrix rank, exact orthogonality, and exact Feng-Rao
    order bound.
    """
    if not isinstance(rec, dict):
        raise ValueError("one_point_ag: witness must be a JSON object")
    submode = rec.get("submode")
    is_css = submode in ("artin_schreier_css", "kummer_css")
    is_as = submode in ("artin_schreier", "artin_schreier_css")
    if is_as:
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "one_point_ag", ONE_POINT_AG_AS_KEYS, allow_embedded_id=_allow_embedded_id
        )
    elif submode in ("kummer", "kummer_css"):
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "one_point_ag", ONE_POINT_AG_KUMMER_KEYS, allow_embedded_id=_allow_embedded_id
        )
    else:
        raise ValueError(
            f"one_point_ag: unsupported submode {submode!r}; expected "
            f"'artin_schreier', 'kummer', 'artin_schreier_css', or 'kummer_css'"
        )

    if q > MAX_WEIGHTED_AG_Q:
        raise ValueError(f"{wid}: one_point_ag supports q <= {MAX_WEIGHTED_AG_Q}, got q={q}")
    t = _require_int(rec["t"], f"{wid}.t")
    if t < 1 or 2 * t > n or t > MAX_AG_WEIERSTRASS_T:
        raise ValueError(
            f"{wid}: invalid t={t} for n={n} (require 1 <= t <= min(n//2, {MAX_AG_WEIERSTRASS_T}))"
        )
    if t * n > MAX_AG_MATRIX_ENTRIES:
        raise ValueError(
            f"{wid}: AG matrix size t*n={t * n} exceeds budget {MAX_AG_MATRIX_ENTRIES}"
        )
    expected_k = n - 2 * t
    if k != expected_k:
        raise ValueError(f"{wid}: k={k} != n - 2*t = {expected_k}")

    pts_raw = rec["pts"]
    if not isinstance(pts_raw, list) or len(pts_raw) != n:
        raise ValueError(f"{wid}: pts must be a list of length {n}")
    w_raw = rec["w"]
    if not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: w must be a list of length {n}")

    mod_deg = m if is_css else (2 * m)
    mod_poly = _validate_mod_poly(rec["mod_poly"], p, mod_deg, f"{wid}.mod_poly")
    F_curve = _get_field_ext(p, mod_poly)
    Q = F_curve.size

    raw_f = rec["f_coeffs"]
    if not isinstance(raw_f, list) or len(raw_f) < 3 or len(raw_f) - 1 > MAX_AG_CURVE_B:
        raise ValueError(
            f"{wid}: f_coeffs must have degree b in [2, {MAX_AG_CURVE_B}]"
        )
    f_coeffs = [_require_int(c, f"{wid}.f_coeffs[{i}]") for i, c in enumerate(raw_f)]
    if any(not (0 <= c < Q) for c in f_coeffs) or f_coeffs[-1] == 0:
        raise ValueError(f"{wid}: f_coeffs entries must lie in [0, {Q - 1}] with nonzero leading term")
    b = len(f_coeffs) - 1

    if is_as:
        raw_L = rec["L_coeffs"]
        if not isinstance(raw_L, list) or len(raw_L) < 2:
            raise ValueError(f"{wid}: L_coeffs must have length e + 1 >= 2")
        L_coeffs = [_require_int(c, f"{wid}.L_coeffs[{i}]") for i, c in enumerate(raw_L)]
        if any(not (0 <= c < Q) for c in L_coeffs):
            raise ValueError(f"{wid}: L_coeffs entries must lie in [0, {Q - 1}]")
        if L_coeffs[0] == 0 or L_coeffs[-1] == 0:
            raise ValueError(
                f"{wid}: Artin-Schreier smoothness requires L_coeffs[0] != 0 and L_coeffs[-1] != 0"
            )
        e_deg = len(L_coeffs) - 1
        a = p ** e_deg
        if a > MAX_AG_CURVE_A:
            raise ValueError(f"{wid}: Artin-Schreier degree a=p^{e_deg}={a} exceeds cap {MAX_AG_CURVE_A}")
        if math.gcd(p, b) != 1:
            raise ValueError(
                f"{wid}: Artin-Schreier single smooth place at infinity requires gcd(p={p}, b={b}) == 1"
            )

        def eval_lhs(y_val: int) -> int:
            acc = 0
            yp = y_val
            for l_idx, c_l in enumerate(L_coeffs):
                if c_l:
                    acc = F_curve.add(acc, F_curve.mul(c_l, yp))
                if l_idx + 1 < len(L_coeffs):
                    yp = F_curve.pow(yp, p)
            return acc
    else:
        a = _require_int(rec["a"], f"{wid}.a")
        if not (2 <= a <= MAX_AG_CURVE_A):
            raise ValueError(f"{wid}: Kummer exponent a={a} out of range [2, {MAX_AG_CURVE_A}]")
        if a % p == 0:
            raise ValueError(f"{wid}: Kummer separability requires p={p} not dividing a={a}")
        if math.gcd(a, b) != 1:
            raise ValueError(f"{wid}: Kummer single place at infinity requires gcd(a={a}, b={b}) == 1")
        if not F_curve.poly_is_squarefree(f_coeffs):
            raise ValueError(f"{wid}: Kummer smoothness requires f(x) to be squarefree (gcd(f, f') == 1)")

        def eval_lhs(y_val: int) -> int:
            return F_curve.pow(y_val, a)

    if n > a * Q:
        raise ValueError(
            f"{wid}: curve of y-degree {a} over F_{Q} has at most {a * Q} affine points, got n={n}"
        )

    g = (a - 1) * (b - 1) // 2
    basis_mons = _weierstrass_semigroup_monomials(a, b, t)
    m_deg = basis_mons[-1][0]
    if m_deg >= n:
        raise ValueError(f"{wid}: m_deg={m_deg} >= n={n} (evaluation map not guaranteed injective)")
    d_goppa = m_deg - (2 * g - 2)
    d_fr = _feng_rao_order_bound(a, b, m_deg)
    if d_fr < 2 or d > d_fr:
        raise ValueError(
            f"{wid}: claimed d={d} exceeds Feng-Rao order bound d_FR={d_fr} (Goppa={d_goppa})"
        )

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
        if eval_lhs(y) != F_curve.poly_eval(f_coeffs, x):
            raise ValueError(f"{wid}: pts[{idx}]={[x, y]} does not satisfy curve equation")
        pt_tuples.append((x, y))

    if is_css:
        w_vec: list[int] = []
        for idx, wi_raw in enumerate(w_raw):
            wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
            if not (1 <= wi < Q):
                raise ValueError(f"{wid}: w[{idx}]={wi} out of range [1, {Q - 1}]")
            w_vec.append(wi)
        H = [
            [F_curve.mul(F_curve.pow(x, i), F_curve.pow(y, j)) for x, y in pt_tuples]
            for (_, i, j) in basis_mons
        ]
        rk = F_curve.rank(H)
        if rk != t:
            raise ValueError(f"{wid}: rank(H)={rk} != t={t} over F_{Q}")
        for a_idx in range(t):
            ha = H[a_idx]
            for b_idx in range(a_idx, t):
                hb = H[b_idx]
                acc = 0
                for j_idx in range(n):
                    term = F_curve.mul(w_vec[j_idx], F_curve.mul(ha[j_idx], hb[j_idx]))
                    if term:
                        acc = F_curve.add(acc, term)
                if acc != 0:
                    raise ValueError(
                        f"{wid}: weighted Euclidean CSS orthogonality failed at rows "
                        f"({a_idx}, {b_idx}) (inner_product={acc})"
                    )
    else:
        _verify_weighted_ag_matrix_and_orthogonality(wid, F_curve, q, n, t, basis_mons, pt_tuples, rec["w"])

    return {
        "id": wid,
        "kind": "one_point_ag",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "derived": {
            "submode": submode,
            "a": a, "b": b, "t": t, "genus": g, "m_deg": m_deg,
            "d_goppa": d_goppa, "d_fr": d_fr, "d_bound": d_fr, "pure_to": d_fr,
            "pure_certified": True,
        },
    }


# ---------------------------------------------------------------------------
# Kind 14: extended_qr_self_dual (general-q, k == 0, pure == True)
# ---------------------------------------------------------------------------

def _qr_square_root_bound(ell: int) -> int:
    """Exact odd-like square-root bound w_sq on QR code of odd prime length ell."""
    w = 2
    if ell % 4 == 3:
        while w * w - w + 1 < ell:
            w += 1
    else:
        while w * w < ell:
            w += 1
    return w


def verify_extended_qr_self_dual(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify an extended Quadratic-Residue self-dual (k == 0, pure == True) witness."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "extended_qr_self_dual", EXTENDED_QR_KEYS, allow_embedded_id=_allow_embedded_id
    )
    submode = rec["submode"]
    ell = _require_int(rec["ell"], f"{wid}.ell")

    if k != 0 or not pure:
        raise ValueError(f"{wid}: extended_qr_self_dual requires k == 0 and pure == true")
    if ell < 3 or ell > 10**7 or not _is_prime(ell):
        raise ValueError(f"{wid}: ell={ell} must be an odd prime in [3, 10^7]")
    if ell == p:
        raise ValueError(f"{wid}: require ell != p (got ell={ell}, p={p})")
    if n != ell + 1:
        raise ValueError(f"{wid}: require n == ell + 1 ({ell + 1}), got {n}")

    if submode == "hermitian":
        leg = pow((-q) % ell, (ell - 1) // 2, ell)
        if leg != ell - 1:
            raise ValueError(
                f"{wid}: hermitian extended QR requires Legendre symbol (-{q}/{ell}) == -1"
            )
        mult = q * q
    elif submode == "css_binary_doubly_even":
        if q != 2 or ell % 8 != 7:
            raise ValueError(
                f"{wid}: css_binary_doubly_even requires q == 2 and ell == 7 (mod 8), "
                f"got q={q}, ell={ell}"
            )
        mult = 2
    elif submode == "css_ternary_self_dual":
        if q != 3 or ell % 12 != 11:
            raise ValueError(
                f"{wid}: css_ternary_self_dual requires q == 3 and ell == 11 (mod 12), "
                f"got q={q}, ell={ell}"
            )
        mult = 3
    else:
        raise ValueError(
            f"{wid}: unsupported submode {submode!r}; expected "
            f"'hermitian', 'css_binary_doubly_even', or 'css_ternary_self_dual'"
        )

    w_sq = _qr_square_root_bound(ell)

    cyc_cert = rec["cyc_cert"]
    if cyc_cert is None:
        d_cyc = 0
    else:
        if ell > 10**5:
            raise ValueError(
                f"{wid}: cyclic QR certificate requires ell <= 10^5, got ell={ell}"
            )
        q_set = {(x * x) % ell for x in range(1, ell)}
        d_cyc = _verify_cyclic_bound_cert(
            cyc_cert, f"{wid}.cyc_cert", zeros=q_set, n_len=ell, step=1, mult=mult
        )

    d_raw = max(w_sq, d_cyc) + 1
    if submode == "hermitian":
        d_bound = d_raw + (d_raw & 1) if q == 2 else d_raw
    elif submode == "css_binary_doubly_even":
        d_bound = ((d_raw + 3) // 4) * 4
    else:
        d_bound = ((d_raw + 2) // 3) * 3

    d_cap = min(d_bound, _quantum_singleton(n, 0))
    if d > d_cap:
        raise ValueError(
            f"{wid}: claimed d={d} exceeds verified extended QR bound {d_cap} "
            f"(w_sq={w_sq}, d_cyc={d_cyc}, raw={d_raw}, lifted={d_bound})"
        )

    return {
        "id": wid,
        "kind": "extended_qr_self_dual",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "derived": {
            "submode": submode,
            "ell": ell, "w_sq": w_sq, "d_cyc": d_cyc, "d_raw": d_raw,
            "d_bound": d_cap, "pure_to": d_cap,
            "pure_certified": True,
        },
    }


# ---------------------------------------------------------------------------
# Inline verified auxiliary / outer algebraic sub-code helper
# ---------------------------------------------------------------------------

def _verify_inline_subcode(
    raw_sub: Any,
    name: str,
    *,
    expected_q: int,
    expected_k: int | None,
    depth: int,
) -> tuple[int, int, int, float | int]:
    """Verify an inline algebraic witness (depth-capped) returning (n_sub, k_sub, d_sub, pt_sub)."""
    if depth >= MAX_NESTED_AUX_DEPTH:
        raise ValueError(f"{name}: nested inline algebraic witness exceeds max depth {MAX_NESTED_AUX_DEPTH}")
    res = _verify_algebraic_record_internal(raw_sub, allow_embedded_id=True, allow_cx=False, _depth=depth + 1)
    if res["q"] != expected_q:
        raise ValueError(f"{name}: inline code alphabet q={res['q']} != expected {expected_q}")
    if expected_k is not None and res["k"] != expected_k:
        raise ValueError(f"{name}: inline code k={res['k']} != expected {expected_k}")
    if res["k"] == 0:
        pt_sub: float | int = res["d"]
    elif res["pure"]:
        if not res["derived"].get("pure_certified", False):
            raise ValueError(f"{name}: inline code claims pure=true without pure_certified")
        pt_sub = res["derived"].get("pure_to", res["d"])
    else:
        pt_sub = 1
    return res["n"], res["k"], res["d"], pt_sub


def _verify_aux_code(
    raw_aux: Any,
    name: str,
    *,
    q: int,
    expected_k: int,
    depth: int,
) -> tuple[int, int, float | int]:
    """Verify optional auxiliary code Q_a = [[n_a, e, d_a]]_q (None -> trivial [[e, e, 1]]_q)."""
    if raw_aux is None:
        return expected_k, 1, math.inf
    n_a, _, d_a, pt_a = _verify_inline_subcode(
        raw_aux, name, expected_q=q, expected_k=expected_k, depth=depth
    )
    return n_a, d_a, pt_a


# ---------------------------------------------------------------------------
# Kind 15: construction_x_cyclic (Construction X and orthogonal-split X3)
# ---------------------------------------------------------------------------

def verify_construction_x_cyclic(
    rec: Any, *, _allow_embedded_id: bool = False, _depth: int = 0
) -> dict[str, Any]:
    """Verify Quantum Construction X or X3 on Hermitian constacyclic or CSS cyclic codes."""
    if not isinstance(rec, dict):
        raise ValueError("construction_x_cyclic: witness must be a JSON object")
    submode = rec.get("submode")

    if submode == "hermitian_x":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "construction_x_cyclic", CONSTRUCTION_X_HERMITIAN_KEYS,
            allow_embedded_id=_allow_embedded_id,
        )
        n_cyc = _require_int(rec["n_cyc"], f"{wid}.n_cyc")
        r = _require_int(rec["r"], f"{wid}.r")
        if n_cyc < 2 or math.gcd(n_cyc, p) != 1:
            raise ValueError(f"{wid}: require n_cyc >= 2 and gcd(n_cyc={n_cyc}, p={p}) == 1")
        if r < 1 or (q + 1) % r != 0:
            raise ValueError(f"{wid}: twist order r={r} must divide q + 1 = {q + 1}")

        n_mod = r * n_cyc
        Z = _validate_defining_set(
            rec["Z"], f"{wid}.Z", modulus=n_mod, mult=q * q,
            allow_empty=False, residue_mod=(r, 1 % r),
        )
        neg_qZ = {(-q * z) % n_mod for z in Z}
        E = Z & neg_qZ
        e = len(E)
        if e < 1:
            raise ValueError(f"{wid}: hermitian_x requires hull deficit e=|Z cap (-q*Z)| >= 1")
        Z_big = Z - E

        n_a, d_a, pt_a = _verify_aux_code(rec["aux"], f"{wid}.aux", q=q, expected_k=e, depth=_depth)
        if n != n_cyc + n_a:
            raise ValueError(f"{wid}: n={n} != n_cyc + n_a = {n_cyc + n_a}")
        expected_k = n_cyc - 2 * len(Z) + e
        if expected_k < 0 or k != expected_k:
            raise ValueError(f"{wid}: k={k} != n_cyc - 2*|Z| + e = {expected_k}")

        d_z = _verify_optional_cyclic_bound(rec["cert_z"], f"{wid}.cert_z", zeros=Z, n_len=n_cyc, step=r, mult=q * q)
        d_big = _verify_optional_cyclic_bound(rec["cert_big"], f"{wid}.cert_big", zeros=Z_big, n_len=n_cyc, step=r, mult=q * q)

        d_bound = min(d_z, d_big + d_a)
        pure_to = d_bound if d_bound <= pt_a else pt_a
        if d > d_bound:
            raise ValueError(
                f"{wid}: claimed d={d} exceeds Construction X bound min({d_z}, {d_big}+{d_a})={d_bound}"
            )
        if pure and pure_to < d:
            raise ValueError(
                f"{wid}: claimed pure=true rejected: auxiliary purity limits pure_to={pure_to} < d={d}"
            )
        return {
            "id": wid, "kind": "construction_x_cyclic",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": submode, "n_cyc": n_cyc, "r": r, "e": e,
                "d_z": d_z, "d_big": d_big, "d_a": d_a,
                "d_bound": d_bound, "pure_to": pure_to, "pure_certified": pure_to >= d,
            },
        }

    if submode == "hermitian_x3":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "construction_x_cyclic", CONSTRUCTION_X3_HERMITIAN_KEYS,
            allow_embedded_id=_allow_embedded_id,
        )
        n_cyc = _require_int(rec["n_cyc"], f"{wid}.n_cyc")
        r = _require_int(rec["r"], f"{wid}.r")
        if n_cyc < 2 or math.gcd(n_cyc, p) != 1:
            raise ValueError(f"{wid}: require n_cyc >= 2 and gcd(n_cyc={n_cyc}, p={p}) == 1")
        if r < 1 or (q + 1) % r != 0:
            raise ValueError(f"{wid}: twist order r={r} must divide q + 1 = {q + 1}")

        n_mod = r * n_cyc
        Z = _validate_defining_set(
            rec["Z"], f"{wid}.Z", modulus=n_mod, mult=q * q,
            allow_empty=False, residue_mod=(r, 1 % r),
        )
        E = Z & {(-q * z) % n_mod for z in Z}
        E_a = _validate_defining_set(
            rec["E_a"], f"{wid}.E_a", modulus=n_mod, mult=q * q,
            allow_empty=False, residue_mod=(r, 1 % r),
        )
        if not (E_a < E):
            raise ValueError(f"{wid}: E_a must be a non-empty strict subset of E = Z cap (-q*Z)")
        if {(-q * z) % n_mod for z in E_a} != E_a:
            raise ValueError(
                f"{wid}: hermitian_x3 orthogonal splitting requires E_a == (-q*E_a mod {n_mod})"
            )
        E_b = E - E_a
        e_a, e_b = len(E_a), len(E_b)

        n_a, d_a, pt_a = _verify_aux_code(rec["aux_a"], f"{wid}.aux_a", q=q, expected_k=e_a, depth=_depth)
        n_b, d_b, pt_b = _verify_aux_code(rec["aux_b"], f"{wid}.aux_b", q=q, expected_k=e_b, depth=_depth)
        if n != n_cyc + n_a + n_b:
            raise ValueError(f"{wid}: n={n} != n_cyc + n_a + n_b = {n_cyc + n_a + n_b}")
        expected_k = n_cyc - 2 * len(Z) + e_a + e_b
        if expected_k < 0 or k != expected_k:
            raise ValueError(f"{wid}: k={k} != n_cyc - 2*|Z| + e_a + e_b = {expected_k}")

        d_z = _verify_optional_cyclic_bound(rec["cert_z"], f"{wid}.cert_z", zeros=Z, n_len=n_cyc, step=r, mult=q * q)
        d_no_a = _verify_optional_cyclic_bound(rec["cert_no_a"], f"{wid}.cert_no_a", zeros=Z - E_a, n_len=n_cyc, step=r, mult=q * q)
        d_no_b = _verify_optional_cyclic_bound(rec["cert_no_b"], f"{wid}.cert_no_b", zeros=Z - E_b, n_len=n_cyc, step=r, mult=q * q)
        d_big = _verify_optional_cyclic_bound(rec["cert_big"], f"{wid}.cert_big", zeros=Z - E, n_len=n_cyc, step=r, mult=q * q)

        d_bound = min(d_z, d_no_a + d_a, d_no_b + d_b, d_big + d_a + d_b)
        pure_to = min(d_bound, pt_a, pt_b)
        if d > d_bound:
            raise ValueError(f"{wid}: claimed d={d} exceeds Construction X3 bound {d_bound}")
        if pure and pure_to < d:
            raise ValueError(
                f"{wid}: claimed pure=true rejected: auxiliary purity limits pure_to={pure_to} < d={d}"
            )
        return {
            "id": wid, "kind": "construction_x_cyclic",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": submode, "n_cyc": n_cyc, "r": r, "e_a": e_a, "e_b": e_b,
                "d_bound": d_bound, "pure_to": pure_to, "pure_certified": pure_to >= d,
            },
        }

    if submode == "css_x":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "construction_x_cyclic", CONSTRUCTION_X_CSS_KEYS,
            allow_embedded_id=_allow_embedded_id,
        )
        n_cyc = _require_int(rec["n_cyc"], f"{wid}.n_cyc")
        if n_cyc < 2 or math.gcd(n_cyc, p) != 1:
            raise ValueError(f"{wid}: require n_cyc >= 2 and gcd(n_cyc={n_cyc}, p={p}) == 1")
        Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n_cyc, mult=q, allow_empty=False)
        Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n_cyc, mult=q, allow_empty=False)

        E = Z_1 & {(-z) % n_cyc for z in Z_2}
        e = len(E)
        if e < 1:
            raise ValueError(f"{wid}: css_x requires hull deficit e=|Z_1 cap (-Z_2)| >= 1")
        neg_E = {(-z) % n_cyc for z in E}

        n_a, d_a, pt_a = _verify_aux_code(rec["aux"], f"{wid}.aux", q=q, expected_k=e, depth=_depth)
        if n != n_cyc + n_a:
            raise ValueError(f"{wid}: n={n} != n_cyc + n_a = {n_cyc + n_a}")
        expected_k = n_cyc - len(Z_1) - len(Z_2) + e
        if expected_k < 0 or k != expected_k:
            raise ValueError(f"{wid}: k={k} != n_cyc - |Z_1| - |Z_2| + e = {expected_k}")

        d_1 = _verify_optional_cyclic_bound(rec["cert_1"], f"{wid}.cert_1", zeros=Z_1, n_len=n_cyc, step=1, mult=q)
        d_2 = _verify_optional_cyclic_bound(rec["cert_2"], f"{wid}.cert_2", zeros=Z_2, n_len=n_cyc, step=1, mult=q)
        d_1b = _verify_optional_cyclic_bound(rec["cert_1_big"], f"{wid}.cert_1_big", zeros=Z_1 - E, n_len=n_cyc, step=1, mult=q)
        d_2b = _verify_optional_cyclic_bound(rec["cert_2_big"], f"{wid}.cert_2_big", zeros=Z_2 - neg_E, n_len=n_cyc, step=1, mult=q)

        d_bound = min(d_1, d_2, d_1b + d_a, d_2b + d_a)
        pure_to = d_bound if d_bound <= pt_a else pt_a
        if d > d_bound:
            raise ValueError(f"{wid}: claimed d={d} exceeds CSS Construction X bound {d_bound}")
        if pure and pure_to < d:
            raise ValueError(
                f"{wid}: claimed pure=true rejected: auxiliary purity limits pure_to={pure_to} < d={d}"
            )
        return {
            "id": wid, "kind": "construction_x_cyclic",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": submode, "n_cyc": n_cyc, "e": e,
                "d_bound": d_bound, "pure_to": pure_to, "pure_certified": pure_to >= d,
            },
        }

    if submode == "css_x3":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "construction_x_cyclic", CONSTRUCTION_X3_CSS_KEYS,
            allow_embedded_id=_allow_embedded_id,
        )
        n_cyc = _require_int(rec["n_cyc"], f"{wid}.n_cyc")
        if n_cyc < 2 or math.gcd(n_cyc, p) != 1:
            raise ValueError(f"{wid}: require n_cyc >= 2 and gcd(n_cyc={n_cyc}, p={p}) == 1")
        Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n_cyc, mult=q, allow_empty=False)
        Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n_cyc, mult=q, allow_empty=False)

        E = Z_1 & {(-z) % n_cyc for z in Z_2}
        E_a = _validate_defining_set(rec["E_a"], f"{wid}.E_a", modulus=n_cyc, mult=q, allow_empty=False)
        if not (E_a < E):
            raise ValueError(f"{wid}: E_a must be a non-empty strict subset of E = Z_1 cap (-Z_2)")
        E_b = E - E_a
        neg_Ea = {(-z) % n_cyc for z in E_a}
        neg_Eb = {(-z) % n_cyc for z in E_b}
        neg_E = neg_Ea | neg_Eb
        e_a, e_b = len(E_a), len(E_b)

        n_a, d_a, pt_a = _verify_aux_code(rec["aux_a"], f"{wid}.aux_a", q=q, expected_k=e_a, depth=_depth)
        n_b, d_b, pt_b = _verify_aux_code(rec["aux_b"], f"{wid}.aux_b", q=q, expected_k=e_b, depth=_depth)
        if n != n_cyc + n_a + n_b:
            raise ValueError(f"{wid}: n={n} != n_cyc + n_a + n_b = {n_cyc + n_a + n_b}")
        expected_k = n_cyc - len(Z_1) - len(Z_2) + e_a + e_b
        if expected_k < 0 or k != expected_k:
            raise ValueError(f"{wid}: k={k} != n_cyc - |Z_1| - |Z_2| + e_a + e_b = {expected_k}")

        d_1 = _verify_optional_cyclic_bound(rec["cert_1"], f"{wid}.cert_1", zeros=Z_1, n_len=n_cyc, step=1, mult=q)
        d_2 = _verify_optional_cyclic_bound(rec["cert_2"], f"{wid}.cert_2", zeros=Z_2, n_len=n_cyc, step=1, mult=q)
        d_1na = _verify_optional_cyclic_bound(rec["cert_1_no_a"], f"{wid}.cert_1_no_a", zeros=Z_1 - E_a, n_len=n_cyc, step=1, mult=q)
        d_1nb = _verify_optional_cyclic_bound(rec["cert_1_no_b"], f"{wid}.cert_1_no_b", zeros=Z_1 - E_b, n_len=n_cyc, step=1, mult=q)
        d_1bg = _verify_optional_cyclic_bound(rec["cert_1_big"], f"{wid}.cert_1_big", zeros=Z_1 - E, n_len=n_cyc, step=1, mult=q)
        d_2na = _verify_optional_cyclic_bound(rec["cert_2_no_a"], f"{wid}.cert_2_no_a", zeros=Z_2 - neg_Ea, n_len=n_cyc, step=1, mult=q)
        d_2nb = _verify_optional_cyclic_bound(rec["cert_2_no_b"], f"{wid}.cert_2_no_b", zeros=Z_2 - neg_Eb, n_len=n_cyc, step=1, mult=q)
        d_2bg = _verify_optional_cyclic_bound(rec["cert_2_big"], f"{wid}.cert_2_big", zeros=Z_2 - neg_E, n_len=n_cyc, step=1, mult=q)

        d_x = min(d_1, d_1na + d_a, d_1nb + d_b, d_1bg + d_a + d_b)
        d_z = min(d_2, d_2na + d_a, d_2nb + d_b, d_2bg + d_a + d_b)
        d_bound = min(d_x, d_z)
        pure_to = min(d_bound, pt_a, pt_b)
        if d > d_bound:
            raise ValueError(f"{wid}: claimed d={d} exceeds CSS Construction X3 bound {d_bound}")
        if pure and pure_to < d:
            raise ValueError(
                f"{wid}: claimed pure=true rejected: auxiliary purity limits pure_to={pure_to} < d={d}"
            )
        return {
            "id": wid, "kind": "construction_x_cyclic",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": submode, "n_cyc": n_cyc, "e_a": e_a, "e_b": e_b,
                "d_x": d_x, "d_z": d_z, "d_bound": d_bound,
                "pure_to": pure_to, "pure_certified": pure_to >= d,
            },
        }

    raise ValueError(
        f"construction_x_cyclic: unsupported submode {submode!r}; expected "
        f"'hermitian_x', 'hermitian_x3', 'css_x', or 'css_x3'"
    )


# ---------------------------------------------------------------------------
# Kind 16: plotkin_cyclic ((u | u + v) in char 2, (u + v | u - v) in odd char)
# ---------------------------------------------------------------------------

def verify_plotkin_cyclic(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a Quantum Plotkin witness on Hermitian constacyclic or CSS cyclic codes."""
    if not isinstance(rec, dict):
        raise ValueError("plotkin_cyclic: witness must be a JSON object")
    submode = rec.get("submode")

    if submode == "hermitian":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "plotkin_cyclic", PLOTKIN_HERMITIAN_KEYS, allow_embedded_id=_allow_embedded_id
        )
        n_cyc = _require_int(rec["n_cyc"], f"{wid}.n_cyc")
        r = _require_int(rec["r"], f"{wid}.r")
        if n_cyc < 2 or math.gcd(n_cyc, p) != 1:
            raise ValueError(f"{wid}: require n_cyc >= 2 and gcd(n_cyc={n_cyc}, p={p}) == 1")
        if n != 2 * n_cyc:
            raise ValueError(f"{wid}: plotkin_cyclic requires n == 2 * n_cyc ({2 * n_cyc}), got {n}")
        if r < 1 or (q + 1) % r != 0:
            raise ValueError(f"{wid}: twist order r={r} must divide q + 1 = {q + 1}")

        n_mod = r * n_cyc
        Z_1 = _validate_defining_set(
            rec["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q * q,
            allow_empty=True, residue_mod=(r, 1 % r),
        )
        Z_2 = _validate_defining_set(
            rec["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=q * q,
            allow_empty=False, residue_mod=(r, 1 % r),
        )
        neg_qZ1 = {(-q * z) % n_mod for z in Z_1}
        if Z_1 & neg_qZ1:
            raise ValueError(f"{wid}: Plotkin Hermitian requires Z_1 cap (-q*Z_1) == empty")
        if p == 2:
            if Z_2 & neg_qZ1:
                raise ValueError(
                    f"{wid}: char-2 Plotkin Hermitian requires Z_2 cap (-q*Z_1) == empty"
                )
        else:
            neg_qZ2 = {(-q * z) % n_mod for z in Z_2}
            if Z_2 & neg_qZ2:
                raise ValueError(
                    f"{wid}: odd-char Plotkin Hermitian requires Z_2 cap (-q*Z_2) == empty"
                )

        expected_k = 2 * n_cyc - 2 * len(Z_1) - 2 * len(Z_2)
        if expected_k < 0 or k != expected_k:
            raise ValueError(f"{wid}: k={k} != 2*n_cyc - 2*|Z_1| - 2*|Z_2| = {expected_k}")

        d_1 = _verify_optional_cyclic_bound(rec["cert_1"], f"{wid}.cert_1", zeros=Z_1, n_len=n_cyc, step=r, mult=q * q)
        d_2 = _verify_optional_cyclic_bound(rec["cert_2"], f"{wid}.cert_2", zeros=Z_2, n_len=n_cyc, step=r, mult=q * q)
        d_bound = min(2 * d_1, d_2)
        if d > d_bound:
            raise ValueError(
                f"{wid}: claimed d={d} exceeds Plotkin bound min(2*{d_1}, {d_2})={d_bound}"
            )
        return {
            "id": wid, "kind": "plotkin_cyclic",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": submode, "n_cyc": n_cyc, "r": r,
                "d_1": d_1, "d_2": d_2, "d_bound": d_bound,
                "pure_to": d_bound, "pure_certified": True,
            },
        }

    if submode == "css":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "plotkin_cyclic", PLOTKIN_CSS_KEYS, allow_embedded_id=_allow_embedded_id
        )
        n_cyc = _require_int(rec["n_cyc"], f"{wid}.n_cyc")
        if n_cyc < 2 or math.gcd(n_cyc, p) != 1:
            raise ValueError(f"{wid}: require n_cyc >= 2 and gcd(n_cyc={n_cyc}, p={p}) == 1")
        if n != 2 * n_cyc:
            raise ValueError(f"{wid}: plotkin_cyclic requires n == 2 * n_cyc ({2 * n_cyc}), got {n}")

        Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n_cyc, mult=q, allow_empty=True)
        Z_2 = _validate_defining_set(rec["Z_2"], f"{wid}.Z_2", modulus=n_cyc, mult=q, allow_empty=False)
        W_1 = _validate_defining_set(rec["W_1"], f"{wid}.W_1", modulus=n_cyc, mult=q, allow_empty=True)
        W_2 = _validate_defining_set(rec["W_2"], f"{wid}.W_2", modulus=n_cyc, mult=q, allow_empty=False)

        neg_W1 = {(-z) % n_cyc for z in W_1}
        neg_W2 = {(-z) % n_cyc for z in W_2}
        if Z_1 & neg_W1:
            raise ValueError(f"{wid}: Plotkin CSS requires Z_1 cap (-W_1) == empty")
        if p == 2:
            if (Z_2 & neg_W1) or (Z_1 & neg_W2):
                raise ValueError(
                    f"{wid}: char-2 Plotkin CSS requires Z_2 cap (-W_1) == empty and Z_1 cap (-W_2) == empty"
                )
        else:
            if Z_2 & neg_W2:
                raise ValueError(f"{wid}: odd-char Plotkin CSS requires Z_2 cap (-W_2) == empty")

        expected_k = 2 * n_cyc - len(Z_1) - len(Z_2) - len(W_1) - len(W_2)
        if expected_k < 0 or k != expected_k:
            raise ValueError(f"{wid}: k={k} != 2*n_cyc - |Z_1| - |Z_2| - |W_1| - |W_2| = {expected_k}")

        d_z1 = _verify_optional_cyclic_bound(rec["cert_z1"], f"{wid}.cert_z1", zeros=Z_1, n_len=n_cyc, step=1, mult=q)
        d_z2 = _verify_optional_cyclic_bound(rec["cert_z2"], f"{wid}.cert_z2", zeros=Z_2, n_len=n_cyc, step=1, mult=q)
        d_w1 = _verify_optional_cyclic_bound(rec["cert_w1"], f"{wid}.cert_w1", zeros=W_1, n_len=n_cyc, step=1, mult=q)
        d_w2 = _verify_optional_cyclic_bound(rec["cert_w2"], f"{wid}.cert_w2", zeros=W_2, n_len=n_cyc, step=1, mult=q)
        d_bound = min(2 * d_z1, d_z2, 2 * d_w1, d_w2)
        if d > d_bound:
            raise ValueError(f"{wid}: claimed d={d} exceeds CSS Plotkin bound {d_bound}")
        return {
            "id": wid, "kind": "plotkin_cyclic",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
            "derived": {
                "submode": submode, "n_cyc": n_cyc,
                "d_z1": d_z1, "d_z2": d_z2, "d_w1": d_w1, "d_w2": d_w2,
                "d_bound": d_bound, "pure_to": d_bound, "pure_certified": True,
            },
        }

    raise ValueError(f"plotkin_cyclic: unsupported submode {submode!r}; expected 'hermitian' or 'css'")


# ---------------------------------------------------------------------------
# Kind 17: gen_concat_cyclic (2-level generalized quantum concatenation)
# ---------------------------------------------------------------------------

def verify_gen_concat_cyclic(
    rec: Any, *, _allow_embedded_id: bool = False, _depth: int = 0
) -> dict[str, Any]:
    """Verify a 2-level generalized quantum concatenation witness with exact purity."""
    if not isinstance(rec, dict):
        raise ValueError("gen_concat_cyclic: witness must be a JSON object")
    submode = rec.get("submode")

    if submode == "hermitian":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "gen_concat_cyclic", GEN_CONCAT_HERMITIAN_KEYS,
            allow_embedded_id=_allow_embedded_id,
        )
        n_in = _require_int(rec["n_in"], f"{wid}.n_in")
        r = _require_int(rec["r"], f"{wid}.r")
        if n_in < 2 or math.gcd(n_in, p) != 1:
            raise ValueError(f"{wid}: require n_in >= 2 and gcd(n_in={n_in}, p={p}) == 1")
        if r < 1 or (q + 1) % r != 0:
            raise ValueError(f"{wid}: twist order r={r} must divide q + 1 = {q + 1}")
        n_mod = r * n_in
        Z_0 = _validate_defining_set(
            rec["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=q * q,
            allow_empty=True, residue_mod=(r, 1 % r),
        )
        Z_1 = _validate_defining_set(
            rec["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q * q,
            allow_empty=False, residue_mod=(r, 1 % r),
        )
        if not (Z_0 < Z_1):
            raise ValueError(f"{wid}: require strict inner nesting Z_0 < Z_1 (Q_1 < Q_0)")
        if Z_1 & {(-q * z) % n_mod for z in Z_1}:
            raise ValueError(f"{wid}: inner Hermitian dual containment Z_1 cap (-q*Z_1) == empty violated")

        k_0 = n_in - 2 * len(Z_0)
        k_1 = n_in - 2 * len(Z_1)
        if k_1 < 1 or k_0 <= k_1:
            raise ValueError(f"{wid}: require k_0 > k_1 >= 1, got k_0={k_0}, k_1={k_1}")
        d_0 = _verify_optional_cyclic_bound(rec["cert_0"], f"{wid}.cert_0", zeros=Z_0, n_len=n_in, step=r, mult=q * q)
        d_1 = _verify_optional_cyclic_bound(rec["cert_1"], f"{wid}.cert_1", zeros=Z_1, n_len=n_in, step=r, mult=q * q)
        pt_0: float | int = math.inf if not Z_0 else d_0

    elif submode == "css":
        wid, q, p, m, n, k, d, pure = _validate_header(
            rec, "gen_concat_cyclic", GEN_CONCAT_CSS_KEYS,
            allow_embedded_id=_allow_embedded_id,
        )
        n_in = _require_int(rec["n_in"], f"{wid}.n_in")
        if n_in < 2 or math.gcd(n_in, p) != 1:
            raise ValueError(f"{wid}: require n_in >= 2 and gcd(n_in={n_in}, p={p}) == 1")
        Z_0 = _validate_defining_set(rec["Z_0"], f"{wid}.Z_0", modulus=n_in, mult=q, allow_empty=True)
        Z_1 = _validate_defining_set(rec["Z_1"], f"{wid}.Z_1", modulus=n_in, mult=q, allow_empty=False)
        W_0 = _validate_defining_set(rec["W_0"], f"{wid}.W_0", modulus=n_in, mult=q, allow_empty=True)
        W_1 = _validate_defining_set(rec["W_1"], f"{wid}.W_1", modulus=n_in, mult=q, allow_empty=False)

        if not (Z_0 <= Z_1 and W_0 <= W_1 and (Z_0 < Z_1 or W_0 < W_1)):
            raise ValueError(f"{wid}: require strict inner CSS nesting (Z_0 <= Z_1, W_0 <= W_1)")
        if Z_1 & {(-z) % n_in for z in W_1}:
            raise ValueError(f"{wid}: inner CSS dual containment Z_1 cap (-W_1) == empty violated")

        k_0 = n_in - len(Z_0) - len(W_0)
        k_1 = n_in - len(Z_1) - len(W_1)
        if k_1 < 1 or k_0 <= k_1:
            raise ValueError(f"{wid}: require k_0 > k_1 >= 1, got k_0={k_0}, k_1={k_1}")
        d_z0 = _verify_optional_cyclic_bound(rec["cert_z0"], f"{wid}.cert_z0", zeros=Z_0, n_len=n_in, step=1, mult=q)
        d_z1 = _verify_optional_cyclic_bound(rec["cert_z1"], f"{wid}.cert_z1", zeros=Z_1, n_len=n_in, step=1, mult=q)
        d_w0 = _verify_optional_cyclic_bound(rec["cert_w0"], f"{wid}.cert_w0", zeros=W_0, n_len=n_in, step=1, mult=q)
        d_w1 = _verify_optional_cyclic_bound(rec["cert_w1"], f"{wid}.cert_w1", zeros=W_1, n_len=n_in, step=1, mult=q)
        d_0 = min(d_z0, d_w0)
        d_1 = min(d_z1, d_w1)
        pt_0 = math.inf if (not Z_0 and not W_0) else d_0
    else:
        raise ValueError(
            f"gen_concat_cyclic: unsupported submode {submode!r}; expected 'hermitian' or 'css'"
        )

    if n % n_in != 0 or n // n_in < 2:
        raise ValueError(f"{wid}: require n == n_in * N with N >= 2, got n={n}, n_in={n_in}")
    n_out_expected = n // n_in

    r_1 = k_0 - k_1
    r_2 = k_1
    raw_o1 = rec["outer_1"]
    if not isinstance(raw_o1, dict) or not isinstance(raw_o1.get("q"), int) or isinstance(raw_o1.get("q"), bool):
        raise ValueError(f"{wid}.outer_1: must be a witness object with integer alphabet q")
    if not isinstance(raw_o1.get("n"), int) or isinstance(raw_o1.get("n"), bool):
        raise ValueError(f"{wid}.outer_1: must specify integer length n")
    if raw_o1["n"] != n_out_expected:
        raise ValueError(f"{wid}: outer_1 length {raw_o1['n']} != n // n_in = {n_out_expected}")
    q_o1_cand = raw_o1["q"]
    if q_o1_cand < 2 or r_1 > q_o1_cand.bit_length() or q ** r_1 != q_o1_cand:
        raise ValueError(
            f"{wid}.outer_1: alphabet q={q_o1_cand} != q^r_1 ({q}^{r_1})"
        )
    q_o1 = q_o1_cand

    raw_o2 = rec["outer_2"]
    q_o2 = 0
    if raw_o2 is not None:
        if not isinstance(raw_o2, dict) or not isinstance(raw_o2.get("q"), int) or isinstance(raw_o2.get("q"), bool):
            raise ValueError(f"{wid}.outer_2: must be a witness object with integer alphabet q")
        if not isinstance(raw_o2.get("n"), int) or isinstance(raw_o2.get("n"), bool):
            raise ValueError(f"{wid}.outer_2: must specify integer length n")
        if raw_o2["n"] != n_out_expected:
            raise ValueError(f"{wid}: outer_2 length {raw_o2['n']} != n // n_in = {n_out_expected}")
        q_o2_cand = raw_o2["q"]
        if q_o2_cand < 2 or r_2 > q_o2_cand.bit_length() or q ** r_2 != q_o2_cand:
            raise ValueError(
                f"{wid}.outer_2: alphabet q={q_o2_cand} != q^r_2 ({q}^{r_2})"
            )
        q_o2 = q_o2_cand

    n_o1, k_o1, d_o1, pt_o1 = _verify_inline_subcode(
        raw_o1, f"{wid}.outer_1", expected_q=q_o1, expected_k=None, depth=_depth
    )
    if n_o1 != n_out_expected:
        raise ValueError(f"{wid}: outer_1 length {n_o1} != n // n_in = {n_out_expected}")
    if raw_o2 is None:
        n_o2, k_o2, d_o2, pt_o2 = n_o1, n_o1, 1, math.inf
    else:
        n_o2, k_o2, d_o2, pt_o2 = _verify_inline_subcode(
            raw_o2, f"{wid}.outer_2", expected_q=q_o2, expected_k=None, depth=_depth
        )
        if n_o2 != n_o1:
            raise ValueError(f"{wid}: outer_2 length {n_o2} != outer_1 length {n_o1}")

    if n != n_in * n_o1:
        raise ValueError(f"{wid}: n={n} != n_in * N = {n_in * n_o1}")
    expected_k = r_1 * k_o1 + r_2 * k_o2
    if k != expected_k:
        raise ValueError(f"{wid}: k={k} != (k_0-k_1)*K_1 + k_1*K_2 = {expected_k}")

    terms: list[float | int] = [d_0 * pt_o1]
    if k_o1 >= 1:
        terms.append(d_0 * d_o1)
    if rec["outer_2"] is None or k_o2 >= 1:
        terms.append(d_1 * d_o2)
    elif k_o1 == 0:
        terms.append(d_1 * pt_o2)
    d_bound_raw = min(terms)
    assert isinstance(d_bound_raw, int)
    pure_to = min(pt_0, d_0 * pt_o1, d_1 * pt_o2)
    d_bound = min(d_bound_raw, pure_to) if k == 0 else d_bound_raw
    assert isinstance(d_bound, int)

    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} exceeds generalized concatenation bound {d_bound}")
    if pure and pure_to < d:
        raise ValueError(
            f"{wid}: claimed pure=true rejected: inner/outer stabilizer weight limits "
            f"pure_to={pure_to} < d={d}"
        )

    return {
        "id": wid,
        "kind": "gen_concat_cyclic",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "derived": {
            "submode": submode,
            "n_in": n_in, "k_0": k_0, "k_1": k_1, "d_0": d_0, "d_1": d_1,
            "n_out": n_o1, "k_o1": k_o1, "k_o2": k_o2,
            "d_bound": d_bound, "pure_to": pure_to, "pure_certified": pure_to >= d,
        },
    }


# ---------------------------------------------------------------------------
# Kind 18: css_constacyclic_bch (lambda- and lambda^{-1}-constacyclic CSS over F_q)
# ---------------------------------------------------------------------------

def verify_css_constacyclic_bch(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    """Verify a CSS constacyclic BCH/HT/Roos/VLW stabilizer witness over F_q.

    C_1 is lambda-constacyclic (ord(lambda) = r | (q - 1), Z_1 subset {z == 1 mod r}),
    C_2 is lambda^{-1}-constacyclic (Z_2 subset {z == -1 mod r}). Then C_2^perp is
    lambda-constacyclic with defining set {z == 1 mod r} \\ (-Z_2), so C_2^perp <= C_1
    iff Z_1 cap (-Z_2) == empty. Reversing coordinates maps C_2 isometrically to the
    lambda-constacyclic code with defining set -Z_2, so ht2 certifies d(C_2) on -Z_2.
    """
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "css_constacyclic_bch", CSS_CONSTACYCLIC_KEYS, allow_embedded_id=_allow_embedded_id
    )
    r = _require_int(rec["r"], f"{wid}.r")
    if n < 2 or math.gcd(n, p) != 1:
        raise ValueError(f"{wid}: require n >= 2 and gcd(n={n}, p={p}) == 1")
    if r < 1 or (q - 1) % r != 0:
        raise ValueError(f"{wid}: twist order r={r} must be >= 1 and divide q - 1 = {q - 1}")

    n_mod = r * n
    Z_1 = _validate_defining_set(
        rec["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q,
        allow_empty=False, residue_mod=(r, 1 % r),
    )
    Z_2 = _validate_defining_set(
        rec["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=q,
        allow_empty=False, residue_mod=(r, (-1) % r),
    )
    neg_Z2 = {(-z) % n_mod for z in Z_2}
    overlap = sorted(Z_1 & neg_Z2)
    if overlap:
        raise ValueError(
            f"{wid}: CSS constacyclic dual containment Z_1 cap (-Z_2) == empty violated at {overlap[:5]}"
        )

    expected_k = n - len(Z_1) - len(Z_2)
    if expected_k < 0 or k != expected_k:
        raise ValueError(
            f"{wid}: k={k} != n - |Z_1| - |Z_2| = {expected_k}"
        )

    d1_lb = _verify_ht_cert(rec["ht1"], f"{wid}.ht1", zeros=Z_1, n_len=n, step=r, mult=q)
    d2_lb = _verify_ht_cert(rec["ht2"], f"{wid}.ht2", zeros=neg_Z2, n_len=n, step=r, mult=q)
    d_bound = min(d1_lb, d2_lb)
    if d > d_bound:
        raise ValueError(
            f"{wid}: claimed d={d} exceeds verified constacyclic CSS bound "
            f"min(d1={d1_lb}, d2={d2_lb})={d_bound}"
        )

    return {
        "id": wid,
        "kind": "css_constacyclic_bch",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "derived": {
            "r": r, "n_mod": n_mod, "d1_lb": d1_lb, "d2_lb": d2_lb,
            "d_bound": d_bound, "pure_to": d_bound, "pure_certified": True,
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
    _depth: int = 0,
) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError(f"Algebraic witness must be a JSON object, got {type(rec).__name__}")
    kind = rec.get("kind")
    if kind == "css_cyclic_bch":
        return verify_css_cyclic_bch(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "css_constacyclic_bch":
        return verify_css_constacyclic_bch(rec, _allow_embedded_id=allow_embedded_id)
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
        if not allow_cx or _depth > 0:
            raise ValueError("Nested catalytic_cx is forbidden")
        return verify_catalytic_cx(rec)
    if kind == "plotkin_nested_cyclic":
        return verify_plotkin_nested_cyclic(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "qr_extended_selfdual":
        return verify_qr_extended_selfdual(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "one_point_ag":
        return verify_one_point_ag(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "extended_qr_self_dual":
        return verify_extended_qr_self_dual(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "construction_x_cyclic":
        if not allow_cx and _depth == 0:
            raise ValueError("Nested construction_x_cyclic is forbidden inside catalytic_cx")
        return verify_construction_x_cyclic(rec, _allow_embedded_id=allow_embedded_id, _depth=_depth)
    if kind == "plotkin_cyclic":
        return verify_plotkin_cyclic(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "gen_concat_cyclic":
        if not allow_cx and _depth == 0:
            raise ValueError("Nested gen_concat_cyclic is forbidden inside catalytic_cx")
        return verify_gen_concat_cyclic(rec, _allow_embedded_id=allow_embedded_id, _depth=_depth)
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
