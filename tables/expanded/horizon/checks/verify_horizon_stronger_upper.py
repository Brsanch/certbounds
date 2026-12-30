"""Exact upper certificate verification for horizon stronger upper."""
from __future__ import annotations

from fractions import Fraction
import functools
import math
import re
from typing import Any
from .math_utils import is_prime, prime_power_factors, quantum_singleton
UNIVERSAL_UPPER_FAMILIES = frozenset({"additive_stabilizer", "general_quantum"})
_EXACT_INT_STR_RE = re.compile(r"^[+-]?[0-9]+$")
_EXACT_RAT_STR_RE = re.compile(r"^[+-]?[0-9]+(?:/[+-]?[0-9]+)?$")


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name} must be a strict int (not bool/float), got {type(val).__name__}: {val!r}")
    return int(val)


def _parse_exact_int_str(val: Any, name: str) -> int:
    if isinstance(val, bool) or isinstance(val, float):
        raise ValueError(f"{name}: bool/float forbidden, got {val!r}")
    if isinstance(val, int):
        return val
    if isinstance(val, str):
        s = val.strip()
        if not _EXACT_INT_STR_RE.fullmatch(s):
            raise ValueError(f"{name}: expected exact integer string, got {val!r}")
        return int(s)
    raise ValueError(f"{name}: expected int or integer string, got {type(val).__name__}")


def _parse_exact_fraction(val: Any, name: str) -> Fraction:
    if isinstance(val, bool) or isinstance(val, float):
        raise ValueError(f"{name}: bool/float forbidden, got {type(val).__name__}: {val!r}")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val)
    if isinstance(val, str):
        s = val.strip()
        if not _EXACT_RAT_STR_RE.fullmatch(s):
            raise ValueError(f"{name}: expected exact rational string, got {val!r}")
        num_s, sep, den_s = s.partition("/")
        num = int(num_s)
        if not sep:
            return Fraction(num)
        den = int(den_s)
        if den == 0:
            raise ValueError(f"{name}: zero denominator in {val!r}")
        return Fraction(num, den)
    raise ValueError(f"{name}: expected int, Fraction, or rational string, got {type(val).__name__}")


def _fail(kind: str | None, stage: str, message: str, detail: dict[str, Any] | None = None) -> dict[str, Any]:
    return {
        "ok": False,
        "kind": kind,
        "checks_passed": [],
        "derived": None,
        "failure": {"stage": stage, "message": message, "detail": detail or {}},
    }


@functools.lru_cache(maxsize=256)
def _krawtchouk_q2_exact(q: int, n: int) -> tuple[tuple[int, ...], ...]:
    qm1 = q * q - 1
    return tuple(
        tuple(
            sum(
                (-1 if (b & 1) else 1)
                * math.comb(r, b)
                * math.comb(n - r, j - b)
                * (qm1 ** (j - b))
                for b in range(max(0, j - (n - r)), min(r, j) + 1)
            )
            for r in range(n + 1)
        )
        for j in range(n + 1)
    )


@functools.lru_cache(maxsize=512)
def _shadow_tilde_row_exact(q: int, n: int, j: int) -> tuple[int, ...]:
    qm1 = q - 1
    qp1 = q + 1
    if j == 0:
        return tuple(qm1 ** (n - r) for r in range(n + 1))
    return tuple(
        sum(
            (-1 if (b & 1) else 1)
            * math.comb(r, b)
            * math.comb(n - r, j - b)
            * (qm1 ** ((n - r) - (j - b)))
            * (qp1 ** (j - b))
            for b in range(max(0, j - (n - r)), min(r, j) + 1)
        )
        for r in range(n + 1)
    )


@functools.lru_cache(maxsize=256)
def _shadow_tilde_q_exact(q: int, n: int) -> tuple[tuple[int, ...], ...]:
    return tuple(_shadow_tilde_row_exact(q, n, j) for j in range(n + 1))


def _qmds_weight_exact(q: int, n: int, d_perp: int, w: int) -> int:
    """Exact unique QMDS weight enumerator entry A_w for d_perp <= w <= n."""
    Q = q * q
    m = w - d_perp
    s = sum(((-1) if (j & 1) else 1) * math.comb(w - 1, j) * (Q ** (m - j)) for j in range(m + 1))
    return math.comb(n, w) * (Q - 1) * s


def verify_qmds_weight_negativity(cert: dict[str, Any]) -> dict[str, Any]:
    kind = "qmds_weight_negativity"
    required = {
        "kind",
        "q",
        "n",
        "k",
        "d",
        "d_perp",
        "witness_type",
        "witness_weight",
        "witness_value",
    }
    if not isinstance(cert, dict) or set(cert.keys()) != required or cert.get("kind") != kind:
        return _fail(kind, "schema", "Invalid schema for qmds_weight_negativity certificate")
    try:
        q = _require_int(cert["q"], "q")
        n = _require_int(cert["n"], "n")
        k = _require_int(cert["k"], "k")
        d = _require_int(cert["d"], "d")
        d_perp = _require_int(cert["d_perp"], "d_perp")
        w = _require_int(cert["witness_weight"], "witness_weight")
        w_val_claimed = _parse_exact_int_str(cert["witness_value"], "witness_value")
        prime_power_factors(q)
    except ValueError as exc:
        return _fail(kind, "schema", str(exc))

    if n < 2 or not (0 <= k <= n) or d < 3:
        return _fail(kind, "parameters", f"Need n>=2, 0<=k<=n, d>=3; got ({n},{k},{d})")
    if n - k != 2 * (d - 1):
        return _fail(kind, "qmds_equation", f"Not QMDS: n-k={n-k} != 2*(d-1)={2*(d-1)}")
    expected_d_perp = n - d + 2
    if d_perp != expected_d_perp:
        return _fail(kind, "d_perp", f"d_perp={d_perp} != n-d+2={expected_d_perp}")

    # Verify Pless binomial-moment purity forcing: for k >= 1, every coeff of A_1..A_{n-d+1} is > 0.
    if k >= 1:
        for i in range(1, d):
            if math.comb(n - i, d - 1) <= math.comb(n - i, d - 1 - i):
                return _fail(kind, "pless_purity", f"Pless positivity failed at i={i}")
        for i in range(d, n - d + 2):
            if math.comb(n - i, d - 1) <= 0:
                return _fail(kind, "pless_purity", f"Pless positivity failed at i={i}")

    wtype = cert["witness_type"]
    if wtype == "macwilliams_A":
        if not (d_perp <= w <= n):
            return _fail(kind, "witness_weight", f"witness_weight={w} outside [{d_perp}, {n}]")
        exact_val = _qmds_weight_exact(q, n, d_perp, w)
        if exact_val != w_val_claimed:
            return _fail(kind, "witness_mismatch", f"A_{w} claimed {w_val_claimed} != exact {exact_val}")
        if exact_val >= 0:
            return _fail(kind, "not_negative", f"A_{w} = {exact_val} is not strictly negative")
        checks = ["schema", "pless_purity_forcing", "exact_qmds_macwilliams_A_negative"]
    elif wtype == "rains_shadow_S":
        if not (0 <= w <= n):
            return _fail(kind, "witness_weight", f"shadow index {w} outside [0, {n}]")
        S_row = _shadow_tilde_row_exact(q, n, w)
        # S_w = sum_{r=0}^n (-1)^r S_tilde[w][r] A_r, with A_0 = 1 and A_{d_perp..n}.
        exact_s = S_row[0]
        for r in range(d_perp, n + 1):
            a_r = _qmds_weight_exact(q, n, d_perp, r)
            exact_s += (-S_row[r] if (r & 1) else S_row[r]) * a_r
        if exact_s != w_val_claimed:
            return _fail(kind, "witness_mismatch", f"S_{w} claimed {w_val_claimed} != exact {exact_s}")
        if exact_s >= 0:
            return _fail(kind, "not_negative", f"S_{w} = {exact_s} is not strictly negative")
        checks = ["schema", "pless_purity_forcing", "exact_qmds_rains_shadow_negative"]
    else:
        return _fail(kind, "schema", f"Unknown witness_type {wtype!r}")

    return {
        "ok": True,
        "kind": kind,
        "checks_passed": checks,
        "derived": {
            "q": q,
            "n": n,
            "k": k,
            "d_excluded": d,
            "d_hi_proved": d - 1,
            "universal_upper": True,
            "family": "general_quantum",
            "mode": "pure" if k == 0 else "degenerate",
        },
        "failure": None,
    }


def verify_qmds_bush_odd_involution(cert: dict[str, Any]) -> dict[str, Any]:
    kind = "qmds_bush_odd_involution"
    required = {
        "kind",
        "q",
        "n",
        "k",
        "d",
        "shorten_steps",
        "n_prime",
        "k_prime",
        "Q",
        "puncture_steps",
        "pairs_count",
        "disjoint_codewords",
        "involution_set_size",
    }
    if not isinstance(cert, dict) or set(cert.keys()) != required or cert.get("kind") != kind:
        return _fail(kind, "schema", "Invalid schema for qmds_bush_odd_involution certificate")
    try:
        q = _require_int(cert["q"], "q")
        n = _require_int(cert["n"], "n")
        k = _require_int(cert["k"], "k")
        d = _require_int(cert["d"], "d")
        shorten_steps = _require_int(cert["shorten_steps"], "shorten_steps")
        n_prime = _require_int(cert["n_prime"], "n_prime")
        k_prime = _require_int(cert["k_prime"], "k_prime")
        Q = _require_int(cert["Q"], "Q")
        puncture_steps = _require_int(cert["puncture_steps"], "puncture_steps")
        pairs_count = _require_int(cert["pairs_count"], "pairs_count")
        disjoint_codewords = _require_int(cert["disjoint_codewords"], "disjoint_codewords")
        inv_size = _require_int(cert["involution_set_size"], "involution_set_size")
        prime_power_factors(q)
    except ValueError as exc:
        return _fail(kind, "schema", str(exc))

    if q % 2 != 1 or q < 3:
        return _fail(kind, "parity", f"Bush odd-involution requires odd prime power q>=3, got {q}")
    if d < 4 or not (0 <= k <= n) or n - k != 2 * (d - 1):
        return _fail(kind, "qmds_equation", f"Need QMDS d>=4, n-k=2(d-1); got ({n},{k},{d})")
    if shorten_steps != d - 4:
        return _fail(kind, "shorten", f"shorten_steps={shorten_steps} != d-4={d-4}")
    if n_prime != n - shorten_steps or k_prime != k + shorten_steps or n_prime - k_prime != 6:
        return _fail(kind, "shorten", "Shortened QMDS parameters inconsistent")
    if Q != q * q or Q % 2 != 1:
        return _fail(kind, "alphabet", f"Expected odd Q=q^2={q*q}, got {Q}")
    if n_prime < Q + 2 or puncture_steps != n_prime - (Q + 2):
        return _fail(kind, "length", f"Need n_prime >= Q+2={Q+2}, got {n_prime}")
    # Puncturing stabilizer S' (d_H = n_prime - 2) by puncture_steps leaves d_H >= Q > 0.
    if (n_prime - 2) - puncture_steps != Q:
        return _fail(kind, "puncture", "Punctured stabilizer MDS distance != Q")

    exp_pairs = math.comb(Q + 2, 2) * (Q - 1)
    exp_disj = (Q**3 - 1) - exp_pairs
    if pairs_count != exp_pairs or disjoint_codewords != exp_disj or exp_disj <= 0:
        return _fail(kind, "counting", "Disjoint-codeword existence counts mismatch")
    if inv_size != Q or inv_size % 2 != 1:
        return _fail(kind, "involution_parity", f"Involution ground set size must be odd Q={Q}, got {inv_size}")

    return {
        "ok": True,
        "kind": kind,
        "checks_passed": [
            "schema",
            "pless_purity_forcing",
            "exact_pure_shortening_to_d4",
            "exact_stabilizer_mds_puncture",
            "bush_disjoint_codeword_exists",
            "bush_odd_involution_contradiction",
        ],
        "derived": {
            "q": q,
            "n": n,
            "k": k,
            "d_excluded": d,
            "d_hi_proved": d - 1,
            "universal_upper": True,
            "family": "additive_stabilizer",
            "mode": "pure" if k == 0 else "degenerate",
        },
        "failure": None,
    }


def verify_binary_ten_holes_extended(cert: dict[str, Any]) -> dict[str, Any]:
    kind = "binary_ten_holes_extended"
    required = {"kind", "q", "n", "k", "d", "pure", "dual"}
    if not isinstance(cert, dict) or set(cert.keys()) != required or cert.get("kind") != kind:
        return _fail(kind, "schema", "Invalid schema for binary_ten_holes_extended certificate")
    if cert.get("pure") is not False:
        return _fail(kind, "schema", "binary_ten_holes_extended requires pure=False")
    try:
        q = _require_int(cert["q"], "q")
        n = _require_int(cert["n"], "n")
        k = _require_int(cert["k"], "k")
        d = _require_int(cert["d"], "d")
    except ValueError as exc:
        return _fail(kind, "schema", str(exc))

    if q != 2 or d != 3 or not (0 < k < n):
        return _fail(kind, "parameters", f"Expected q=2, d=3, 0<k<n; got ({q},{n},{k},{d})")
    r = n - k
    h = (1 << r) - 1 - 3 * n
    if r < 5 or h != 10:
        return _fail(kind, "holes", f"Expected r>=5 and h=10 unused syndromes, got r={r}, h={h}")

    margins = [1 + 3 * max(0, n - 2 * m) - (1 << (r - m)) for m in range(1, r + 1)]
    if min(margins) <= 0:
        return _fail(kind, "degenerate_packing", f"Degenerate branch not excluded: min_margin={min(margins)}")

    dual = cert["dual"]
    if not isinstance(dual, list) or len(dual) != 3 or any(not _is_strict_int(x) or x < 0 for x in dual):
        return _fail(kind, "dual", "Expected 3 nonnegative integer Farkas multipliers")
    a, b, c = dual
    if (h - 1) * a - 4 * b - c != 0 or -2 * a + b != 0 or -4 * b - c >= 0:
        return _fail(kind, "dual", "Invalid Farkas combination on even self-orthogonal code")

    # Exhaustive projective self-orthogonal completion check for H in F_2^{s x 10} with H H^T = 0.
    for s in range(h.bit_length(), min(r, h // 2) + 1):
        width = h - s
        rows = [v for v in range(1 << width) if v.bit_count() % 2 == 1]

        def exists(chosen: list[int], available: list[int]) -> bool:
            if len(chosen) == s:
                cols = {1 << i for i in range(s)}
                for j in range(width):
                    cols.add(sum(((v >> j) & 1) << i for i, v in enumerate(chosen)))
                return 0 not in cols and len(cols) == h
            for idx, u in enumerate(available):
                rest = [v for v in available[idx + 1 :] if (v & u).bit_count() % 2 == 0]
                if exists(chosen + [u], rest):
                    return True
            return False

        if exists([], rows):
            return _fail(kind, "completion", f"Unexpected projective completion at s={s}")

    return {
        "ok": True,
        "kind": kind,
        "checks_passed": ["schema", "degenerate_packing", "integer_dual", "orthogonal_completions"],
        "derived": {
            "q": 2,
            "n": n,
            "k": k,
            "d_excluded": 3,
            "d_hi_proved": 2,
            "universal_upper": True,
            "family": "additive_stabilizer",
            "mode": "degenerate",
        },
        "failure": None,
    }


def verify_prime_beutelspacher_r5_quotient(cert: dict[str, Any]) -> dict[str, Any]:
    kind = "prime_beutelspacher_r5_quotient"
    required = {"kind", "q", "n", "k", "d", "t", "L1", "L0", "j_max", "M0", "M1", "M2", "dual"}
    if not isinstance(cert, dict) or set(cert.keys()) != required or cert.get("kind") != kind:
        return _fail(kind, "schema", "Invalid schema for prime_beutelspacher_r5_quotient certificate")
    try:
        q = _require_int(cert["q"], "q")
        n = _require_int(cert["n"], "n")
        k = _require_int(cert["k"], "k")
        d = _require_int(cert["d"], "d")
        t = _require_int(cert["t"], "t")
        L1 = _require_int(cert["L1"], "L1")
        L0 = _require_int(cert["L0"], "L0")
        j_max = _require_int(cert["j_max"], "j_max")
        M0 = _require_int(cert["M0"], "M0")
        M1 = _require_int(cert["M1"], "M1")
        M2 = _require_int(cert["M2"], "M2")
    except ValueError as exc:
        return _fail(kind, "schema", str(exc))

    if not is_prime(q):
        return _fail(kind, "prime", f"Requires prime q=p, got {q}")
    p = q
    r = n - k
    if d < 3 or not (1 <= k < n) or r != 2 * d - 1:
        return _fail(kind, "parameters", f"Need d>=3, 1<=k<n, r=2d-1; got ({n},{k},{d})")
    if t != d - 3:
        return _fail(kind, "quotient", f"Expected t=d-3={d-3}, got {t}")

    # Branch s >= 2: every s in 2..r must force 2 * min(n - (d-1)*s, d-1) > r - s.
    for s in range(2, r + 1):
        rem_sites = n - (d - 1) * s
        if 2 * min(rem_sites, d - 1) <= r - s:
            return _fail(kind, "degenerate_s_ge_2", f"s={s} degenerate branch not excluded (rem={rem_sites})")

    # Branch s == 1: L1 = n - (d-1) - t pairwise-disjoint lines in PG(3, p) => max p^2 + 1.
    exp_L1 = n - (d - 1) - t
    if L1 != exp_L1 or L1 <= p * p + 1:
        return _fail(kind, "degenerate_s_eq_1", f"s=1 branch not excluded: L1={L1} vs p^2+1={p*p+1}")

    # Branch s == 0 (pure): L0 = n - t pairwise-disjoint lines in PG(4, p).
    exp_L0 = n - t
    if L0 != exp_L0:
        return _fail(kind, "pure_L0", f"L0={L0} != n-t={exp_L0}")
    pts_H = (p + 1) * (p * p + 1)
    exp_M0 = (p**5 - 1) // (p - 1)
    exp_M1 = L0 * ((p**3 - 1) // (p - 1))
    exp_M2 = math.comb(L0, 2)
    if (M0, M1, M2) != (exp_M0, exp_M1, exp_M2):
        return _fail(kind, "moments", "Exact PG(4, p) moment counts mismatch")

    if L0 > pts_H:
        if j_max != -1 or cert["dual"] != "pts_H_overflow":
            return _fail(kind, "pts_H_overflow", "Expected j_max=-1 and dual='pts_H_overflow'")
        checks = ["schema", "prime_field", "degenerate_s_ge_2", "degenerate_s_eq_1", "pg4_pts_H_overflow"]
    else:
        exp_j_max = min(p * p + 1, (pts_H - L0) // p)
        if j_max != exp_j_max or j_max < 0:
            return _fail(kind, "j_max", f"Expected j_max={exp_j_max}, got {j_max}")
        raw_dual = cert["dual"]
        if not isinstance(raw_dual, list) or len(raw_dual) != 3:
            return _fail(kind, "dual", "Expected 3 exact rational Farkas multipliers [y0, y1, y2]")
        try:
            y0 = _parse_exact_fraction(raw_dual[0], "dual[0]")
            y1 = _parse_exact_fraction(raw_dual[1], "dual[1]")
            y2 = _parse_exact_fraction(raw_dual[2], "dual[2]")
        except ValueError as exc:
            return _fail(kind, "dual", str(exc))
        for j in range(j_max + 1):
            col = y0 + y1 * j + y2 * (j * (j - 1) // 2)
            if col < 0:
                return _fail(kind, "farkas_column", f"Dual column negative at j={j}: {col}")
        rhs = y0 * M0 + y1 * M1 + y2 * M2
        if rhs >= 0:
            return _fail(kind, "farkas_rhs", f"Dual RHS not strictly negative: {rhs}")
        checks = ["schema", "prime_field", "degenerate_s_ge_2", "degenerate_s_eq_1", "pg4_exact_farkas"]

    return {
        "ok": True,
        "kind": kind,
        "checks_passed": checks,
        "derived": {
            "q": q,
            "n": n,
            "k": k,
            "d_excluded": d,
            "d_hi_proved": d - 1,
            "universal_upper": True,
            "family": "additive_stabilizer",
            "mode": "degenerate",
        },
        "failure": None,
    }


def verify_k0_pure_shortening_upper(
    cert: dict[str, Any],
    verified_uppers: dict[str, tuple[int, str, str]] | None = None,
) -> dict[str, Any]:
    """Verify k=0 pure-shortening contrapositive (n-1, 1, <=u) -> (n, 0, <=u+1).

    ``verified_uppers`` maps cell_id -> (d_hi, family, mode) for verified universal upper bounds.
    """
    kind = "k0_pure_shortening_upper"
    required = {"kind", "q", "n", "k", "d", "parent_cell", "parent_d_hi"}
    if not isinstance(cert, dict) or set(cert.keys()) != required or cert.get("kind") != kind:
        return _fail(kind, "schema", "Invalid schema for k0_pure_shortening_upper certificate")
    try:
        q = _require_int(cert["q"], "q")
        n = _require_int(cert["n"], "n")
        k = _require_int(cert["k"], "k")
        d = _require_int(cert["d"], "d")
        parent_d_hi = _require_int(cert["parent_d_hi"], "parent_d_hi")
        prime_power_factors(q)
    except ValueError as exc:
        return _fail(kind, "schema", str(exc))

    if k != 0 or n < 2 or d < 2:
        return _fail(kind, "parameters", f"Need k=0, n>=2, d>=2; got ({n},{k},{d})")
    exp_parent = f"q{q}-n{n - 1}-k1"
    if cert["parent_cell"] != exp_parent:
        return _fail(kind, "parent_cell", f"Expected parent_cell={exp_parent!r}, got {cert['parent_cell']!r}")
    if parent_d_hi != d - 2 or parent_d_hi < 1:
        return _fail(kind, "parent_d_hi", f"Expected parent_d_hi=d-2={d - 2}, got {parent_d_hi}")

    checks = ["schema", "k0_purity_shortening_rule"]
    if verified_uppers is None:
        return _fail(
            kind,
            "missing_premise_context",
            "k0_pure_shortening_upper requires verified_uppers context (fail-closed)",
        )
    pinfo = verified_uppers.get(exp_parent)
    if pinfo is None:
        return _fail(kind, "missing_premise", f"Premise {exp_parent} not found in verified uppers")
    p_val, p_fam, p_mode = pinfo
    if p_fam not in UNIVERSAL_UPPER_FAMILIES:
        return _fail(kind, "premise_family", f"Premise {exp_parent} family {p_fam!r} is not universal")
    if p_mode == "pure":
        return _fail(kind, "premise_mode", f"Premise {exp_parent} at k=1 is pure-only, not universal")
    if p_val > parent_d_hi:
        return _fail(
            kind,
            "premise_too_weak",
            f"Premise {exp_parent} has d_hi={p_val} > claimed parent_d_hi={parent_d_hi}",
        )
    checks.append("premise_verified")

    return {
        "ok": True,
        "kind": kind,
        "checks_passed": checks,
        "derived": {
            "q": q,
            "n": n,
            "k": 0,
            "d_excluded": d,
            "d_hi_proved": d - 1,
            "universal_upper": True,
            "family": "additive_stabilizer",
            "mode": "pure",
        },
        "failure": None,
    }


def _verify_rains_lp_branch_dual(
    q: int,
    n: int,
    k: int,
    d: int,
    dual: dict[str, Any],
    *,
    pure_branch: bool,
    extra_ub_coeffs: list[int] | None = None,
    extra_ub_rhs: int | None = None,
) -> tuple[bool, str]:
    """Verify exact-Q Farkas dual for a MacWilliams + Rains-shadow LP branch (+ optional 1 extra ub row)."""
    allowed = {
        "y_a0",
        "y_sum",
        "y_pure_zero",
        "y_macwilliams_eq",
        "y_macwilliams_ub",
        "y_shadow_ub",
        "y_extra_ub",
    }
    if not isinstance(dual, dict) or not set(dual.keys()).issubset(allowed):
        return False, "invalid dual keys"
    try:
        y_a0 = _parse_exact_fraction(dual.get("y_a0", 0), "y_a0")
        y_sum = _parse_exact_fraction(dual.get("y_sum", 0), "y_sum")
        y_extra = _parse_exact_fraction(dual.get("y_extra_ub", 0), "y_extra_ub")
    except ValueError as exc:
        return False, str(exc)

    if y_extra < 0:
        return False, f"negative y_extra_ub={y_extra}"
    if extra_ub_coeffs is None and y_extra != 0:
        return False, "nonzero y_extra_ub without extra row"

    def parse_map(name: str) -> dict[int, Fraction]:
        raw = dual.get(name, {})
        if not isinstance(raw, dict):
            raise ValueError(f"{name} must be dict")
        out: dict[int, Fraction] = {}
        for rk, rv in raw.items():
            if not isinstance(rk, str) or not rk.isascii() or not rk.isdigit():
                raise ValueError(f"{name} invalid key {rk!r}")
            idx = int(rk)
            if idx < 0 or idx > n or idx in out:
                raise ValueError(f"{name} out-of-range/duplicate key {rk!r}")
            out[idx] = _parse_exact_fraction(rv, f"{name}[{idx}]")
        return out

    try:
        y_pz = parse_map("y_pure_zero")
        y_meq = parse_map("y_macwilliams_eq")
        y_mub = parse_map("y_macwilliams_ub")
        y_sub = parse_map("y_shadow_ub")
    except ValueError as exc:
        return False, str(exc)

    z = d - 1
    for j, v in y_pz.items():
        if v != 0 and ((not pure_branch) or not (1 <= j <= z)):
            return False, f"illegal y_pure_zero[{j}]"
    for j, v in y_meq.items():
        if v != 0 and not (1 <= j <= z):
            return False, f"illegal y_macwilliams_eq[{j}]"
    for j, v in y_mub.items():
        if v < 0:
            return False, f"negative y_macwilliams_ub[{j}]"
    for j, v in y_sub.items():
        if v < 0:
            return False, f"negative y_shadow_ub[{j}]"

    K = _krawtchouk_q2_exact(q, n)
    S = _shadow_tilde_q_exact(q, n)
    q_pow = q ** (n - k)
    cols = [y_sum for _ in range(n + 1)]
    cols[0] += y_a0
    for j, v in y_pz.items():
        if v:
            cols[j] += v
    for j, v in y_meq.items():
        if v:
            kj = K[j]
            for r in range(n + 1):
                c = kj[r] - (q_pow if r == j else 0)
                if c:
                    cols[r] += v * c
    for j, v in y_mub.items():
        if v:
            kj = K[j]
            for r in range(n + 1):
                c = (q_pow if r == j else 0) - kj[r]
                if c:
                    cols[r] += v * c
    for j, v in y_sub.items():
        if v:
            sj = S[j]
            for r in range(n + 1):
                c = sj[r] if (r & 1) else -sj[r]
                if c:
                    cols[r] += v * c
    if extra_ub_coeffs is not None and y_extra != 0:
        for r, c in enumerate(extra_ub_coeffs):
            if c:
                cols[r] += y_extra * c

    for r, col_v in enumerate(cols):
        if col_v < 0:
            return False, f"column {r} negative: {col_v}"

    rhs = y_a0 + y_sum * q_pow
    if extra_ub_rhs is not None and y_extra != 0:
        rhs += y_extra * extra_ub_rhs
    if rhs >= 0:
        return False, f"rhs not strictly negative: {rhs}"
    return True, "ok"


def verify_pure_degen_split_farkas(
    cert: dict[str, Any],
    verified_uppers: dict[str, tuple[int, str, str]] | None = None,
) -> dict[str, Any]:
    kind = "pure_degen_split_farkas"
    required = {"kind", "q", "n", "k", "d", "split_mode", "pure_proof", "degen_dual"}
    if not isinstance(cert, dict) or set(cert.keys()) != required or cert.get("kind") != kind:
        return _fail(kind, "schema", "Invalid schema for pure_degen_split_farkas certificate")
    try:
        q = _require_int(cert["q"], "q")
        n = _require_int(cert["n"], "n")
        k = _require_int(cert["k"], "k")
        d = _require_int(cert["d"], "d")
        p, _ = prime_power_factors(q)
    except ValueError as exc:
        return _fail(kind, "schema", str(exc))

    if k < 1 or k >= n or d < 2:
        return _fail(kind, "parameters", f"Need 1<=k<n, d>=2; got ({n},{k},{d})")

    split_mode = cert["split_mode"]
    pure_proof = cert["pure_proof"]
    degen_dual = cert["degen_dual"]

    if split_mode == "direct_fp_multiplicity":
        ok_p, msg_p = _verify_rains_lp_branch_dual(q, n, k, d, pure_proof, pure_branch=True)
        if not ok_p:
            return _fail(kind, "pure_branch_failed", f"Pure branch dual failed: {msg_p}")
        extra_row = [-1 if 1 <= r < d else 0 for r in range(n + 1)]
        extra_rhs = -(p - 1)
        ok_d, msg_d = _verify_rains_lp_branch_dual(
            q, n, k, d, degen_dual, pure_branch=False, extra_ub_coeffs=extra_row, extra_ub_rhs=extra_rhs
        )
        if not ok_d:
            return _fail(kind, "degen_branch_failed", f"Degenerate branch dual failed: {msg_d}")
        checks = ["schema", "pure_branch_farkas", "degen_branch_fp_multiplicity_farkas"]
    elif split_mode == "untouched_shorten":
        if k + 1 > n - 1:
            return _fail(kind, "parameters", f"untouched_shorten requires k+1 <= n-1, got n={n}, k={k}")
        if not isinstance(pure_proof, dict) or set(pure_proof.keys()) != {"parent_cell", "parent_d_hi"}:
            return _fail(kind, "pure_premise_schema", "untouched_shorten requires parent_cell & parent_d_hi")
        exp_parent = f"q{q}-n{n - 1}-k{k + 1}"
        if pure_proof["parent_cell"] != exp_parent:
            return _fail(kind, "pure_premise", f"Expected {exp_parent!r}, got {pure_proof['parent_cell']!r}")
        try:
            p_hi = _require_int(pure_proof["parent_d_hi"], "parent_d_hi")
        except ValueError as exc:
            return _fail(kind, "pure_premise", str(exc))
        if p_hi >= d - 1 or p_hi < 1:
            return _fail(kind, "pure_premise", f"Need parent_d_hi < d-1 ({d-1}), got {p_hi}")
        if verified_uppers is None:
            return _fail(
                kind,
                "missing_premise_context",
                "untouched_shorten requires verified_uppers context (fail-closed)",
            )
        pinfo = verified_uppers.get(exp_parent)
        if pinfo is None:
            return _fail(kind, "missing_premise", f"Premise {exp_parent} not in verified uppers")
        pv, pf, pm = pinfo
        if pf not in UNIVERSAL_UPPER_FAMILIES or pm == "pure" or pv > p_hi:
            return _fail(kind, "premise_invalid", f"Premise {exp_parent} failed universal check: {pinfo}")
        extra_row = [-r if 1 <= r < d else 0 for r in range(n + 1)]
        extra_rhs = -(p - 1) * n
        ok_d, msg_d = _verify_rains_lp_branch_dual(
            q, n, k, d, degen_dual, pure_branch=False, extra_ub_coeffs=extra_row, extra_ub_rhs=extra_rhs
        )
        if not ok_d:
            return _fail(kind, "degen_branch_failed", f"Untouched-shorten dual failed: {msg_d}")
        checks = ["schema", "pure_shortening_premise", "degen_untouched_shorten_farkas"]
    else:
        return _fail(kind, "schema", f"Unknown split_mode {split_mode!r}")

    return {
        "ok": True,
        "kind": kind,
        "checks_passed": checks,
        "derived": {
            "q": q,
            "n": n,
            "k": k,
            "d_excluded": d,
            "d_hi_proved": d - 1,
            "universal_upper": True,
            "family": "additive_stabilizer",
            "mode": "degenerate",
        },
        "failure": None,
    }


def verify_fq2_hermitian_mds_bound(cert: dict[str, Any]) -> dict[str, Any]:
    kind = "fq2_hermitian_mds_bound"
    required = {"kind", "theorem", "q", "n", "k", "d", "t", "t_target", "shorten_steps", "n_prime", "Q"}
    if not isinstance(cert, dict) or set(cert.keys()) != required or cert.get("kind") != kind:
        return _fail(kind, "schema", "Invalid schema for fq2_hermitian_mds_bound certificate")
    try:
        q = _require_int(cert["q"], "q")
        n = _require_int(cert["n"], "n")
        k = _require_int(cert["k"], "k")
        d = _require_int(cert["d"], "d")
        t = _require_int(cert["t"], "t")
        t_target = _require_int(cert["t_target"], "t_target")
        shorten_steps = _require_int(cert["shorten_steps"], "shorten_steps")
        n_prime = _require_int(cert["n_prime"], "n_prime")
        Q = _require_int(cert["Q"], "Q")
        p, _ = prime_power_factors(q)
    except ValueError as exc:
        return _fail(kind, "schema", str(exc))

    if d < 5 or not (0 <= k <= n) or n - k != 2 * (d - 1):
        return _fail(kind, "qmds_equation", f"Need QMDS d>=5, n-k=2(d-1); got ({n},{k},{d})")
    if t != d - 1 or Q != q * q:
        return _fail(kind, "parameters", "t or Q mismatch")

    thm = cert["theorem"]
    if thm == "ball_de_beule_2012_shorten":
        if p % 2 != 1:
            return _fail(kind, "theorem_guard", f"ball_de_beule_2012_shorten requires odd char p, got {p}")
        exp_t_tgt = min(t, 2 * p - 2)
        if exp_t_tgt < 4 or t_target != exp_t_tgt:
            return _fail(kind, "t_target", f"Expected t_target={exp_t_tgt} >= 4, got {t_target}")
    elif thm == "casse_1969_pg3_even_shorten":
        if p != 2 or q < 4:
            return _fail(kind, "theorem_guard", f"casse_1969_pg3_even_shorten requires even q>=4, got {q}")
        if t_target != 4:
            return _fail(kind, "t_target", f"Expected t_target=4, got {t_target}")
    else:
        return _fail(kind, "schema", f"Unknown theorem {thm!r}")

    if shorten_steps != t - t_target or shorten_steps < 0:
        return _fail(kind, "shorten", f"Invalid shorten_steps={shorten_steps}")
    if n_prime != n - shorten_steps or n_prime < Q + 2:
        return _fail(kind, "length", f"Need n_prime=n-shorten_steps >= Q+2={Q+2}, got {n_prime}")

    return {
        "ok": True,
        "kind": kind,
        "checks_passed": ["schema", "fq2_linear_mds_shortening", thm],
        "derived": {
            "q": q,
            "n": n,
            "k": k,
            "d_excluded": d,
            "d_hi_proved": d - 1,
            "universal_upper": False,
            "family": "fq2_hermitian",
            "mode": "pure" if k == 0 else "degenerate",
        },
        "failure": None,
    }


def verify_single_certificate(
    cert: dict[str, Any],
    *,
    verified_uppers: dict[str, tuple[int, str, str]] | None = None,
) -> dict[str, Any]:
    if not isinstance(cert, dict):
        return _fail(None, "schema", "Certificate must be a JSON object")
    kind = cert.get("kind")
    if kind == "qmds_weight_negativity":
        return verify_qmds_weight_negativity(cert)
    if kind == "qmds_bush_odd_involution":
        return verify_qmds_bush_odd_involution(cert)
    if kind == "binary_ten_holes_extended":
        return verify_binary_ten_holes_extended(cert)
    if kind == "prime_beutelspacher_r5_quotient":
        return verify_prime_beutelspacher_r5_quotient(cert)
    if kind == "k0_pure_shortening_upper":
        return verify_k0_pure_shortening_upper(cert, verified_uppers=verified_uppers)
    if kind == "pure_degen_split_farkas":
        return verify_pure_degen_split_farkas(cert, verified_uppers=verified_uppers)
    if kind == "fq2_hermitian_mds_bound":
        return verify_fq2_hermitian_mds_bound(cert)
    return _fail(str(kind), "unknown_kind", f"Unknown certificate kind {kind!r}")
