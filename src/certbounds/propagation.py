"""Propagation rule, contrapositive, trust monotonicity, and global DAG acyclicity checker (spec §4.1.2)."""

from __future__ import annotations

from dataclasses import dataclass
import math
from pathlib import Path
from typing import Any, Mapping, Sequence

from certbounds.diagnostics import Diagnostic, json_pointer
from certbounds.schemas import load_structured_file
from certbounds.semantics import _is_int, is_prime, is_prime_power, is_subfamily_of

TRUST_RANK: dict[str, int] = {"L2": 2, "L3": 3}

STABILIZER_FAMILIES: frozenset[str] = frozenset(
    {"additive_stabilizer", "fq_linear_stabilizer", "fq2_hermitian", "css", "graph_state"}
)

# Families closed under single-qudit ancilla |0> (Z-stabilizer) lengthening
LENGTHENING_CLOSED_FAMILIES: frozenset[str] = frozenset(
    {"general_quantum", "additive_stabilizer", "fq_linear_stabilizer", "css"}
)

# Families valid as the derived target of puncturing / subcode contrapositives at prime q
STABILIZER_CONTRAPOSITIVE_FAMILIES: frozenset[str] = frozenset(
    {"additive_stabilizer", "fq_linear_stabilizer", "css"}
)

ALLOWED_RULES: frozenset[str] = frozenset({"lengthening", "puncturing", "subcode", "shortening"})

# Two-premise rule (arXiv:quant-ph/9608006 section 4): the direct sum of [[n1, k1, d1]] and
# [[n2, k2, d2]] stabilizer codes on disjoint coordinate blocks is [[n1+n2, k1+k2, min(d1, d2)]].
# It is validated by ``validate_direct_sum_step``; the single-premise validator rejects it.
DIRECT_SUM_RULE = "direct_sum"
ALL_RULES: frozenset[str] = ALLOWED_RULES | {DIRECT_SUM_RULE}

PURE_TO_INF = math.inf


def seed_pure_to(params: Mapping[str, Any], bound: Mapping[str, Any]) -> float | int:
    """Infer a lower bound on nonzero stabilizer weight for a certified seed."""
    k, n = params.get("k"), params.get("n")
    if _is_int(k) and k == n:
        return PURE_TO_INF
    scope = bound.get("scope", {})
    if k == 0 or (isinstance(scope, Mapping) and scope.get("distance_mode") == "pure"):
        value = bound.get("value")
        return value if _is_int(value) and value >= 1 else 1
    return 1


def propagated_pure_to(
    rule: str,
    parent_params: Mapping[str, Any],
    derived_params: Mapping[str, Any],
    premise_pure_to: float | int,
    premise_value: int,
) -> float | int:
    """Carry stabilizer purity through a valid lower-direction v1 step."""
    if rule == "lengthening":
        return 1
    if rule not in {"puncturing", "subcode", "shortening"}:
        raise ValueError(f"Unsupported propagation rule {rule!r}")
    if derived_params["k"] == derived_params["n"]:
        return PURE_TO_INF
    if rule == "puncturing":
        return max(1, premise_pure_to - 1)
    if rule == "shortening":
        # Every nonzero normalizer vector of the premise has weight >= d; the child's
        # stabilizer vectors lift to such vectors with one more coordinate.
        return premise_value - 1
    return min(premise_pure_to, premise_value)


@dataclass(frozen=True)
class PropagationStepCheck:
    """Result of validating a single (premise -> derived) propagation step."""

    ok: bool
    reasons: tuple[str, ...] = ()
    pure_to: float | int | None = None


def validate_single_propagation_step(
    *,
    rule: str,
    direction: str,
    parent_params: Mapping[str, Any],
    premise_bound: Mapping[str, Any],
    derived_params: Mapping[str, Any],
    derived_bound: Mapping[str, Any],
    premise_pure_to: float | int | None = None,
) -> PropagationStepCheck:
    """Validate one single-parent v1 propagation step against all §4.1.2 soundness rules."""
    reasons: list[str] = []

    if rule == DIRECT_SUM_RULE:
        return PropagationStepCheck(
            False, ("direct_sum has two premises and is checked by validate_direct_sum_step",)
        )
    if rule not in ALLOWED_RULES:
        return PropagationStepCheck(False, (f"Unsupported propagation rule {rule!r}",))
    if direction not in {"lower", "upper"}:
        return PropagationStepCheck(False, (f"Unsupported propagation direction {direction!r}",))

    q_p, n_p, k_p = parent_params.get("q"), parent_params.get("n"), parent_params.get("k")
    q_d, n_d, k_d = derived_params.get("q"), derived_params.get("n"), derived_params.get("k")

    if not all(_is_int(v) for v in (q_p, n_p, k_p, q_d, n_d, k_d)):
        return PropagationStepCheck(False, ("Parent and derived parameters (q, n, k) must be integers",))
    assert _is_int(q_p) and _is_int(n_p) and _is_int(k_p)
    assert _is_int(q_d) and _is_int(n_d) and _is_int(k_d)

    if q_d != q_p:
        reasons.append(f"Dimension mismatch: derived q={q_d} != premise q={q_p}")
    if not is_prime_power(q_p):
        reasons.append(f"q={q_p} is not a prime power")
    if n_p < 1 or not (0 <= k_p <= n_p):
        reasons.append(f"Invalid premise parameters (n={n_p}, k={k_p}): require n >= 1 and 0 <= k <= n")
    if n_d < 1 or not (0 <= k_d <= n_d):
        reasons.append(f"Invalid derived parameters (n={n_d}, k={k_d}): require n >= 1 and 0 <= k <= n")

    trust_p = premise_bound.get("trust_level")
    trust_d = derived_bound.get("trust_level")
    if trust_p not in TRUST_RANK:
        reasons.append(f"Premise bound must be certified (L2/L3), got trust_level={trust_p!r}")
    if trust_d not in TRUST_RANK:
        reasons.append(f"Derived bound must be certified (L2/L3), got trust_level={trust_d!r}")
    if trust_p in TRUST_RANK and trust_d in TRUST_RANK:
        if TRUST_RANK[trust_d] > TRUST_RANK[trust_p]:
            reasons.append(
                f"Trust monotonicity violated: derived {trust_d} > premise {trust_p}"
            )

    val_p = premise_bound.get("value")
    val_d = derived_bound.get("value")
    if not _is_int(val_p) or not _is_int(val_d) or val_p < 1 or val_d < 1:
        reasons.append(f"Premise value ({val_p!r}) and derived value ({val_d!r}) must be positive integers")
        return PropagationStepCheck(False, tuple(reasons))
    if n_p >= 1 and 0 <= k_p <= n_p and val_p > n_p - k_p + 1:
        reasons.append(f"Premise value {val_p} exceeds n_p - k_p + 1 = {n_p - k_p + 1}")
    if n_d >= 1 and 0 <= k_d <= n_d and val_d > n_d - k_d + 1:
        reasons.append(f"Derived value {val_d} exceeds n_d - k_d + 1 = {n_d - k_d + 1}")

    scope_p = premise_bound.get("scope", {})
    scope_d = derived_bound.get("scope", {})
    if not isinstance(scope_p, Mapping) or not isinstance(scope_d, Mapping):
        return PropagationStepCheck(False, ("Premise and derived bounds must have scope objects",))

    if scope_p.get("assumptions"):
        reasons.append("Premise bound must have assumptions == []")
    if scope_d.get("assumptions"):
        reasons.append("Derived bound must have assumptions == []")

    fam_p = scope_p.get("code_family")
    fam_d = scope_d.get("code_family")
    sub_p = scope_p.get("subfamily")
    sub_d = scope_d.get("subfamily")
    mode_p = scope_p.get("distance_mode")
    mode_d = scope_d.get("distance_mode")

    if not isinstance(fam_p, str) or not isinstance(fam_d, str):
        return PropagationStepCheck(False, ("Premise and derived scopes must declare code_family",))

    if k_p >= 1 and fam_p == "graph_state":
        reasons.append(f"Premise code_family=='graph_state' is invalid when k_p={k_p} >= 1")
    if k_d >= 1 and fam_d == "graph_state":
        reasons.append(f"Derived code_family=='graph_state' is invalid when k_d={k_d} >= 1")

    if direction == "lower":
        # Arbitrary named subfamilies are not proved closed under v1 single-parent propagations
        if sub_d is not None:
            reasons.append(
                f"Lower-direction propagation cannot claim arbitrary derived subfamily {sub_d!r} in v1"
            )
    elif direction == "upper":
        if mode_d != "degenerate":
            reasons.append(
                f"Upper-direction propagation requires derived distance_mode=='degenerate', got {mode_d!r}"
            )
        if mode_p != "degenerate":
            reasons.append(
                f"Upper-direction propagation contrapositive is forbidden from premise distance_mode={mode_p!r} (must be 'degenerate')"
            )
        if sub_p is not None:
            reasons.append(
                f"Upper-direction propagation cannot propagate from arbitrary restricted subfamily {sub_p!r} in v1"
            )

    prime_q = is_prime(q_p)
    parent_pure_to = (
        seed_pure_to(parent_params, premise_bound) if premise_pure_to is None else premise_pure_to
    ) if direction == "lower" else None

    # ------------------------------------------------------------------
    # Rule 1: lengthening
    # ------------------------------------------------------------------
    if rule == "lengthening" and direction == "lower":
        if n_d != n_p + 1 or k_d != k_p:
            reasons.append(
                f"lengthening (lower) requires derived (n+1, k)=({n_p + 1}, {k_p}), got ({n_d}, {k_d})"
            )
        if k_p < 1:
            reasons.append("lengthening (lower) is strictly forbidden at k == 0")
        if fam_p not in STABILIZER_FAMILIES:
            reasons.append(f"lengthening (lower) requires a stabilizer premise family, got {fam_p!r}")
        if mode_d != "degenerate":
            reasons.append(
                f"lengthening (lower) requires derived distance_mode=='degenerate', got {mode_d!r}"
            )
        valid_derived_fam = fam_d in {"additive_stabilizer", "general_quantum"} or (
            fam_d in {"fq_linear_stabilizer", "css"} and is_subfamily_of(fam_p, fam_d)
        )
        if not valid_derived_fam:
            reasons.append(
                f"lengthening (lower) cannot derive family {fam_d!r} from premise family {fam_p!r}"
            )
        if val_d > val_p:
            reasons.append(
                f"lengthening (lower) derived d_lower={val_d} cannot exceed premise d_lower={val_p}"
            )

    elif rule == "lengthening" and direction == "upper":
        if n_p != n_d + 1 or k_p != k_d:
            reasons.append(
                f"lengthening (upper) requires premise (n+1, k)=({n_d + 1}, {k_d}), got ({n_p}, {k_p})"
            )
        if k_d < 1 or k_p < 1:
            reasons.append("lengthening (upper) is strictly forbidden at k == 0")
        if fam_p not in LENGTHENING_CLOSED_FAMILIES:
            reasons.append(
                f"lengthening (upper) premise family {fam_p!r} is not closed under ancilla Z-lengthening"
            )
        if not is_subfamily_of(fam_d, fam_p):
            reasons.append(
                f"lengthening (upper) premise family {fam_p!r} does not cover derived family {fam_d!r}"
            )
        if val_d < val_p:
            reasons.append(
                f"lengthening (upper) derived d_upper={val_d} cannot be tighter than premise d_upper={val_p}"
            )

    # ------------------------------------------------------------------
    # Rule 2: puncturing
    # ------------------------------------------------------------------
    elif rule == "puncturing" and direction == "lower":
        if n_d != n_p - 1 or k_d != k_p:
            reasons.append(
                f"puncturing (lower) requires derived (n-1, k)=({n_p - 1}, {k_p}), got ({n_d}, {k_d})"
            )
        if n_p < 2:
            reasons.append(f"puncturing (lower) requires premise n >= 2, got n={n_p}")
        if val_p < 2:
            reasons.append(f"puncturing (lower) requires premise d >= 2, got d={val_p}")
        if not ((prime_q and fam_p in STABILIZER_FAMILIES) or is_subfamily_of(fam_p, "fq_linear_stabilizer")):
            reasons.append(
                f"puncturing (lower) requires prime q or fq_linear_stabilizer premise (got q={q_p}, family={fam_p!r})"
            )
        if k_p == 0:
            # arXiv:quant-ph/9608006 Thm 6(d) at k = 0: symplectic reduction of a stabilizer
            # state of pure distance d gives a state of pure distance >= d - 1.
            if mode_p != "pure":
                reasons.append(
                    f"puncturing (lower) at k == 0 requires a pure premise, got distance_mode={mode_p!r}"
                )
            if mode_d != "pure":
                reasons.append(
                    f"puncturing (lower) at k == 0 requires derived distance_mode=='pure', got {mode_d!r}"
                )
        elif mode_d != "degenerate":
            reasons.append(
                f"puncturing (lower) requires derived distance_mode=='degenerate', got {mode_d!r}"
            )
        valid_derived_fam = fam_d in {"additive_stabilizer", "general_quantum"} or (
            fam_d == "fq_linear_stabilizer" and is_subfamily_of(fam_p, "fq_linear_stabilizer")
        ) or (fam_d == "css" and fam_p == "css")
        if not valid_derived_fam:
            reasons.append(
                f"puncturing (lower) cannot derive family {fam_d!r} from premise family {fam_p!r}"
            )
        if val_d > val_p - 1:
            reasons.append(
                f"puncturing (lower) derived d_lower={val_d} cannot exceed premise d_lower - 1 = {val_p - 1}"
            )

    elif rule == "puncturing" and direction == "upper":
        if n_p != n_d - 1 or k_p != k_d:
            reasons.append(
                f"puncturing (upper) requires premise (n-1, k)=({n_d - 1}, {k_d}), got ({n_p}, {k_p})"
            )
        if n_p < 1:
            reasons.append(f"puncturing (upper) requires premise n - 1 >= 1, got {n_p}")
        if k_p < 1 or k_d < 1:
            reasons.append(f"puncturing (upper) requires k >= 1, got k={k_d}")
        if fam_p not in LENGTHENING_CLOSED_FAMILIES:
            reasons.append(f"puncturing (upper) unsupported premise family {fam_p!r}")
        if not is_subfamily_of(fam_d, fam_p):
            reasons.append(
                f"puncturing (upper) premise family {fam_p!r} does not cover derived family {fam_d!r}"
            )
        if prime_q:
            if fam_d not in STABILIZER_CONTRAPOSITIVE_FAMILIES:
                reasons.append(
                    f"puncturing (upper) at prime q={q_p} applies to stabilizer families, got derived {fam_d!r}"
                )
        else:
            if not is_subfamily_of(fam_d, "fq_linear_stabilizer"):
                reasons.append(
                    f"puncturing (upper) at non-prime q={q_p} requires fq_linear_stabilizer derived family, got {fam_d!r}"
                )
        if val_d < val_p + 1:
            reasons.append(
                f"puncturing (upper) derived d_upper={val_d} cannot be tighter than premise d_upper + 1 = {val_p + 1}"
            )

    # ------------------------------------------------------------------
    # Rule 3: subcode
    # ------------------------------------------------------------------
    elif rule == "subcode" and direction == "lower":
        if n_d != n_p or k_d != k_p - 1:
            reasons.append(
                f"subcode (lower) requires derived (n, k-1)=({n_p}, {k_p - 1}), got ({n_d}, {k_d})"
            )
        if k_p < 1:
            reasons.append(f"subcode (lower) requires premise k >= 1, got k={k_p}")
        if not ((prime_q and fam_p in STABILIZER_FAMILIES) or is_subfamily_of(fam_p, "fq_linear_stabilizer")):
            reasons.append(
                f"subcode (lower) requires prime q or fq_linear_stabilizer premise (got q={q_p}, family={fam_p!r})"
            )
        if k_p >= 2:
            if mode_d != "degenerate":
                reasons.append(
                    f"subcode (lower) at k >= 2 requires derived distance_mode=='degenerate', got {mode_d!r}"
                )
        elif k_p == 1:
            assert parent_pure_to is not None
            if not parent_pure_to >= val_d:
                reasons.append(
                    f"subcode (lower) at k == 1 -> k == 0 requires premise pure_to >= needed weight "
                    f"{val_d}, got pure_to={parent_pure_to} (premise distance_mode=='pure' "
                    f"would certify purity through the premise value; got {mode_p!r})"
                )
            if mode_d != "pure":
                reasons.append(
                    f"subcode (lower) at k == 1 -> k == 0 requires derived distance_mode=='pure', got {mode_d!r}"
                )
        valid_derived_fam = fam_d in {"additive_stabilizer", "general_quantum"} or (
            fam_d == "fq_linear_stabilizer" and is_subfamily_of(fam_p, "fq_linear_stabilizer")
        ) or (fam_d == "css" and fam_p == "css")
        if not valid_derived_fam:
            reasons.append(
                f"subcode (lower) cannot derive family {fam_d!r} from premise family {fam_p!r}"
            )
        if val_d > val_p:
            reasons.append(
                f"subcode (lower) derived d_lower={val_d} cannot exceed premise d_lower={val_p}"
            )

    elif rule == "subcode" and direction == "upper":
        if n_p != n_d or k_p != k_d - 1:
            reasons.append(
                f"subcode (upper) requires premise (n, k-1)=({n_d}, {k_d - 1}), got ({n_p}, {k_p})"
            )
        if k_d < 2:
            reasons.append(
                f"subcode (upper) is strictly forbidden at derived k == {k_d} (requires k >= 2 so premise k-1 >= 1)"
            )
        if fam_p not in LENGTHENING_CLOSED_FAMILIES:
            reasons.append(f"subcode (upper) unsupported premise family {fam_p!r}")
        if not is_subfamily_of(fam_d, fam_p):
            reasons.append(
                f"subcode (upper) premise family {fam_p!r} does not cover derived family {fam_d!r}"
            )
        if prime_q:
            if fam_d not in STABILIZER_CONTRAPOSITIVE_FAMILIES:
                reasons.append(
                    f"subcode (upper) at prime q={q_p} applies to stabilizer families, got derived {fam_d!r}"
                )
        else:
            if not is_subfamily_of(fam_d, "fq_linear_stabilizer"):
                reasons.append(
                    f"subcode (upper) at non-prime q={q_p} requires fq_linear_stabilizer derived family, got {fam_d!r}"
                )
        if val_d < val_p:
            reasons.append(
                f"subcode (upper) derived d_upper={val_d} cannot be tighter than premise d_upper={val_p}"
            )

    # ------------------------------------------------------------------
    # Rule 4: shortening (lower only; arXiv:quant-ph/9608006 Thm 6(b))
    # ------------------------------------------------------------------
    elif rule == "shortening" and direction == "lower":
        if n_d != n_p - 1 or k_d != k_p + 1:
            reasons.append(
                f"shortening (lower) requires derived (n-1, k+1)=({n_p - 1}, {k_p + 1}), got ({n_d}, {k_d})"
            )
        if n_p < 2:
            reasons.append(f"shortening (lower) requires premise n >= 2, got n={n_p}")
        if k_p + 1 > n_p - 1:
            reasons.append(f"shortening (lower) requires k + 1 <= n - 1, got (n={n_p}, k={k_p})")
        if val_p < 2:
            reasons.append(f"shortening (lower) requires premise d >= 2, got d={val_p}")
        assert parent_pure_to is not None
        if not parent_pure_to >= val_p:
            reasons.append(
                f"shortening (lower) requires a pure premise (pure_to >= d = {val_p}), got pure_to={parent_pure_to}"
            )
        if not ((prime_q and fam_p in STABILIZER_FAMILIES) or is_subfamily_of(fam_p, "fq_linear_stabilizer")):
            reasons.append(
                f"shortening (lower) requires prime q or fq_linear_stabilizer premise (got q={q_p}, family={fam_p!r})"
            )
        if mode_d != "degenerate":
            reasons.append(
                f"shortening (lower) requires derived distance_mode=='degenerate', got {mode_d!r}"
            )
        valid_derived_fam = fam_d in {"additive_stabilizer", "general_quantum"} or (
            fam_d == "fq_linear_stabilizer" and is_subfamily_of(fam_p, "fq_linear_stabilizer")
        )
        if not valid_derived_fam:
            reasons.append(
                f"shortening (lower) cannot derive family {fam_d!r} from premise family {fam_p!r}"
            )
        if val_d > val_p - 1:
            reasons.append(
                f"shortening (lower) derived d_lower={val_d} cannot exceed premise d_lower - 1 = {val_p - 1}"
            )

    elif rule == "shortening":
        reasons.append("shortening is a lower-direction rule only")

    pure_to = None
    if not reasons and direction == "lower":
        assert parent_pure_to is not None
        pure_to = propagated_pure_to(rule, parent_params, derived_params, parent_pure_to, val_p)
    return PropagationStepCheck(ok=not reasons, reasons=tuple(reasons), pure_to=pure_to)


def validate_direct_sum_step(
    *,
    direction: str,
    first_params: Mapping[str, Any],
    first_bound: Mapping[str, Any],
    second_params: Mapping[str, Any],
    second_bound: Mapping[str, Any],
    derived_params: Mapping[str, Any],
    derived_bound: Mapping[str, Any],
    first_pure_to: float | int | None = None,
    second_pure_to: float | int | None = None,
) -> PropagationStepCheck:
    """Validate a two-premise direct sum step (arXiv:quant-ph/9608006 section 4).

    Stabilizers on disjoint coordinate blocks: [[n1, k1, d1]] + [[n2, k2, d2]] gives
    [[n1 + n2, k1 + k2, min(d1, d2)]].  Lower direction only.  Trust is the weaker premise,
    the derived family must be implied by both premise families, and stabilizer purity is
    the minimum of the premise purities.  ``k = 0`` premises count with their pure distance
    (their normalizer is their stabilizer); the derived bound is pure exactly when k1 + k2 = 0.
    """
    reasons: list[str] = []
    if direction != "lower":
        return PropagationStepCheck(False, ("direct_sum is a lower-direction rule only",))
    params = (first_params, second_params, derived_params)
    keys = ("q", "n", "k")
    if not all(_is_int(pp.get(x)) for pp in params for x in keys):
        return PropagationStepCheck(False, ("Premise and derived parameters (q, n, k) must be integers",))
    (q1, n1, k1), (q2, n2, k2), (qd, nd, kd) = (tuple(pp[x] for x in keys) for pp in params)
    if not (q1 == q2 == qd):
        reasons.append(f"Dimension mismatch: premises q={q1}, q={q2}, derived q={qd}")
    if not is_prime_power(qd):
        reasons.append(f"q={qd} is not a prime power")
    for label, n_, k_ in (("first premise", n1, k1), ("second premise", n2, k2), ("derived", nd, kd)):
        if n_ < 1 or not (0 <= k_ <= n_):
            reasons.append(f"Invalid {label} parameters (n={n_}, k={k_}): require n >= 1 and 0 <= k <= n")
    if nd != n1 + n2 or kd != k1 + k2:
        reasons.append(
            f"direct_sum requires derived (n1+n2, k1+k2)=({n1 + n2}, {k1 + k2}), got ({nd}, {kd})"
        )

    trusts = [b.get("trust_level") for b in (first_bound, second_bound, derived_bound)]
    if any(t not in TRUST_RANK for t in trusts):
        reasons.append(f"Premise and derived bounds must be certified (L2/L3), got {trusts!r}")
    elif TRUST_RANK[trusts[2]] > min(TRUST_RANK[trusts[0]], TRUST_RANK[trusts[1]]):
        reasons.append(
            f"Trust monotonicity violated: derived {trusts[2]} > weaker premise "
            f"{min(trusts[:2], key=lambda t: TRUST_RANK[t])}"
        )

    vals = [b.get("value") for b in (first_bound, second_bound, derived_bound)]
    if not all(_is_int(v) and v >= 1 for v in vals):
        reasons.append(f"Premise and derived values must be positive integers, got {vals!r}")
        return PropagationStepCheck(False, tuple(reasons))
    v1, v2, vd = vals
    if vd > min(v1, v2):
        reasons.append(f"direct_sum derived d_lower={vd} cannot exceed min(premise d_lower) = {min(v1, v2)}")
    for label, n_, k_, v_ in (("first premise", n1, k1, v1), ("second premise", n2, k2, v2), ("derived", nd, kd, vd)):
        if n_ >= 1 and 0 <= k_ <= n_ and v_ > n_ - k_ + 1:
            reasons.append(f"{label} value {v_} exceeds n - k + 1 = {n_ - k_ + 1}")

    scopes = [b.get("scope") for b in (first_bound, second_bound, derived_bound)]
    if not all(isinstance(sc, Mapping) for sc in scopes):
        return PropagationStepCheck(False, ("Premise and derived bounds must have scope objects",))
    s1, s2, sd = scopes
    for label, sc in (("First premise", s1), ("Second premise", s2), ("Derived", sd)):
        if sc.get("assumptions"):
            reasons.append(f"{label} bound must have assumptions == []")
    if sd.get("subfamily") is not None:
        reasons.append(f"direct_sum cannot claim arbitrary derived subfamily {sd.get('subfamily')!r}")
    fam1, fam2, famd = s1.get("code_family"), s2.get("code_family"), sd.get("code_family")
    for label, fam, k_ in (("first premise", fam1, k1), ("second premise", fam2, k2)):
        if fam not in STABILIZER_FAMILIES:
            reasons.append(f"direct_sum requires stabilizer premise families, got {label} {fam!r}")
        elif fam == "graph_state" and k_ >= 1:
            reasons.append(f"{label} code_family=='graph_state' is invalid when k={k_} >= 1")
    valid_derived_fam = famd in {"additive_stabilizer", "general_quantum"} or (
        famd == "fq_linear_stabilizer"
        and isinstance(fam1, str) and isinstance(fam2, str)
        and is_subfamily_of(fam1, "fq_linear_stabilizer")
        and is_subfamily_of(fam2, "fq_linear_stabilizer")
    )
    if not valid_derived_fam:
        reasons.append(f"direct_sum cannot derive family {famd!r} from premise families {fam1!r}, {fam2!r}")
    mode1, mode2, moded = s1.get("distance_mode"), s2.get("distance_mode"), sd.get("distance_mode")
    for label, mode, k_ in (("first premise", mode1, k1), ("second premise", mode2, k2)):
        if k_ == 0 and mode != "pure":
            reasons.append(f"direct_sum {label} at k == 0 must be pure, got distance_mode={mode!r}")
    expected_mode = "pure" if kd == 0 else "degenerate"
    if moded != expected_mode:
        reasons.append(f"direct_sum requires derived distance_mode=={expected_mode!r}, got {moded!r}")

    pt1 = seed_pure_to(first_params, first_bound) if first_pure_to is None else first_pure_to
    pt2 = seed_pure_to(second_params, second_bound) if second_pure_to is None else second_pure_to
    if reasons:
        return PropagationStepCheck(False, tuple(reasons))
    return PropagationStepCheck(True, (), min(pt1, pt2))


def _iter_active_certified_bounds(
    cell: Mapping[str, Any],
) -> list[tuple[str, str, Mapping[str, Any]]]:
    """Return [(direction, json_pointer, bound_dict)] for certified & subfamily_bounds."""
    out: list[tuple[str, str, Mapping[str, Any]]] = []
    certified = cell.get("certified")
    if isinstance(certified, Mapping):
        if isinstance(certified.get("d_lower"), Mapping):
            out.append(("lower", "/certified/d_lower", certified["d_lower"]))
        if isinstance(certified.get("d_upper"), Mapping):
            out.append(("upper", "/certified/d_upper", certified["d_upper"]))
    for idx, entry in enumerate(cell.get("subfamily_bounds", [])):
        if isinstance(entry, Mapping) and isinstance(entry.get("bound"), Mapping):
            direction = entry.get("direction")
            if direction in {"lower", "upper"}:
                out.append((direction, json_pointer(["subfamily_bounds", idx, "bound"]), entry["bound"]))
    return out


def _iter_history_certified_bounds(
    cell: Mapping[str, Any],
) -> list[tuple[str, str, Mapping[str, Any]]]:
    """Return [(direction, json_pointer, bound_dict)] for superseded history entries."""
    out: list[tuple[str, str, Mapping[str, Any]]] = []
    for idx, entry in enumerate(cell.get("history", [])):
        if isinstance(entry, Mapping) and isinstance(entry.get("bound"), Mapping):
            direction = entry.get("direction")
            if direction in {"lower", "upper"}:
                out.append((direction, json_pointer(["history", idx, "bound"]), entry["bound"]))
    return out


def _detect_cycles(
    edges: Mapping[tuple[str, str], list[tuple[tuple[str, str], str, str]]],
) -> list[Diagnostic]:
    """Deterministic 3-color DFS cycle detection on (cell_id, direction) dependency graph."""
    WHITE, GRAY, BLACK = 0, 1, 2
    color: dict[tuple[str, str], int] = {}
    reported_cycles: set[tuple[tuple[str, str], ...]] = set()
    diagnostics: list[Diagnostic] = []

    all_nodes = sorted(set(edges.keys()) | {dst for lst in edges.values() for dst, _, _ in lst})

    def dfs(node: tuple[str, str], stack: list[tuple[str, str]]) -> None:
        color[node] = GRAY
        stack.append(node)
        for dst, display_path, ptr in edges.get(node, ()):
            dst_color = color.get(dst, WHITE)
            if dst_color == GRAY:
                idx = stack.index(dst)
                cycle_nodes = tuple(stack[idx:])
                # Canonicalize rotation so each cycle is reported once
                min_pos = min(range(len(cycle_nodes)), key=lambda i: cycle_nodes[i])
                canon = cycle_nodes[min_pos:] + cycle_nodes[:min_pos]
                if canon not in reported_cycles:
                    reported_cycles.add(canon)
                    chain = " -> ".join(f"{cid}({d})" for cid, d in (*cycle_nodes, dst))
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            ptr,
                            "propagation_cycle",
                            f"Directed cycle in propagation dependency graph: {chain}",
                        )
                    )
            elif dst_color == WHITE:
                dfs(dst, stack)
        stack.pop()
        color[node] = BLACK

    for node in all_nodes:
        if color.get(node, WHITE) == WHITE:
            dfs(node, [])

    return diagnostics


def validate_propagation_graph(
    cells: Mapping[str, tuple[str, dict[str, Any]]],
    lower_purity_out: dict[str, float | int | None] | None = None,
) -> list[Diagnostic]:
    """Validate all propagation_step entries and global DAG acyclicity across a set of cell records.

    Args:
        cells: mapping cell_id -> (display_path, cell_dict)
        lower_purity_out: if given, filled with the purity (``pure_to``) the validator grants
            each cell's active certified lower bound (None when no valid chain exists).
    """
    diagnostics: list[Diagnostic] = []
    edges: dict[tuple[str, str], list[tuple[tuple[str, str], str, str]]] = {}

    def premise_candidates(
        parent_cell: Mapping[str, Any], direction: str, is_history: bool,
    ) -> list[tuple[str, Mapping[str, Any], bool]]:
        pool = [(d, p, b, False) for d, p, b in _iter_active_certified_bounds(parent_cell)]
        if is_history:
            pool += [(d, p, b, True) for d, p, b in _iter_history_certified_bounds(parent_cell)]
        return [(p, b, h) for d, p, b, h in pool if d == direction]

    purity_cache: dict[tuple[str, str, bool], float | int | None] = {}
    purity_visiting: set[tuple[str, str, bool]] = set()

    def chain_pure_to(
        cell_id: str, ptr: str, bound: Mapping[str, Any], is_history: bool,
    ) -> float | int | None:
        """Maximum purity from a valid lower chain, respecting each bound's history status."""
        # The history flag is part of the key: a historical bound may draw on historical
        # premises, an active bound may not, so the two can carry different guarantees.
        key = (cell_id, ptr, is_history)
        if key in purity_cache:
            return purity_cache[key]
        if key in purity_visiting:
            return None  # Cycles receive their own diagnostics below.
        params = cells[cell_id][1].get("parameters", {})
        cert = bound.get("certificate", {})
        if not isinstance(cert, Mapping) or cert.get("certificate_kind") != "propagation_step":
            result = seed_pure_to(params, bound)
            if isinstance(cert, Mapping) and cert.get("certificate_kind") == "lean_theorem":
                # A propagation replay promoted to L3 keeps the purity of the recorded lower
                # step it superseded (the Lean replay node carries the same purity in its
                # Meta); otherwise promoting a premise would orphan its L2 children.  The
                # family lattice does not show two existential bounds share a witness, so the
                # Lean bound inherits purity from a historical step only in the exact same
                # code_family, with a declared string family on each side (a missing or
                # malformed scope matches nothing, including when both sides lack a family).
                lean_scope = bound.get("scope")
                lean_family = lean_scope.get("code_family") if isinstance(lean_scope, Mapping) else None
                purity_visiting.add(key)
                for h_dir, h_ptr, h_bound in _iter_history_certified_bounds(cells[cell_id][1]):
                    h_cert = h_bound.get("certificate", {})
                    h_scope = h_bound.get("scope")
                    h_family = h_scope.get("code_family") if isinstance(h_scope, Mapping) else None
                    if (h_dir == "lower" and isinstance(h_cert, Mapping)
                            and h_cert.get("certificate_kind") == "propagation_step"
                            and h_bound.get("value") == bound.get("value")
                            and isinstance(lean_family, str) and isinstance(h_family, str)
                            and lean_family == h_family):
                        h_purity = chain_pure_to(cell_id, h_ptr, h_bound, True)
                        if h_purity is not None:
                            result = max(result, h_purity)
                purity_visiting.remove(key)
            purity_cache[key] = result
            return result

        prop = cert.get("propagation", {})
        if not isinstance(prop, Mapping) or prop.get("direction") != "lower":
            return None
        if prop.get("rule") == DIRECT_SUM_RULE:
            purity_visiting.add(key)
            result = direct_sum_purity(cell_id, bound, prop, is_history)[0]
            purity_visiting.remove(key)
            purity_cache[key] = result
            return result
        parent_id = prop.get("parent_cell_id")
        if not isinstance(parent_id, str) or parent_id not in cells or parent_id == cell_id:
            return None
        parent_cell = cells[parent_id][1]
        purity_visiting.add(key)
        result = None
        for p_ptr, p_bound, p_history in premise_candidates(parent_cell, "lower", is_history):
            parent_purity = chain_pure_to(parent_id, p_ptr, p_bound, p_history)
            if parent_purity is None:
                continue
            check = validate_single_propagation_step(
                rule=str(prop.get("rule")), direction="lower",
                parent_params=parent_cell.get("parameters", {}), premise_bound=p_bound,
                derived_params=params, derived_bound=bound, premise_pure_to=parent_purity,
            )
            if check.ok and check.pure_to is not None:
                result = check.pure_to if result is None else max(result, check.pure_to)
        purity_visiting.remove(key)
        purity_cache[key] = result
        return result

    def direct_sum_purity(
        cell_id: str, bound: Mapping[str, Any], prop: Mapping[str, Any], is_history: bool,
    ) -> tuple[float | int | None, list[str]]:
        """Best purity over all valid premise pairs of a direct_sum step, plus failure details."""
        ids = (prop.get("parent_cell_id"), prop.get("second_parent_cell_id"))
        details: list[str] = []
        if not all(isinstance(i, str) and i in cells and i != cell_id for i in ids):
            return None, [f"direct_sum premises {ids!r} must be two existing cells other than {cell_id}"]
        first_id, second_id = ids
        first_cell, second_cell = cells[first_id][1], cells[second_id][1]
        derived_params = cells[cell_id][1].get("parameters", {})
        result: float | int | None = None
        for p1, b1, h1 in premise_candidates(first_cell, "lower", is_history):
            pt1 = chain_pure_to(first_id, p1, b1, h1)
            if pt1 is None:
                details.append(f"{first_id}{p1}: no valid lower propagation chain for pure_to")
                continue
            for p2, b2, h2 in premise_candidates(second_cell, "lower", is_history):
                pt2 = chain_pure_to(second_id, p2, b2, h2)
                if pt2 is None:
                    details.append(f"{second_id}{p2}: no valid lower propagation chain for pure_to")
                    continue
                check = validate_direct_sum_step(
                    direction="lower",
                    first_params=first_cell.get("parameters", {}), first_bound=b1,
                    second_params=second_cell.get("parameters", {}), second_bound=b2,
                    derived_params=derived_params, derived_bound=bound,
                    first_pure_to=pt1, second_pure_to=pt2,
                )
                if check.ok and check.pure_to is not None:
                    result = check.pure_to if result is None else max(result, check.pure_to)
                else:
                    details.append(f"{first_id}{p1} + {second_id}{p2}: {'; '.join(check.reasons)}")
        return result, details

    for cell_id in sorted(cells.keys()):
        display_path, cell = cells[cell_id]
        derived_params = cell.get("parameters", {})
        if isinstance(derived_params, Mapping):
            cq, cn, ck = derived_params.get("q"), derived_params.get("n"), derived_params.get("k")
            if _is_int(cq) and _is_int(cn) and _is_int(ck):
                expected_cid = f"q{cq}-n{cn}-k{ck}"
                if cell_id != expected_cid:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            "/cell_id",
                            "cell_id_mismatch",
                            f"cell_id={cell_id!r} does not match parameters ({expected_cid!r})",
                        )
                    )
        active_bounds = [(d, p, b, False) for d, p, b in _iter_active_certified_bounds(cell)]
        history_bounds = [(d, p, b, True) for d, p, b in _iter_history_certified_bounds(cell)]
        for direction, ptr, bound, is_history in active_bounds + history_bounds:
            cert = bound.get("certificate", {})
            if not isinstance(cert, Mapping) or cert.get("certificate_kind") != "propagation_step":
                continue

            prop = cert.get("propagation")
            if not isinstance(prop, Mapping):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr + "/certificate/propagation",
                        "missing_propagation_spec",
                        "propagation_step is missing propagation specification object",
                    )
                )
                continue

            rule = prop.get("rule")
            prop_dir = prop.get("direction")
            parent_id = prop.get("parent_cell_id")

            if prop_dir != direction:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr + "/certificate/propagation/direction",
                        "propagation_direction_mismatch",
                        f"Propagation direction {prop_dir!r} does not match bound direction {direction!r}",
                    )
                )
                continue

            if not isinstance(parent_id, str) or not parent_id:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr + "/certificate/propagation/parent_cell_id",
                        "missing_parent_cell_id",
                        "propagation_step must specify parent_cell_id",
                    )
                )
                continue

            second_id = prop.get("second_parent_cell_id")
            if rule == DIRECT_SUM_RULE:
                if not isinstance(second_id, str) or not second_id:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            ptr + "/certificate/propagation/second_parent_cell_id",
                            "missing_parent_cell_id",
                            "direct_sum propagation_step must specify second_parent_cell_id",
                        )
                    )
                    continue
            elif second_id is not None:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr + "/certificate/propagation/second_parent_cell_id",
                        "invalid_propagation_step",
                        f"second_parent_cell_id is only allowed for rule {DIRECT_SUM_RULE!r}, got rule {rule!r}",
                    )
                )
                continue

            # Record edges for global cycle detection regardless of local rule check
            src_node = (cell_id, direction)
            premise_ids = [parent_id] + ([second_id] if rule == DIRECT_SUM_RULE else [])
            for pid in premise_ids:
                edges.setdefault(src_node, []).append(((pid, direction), display_path, ptr + "/certificate/propagation"))

            if cell_id in premise_ids:
                continue

            if rule == DIRECT_SUM_RULE:
                missing = [pid for pid in premise_ids if pid not in cells]
                if missing:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            ptr + "/certificate/propagation",
                            "missing_parent_cell",
                            f"Premise cell(s) {missing!r} not found in cell registry",
                        )
                    )
                    continue
                if direction != "lower":
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            ptr + "/certificate/propagation/direction",
                            "invalid_propagation_step",
                            "direct_sum is a lower-direction rule only",
                        )
                    )
                    continue
                purity, details = direct_sum_purity(cell_id, bound, prop, is_history)
                if purity is None:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            ptr + "/certificate/propagation",
                            "invalid_propagation_step",
                            f"Invalid direct_sum (lower) from {parent_id} + {second_id} to {cell_id}: "
                            + (" | ".join(details) or "no certified lower premise bounds"),
                        )
                    )
                continue

            parent_entry = cells.get(parent_id)
            if parent_entry is None:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr + "/certificate/propagation/parent_cell_id",
                        "missing_parent_cell",
                        f"Premise cell {parent_id!r} not found in cell registry",
                    )
                )
                continue

            _, parent_cell = parent_entry
            parent_params = parent_cell.get("parameters", {})
            candidates = premise_candidates(parent_cell, direction, is_history)
            if not candidates:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr + "/certificate/propagation",
                        "missing_premise_bound",
                        f"Premise cell {parent_id!r} has no certified {direction} bound",
                    )
                )
                continue

            matched = False
            failure_details: list[str] = []
            for p_ptr, p_bound, p_history in candidates:
                parent_purity = None
                if direction == "lower":
                    parent_purity = chain_pure_to(parent_id, p_ptr, p_bound, p_history)
                    if parent_purity is None:
                        failure_details.append(f"{parent_id}{p_ptr}: no valid lower propagation chain for pure_to")
                        continue
                res = validate_single_propagation_step(
                    rule=str(rule),
                    direction=direction,
                    parent_params=parent_params,
                    premise_bound=p_bound,
                    derived_params=derived_params,
                    derived_bound=bound,
                    premise_pure_to=parent_purity,
                )
                if res.ok:
                    matched = True
                    break
                failure_details.append(f"{parent_id}{p_ptr}: {'; '.join(res.reasons)}")

            if not matched:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr + "/certificate/propagation",
                        "invalid_propagation_step",
                        f"Invalid {rule} ({direction}) from {parent_id} to {cell_id}: "
                        + " | ".join(failure_details),
                    )
                )

    diagnostics.extend(_detect_cycles(edges))
    if lower_purity_out is not None:
        for cell_id, (_display_path, cell) in cells.items():
            if not isinstance(cell, Mapping):
                continue
            for direction, ptr, bound in _iter_active_certified_bounds(cell):
                if direction == "lower":
                    lower_purity_out[cell_id] = chain_pure_to(cell_id, ptr, bound, False)
    return diagnostics


def load_cells_from_directories(
    dirs: Sequence[Path], *, repo_root: Path | None = None, require_existing: bool = True
) -> tuple[dict[str, tuple[str, dict[str, Any]]], list[Diagnostic]]:
    """Load all cell YAML files under the given directories into a cell_id map (fail-closed)."""
    cells: dict[str, tuple[str, dict[str, Any]]] = {}
    diagnostics: list[Diagnostic] = []

    for base in dirs:
        if not base.exists():
            if require_existing:
                diagnostics.append(
                    Diagnostic(str(base), "1", "io_error", f"Cell path does not exist: {base}")
                )
            continue
        paths = [base] if base.is_file() else sorted(base.rglob("*.yaml"))
        for p in paths:
            if not p.is_file():
                continue
            label = str(p)
            if repo_root is not None:
                try:
                    label = p.resolve().relative_to(repo_root.resolve()).as_posix()
                except ValueError:
                    pass
            data, load_diags = load_structured_file(p, display_path=label)
            if load_diags or data is None:
                diagnostics.extend(load_diags)
                continue
            if data.get("record_type") != "cell":
                continue
            cid = data.get("cell_id")
            if not isinstance(cid, str) or not cid:
                diagnostics.append(
                    Diagnostic(label, "/cell_id", "missing_cell_id", "Cell record is missing cell_id")
                )
                continue
            if cid in cells:
                diagnostics.append(
                    Diagnostic(
                        label,
                        "/cell_id",
                        "duplicate_cell_id",
                        f"Duplicate cell_id {cid!r} (also loaded from {cells[cid][0]})",
                    )
                )
                continue
            cells[cid] = (label, data)

    return cells, diagnostics
