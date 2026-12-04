"""Pure k = 0 puncturing, shortening, and two-premise direct sums (arXiv:quant-ph/9608006)."""

from __future__ import annotations

import copy
import math
from pathlib import Path
from typing import Any

import pytest
import yaml

from certbounds import lean_replay
from certbounds.propagation import (
    validate_direct_sum_step,
    validate_propagation_graph,
    validate_single_propagation_step,
)
from certbounds.schemas import load_schema_bundle, validate_record_schema

REPO = Path(__file__).resolve().parents[1]


def _bound(value: int, *, family: str = "additive_stabilizer", mode: str = "degenerate",
           trust: str = "L2") -> dict[str, Any]:
    return {"value": value, "trust_level": trust,
            "scope": {"code_family": family, "distance_mode": mode, "assumptions": []}}


def _p(q: int, n: int, k: int) -> dict[str, int]:
    return {"q": q, "n": n, "k": k}


# ---------------------------------------------------------------------------
# Puncturing at k = 0 (Thm 6(d))
# ---------------------------------------------------------------------------

def test_puncturing_k0_pure_premise_gives_pure_child() -> None:
    res = validate_single_propagation_step(
        rule="puncturing", direction="lower",
        parent_params=_p(4, 4, 0), premise_bound=_bound(3, family="fq2_hermitian", mode="pure"),
        derived_params=_p(4, 3, 0), derived_bound=_bound(2, family="fq_linear_stabilizer", mode="pure"),
    )
    assert res.ok, res.reasons
    assert res.pure_to == 2


@pytest.mark.parametrize("derived_mode,derived_value", [("degenerate", 2), ("pure", 3)])
def test_puncturing_k0_rejects_degenerate_child_and_overclaim(derived_mode: str, derived_value: int) -> None:
    res = validate_single_propagation_step(
        rule="puncturing", direction="lower",
        parent_params=_p(4, 4, 0), premise_bound=_bound(3, family="fq2_hermitian", mode="pure"),
        derived_params=_p(4, 3, 0),
        derived_bound=_bound(derived_value, family="fq_linear_stabilizer", mode=derived_mode),
    )
    assert not res.ok


def test_puncturing_k0_rejects_impure_premise_and_additive_ququart_premise() -> None:
    res = validate_single_propagation_step(
        rule="puncturing", direction="lower",
        parent_params=_p(2, 6, 0), premise_bound=_bound(4, mode="degenerate"),
        derived_params=_p(2, 5, 0), derived_bound=_bound(3, mode="pure"),
    )
    assert not res.ok
    res = validate_single_propagation_step(
        rule="puncturing", direction="lower",
        parent_params=_p(4, 4, 0), premise_bound=_bound(3, family="additive_stabilizer", mode="pure"),
        derived_params=_p(4, 3, 0), derived_bound=_bound(2, mode="pure"),
    )
    assert not res.ok  # non-prime q needs an F_q-linear premise


# ---------------------------------------------------------------------------
# Shortening (Thm 6(b))
# ---------------------------------------------------------------------------

def test_shortening_from_pure_premise() -> None:
    res = validate_single_propagation_step(
        rule="shortening", direction="lower",
        parent_params=_p(4, 4, 0), premise_bound=_bound(3, family="fq2_hermitian", mode="pure"),
        derived_params=_p(4, 3, 1), derived_bound=_bound(2, family="fq_linear_stabilizer"),
    )
    assert res.ok, res.reasons
    assert res.pure_to == 2
    # k + 1 = n - 1: the child stabilizer is trivial, purity is infinite
    res = validate_single_propagation_step(
        rule="shortening", direction="lower",
        parent_params=_p(2, 4, 2), premise_bound=_bound(2, mode="pure"),
        derived_params=_p(2, 3, 3), derived_bound=_bound(1),
    )
    assert res.ok, res.reasons
    assert res.pure_to == math.inf


def test_shortening_rejects_impure_premise_and_bad_targets() -> None:
    # Degenerate seed: purity 1 < d
    res = validate_single_propagation_step(
        rule="shortening", direction="lower",
        parent_params=_p(2, 9, 1), premise_bound=_bound(3),
        derived_params=_p(2, 8, 2), derived_bound=_bound(2),
    )
    assert not res.ok and any("pure premise" in r for r in res.reasons)
    # Explicit low purity overrides a pure label
    res = validate_single_propagation_step(
        rule="shortening", direction="lower",
        parent_params=_p(2, 5, 1), premise_bound=_bound(3, mode="pure"),
        derived_params=_p(2, 4, 2), derived_bound=_bound(2), premise_pure_to=2,
    )
    assert not res.ok
    for derived, value, mode, family in (
        (_p(2, 4, 1), 2, "degenerate", "additive_stabilizer"),  # k not raised
        (_p(2, 4, 2), 3, "degenerate", "additive_stabilizer"),  # d not lowered
        (_p(2, 4, 2), 2, "pure", "additive_stabilizer"),        # derived mode
        (_p(2, 4, 2), 2, "degenerate", "fq_linear_stabilizer"),  # family from additive premise
    ):
        res = validate_single_propagation_step(
            rule="shortening", direction="lower",
            parent_params=_p(2, 5, 1), premise_bound=_bound(3, mode="pure"),
            derived_params=derived, derived_bound=_bound(value, family=family, mode=mode),
        )
        assert not res.ok, (derived, value, mode, family)
    res = validate_single_propagation_step(
        rule="shortening", direction="upper",
        parent_params=_p(2, 5, 1), premise_bound=_bound(3, mode="pure"),
        derived_params=_p(2, 4, 2), derived_bound=_bound(2),
    )
    assert not res.ok


def test_shortening_hermitian_child_family_is_rejected() -> None:
    res = validate_single_propagation_step(
        rule="shortening", direction="lower",
        parent_params=_p(4, 4, 0), premise_bound=_bound(3, family="fq2_hermitian", mode="pure"),
        derived_params=_p(4, 3, 1), derived_bound=_bound(2, family="fq2_hermitian"),
    )
    assert not res.ok


# ---------------------------------------------------------------------------
# Direct sum
# ---------------------------------------------------------------------------

def _dsum(first: tuple[dict[str, int], dict[str, Any]], second: tuple[dict[str, int], dict[str, Any]],
          derived: tuple[dict[str, int], dict[str, Any]], **kw: Any):
    return validate_direct_sum_step(
        direction=kw.pop("direction", "lower"),
        first_params=first[0], first_bound=first[1],
        second_params=second[0], second_bound=second[1],
        derived_params=derived[0], derived_bound=derived[1], **kw,
    )


def test_direct_sum_min_distance_and_purity() -> None:
    res = _dsum((_p(4, 9, 1), _bound(5, family="fq_linear_stabilizer", mode="pure", trust="L3")),
                (_p(4, 17, 9), _bound(5, family="fq_linear_stabilizer", mode="pure")),
                (_p(4, 26, 10), _bound(5, family="fq_linear_stabilizer")))
    assert res.ok, res.reasons
    assert res.pure_to == 5
    res = _dsum((_p(2, 5, 1), _bound(3, mode="pure")), (_p(2, 2, 0), _bound(2, mode="pure")),
                (_p(2, 7, 1), _bound(2)))
    assert res.ok and res.pure_to == 2
    # Two k = 0 states sum to a pure k = 0 state
    res = _dsum((_p(2, 6, 0), _bound(4, mode="pure")), (_p(2, 2, 0), _bound(2, mode="pure")),
                (_p(2, 8, 0), _bound(2, mode="pure")))
    assert res.ok, res.reasons


@pytest.mark.parametrize("case", [
    "overclaim", "trust", "params", "mode_k0", "mode_k1", "family", "q", "upper", "premise_k0_degenerate",
])
def test_direct_sum_rejections(case: str) -> None:
    first = (_p(2, 5, 1), _bound(3, mode="pure"))
    second = (_p(2, 2, 0), _bound(2, mode="pure"))
    derived = (_p(2, 7, 1), _bound(2))
    kw: dict[str, Any] = {}
    if case == "overclaim":
        derived = (_p(2, 7, 1), _bound(3))
    elif case == "trust":
        derived = (_p(2, 7, 1), _bound(2, trust="L3"))
    elif case == "params":
        derived = (_p(2, 7, 0), _bound(2, mode="pure"))
    elif case == "mode_k0":
        first = (_p(2, 6, 0), _bound(4, mode="pure"))
        derived = (_p(2, 8, 0), _bound(2, mode="degenerate"))
    elif case == "mode_k1":
        derived = (_p(2, 7, 1), _bound(2, mode="pure"))
    elif case == "family":
        derived = (_p(2, 7, 1), _bound(2, family="fq_linear_stabilizer"))
    elif case == "q":
        second = (_p(4, 2, 0), _bound(2, family="fq2_hermitian", mode="pure"))
        derived = (_p(4, 7, 1), _bound(2))
    elif case == "upper":
        kw["direction"] = "upper"
    elif case == "premise_k0_degenerate":
        second = (_p(2, 2, 0), _bound(2, mode="degenerate"))
    assert not _dsum(first, second, derived, **kw).ok


def test_single_step_validator_refuses_direct_sum() -> None:
    res = validate_single_propagation_step(
        rule="direct_sum", direction="lower",
        parent_params=_p(2, 5, 1), premise_bound=_bound(3, mode="pure"),
        derived_params=_p(2, 10, 2), derived_bound=_bound(3),
    )
    assert not res.ok


# ---------------------------------------------------------------------------
# Graph validator and schema
# ---------------------------------------------------------------------------

def _seed_cell(q: int, n: int, k: int, value: int, mode: str) -> dict[str, Any]:
    b = _bound(value, mode=mode)
    b["certificate"] = {"certificate_kind": "stabilizer_and_lrat"}
    return {"record_type": "cell", "cell_id": f"q{q}-n{n}-k{k}", "parameters": _p(q, n, k),
            "certified": {"d_lower": b}}


def _prop_cell(q: int, n: int, k: int, value: int, mode: str, prop: dict[str, Any]) -> dict[str, Any]:
    b = _bound(value, mode=mode)
    b["certificate"] = {"certificate_kind": "propagation_step", "propagation": prop}
    return {"record_type": "cell", "cell_id": f"q{q}-n{n}-k{k}", "parameters": _p(q, n, k),
            "certified": {"d_lower": b}}


def _graph(*cells: dict[str, Any]) -> list[str]:
    reg = {c["cell_id"]: (c["cell_id"], c) for c in cells}
    return [f"{d.code}: {d.message}" for d in validate_propagation_graph(reg)]


def test_graph_accepts_direct_sum_and_downstream_steps() -> None:
    a = _seed_cell(2, 5, 1, 3, "pure")
    b = _seed_cell(2, 2, 0, 2, "pure")
    s = _prop_cell(2, 7, 1, 2, "degenerate", {"rule": "direct_sum", "direction": "lower",
                                             "parent_cell_id": "q2-n5-k1", "second_parent_cell_id": "q2-n2-k0"})
    # Purity min(3, 2) = 2 >= d = 2 lets the k = 1 -> 0 subcode through.
    t = _prop_cell(2, 7, 0, 2, "pure", {"rule": "subcode", "direction": "lower", "parent_cell_id": "q2-n7-k1"})
    assert _graph(a, b, s, t) == []


def test_graph_direct_sum_requires_both_premises() -> None:
    a = _seed_cell(2, 5, 1, 3, "pure")
    s = _prop_cell(2, 7, 1, 2, "degenerate", {"rule": "direct_sum", "direction": "lower",
                                             "parent_cell_id": "q2-n5-k1"})
    assert any("second_parent_cell_id" in m for m in _graph(a, s))
    s2 = _prop_cell(2, 7, 1, 2, "degenerate", {"rule": "direct_sum", "direction": "lower",
                                              "parent_cell_id": "q2-n5-k1", "second_parent_cell_id": "q2-n2-k0"})
    assert any("missing_parent_cell" in m for m in _graph(a, s2))


def test_graph_direct_sum_trust_is_weakest_premise() -> None:
    a = _seed_cell(2, 5, 1, 3, "pure")
    a["certified"]["d_lower"]["trust_level"] = "L3"
    b = _seed_cell(2, 2, 0, 2, "pure")
    s = _prop_cell(2, 7, 1, 2, "degenerate", {"rule": "direct_sum", "direction": "lower",
                                             "parent_cell_id": "q2-n5-k1", "second_parent_cell_id": "q2-n2-k0"})
    s["certified"]["d_lower"]["trust_level"] = "L3"
    assert any("Trust monotonicity" in m for m in _graph(a, b, s))


def test_graph_second_parent_only_for_direct_sum_and_cycles_through_it() -> None:
    a = _seed_cell(2, 5, 1, 3, "pure")
    s = _prop_cell(2, 6, 1, 3, "degenerate", {"rule": "lengthening", "direction": "lower",
                                             "parent_cell_id": "q2-n5-k1", "second_parent_cell_id": "q2-n5-k1"})
    assert any("only allowed" in m for m in _graph(a, s))
    x = _prop_cell(2, 7, 1, 2, "degenerate", {"rule": "direct_sum", "direction": "lower",
                                             "parent_cell_id": "q2-n5-k1", "second_parent_cell_id": "q2-n7-k1"})
    assert any(m.startswith("propagation_cycle") for m in _graph(a, x))


def _cell_with_prop(prop: dict[str, Any]) -> dict[str, Any]:
    path = REPO / "cells" / "q=04" / "n=0010" / "k=0003.yaml"
    cell = yaml.safe_load(path.read_text(encoding="utf-8"))
    entry = copy.deepcopy(cell["history"][0]["bound"])
    entry["certificate"]["propagation"] = prop
    cell["certified"]["d_lower"] = entry
    cell["history"] = []
    return cell


@pytest.mark.parametrize("prop,ok", [
    ({"rule": "direct_sum", "direction": "lower", "parent_cell_id": "q4-n9-k1",
      "second_parent_cell_id": "q4-n1-k1"}, True),
    ({"rule": "direct_sum", "direction": "lower", "parent_cell_id": "q4-n9-k1"}, False),
    ({"rule": "direct_sum", "direction": "upper", "parent_cell_id": "q4-n9-k1",
      "second_parent_cell_id": "q4-n1-k1"}, False),
    ({"rule": "puncturing", "direction": "lower", "parent_cell_id": "q4-n11-k3",
      "second_parent_cell_id": "q4-n1-k1"}, False),
    ({"rule": "shortening", "direction": "lower", "parent_cell_id": "q4-n11-k2"}, True),
    ({"rule": "shortening", "direction": "upper", "parent_cell_id": "q4-n11-k2"}, False),
])
def test_schema_propagation_spec(prop: dict[str, Any], ok: bool) -> None:
    bundle = load_schema_bundle(REPO / "schemas")
    diags = validate_record_schema(_cell_with_prop(prop), "cell", "<test>", bundle)
    assert (not diags) == ok, [d.format() for d in diags]


# ---------------------------------------------------------------------------
# Lean replay parsing
# ---------------------------------------------------------------------------

_Q2_REPLAY = """
def q2_n5_k1_meta : Meta := ⟨5,1,3,3,true⟩
theorem q2_n5_k1_with_purity : q2_n5_k1_meta.HoldsAt 2 1 := of_pure Witnesses.q2_n5_k1_d_lower

def q2_n9_k1_meta : Meta := ⟨9,1,3,1,false⟩
theorem q2_n9_k1_with_purity : q2_n9_k1_meta.HoldsAt 2 1 := of_lower Witnesses.q2_n9_k1_d_lower (by decide)

/-- Additive existence replay of `q2-n5-k1` + `q2-n9-k1` by direct sum. -/
def q2_n14_k2_meta : Meta := ⟨14,2,3,1,false⟩
theorem q2_n14_k2_step : checkSum q2_n5_k1_meta q2_n9_k1_meta q2_n14_k2_meta = true := by decide +kernel
theorem q2_n14_k2_with_purity : q2_n14_k2_meta.HoldsAt 2 1 :=
  sum_sound_at 2 1 q2_n5_k1_meta q2_n9_k1_meta q2_n14_k2_meta q2_n14_k2_step q2_n5_k1_with_purity q2_n9_k1_with_purity

theorem q2_n14_k2_d_lower : CertBounds.Spec.LowerBound 2 1 14 2 3 :=
  to_lowerBound q2_n14_k2_with_purity (by decide)

/-- Additive existence replay of `q2-n5-k1` by shortening. -/
def q2_n4_k2_meta : Meta := ⟨4,2,2,⊤,false⟩
theorem q2_n4_k2_step : checkStep .shortening (some q2_n5_k1_meta) q2_n4_k2_meta = true := by decide +kernel
theorem q2_n4_k2_with_purity : q2_n4_k2_meta.HoldsAt 2 1 :=
  step_sound_at 2 1 .shortening q2_n5_k1_meta q2_n4_k2_meta q2_n4_k2_step q2_n5_k1_with_purity
"""


def test_replay_parser_reads_direct_sum_shortening_and_seed_lifts() -> None:
    g = lean_replay.parse_replay_source(_Q2_REPLAY, (2, 1))
    assert g.problems == []
    s = g.nodes["q2_n14_k2"]
    assert (s.rule, s.parent, s.parent2) == ("direct_sum", "q2_n5_k1", "q2_n9_k1")
    assert s.export_statement == "CertBounds.Spec.LowerBound 2 1 14 2 3"
    assert g.nodes["q2_n9_k1"].seed_lift == "of_lower"
    assert (g.nodes["q2_n4_k2"].rule, g.nodes["q2_n4_k2"].parent) == ("shortening", "q2_n5_k1")
    assert lean_replay.replay_ancestors(g, "q2_n14_k2") == ["q2_n5_k1", "q2_n9_k1"]


def test_replay_parser_rejects_wrong_field_and_seed_purity() -> None:
    g = lean_replay.parse_replay_source(_Q2_REPLAY, (2, 2))
    assert any("(p, m)" in p for p in g.problems)
    bad = _Q2_REPLAY.replace("⟨9,1,3,1,false⟩", "⟨9,1,3,3,false⟩")
    assert any("seed purity" in p for p in lean_replay.parse_replay_source(bad, (2, 1)).problems)
    mixed = _Q2_REPLAY.replace("sum_sound_at 2 1", "sum_sound_at 2 2")
    assert any("field" in p for p in lean_replay.parse_replay_source(mixed, (2, 1)).problems)
    swapped = _Q2_REPLAY.replace("q2_n14_k2_step q2_n5_k1_with_purity q2_n9_k1_with_purity",
                                 "q2_n14_k2_step q2_n9_k1_with_purity q2_n5_k1_with_purity")
    assert lean_replay.parse_replay_source(swapped, (2, 1)).problems


def test_replay_binding_requires_both_recorded_premises() -> None:
    g = lean_replay.parse_replay_source(_Q2_REPLAY, (2, 1))
    seed5 = _seed_cell(2, 5, 1, 3, "pure")
    seed9 = _seed_cell(2, 9, 1, 3, "degenerate")
    dsum = _prop_cell(2, 14, 2, 3, "degenerate", {"rule": "direct_sum", "direction": "lower",
                                                 "parent_cell_id": "q2-n5-k1", "second_parent_cell_id": "q2-n9-k1"})
    short = _prop_cell(2, 4, 2, 2, "degenerate", {"rule": "shortening", "direction": "lower",
                                                 "parent_cell_id": "q2-n5-k1"})
    cells = {c["cell_id"]: c for c in (seed5, seed9, dsum, short)}
    from certbounds.lean_l3 import canonical_statement
    assert lean_replay.check_replay_against_registry(g, cells, canonical_statement=canonical_statement) == []
    other = copy.deepcopy(cells)
    other["q2-n14-k2"]["certified"]["d_lower"]["certificate"]["propagation"]["second_parent_cell_id"] = "q2-n5-k1"
    assert lean_replay.check_replay_against_registry(g, other, canonical_statement=canonical_statement)
    # A derived L3 replay bound needs both summands at L3.
    l3 = copy.deepcopy(cells)
    l3["q2-n14-k2"]["certified"]["d_lower"] = {
        "value": 3, "trust_level": "L3", "scope": dsum["certified"]["d_lower"]["scope"],
        "certificate": {"certificate_kind": "lean_theorem", "lean_decl": "CertBounds.Replay.q2_n14_k2_d_lower"}}
    l3["q2-n14-k2"]["history"] = [{"direction": "lower", "bound": dsum["certified"]["d_lower"]}]
    probs = lean_replay.derived_l3_replay_problems(g, l3, q=2)
    assert any("q2-n5-k1" in p for p in probs) and any("q2-n9-k1" in p for p in probs)
