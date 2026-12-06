"""Integer stabilizer-purity guarantees survive lower propagation chains."""

from __future__ import annotations

from copy import deepcopy

import pytest

from certbounds.propagation import (
    PURE_TO_INF,
    propagated_pure_to,
    seed_pure_to,
    validate_propagation_graph,
    validate_single_propagation_step,
)
from certbounds.propagation_backfill import compute_derived_lower_bounds
from certbounds.site.left_to_certify import compute_left_to_certify


def params(n=7, k=1):
    return {"q": 2, "n": n, "k": k}


def bound(value=3, mode="degenerate", *, parent=None, rule="subcode"):
    result = {"value": value, "trust_level": "L2",
              "scope": {"code_family": "additive_stabilizer", "distance_mode": mode,
                        "assumptions": []}}
    if parent is not None:
        result["certificate"] = {
            "certificate_kind": "propagation_step",
            "propagation": {"rule": rule, "direction": "lower", "parent_cell_id": parent},
        }
    return result


def cell(n, k, lower):
    cid = f"q2-n{n}-k{k}"
    return {cid: (cid + ".yaml", {"cell_id": cid, "parameters": params(n, k),
                                "certified": {"d_lower": lower}})}


@pytest.mark.parametrize("n,k,mode,value,expected", [
    (7, 1, "pure", 3, 3),
    (7, 1, "degenerate", 3, 1),
    (7, 7, "degenerate", 1, PURE_TO_INF),
    (7, 7, "pure", 1, PURE_TO_INF),
    (7, 0, "pure", 3, 3),
    (7, 0, "degenerate", 3, 3),
])
def test_seed_purity(n, k, mode, value, expected):
    assert seed_pure_to(params(n, k), bound(value, mode)) == expected


@pytest.mark.parametrize("rule,parent,derived,purity,value,expected", [
    ("lengthening", params(), params(8), 3, 3, 1),
    ("lengthening", params(7, 7), params(8, 7), PURE_TO_INF, 1, 1),
    ("puncturing", params(), params(6), 4, 3, 3),
    ("puncturing", params(), params(6), 1, 3, 1),
    ("puncturing", params(), params(6), PURE_TO_INF, 3, PURE_TO_INF),
    ("puncturing", params(7, 6), params(6, 6), 1, 2, PURE_TO_INF),
    ("subcode", params(7, 2), params(7, 1), 4, 3, 3),
    ("subcode", params(7, 2), params(7, 1), 2, 3, 2),
    ("subcode", params(7, 2), params(7, 1), 1, 3, 1),
    ("subcode", params(7, 7), params(7, 6), PURE_TO_INF, 1, 1),
])
def test_rule_purity(rule, parent, derived, purity, value, expected):
    assert propagated_pure_to(rule, parent, derived, purity, value) == expected


@pytest.mark.parametrize("purity,expected", [(1, False), (2, False), (3, True),
                                           (4, True), (PURE_TO_INF, True)])
def test_subcode_into_state_needs_sufficient_chain_purity(purity, expected):
    check = validate_single_propagation_step(
        rule="subcode", direction="lower", parent_params=params(), premise_bound=bound(4),
        derived_params=params(7, 0), derived_bound=bound(3, "pure"), premise_pure_to=purity,
    )
    assert check.ok is expected, check.reasons
    if expected:
        assert check.pure_to == min(purity, 4)
    else:
        assert check.pure_to is None
        assert any("pure_to" in reason and "needed weight 3" in reason for reason in check.reasons)


@pytest.mark.parametrize("mode,expected", [("pure", True), ("degenerate", False)])
def test_standalone_step_infers_purity_from_mode(mode, expected):
    check = validate_single_propagation_step(
        rule="subcode", direction="lower", parent_params=params(), premise_bound=bound(3, mode),
        derived_params=params(7, 0), derived_bound=bound(3, "pure"),
    )
    assert check.ok is expected


def test_purity_does_not_relax_derived_state_mode():
    check = validate_single_propagation_step(
        rule="subcode", direction="lower", parent_params=params(), premise_bound=bound(),
        derived_params=params(7, 0), derived_bound=bound(), premise_pure_to=3,
    )
    assert not check.ok
    assert any("derived distance_mode=='pure'" in reason for reason in check.reasons)


def test_lengthening_step_discards_pure_seed_guarantee():
    check = validate_single_propagation_step(
        rule="lengthening", direction="lower", parent_params=params(),
        premise_bound=bound(3, "pure"), derived_params=params(8), derived_bound=bound(),
    )
    assert check.ok, check.reasons
    assert check.pure_to == 1


def test_pure_seed_survives_two_subcodes_with_degenerate_intermediate():
    cells = {**cell(7, 2, bound(3, "pure")),
             **cell(7, 1, bound(parent="q2-n7-k2")),
             **cell(7, 0, bound(3, "pure", parent="q2-n7-k1"))}
    assert validate_propagation_graph(cells) == []


def test_lengthening_poisons_chain_into_state():
    cells = {**cell(7, 2, bound(3, "pure")),
             **cell(8, 2, bound(parent="q2-n7-k2", rule="lengthening")),
             **cell(8, 1, bound(parent="q2-n8-k2")),
             **cell(8, 0, bound(3, "pure", parent="q2-n8-k1"))}
    diagnostics = validate_propagation_graph(cells)
    assert len(diagnostics) == 1
    assert diagnostics[0].code == "invalid_propagation_step"
    assert "pure_to=1" in diagnostics[0].message


@pytest.mark.parametrize("needed,expected", [(2, True), (3, False)])
def test_puncturing_chain_loses_one_unit_of_purity(needed, expected):
    cells = {**cell(7, 1, bound(3, "pure")),
             **cell(6, 1, bound(2, parent="q2-n7-k1", rule="puncturing")),
             **cell(6, 0, bound(needed, "pure", parent="q2-n6-k1"))}
    diagnostics = validate_propagation_graph(cells)
    assert (not diagnostics) is expected
    if not expected:
        assert "pure_to=2" in diagnostics[0].message


@pytest.mark.parametrize("valid_pure_candidate", [True, False])
def test_graph_chooses_highest_purity_among_valid_premises(valid_pure_candidate):
    cells = {**cell(7, 2, bound()),
             **cell(7, 1, bound(parent="q2-n7-k2")),
             **cell(7, 0, bound(3, "pure", parent="q2-n7-k1"))}
    pure = bound(3, "pure")
    if not valid_pure_candidate:
        pure["scope"]["assumptions"] = ["unproved"]
    cells["q2-n7-k2"][1]["subfamily_bounds"] = [{"direction": "lower", "bound": pure}]
    diagnostics = validate_propagation_graph(cells)
    assert (not diagnostics) is valid_pure_candidate


@pytest.mark.parametrize("history_target", [True, False])
def test_history_purity_is_available_only_through_history_bounds(history_target):
    cells = {**cell(7, 2, bound()),
             **cell(7, 1, bound(parent="q2-n7-k2")),
             **cell(7, 0, bound(3, "pure", parent="q2-n7-k1"))}
    cells["q2-n7-k2"][1]["history"] = [{"direction": "lower", "bound": bound(3, "pure")}]
    cells["q2-n7-k1"][1]["history"] = [
        {"direction": "lower", "bound": bound(parent="q2-n7-k2")},
    ]
    if history_target:
        target = cells["q2-n7-k0"][1]
        target["history"] = [{"direction": "lower", "bound": target["certified"].pop("d_lower")}]
    diagnostics = validate_propagation_graph(cells)
    assert (not diagnostics) is history_target


def test_active_premise_of_history_bound_cannot_borrow_its_own_history():
    cells = {**cell(7, 2, bound()),
             **cell(7, 1, bound(parent="q2-n7-k2")),
             **cell(7, 0, bound(3, "pure", parent="q2-n7-k1"))}
    cells["q2-n7-k2"][1]["history"] = [{"direction": "lower", "bound": bound(3, "pure")}]
    target = cells["q2-n7-k0"][1]
    target["history"] = [{"direction": "lower", "bound": target["certified"].pop("d_lower")}]
    assert any(d.code == "invalid_propagation_step" for d in validate_propagation_graph(cells))


def test_recursive_purity_is_cycle_safe():
    cells = {**cell(7, 1, bound(parent="q2-n6-k1", rule="lengthening")),
             **cell(6, 1, bound(parent="q2-n7-k1", rule="puncturing")),
             **cell(6, 0, bound(3, "pure", parent="q2-n6-k1"))}
    assert any(d.code == "propagation_cycle" for d in validate_propagation_graph(cells))


@pytest.mark.parametrize("rule,parent,derived,pvalue,dvalue", [
    ("lengthening", params(8), params(7), 3, 3),
    ("puncturing", params(6), params(7), 2, 3),
    ("subcode", params(7, 1), params(7, 2), 3, 3),
])
@pytest.mark.parametrize("mode,expected", [("degenerate", True), ("pure", False)])
def test_upper_direction_still_requires_degenerate_premise(rule, parent, derived, pvalue,
                                                         dvalue, mode, expected):
    check = validate_single_propagation_step(
        rule=rule, direction="upper", parent_params=parent, premise_bound=bound(pvalue, mode),
        derived_params=derived, derived_bound=bound(dvalue), premise_pure_to=PURE_TO_INF,
    )
    assert check.ok is expected, check.reasons
    assert check.pure_to is None


def test_backfill_drops_k0_proposal_when_recorded_premise_is_degenerate(monkeypatch, tmp_path):
    # q2-n7-k1 is recorded as a degenerate seed.  The BFS also derives a purer q2-n7-k1 fact
    # by subcode from the pure q2-n7-k2 seed, but the written certificate would name the
    # recorded (degenerate) q2-n7-k1 bound, so the k=0 proposal must not be emitted.
    cells = {**cell(7, 1, bound()), **cell(7, 2, bound(3, "pure"))}
    original = deepcopy(cells)
    monkeypatch.setattr("certbounds.propagation_backfill.load_cells_from_directories",
                        lambda *args, **kwargs: (cells, []))
    derived = {d.cell_id: d for d in compute_derived_lower_bounds(tmp_path, n_max=8)}
    assert "q2-n7-k0" not in derived
    # q2-n6-k0 is reachable without the degenerate q2-n7-k1: puncture the pure [[7, 2, 3]]
    # seed (pure_to 2), then two subcode steps; every step is a new recorded proposal.
    assert [(c, derived[c].rule, derived[c].parent_cell_id, derived[c].value, derived[c].pure_to)
            for c in ("q2-n6-k2", "q2-n6-k1", "q2-n6-k0")] == [
        ("q2-n6-k2", "puncturing", "q2-n7-k2", 2, 2),
        ("q2-n6-k1", "subcode", "q2-n6-k2", 2, 2),
        ("q2-n6-k0", "subcode", "q2-n6-k1", 2, 2),
    ]
    assert not any(d.purity_rewrite for d in derived.values())
    assert cells == original
    assert list(tmp_path.iterdir()) == []


def test_backfill_keeps_k0_proposal_when_recorded_premise_chain_is_pure(monkeypatch, tmp_path):
    # q2-n7-k1 is itself a recorded subcode step from the pure q2-n7-k2 seed, so the chain
    # purity survives and the k=1 -> k=0 subcode is accepted by the graph validator.
    cells = {**cell(7, 1, bound(3, parent="q2-n7-k2")), **cell(7, 2, bound(3, "pure"))}
    original = deepcopy(cells)
    monkeypatch.setattr("certbounds.propagation_backfill.load_cells_from_directories",
                        lambda *args, **kwargs: (cells, []))
    derived = {d.cell_id: d for d in compute_derived_lower_bounds(tmp_path, n_max=8)}
    assert derived["q2-n7-k0"].value == 3
    assert derived["q2-n7-k0"].parent_cell_id == "q2-n7-k1"
    assert cells == original
    assert list(tmp_path.iterdir()) == []


@pytest.mark.parametrize("kind", ["certified", "literature"])
def test_display_bfs_preserves_purity_and_provenance(kind):
    cells = {**cell(7, 1, bound()), **cell(7, 2, bound(3, "pure"))}
    records = {cid: deepcopy(record) for cid, (_, record) in cells.items()}
    if kind == "literature":
        for record in records.values():
            record["claimed"] = record.pop("certified")
            record["claimed"]["d_lower"]["sources"] = [{"arxiv": "quant-ph/9703048"}]
    original = deepcopy(records)
    slots = compute_left_to_certify(records, [], q_values=(2,), n_max=8)
    assert slots["q2-n7-k0"].d_lower.value == 3
    assert slots["q2-n6-k0"].d_lower.value == 2
    assert slots["q2-n8-k0"].d_lower.value == 1
    expected_kind = "computed" if kind == "certified" else "literature"
    assert slots["q2-n7-k0"].d_lower.kind == expected_kind
    assert records == original


def test_backfill_rewrites_recorded_step_only_when_a_child_needs_the_purer_chain(monkeypatch, tmp_path):
    # q2-n7-k1 is a recorded lengthening step (purity 1) of the same value as the pure
    # subcode chain from the [[7, 2, 3]] seed.  The k = 0 child needs the purer chain, so the
    # backfill re-records q2-n7-k1 as a subcode step; without that child nothing is rewritten.
    cells = {**cell(6, 1, bound(3, "pure")), **cell(7, 1, bound(3, parent="q2-n6-k1", rule="lengthening")),
             **cell(7, 2, bound(3, "pure"))}
    monkeypatch.setattr("certbounds.propagation_backfill.load_cells_from_directories",
                        lambda *args, **kwargs: (cells, []))
    derived = {d.cell_id: d for d in compute_derived_lower_bounds(tmp_path, n_max=7)}
    assert derived["q2-n7-k1"].purity_rewrite
    assert (derived["q2-n7-k1"].rule, derived["q2-n7-k1"].parent_cell_id) == ("subcode", "q2-n7-k2")
    assert (derived["q2-n7-k0"].rule, derived["q2-n7-k0"].parent_cell_id, derived["q2-n7-k0"].value) == (
        "subcode", "q2-n7-k1", 3)
    monkeypatch.setattr("certbounds.propagation_backfill.load_cells_from_directories",
                        lambda *args, **kwargs: ({**cells, **cell(7, 0, bound(3, "pure"))}, []))
    derived = {d.cell_id: d for d in compute_derived_lower_bounds(tmp_path, n_max=7)}
    assert not any(d.purity_rewrite for d in derived.values())


def test_backfill_drops_dependants_of_a_dropped_proposal(monkeypatch, tmp_path):
    from certbounds.propagation_backfill import _drop_proposals_rejected_by_graph, DerivedBound

    cells = {**cell(7, 2, bound(3, "pure"))}
    # q2-n6-k2 is invalid (value 3 cannot follow from puncturing a d = 3 premise); its
    # lengthened child q2-n7-k2... is not proposed, but q2-n6-k1 (subcode of q2-n6-k2) is.
    bad = DerivedBound("q2-n6-k2", 2, 6, 2, 3, "additive_stabilizer", "degenerate", "L2", "puncturing",
                       "q2-n7-k2", [], False)
    child = DerivedBound("q2-n6-k1", 2, 6, 1, 3, "additive_stabilizer", "degenerate", "L2", "subcode",
                         "q2-n6-k2", [], False)
    kept = _drop_proposals_rejected_by_graph(cells, {"q2-n6-k2": bad, "q2-n6-k1": child})
    assert kept == {}


def test_promoted_replay_keeps_the_purity_of_its_superseded_step():
    from certbounds.propagation import validate_propagation_graph

    # q2-n6-k2 >= 2 was recorded as puncturing of the pure [[7, 2, 3]] seed (pure_to 2) and
    # then promoted to an L3 lean_theorem; its L2 child by shortening needs pure_to >= 2.
    punctured = bound(2, parent="q2-n7-k2", rule="puncturing")
    promoted = {"value": 2, "trust_level": "L3",
                "scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate", "assumptions": []},
                "certificate": {"certificate_kind": "lean_theorem",
                                "lean_decl": "CertBounds.Replay.q2_n6_k2_d_lower"}}
    cells = {**cell(7, 2, bound(3, "pure")), **cell(6, 2, promoted),
             **cell(5, 3, bound(1, parent="q2-n6-k2", rule="shortening"))}
    cells["q2-n6-k2"][1]["history"] = [{"direction": "lower", "bound": punctured}]
    purity = {}
    diags = validate_propagation_graph(cells, lower_purity_out=purity)
    assert [d for d in diags if d.code == "invalid_propagation_step"] == []
    assert purity["q2-n6-k2"] == 2
    # Without the superseded step the promoted bound only has its seed purity.
    cells["q2-n6-k2"][1]["history"] = []
    purity = {}
    validate_propagation_graph(cells, lower_purity_out=purity)
    assert purity["q2-n6-k2"] == 1


def test_textual_supersede_appends_to_a_column_zero_history_list(tmp_path):
    import yaml

    from certbounds.propagation_backfill import supersede_lower_entry

    lower = bound(2, parent="q2-n7-k2", rule="puncturing")
    upper = {"value": 3, "trust_level": "L2",
             "scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate", "assumptions": [],
                       "proves": "placeholder text for an upper bound entry"}}
    text = yaml.safe_dump({"cell_id": "q2-n6-k2", "certified": {"d_lower": lower}}, sort_keys=False)
    text += "history:\n- direction: upper\n  superseded_at: '2026-12-04T00:00:00Z'\n  bound:\n"
    text += "".join("    " + line + "\n" for line in yaml.safe_dump(upper, sort_keys=False).splitlines())
    text += "disputes: []\n"
    path = tmp_path / "cell.yaml"
    path.write_text(text, encoding="utf-8")
    supersede_lower_entry(path, {**lower, "value": 3}, "2026-12-05T00:00:00Z")
    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    assert data["certified"]["d_lower"]["value"] == 3
    assert [(h["direction"], h["bound"]["value"]) for h in data["history"]] == [("upper", 3), ("lower", 2)]
    assert data["disputes"] == []


def test_backfill_never_replaces_a_seed_with_an_unrelated_family(monkeypatch, tmp_path):
    # A graph_state seed of the same value as a derived fq_linear step stays (q3-n5-k1 is an
    # unrelated L3 bystander).
    graph_seed = {"value": 3, "trust_level": "L2",
                  "scope": {"code_family": "graph_state", "distance_mode": "pure", "assumptions": []}}
    l3 = {"value": 2, "trust_level": "L3",
          "scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate", "assumptions": []},
          "certificate": {"certificate_kind": "lean_theorem", "lean_decl": "CertBounds.Replay.q3_n5_k1_d_lower"}}
    linear = {"value": 4, "trust_level": "L2",
              "scope": {"code_family": "fq_linear_stabilizer", "distance_mode": "pure", "assumptions": []}}
    cells = {"q3-n6-k0": ("q3-n6-k0.yaml", {"cell_id": "q3-n6-k0", "parameters": {"q": 3, "n": 6, "k": 0},
                                             "certified": {"d_lower": linear}}),
             "q3-n5-k0": ("q3-n5-k0.yaml", {"cell_id": "q3-n5-k0", "parameters": {"q": 3, "n": 5, "k": 0},
                                             "certified": {"d_lower": graph_seed}}),
             "q3-n5-k1": ("q3-n5-k1.yaml", {"cell_id": "q3-n5-k1", "parameters": {"q": 3, "n": 5, "k": 1},
                                             "certified": {"d_lower": l3}})}
    monkeypatch.setattr("certbounds.propagation_backfill.load_cells_from_directories",
                        lambda *args, **kwargs: (cells, []))
    derived = {d.cell_id: d for d in compute_derived_lower_bounds(tmp_path, n_max=6, rules=["puncturing"])}
    assert "q3-n5-k0" not in derived  # pure k = 0 puncturing gives 3 = the graph_state seed
