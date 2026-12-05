"""The lower propagation backfill reaches a fixpoint of what can be written and validated."""

from __future__ import annotations

from copy import deepcopy
from pathlib import Path

import pytest
import yaml

import certbounds.propagation_backfill as backfill
from certbounds.propagation import validate_propagation_graph
from certbounds.propagation_backfill import (
    apply_derived_lower_bounds,
    cell_path,
    check_graph,
    compute_derived_lower_bounds,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


def bound(value, mode="degenerate", *, trust="L2", family="additive_stabilizer", parent=None, rule=None,
          lean_decl=None):
    result = {"value": value, "trust_level": trust,
              "scope": {"code_family": family, "distance_mode": mode, "assumptions": []}}
    if parent is not None:
        result["certificate"] = {"certificate_kind": "propagation_step",
                                 "propagation": {"rule": rule, "direction": "lower", "parent_cell_id": parent}}
    elif lean_decl is not None:
        result["certificate"] = {"certificate_kind": "lean_theorem", "lean_decl": lean_decl}
    return result


def cell(n, k, lower, *, q=2, history=None):
    cid = f"q{q}-n{n}-k{k}"
    record = {"schema_version": "1.2", "record_type": "cell", "cell_id": cid,
              "parameters": {"q": q, "n": n, "k": k}, "certified": {"d_lower": lower}}
    if history is not None:
        record["history"] = history
    return {cid: (f"cells/{cid}.yaml", record)}


def use_cells(monkeypatch, cells):
    monkeypatch.setattr(backfill, "load_cells_from_directories",
                        lambda *args, **kwargs: (deepcopy(cells), []))


def summary(derived):
    return [(d.cell_id, d.value, d.rule, d.parent_cell_id, d.second_parent_cell_id, d.family, d.mode, d.pure_to)
            for d in derived]


def assert_graph_accepts(cells, derived):
    merged, _labels = backfill._merge_proposals(cells, {d.cell_id: d for d in derived})
    assert [d.format() for d in validate_propagation_graph(merged)] == []


# q2-n7-k1 is recorded as a degenerate seed (purity 1) of the same value as the pure
# [[7, 2, 4]] seed's subcode, so the in-memory closure sees a pure q2-n7-k1 fact and its best
# k = 0 candidate is q2-n7-k0 >= 4 by subcode of q2-n7-k1.  The written step would name the
# recorded degenerate bound, which the graph validator rejects; the next candidate, pure k = 0
# puncturing of the pure [[8, 0, 4]] seed, gives q2-n7-k0 >= 3.
FALLBACK = {**cell(7, 2, bound(4, "pure")), **cell(7, 1, bound(4)), **cell(8, 0, bound(4, "pure"))}


def test_rejected_candidate_falls_back_to_the_next_candidate(monkeypatch, tmp_path):
    use_cells(monkeypatch, FALLBACK)
    derived = {d.cell_id: d for d in compute_derived_lower_bounds(tmp_path, n_max=8, rules=["subcode", "puncturing"])}
    k0 = derived["q2-n7-k0"]
    assert (k0.value, k0.rule, k0.parent_cell_id, k0.mode, k0.pure_to) == (3, "puncturing", "q2-n8-k0", "pure", 3)
    assert_graph_accepts(FALLBACK, derived.values())


def test_single_pass_without_fallback_would_lose_the_child(monkeypatch, tmp_path):
    # The superseded drop step removes the rejected best candidate and proposes nothing else.
    use_cells(monkeypatch, FALLBACK)
    best = backfill._closure(deepcopy(FALLBACK), 8, frozenset({"subcode", "puncturing"}), None, set())
    assert (best["q2-n7-k0"].value, best["q2-n7-k0"].rule) == (4, "subcode")
    assert "q2-n7-k0" not in backfill._drop_proposals_rejected_by_graph(deepcopy(FALLBACK), best)


def test_history_edge_cycle_blames_one_proposal_and_keeps_the_rest(monkeypatch, tmp_path):
    # q2-n6-k1 is an L3 pure bound whose superseded value-1 step is a subcode of q2-n6-k2, so the
    # graph has an edge q2-n6-k1 -> q2-n6-k2.  Shortening q2-n6-k1 gives q2-n5-k2 >= 2, and
    # lengthening that gives q2-n6-k2 >= 2 (recorded 1), which would close a cycle.  The
    # smaller gain (q2-n6-k2, +1) is blacklisted; q2-n5-k2 (+2) is kept.
    old = bound(1, parent="q2-n6-k2", rule="subcode")
    cells = {**cell(6, 1, bound(3, "pure", trust="L3", lean_decl="CertBounds.X.q2_n6_k1"),
                    history=[{"direction": "lower", "superseded_at": "2026-12-01T00:00:00Z", "bound": old}]),
             **cell(6, 2, bound(1))}
    use_cells(monkeypatch, cells)
    derived = {d.cell_id: d for d in compute_derived_lower_bounds(
        tmp_path, n_max=6, rules=["shortening", "lengthening"])}
    assert (derived["q2-n5-k2"].value, derived["q2-n5-k2"].rule) == (2, "shortening")
    assert "q2-n6-k2" not in derived
    assert_graph_accepts(cells, derived.values())


def test_overclaimed_purity_is_capped_to_what_the_graph_grants(monkeypatch, tmp_path):
    # Puncturing the recorded degenerate q2-n7-k1 and subcode of the punctured pure seed both
    # give q2-n6-k1 >= 3; only the latter is pure to 3 once written, and q2-n6-k0 needs it.
    cells = {**cell(7, 1, bound(4)), **cell(7, 2, bound(4, "pure"))}
    use_cells(monkeypatch, cells)
    derived = {d.cell_id: d for d in compute_derived_lower_bounds(tmp_path, n_max=7)}
    assert (derived["q2-n6-k1"].rule, derived["q2-n6-k1"].parent_cell_id, derived["q2-n6-k1"].pure_to) == (
        "subcode", "q2-n6-k2", 3)
    assert (derived["q2-n6-k0"].value, derived["q2-n6-k0"].parent_cell_id) == (3, "q2-n6-k1")
    granted = backfill._recorded_lower_purity(
        backfill._merge_proposals(cells, derived)[0])
    assert all(granted[c] >= d.pure_to for c, d in derived.items())


def test_output_is_deterministic_and_independent_of_registry_order(monkeypatch, tmp_path):
    cells = {**cell(7, 1, bound(4)), **cell(7, 2, bound(4, "pure")), **cell(8, 0, bound(4, "pure")),
             **cell(3, 1, bound(2, "pure")), **cell(4, 0, bound(2, "pure"))}
    use_cells(monkeypatch, cells)
    first = summary(compute_derived_lower_bounds(tmp_path, n_max=10))
    assert first == summary(compute_derived_lower_bounds(tmp_path, n_max=10))
    use_cells(monkeypatch, dict(reversed(list(cells.items()))))
    assert summary(compute_derived_lower_bounds(tmp_path, n_max=10)) == first
    assert any(row[2] == "direct_sum" for row in first)


def test_iteration_guards_raise(monkeypatch, tmp_path):
    use_cells(monkeypatch, FALLBACK)
    monkeypatch.setattr(backfill, "MAX_ROUNDS", 1)
    with pytest.raises(RuntimeError, match="fixpoint"):
        compute_derived_lower_bounds(tmp_path, n_max=8)
    monkeypatch.setattr(backfill, "MAX_ROUNDS", 64)
    monkeypatch.setattr(backfill, "MAX_RETRIES_PER_ROUND", 1)
    with pytest.raises(RuntimeError, match="retries"):
        compute_derived_lower_bounds(tmp_path, n_max=8)


@pytest.mark.parametrize("cells,rules,forbidden", [
    # lengthening is never applied at k = 0, even though it would give q2-n7-k0 >= 4
    (cell(6, 0, bound(4, "pure")), None, ("q2-n7-k0", None)),
    # pure k = 0 puncturing needs a pure-labelled premise
    (cell(7, 0, bound(4)), ["puncturing"], ("q2-n6-k0", None)),
    # shortening needs premise purity >= d: q2-n7-k1 is recorded degenerate (purity 1), even
    # though the closure also derives a pure q2-n7-k1 fact from the pure [[7, 2, 4]] seed
    ({**cell(7, 1, bound(4)), **cell(7, 2, bound(4, "pure"))}, ["subcode", "shortening"],
     ("q2-n6-k2", "q2-n7-k1")),
])
def test_unsound_steps_are_never_proposed(monkeypatch, tmp_path, cells, rules, forbidden):
    use_cells(monkeypatch, cells)
    derived = compute_derived_lower_bounds(tmp_path, n_max=8, rules=rules)
    child, parent = forbidden
    assert not [d for d in derived if d.cell_id == child and (parent is None or d.parent_cell_id == parent)]
    assert_graph_accepts(cells, derived)


def _write_registry(root: Path, cells) -> None:
    for _cid, (_label, record) in cells.items():
        p = record["parameters"]
        path = cell_path(root, p["q"], p["n"], p["k"])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(yaml.safe_dump({**record, "history": record.get("history", []), "disputes": []},
                                       sort_keys=False), encoding="utf-8")


def test_write_derived_reaches_the_fixpoint_in_one_invocation(tmp_path):
    cells = {**FALLBACK, **cell(3, 1, bound(2, "pure")), **cell(4, 0, bound(2, "pure"))}
    _write_registry(tmp_path, cells)
    derived = compute_derived_lower_bounds(tmp_path, n_max=9)
    assert derived
    apply_derived_lower_bounds(tmp_path, derived)
    assert check_graph(tmp_path) == []
    assert compute_derived_lower_bounds(tmp_path, n_max=9) == []


def test_recorded_registry_is_a_backfill_fixpoint():
    # `./certify propagate --write-derived --dry-run` must have nothing to write.
    assert summary(compute_derived_lower_bounds(REPO_ROOT)) == []
