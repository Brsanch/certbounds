# SPDX-License-Identifier: MIT
"""Lean propagation-DAG replay binding: the Lean replay graph must match the recorded chains."""

from __future__ import annotations

import copy
from pathlib import Path
from typing import Any

import pytest
import yaml

from certbounds import lean_l3, lean_replay

REPO_ROOT = Path(__file__).resolve().parents[1]
SOURCE = REPO_ROOT / lean_replay.REPLAY_SOURCE

K0_TARGETS = {"q4-n6-k0", "q4-n7-k0", "q4-n8-k0", "q4-n11-k0"}


_CACHED_CELLS: dict[str, dict[str, Any]] | None = None
_CACHED_LOADED_CELLS: dict[str, tuple[str, dict[str, Any]]] | None = None


def _cells() -> dict[str, dict[str, Any]]:
    global _CACHED_CELLS
    if _CACHED_CELLS is None:
        loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
        cells: dict[str, dict[str, Any]] = {}
        for path in sorted((REPO_ROOT / "cells").rglob("*.yaml")):
            data = yaml.load(path.read_text(encoding="utf-8"), Loader=loader)
            if isinstance(data, dict) and "cell_id" in data:
                cells[data["cell_id"]] = data
        _CACHED_CELLS = cells
    return copy.deepcopy(_CACHED_CELLS)


def _graph(text: str | None = None) -> lean_replay.ReplayGraph:
    return lean_replay.parse_replay_source(text if text is not None else SOURCE.read_text(encoding="utf-8"))


def _recorded_step_cert(cell: dict[str, Any]) -> dict[str, Any]:
    """The recorded lower propagation_step certificate: active, else most recent in history
    (used after the active bound became a Lean theorem)."""
    active = cell["certified"]["d_lower"].get("certificate") or {}
    if active.get("certificate_kind") == "propagation_step":
        return active
    hist = [h for h in cell.get("history") or [] if h.get("direction") == "lower"]
    for entry in reversed(hist):
        cert = (entry.get("bound") or {}).get("certificate") or {}
        if cert.get("certificate_kind") == "propagation_step":
            return cert
    raise AssertionError("no recorded lower propagation step")


def _check(graph: lean_replay.ReplayGraph, cells: dict[str, Any]) -> list[str]:
    return lean_replay.check_replay_against_registry(
        graph, cells, canonical_statement=lean_l3.canonical_statement
    )


def test_replay_graph_matches_recorded_propagation_chains() -> None:
    graph = _graph()
    assert graph.problems == []
    assert len(graph.nodes) == 70
    derived = [n for n in graph.nodes.values() if n.rule is not None]
    seeds = [n for n in graph.nodes.values() if n.seed_decl is not None]
    assert len(derived) == 65
    assert {n.cell_id for n in seeds} == {"q4-n11-k3", "q4-n9-k1", "q4-n11-k2", "q4-n4-k0", "q4-n2-k0"}
    by_cell = {n.cell_id: n for n in graph.nodes.values()}
    # Item B: pure k = 0 puncturing and shortening of the Lean seed [[4, 0, 3]]_4.
    assert (by_cell["q4-n3-k0"].rule, by_cell["q4-n3-k0"].d) == ("puncturing", 2)
    assert (by_cell["q4-n3-k1"].rule, by_cell["q4-n3-k1"].d) == ("shortening", 2)
    # CB-19: the propagation fixpoint's replayed bounds.
    assert (by_cell["q4-n9-k5"].rule, by_cell["q4-n9-k5"].d) == ("shortening", 3)
    assert (by_cell["q4-n8-k6"].rule, by_cell["q4-n8-k6"].d) == ("shortening", 2)
    assert (by_cell["q4-n9-k6"].rule, by_cell["q4-n9-k6"].d) == ("lengthening", 2)
    assert (by_cell["q4-n11-k7"].rule, by_cell["q4-n11-k7"].d) == ("direct_sum", 2)
    assert (by_cell["q4-n17-k0"].rule, by_cell["q4-n17-k0"].d) == ("puncturing", 4)
    # CB-18: shortening of the pure-to-4 node [[10, 3, 4]]_4 (puncturing of [[11, 3, 5]]_4).
    assert (by_cell["q4-n10-k3"].rule, by_cell["q4-n10-k3"].d) == ("puncturing", 4)
    assert (by_cell["q4-n9-k4"].rule, by_cell["q4-n9-k4"].parent, by_cell["q4-n9-k4"].d) == ("shortening", "q4_n10_k3", 3)
    assert (by_cell["q4-n8-k5"].rule, by_cell["q4-n8-k5"].parent, by_cell["q4-n8-k5"].d) == ("shortening", "q4_n9_k4", 2)
    assert _check(graph, _cells()) == []


def test_k0_targets_are_replayed_with_pure_statement() -> None:
    graph = _graph()
    by_cell = {n.cell_id: n for n in graph.nodes.values()}
    for cid in K0_TARGETS:
        node = by_cell[cid]
        assert node.rule == "subcode"
        assert node.export_statement == f"CertBounds.Pure.PureLowerBound 2 2 {node.n} 0 {node.d}"
        roots = lean_replay.replay_ancestors(graph, node.node)
        assert roots[-1] in {"q4_n9_k1", "q4_n11_k2"}


def test_replay_rejects_wrong_recorded_distance() -> None:
    cells = _cells()
    cells["q4-n8-k0"]["certified"]["d_lower"]["value"] = 5
    problems = _check(_graph(), cells)
    assert any("q4-n8-k0" in p and "distance" in p for p in problems)


def test_replay_rejects_recorded_parent_mismatch() -> None:
    cells = _cells()
    _recorded_step_cert(cells["q4-n7-k0"])["propagation"]["parent_cell_id"] = "q4-n8-k1"
    problems = _check(_graph(), cells)
    assert any("q4-n7-k0" in p and "recorded step" in p for p in problems)


def test_replay_rejects_recorded_rule_mismatch() -> None:
    cells = _cells()
    _recorded_step_cert(cells["q4-n10-k3"])["propagation"]["rule"] = "lengthening"
    problems = _check(_graph(), cells)
    assert any("q4-n10-k3" in p and "recorded step" in p for p in problems)


def test_replay_rejects_lean_step_with_wrong_parent() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    mutated = text.replace(
        "theorem q4_n6_k0_step : checkStep .subcode (some q4_n6_k1_meta)",
        "theorem q4_n6_k0_step : checkStep .subcode (some q4_n7_k1_meta)",
    )
    assert mutated != text
    problems = _check(_graph(mutated), _cells())
    assert any("q4_n6_k0" in p for p in problems)


def test_replay_rejects_lean_distance_overclaim() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    mutated = text.replace(
        "theorem q4_n6_k0_d_lower : CertBounds.Pure.PureLowerBound 2 2 6 0 2",
        "theorem q4_n6_k0_d_lower : CertBounds.Pure.PureLowerBound 2 2 6 0 3",
    )
    assert mutated != text
    problems = _check(_graph(mutated), _cells())
    assert any("q4-n6-k0" in p and "canonical" in p for p in problems)


def test_replay_rejects_degenerate_statement_for_pure_k0() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    mutated = text.replace(
        "theorem q4_n11_k0_d_lower : CertBounds.Pure.PureLowerBound 2 2 11 0 5",
        "theorem q4_n11_k0_d_lower : CertBounds.Spec.LowerBound 2 2 11 0 5",
    )
    assert mutated != text
    problems = _check(_graph(mutated), _cells())
    assert any("q4-n11-k0" in p and "canonical" in p for p in problems)


def test_replay_rejects_missing_step_theorem() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    mutated = text.replace(
        "theorem q4_n11_k0_step : checkStep .subcode (some q4_n11_k1_meta) q4_n11_k0_meta = true",
        "",
    )
    assert mutated != text
    graph = _graph(mutated)
    assert any("q4_n11_k0" in p and "no checked step" in p for p in graph.problems)


def test_replay_rejects_cycle_in_lean_graph() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    mutated = text.replace(
        "theorem q4_n7_k1_step : checkStep .puncturing (some q4_n8_k1_meta)",
        "theorem q4_n7_k1_step : checkStep .puncturing (some q4_n6_k1_meta)",
    )
    assert mutated != text
    problems = _check(_graph(mutated), _cells())
    assert any("cycle" in p for p in problems)


def _promote(cells: dict[str, Any], cid: str) -> None:
    n = cells[cid]["parameters"]["n"]
    k = cells[cid]["parameters"]["k"]
    lower = cells[cid]["certified"]["d_lower"]
    decl = lean_replay.REPLAY_DECL_PREFIX + f"q4_n{n}_k{k}_d_lower"
    lower["trust_level"] = "L3"
    lower["verification_id"] = f"lean:{decl}"
    lower["certificate"] = {"certificate_kind": "lean_theorem", "lean_decl": decl, "lean_commit": "0" * 40}


def _demote_to_l2(cells: dict[str, Any], cid: str) -> None:
    """Restore the superseded L2 record as the active lower bound."""
    cell = cells[cid]
    hist = [h for h in cell.get("history") or [] if h.get("direction") == "lower"]
    l2 = [h["bound"] for h in hist if h["bound"].get("trust_level") == "L2"]
    cell["certified"]["d_lower"] = copy.deepcopy(l2[-1])


def test_derived_l3_requires_every_ancestor_l3() -> None:
    graph = _graph()
    cells = _cells()
    _promote(cells, "q4-n6-k0")
    for anc in ("q4-n6-k1", "q4-n7-k1", "q4-n8-k1", "q4-n9-k1"):
        _demote_to_l2(cells, anc)
    problems = lean_replay.derived_l3_replay_problems(graph, cells, q=4)
    joined = "\n".join(problems)
    for anc in ("q4-n6-k1", "q4-n7-k1", "q4-n8-k1", "q4-n9-k1"):
        assert anc in joined


def test_derived_l3_accepts_fully_l3_chain() -> None:
    graph = _graph()
    cells = _cells()
    for cid in ("q4-n10-k3", "q4-n12-k3"):
        _promote(cells, cid)
    assert lean_replay.derived_l3_replay_problems(graph, cells, q=4) == []


def test_derived_l3_replay_decl_must_name_its_own_cell() -> None:
    graph = _graph()
    cells = _cells()
    _promote(cells, "q4-n10-k3")
    cells["q4-n10-k3"]["certified"]["d_lower"]["certificate"]["lean_decl"] = (
        "CertBounds.Replay.q4_n12_k3_d_lower"
    )
    problems = lean_replay.derived_l3_replay_problems(graph, cells, q=4)
    assert any("does not name" in p for p in problems)


def test_history_propagation_step_is_used_after_promotion() -> None:
    cells = _cells()
    cell = copy.deepcopy(cells["q4-n8-k0"])
    assert cell["certified"]["d_lower"]["certificate"]["certificate_kind"] == "lean_theorem"
    assert lean_replay.recorded_lower_chain_step(cell) == ("subcode", "q4-n8-k1")


def _loaded_cells() -> dict[str, tuple[str, dict[str, Any]]]:
    global _CACHED_LOADED_CELLS
    if _CACHED_LOADED_CELLS is None:
        from certbounds.propagation import load_cells_from_directories

        cells, diags = load_cells_from_directories([REPO_ROOT / "cells"], repo_root=REPO_ROOT)
        assert diags == []
        _CACHED_LOADED_CELLS = cells
    return copy.deepcopy(_CACHED_LOADED_CELLS)


def test_replay_gate_hook_is_clean_on_repository() -> None:
    assert lean_replay.replay_diagnostics(REPO_ROOT, _loaded_cells()) == []


def test_q3_replay_graph_covers_all_495_qutrit_cells() -> None:
    q3_source = REPO_ROOT / lean_replay.QUTRIT_REPLAY_SOURCE
    graph = lean_replay.parse_replay_source(q3_source.read_text(encoding="utf-8"), (3, 1))
    assert graph.problems == []
    assert len(graph.nodes) == 495
    seeds = [n for n in graph.nodes.values() if n.seed_decl is not None]
    derived = [n for n in graph.nodes.values() if n.rule is not None]
    assert len(seeds) == 123
    assert len(derived) == 372
    assert _check(graph, _cells()) == []
    assert lean_replay.derived_l3_replay_problems(graph, _cells(), q=3) == []


def test_replay_gate_hook_reports_recorded_chain_mismatch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    cells = _loaded_cells()
    path, record = cells["q4-n6-k0"]
    record = copy.deepcopy(record)
    _recorded_step_cert(record)["propagation"]["parent_cell_id"] = "q4-n7-k1"
    cells["q4-n6-k0"] = (path, record)
    diags = lean_replay.replay_diagnostics(REPO_ROOT, cells)
    assert diags and {d.code for d in diags} == {"lean_replay_mismatch"}
    assert "q4-n6-k0" in diags[0].message


def test_replay_gate_hook_reports_derived_l3_with_l2_ancestors() -> None:
    cells = _loaded_cells()
    path, record = cells["q4-n11-k0"]
    record = copy.deepcopy(record)
    decl = "CertBounds.Replay.q4_n11_k0_d_lower"
    old = copy.deepcopy(record["certified"]["d_lower"])
    record["history"] = [{"direction": "lower", "superseded_at": "2026-12-04T00:00:00Z", "bound": old}]
    record["certified"]["d_lower"]["trust_level"] = "L3"
    record["certified"]["d_lower"]["verification_id"] = f"lean:{decl}"
    record["certified"]["d_lower"]["certificate"] = {
        "certificate_kind": "lean_theorem",
        "lean_decl": decl,
        "lean_commit": "0" * 40,
    }
    cells["q4-n11-k0"] = (path, record)
    for anc in ("q4-n11-k1", "q4-n11-k2"):
        apath, arec = cells[anc]
        arec = copy.deepcopy(arec)
        _demote_to_l2({anc: arec}, anc)
        cells[anc] = (apath, arec)
    messages = [d.message for d in lean_replay.replay_diagnostics(REPO_ROOT, cells)]
    assert any("q4-n11-k1" in m and "not an L3" in m for m in messages)
    assert any("q4-n11-k2" in m and "not an L3" in m for m in messages)


def test_superseded_l3_replay_by_strictly_larger_l2_passes_and_mutants_fail() -> None:
    cells = _loaded_cells()
    # Live registry exercises both superseded leaves (q4-n5-k0: L3 d=2 -> L2 d=3) and superseded
    # ancestors (q4-n5-k1: L3 d=2 -> L2 d=3 while child q4-n4-k1 stays active L3 d=2).
    assert cells["q4-n5-k0"][1]["certified"]["d_lower"]["trust_level"] == "L2"
    assert cells["q4-n5-k0"][1]["certified"]["d_lower"]["value"] == 3
    assert cells["q4-n4-k1"][1]["certified"]["d_lower"]["trust_level"] == "L3"
    assert lean_replay.replay_diagnostics(REPO_ROOT, cells) == []

    # Mutant 1: non-strictly-larger L2 override (d=2 replacing L3 d=2) must fail closed.
    bad_equal = copy.deepcopy(cells)
    bad_equal["q4-n5-k0"][1]["certified"]["d_lower"]["value"] = 2
    msgs_eq = [d.message for d in lean_replay.replay_diagnostics(REPO_ROOT, bad_equal)]
    assert any("q4-n5-k0" in m and "strictly larger" in m for m in msgs_eq)

    # Mutant 2: corrupted historical propagation step below superseded L3 must fail closed.
    bad_step = copy.deepcopy(cells)
    bad_step["q4-n5-k0"][1]["history"][0]["bound"]["certificate"]["propagation"]["parent_cell_id"] = "q4-n4-k0"
    msgs_step = [d.message for d in lean_replay.replay_diagnostics(REPO_ROOT, bad_step)]
    assert any("q4-n5-k0" in m and "recorded step" in m for m in msgs_step)

    # Mutant 3: missing historical propagation step below superseded derived L3 must fail closed.
    bad_missing = copy.deepcopy(cells)
    bad_missing["q4-n5-k0"][1]["history"].pop(0)
    msgs_missing = [d.message for d in lean_replay.replay_diagnostics(REPO_ROOT, bad_missing)]
    assert any("q4-n5-k0" in m and "no lower propagation step" in m for m in msgs_missing)

    # Mutant 4: corrupted historical L3 distance in history must fail closed.
    bad_dist = copy.deepcopy(cells)
    bad_dist["q4-n5-k0"][1]["history"][-1]["bound"]["value"] = 1
    msgs_dist = [d.message for d in lean_replay.replay_diagnostics(REPO_ROOT, bad_dist)]
    assert any("q4-n5-k0" in m and "distance" in m for m in msgs_dist)

    # Mutant 5: mismatched lean_decl on superseded L3 entry in history must fail closed.
    bad_decl = copy.deepcopy(cells)
    bad_decl["q4-n5-k0"][1]["history"][-1]["bound"]["certificate"]["lean_decl"] = "CertBounds.Replay.q4_n4_k0_d_lower"
    msgs_decl = [d.message for d in lean_replay.replay_diagnostics(REPO_ROOT, bad_decl)]
    assert any("q4-n5-k0" in m and "does not name this cell's replay theorem" in m for m in msgs_decl)
