# SPDX-License-Identifier: MIT
"""L3 `lean_theorem` d_lower obligations: wired only for k >= 1 witness declarations."""

from __future__ import annotations

import copy
import json
from pathlib import Path
from typing import Any

import pytest
import yaml

from certbounds import lean_l3
from certbounds.schemas import SchemaBundle
from certbounds.semantics import validate_record_semantics

REPO_ROOT = Path(__file__).resolve().parents[1]
CELL = REPO_ROOT / "cells/q=04/n=0011/k=0003.yaml"
DECL = "CertBounds.Witnesses.q4_n11_k3_hermitian"
STMT = "CertBounds.F4Linear.HermitianPureLowerBound 11 3 5"
SUPERSEDED_DECL = "CertBounds.Witnesses.q4_n11_k3_d_lower"
SUPERSEDED_STMT = "CertBounds.Pure.PureLowerBound 2 2 11 3 5"
DEG_STMT = "CertBounds.Spec.LowerBound 2 2 11 3 5"
UPPER = ("CertBounds.Cells.q4_n11_k3_d_upper", "CertBounds.Spec.UpperBound 2 2 11 3 5", "ok")
REPLAY_DECL = "CertBounds.Replay.q4_n9_k4_d_lower"
REPLAY_STMT = "CertBounds.Spec.LowerBound 2 2 9 4 3"


def _cell() -> dict[str, Any]:
    return yaml.safe_load(CELL.read_text(encoding="utf-8"))


def _report(tmp_path: Path, entries: list[tuple[str, str, str]]) -> Path:
    report = {
        "schema": lean_l3.REPORT_SCHEMA,
        "spec_sha256": lean_l3.SPEC_SHA256,
        "comparator_sha256": lean_l3.COMPARATOR_SHA256,
        "ok": True,
        "errors": [],
        "entries": [{"lean_decl": d, "statement": s, "status": st} for d, s, st in entries],
    }
    path = tmp_path / f"report-{len(list(tmp_path.glob('report-*')))}.json"
    path.write_text(json.dumps(report), encoding="utf-8")
    return path


def _codes(cell: dict[str, Any], bundle: SchemaBundle) -> set[str]:
    return {
        d.code
        for d in validate_record_semantics(
            "cell", cell, "cell.yaml", bundle, require_certificates=True,
            cert_roots=[REPO_ROOT / "certificates"], repo_root=REPO_ROOT,
        )
    }


def test_cell_record_lower_is_l3_lean_theorem_and_keeps_l2_history() -> None:
    cell = _cell()
    lower = cell["certified"]["d_lower"]
    assert lower["trust_level"] == "L3"
    assert lower["certificate"]["certificate_kind"] == "lean_theorem"
    assert lower["certificate"]["lean_decl"] == DECL
    hist = [h for h in cell["history"] if h["direction"] == "lower"]
    assert len(hist) == 2
    assert hist[0]["bound"]["trust_level"] == "L2"
    assert hist[0]["bound"]["certificate"]["certificate_kind"] == "stabilizer_and_lrat"
    # The superseded additive-statement L3 record is kept in history.
    assert hist[1]["bound"]["trust_level"] == "L3"
    assert hist[1]["bound"]["certificate"]["lean_decl"] == SUPERSEDED_DECL


def test_lower_witness_obligation_is_collected_and_cells_module_unchanged() -> None:
    obligations, errors = lean_l3.collect_cell_obligations(REPO_ROOT)
    assert errors == []
    lower = [o for o in obligations if o["direction"] == "lower"]
    got = [(o["cell_id"], o["pointer"], o["lean_decl"], o["statement"]) for o in lower]
    assert ("q4-n11-k3", "/certified/d_lower", DECL, STMT) in got
    # Superseded additive-statement L3 record in history keeps its own statement.
    assert (
        "q4-n11-k3",
        "/history/1/bound",
        SUPERSEDED_DECL,
        "CertBounds.Pure.PureLowerBound 2 2 11 3 5",
    ) in got
    active = [g for g in got if g[1] == "/certified/d_lower"]
    hist_l3 = [g for g in got if g[1].startswith("/history/")]
    # Every L3 lower declaration remains accounted for across active + superseded history:
    # 35 active + 37 history = 72 on q = 4, 237 active + 258 history = 495 on q = 3,
    # and 26 active + 242 history = 268 on q = 2.
    assert len([g for g in active if g[0].startswith("q4-")]) == 35
    assert len([g for g in active if g[0].startswith("q3-")]) == 237
    assert len([g for g in active if g[0].startswith("q2-")]) == 26
    assert len(active) == 298
    assert len([g for g in hist_l3 if g[0].startswith("q4-")]) == 37
    assert len([g for g in hist_l3 if g[0].startswith("q3-")]) == 258
    assert len([g for g in hist_l3 if g[0].startswith("q2-")]) == 242
    assert len(got) == 835
    rendered = lean_l3.render_cells_module(obligations)
    assert (REPO_ROOT / lean_l3.CELLS_MODULE_REL).read_text(encoding="utf-8") == rendered
    assert DECL not in rendered


def test_lower_witness_passes_with_matching_report(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(_report(tmp_path, [UPPER, (DECL, STMT, "ok"), (SUPERSEDED_DECL, SUPERSEDED_STMT, "ok")])),
    )
    assert _codes(_cell(), schema_bundle) == set()


def test_lower_witness_fails_closed_without_report(
    schema_bundle: SchemaBundle, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.delenv(lean_l3.REPORT_ENV, raising=False)
    assert "l3_comparator_report_missing" in _codes(_cell(), schema_bundle)


def test_lower_witness_wrong_d_rejected(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Report only has the theorem at d = 5; a cell claiming d = 6 generates a different statement.
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [UPPER, (DECL, STMT, "ok")])))
    cell = _cell()
    cell["certified"]["d_lower"]["value"] = 6
    assert "l3_comparator_not_passed" in _codes(cell, schema_bundle)
    # And a report entry with the wrong d does not satisfy the real cell.
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(_report(tmp_path, [UPPER, (DECL, "CertBounds.Spec.LowerBound 2 2 11 3 6", "ok")])),
    )
    assert "l3_comparator_not_passed" in _codes(_cell(), schema_bundle)


@pytest.mark.parametrize("decl", [
    "CertBounds.Witnesses.q4_n11_k2_d_lower",
    "CertBounds.Witnesses.q4_n10_k3_d_lower",
    "CertBounds.Witnesses.q2_n11_k3_d_lower",
    "CertBounds.Cells.q4_n11_k3_d_upper",
])
def test_lower_witness_wrong_cell_declaration_rejected(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, decl: str
) -> None:
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [UPPER, (decl, STMT, "ok"), (DECL, STMT, "ok")])))
    cell = _cell()
    cell["certified"]["d_lower"]["certificate"]["lean_decl"] = decl
    cell["certified"]["d_lower"]["verification_id"] = f"lean:{decl}"
    assert "l3_lean_verifier_unimplemented" in _codes(cell, schema_bundle)


def test_lower_witness_missing_theorem_rejected(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # The comparator records a failed entry when the declaration is missing.
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [UPPER, (DECL, STMT, "fail")])))
    assert "l3_comparator_not_passed" in _codes(_cell(), schema_bundle)
    # Or no entry at all.
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [UPPER])))
    assert "l3_comparator_not_passed" in _codes(_cell(), schema_bundle)


def test_lower_witness_nonstandard_axiom_rejected(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # A theorem depending on a non-standard axiom (e.g. native_decide) fails the comparator,
    # which records status "fail" for that obligation.
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [UPPER, (DECL, STMT, "fail")])))
    assert "l3_comparator_not_passed" in _codes(_cell(), schema_bundle)


def _k0_cell(mode: str, decl: str) -> dict[str, Any]:
    """Pure k = 0 cell q4-n6-k0 rewritten as an L3 lean_theorem record at value 2."""
    cell = yaml.safe_load((REPO_ROOT / "cells/q=04/n=0006/k=0000.yaml").read_text(encoding="utf-8"))
    lower = cell["certified"]["d_lower"]
    lower["value"] = 2
    lower["trust_level"] = "L3"
    lower["verification_id"] = f"lean:{decl}"
    lower["certificate"] = {
        "certificate_kind": "lean_theorem",
        "lean_decl": decl,
        "lean_commit": "0" * 40,
    }
    lower["scope"]["code_family"] = "fq_linear_stabilizer"
    lower["scope"]["distance_mode"] = mode
    lower["credits"] = {"verification": [{"name": "CertBounds L3 Lean comparator", "role": "system"}]}
    cell["history"] = []
    return cell


def test_lower_replay_k0_pure_accepted(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    decl = "CertBounds.LinearReplay.q4_n6_k0_f4_linear"
    stmt = "CertBounds.F4Linear.LinearPureLowerBound 6 0 2"
    assert lean_l3.linear_canonical_statement(6, 0, 2, "pure") == stmt
    # The live q4-n6-k0 record now also has an L3 Singleton upper; the stub
    # report must accept that obligation too.
    upper_decl = "CertBounds.Cells.q4_n6_k0_d_upper"
    upper_stmt = "CertBounds.Pure.PureUpperBound 2 2 6 4"
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [(decl, stmt, "ok"), (upper_decl, upper_stmt, "ok")])))
    assert _codes(_k0_cell("pure", decl), schema_bundle) == set()


def test_lower_replay_k0_vacuous_degenerate_statement_rejected(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A k = 0 pure cell cannot pass on the vacuous Spec.LowerBound statement."""
    decl = "CertBounds.LinearReplay.q4_n6_k0_f4_linear"
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(_report(tmp_path, [(decl, "CertBounds.Spec.LowerBound 2 2 6 0 2", "ok")])),
    )
    assert "l3_comparator_not_passed" in _codes(_k0_cell("pure", decl), schema_bundle)


def test_lower_witness_k0_degenerate_scope_rejected(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    decl = "CertBounds.Witnesses.q4_n6_k0_f4_linear"
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(_report(tmp_path, [(decl, "CertBounds.Spec.LowerBound 2 2 6 0 2", "ok")])),
    )
    assert "l3_lean_verifier_unimplemented" in _codes(_k0_cell("degenerate", decl), schema_bundle)


def test_lower_replay_declaration_must_match_cell(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    decl = "CertBounds.LinearReplay.q4_n7_k0_f4_linear"
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(_report(tmp_path, [(decl, "CertBounds.F4Linear.LinearPureLowerBound 6 0 2", "ok")])),
    )
    assert "l3_lean_verifier_unimplemented" in _codes(_k0_cell("pure", decl), schema_bundle)


def test_lower_declaration_other_namespace_rejected(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    decl = "CertBounds.Cells.q4_n6_k0_d_lower"
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(_report(tmp_path, [(decl, "CertBounds.Pure.PureLowerBound 2 2 6 0 2", "ok")])),
    )
    assert "l3_lean_verifier_unimplemented" in _codes(_k0_cell("pure", decl), schema_bundle)


def test_lean_theorem_upper_still_unimplemented(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [UPPER, (DECL, STMT, "ok")])))
    cell = _cell()
    upper = copy.deepcopy(cell["certified"]["d_upper"])
    upper["certificate"] = {"certificate_kind": "lean_theorem", "lean_decl": DECL, "lean_commit": "0" * 40}
    upper["verification_id"] = f"lean:{DECL}"
    cell["certified"]["d_upper"] = upper
    assert "l3_lean_verifier_unimplemented" in _codes(cell, schema_bundle)


@pytest.mark.parametrize("family,mode", [("general_quantum", "pure"), ("graph_state", "pure"), ("fq2_hermitian", "impure")])
def test_lower_witness_scope_mismatch_rejected(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, family: str, mode: str
) -> None:
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [UPPER, (DECL, STMT, "ok"), (DECL, DEG_STMT, "ok")])))
    cell = _cell()
    cell["certified"]["d_lower"]["scope"]["code_family"] = family
    cell["certified"]["d_lower"]["scope"]["distance_mode"] = mode
    assert "l3_lean_verifier_unimplemented" in _codes(cell, schema_bundle)


def test_pure_scope_needs_pure_statement(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A pure-scoped lower bound is not accepted on the weaker degenerate statement."""
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [UPPER, (DECL, DEG_STMT, "ok")])))
    assert "l3_comparator_not_passed" in _codes(_cell(), schema_bundle)


def test_degenerate_scope_uses_degenerate_statement(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    decl = SUPERSEDED_DECL
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [UPPER, (decl, DEG_STMT, "ok")])))
    cell = _cell()
    lower = cell["certified"]["d_lower"]
    lower["certificate"]["lean_decl"] = decl
    lower["verification_id"] = f"lean:{decl}"
    lower["scope"]["distance_mode"] = "degenerate"
    lower["scope"]["code_family"] = "additive_stabilizer"
    cell["history"] = []
    assert _codes(cell, schema_bundle) == set()


def _set_lower_decl(cell: dict[str, Any], decl: str) -> None:
    lower = cell["certified"]["d_lower"]
    lower["certificate"]["lean_decl"] = decl
    lower["verification_id"] = f"lean:{decl}"


def test_linear_scope_rejects_additive_statement_declaration(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """An fq_linear_stabilizer scope is not certified by an additive-statement declaration."""
    cell = yaml.safe_load((REPO_ROOT / "cells/q=04/n=0009/k=0001.yaml").read_text(encoding="utf-8"))
    assert cell["certified"]["d_lower"]["scope"]["code_family"] == "fq_linear_stabilizer"
    additive = "CertBounds.Witnesses.q4_n9_k1_d_lower"
    additive_stmt = "CertBounds.Pure.PureLowerBound 2 2 9 1 5"
    _set_lower_decl(cell, additive)
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [(additive, additive_stmt, "ok")])))
    assert "l3_lean_verifier_unimplemented" in _codes(cell, schema_bundle)


def test_linear_scope_accepts_linear_statement_declaration(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    cell = yaml.safe_load((REPO_ROOT / "cells/q=04/n=0009/k=0001.yaml").read_text(encoding="utf-8"))
    decl = "CertBounds.Witnesses.q4_n9_k1_f4_linear"
    assert cell["certified"]["d_lower"]["certificate"]["lean_decl"] == decl
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(
            _report(
                tmp_path,
                [
                    ("CertBounds.Cells.q4_n9_k1_d_upper", "CertBounds.Spec.UpperBound 2 2 9 1 5", "ok"),
                    (decl, "CertBounds.F4Linear.LinearPureLowerBound 9 1 5", "ok"),
                ],
            )
        ),
    )
    assert _codes(cell, schema_bundle) == set()


def test_hermitian_scope_rejects_linear_statement_declaration(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """An fq2_hermitian scope needs the Hermitian-family statement, not only F4-linearity."""
    cell = _cell()
    assert cell["certified"]["d_lower"]["scope"]["code_family"] == "fq2_hermitian"
    linear = "CertBounds.Witnesses.q4_n11_k3_f4_linear"
    _set_lower_decl(cell, linear)
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(_report(tmp_path, [UPPER, (linear, "CertBounds.F4Linear.LinearPureLowerBound 11 3 5", "ok")])),
    )
    assert "l3_lean_verifier_unimplemented" in _codes(cell, schema_bundle)


def test_superseded_history_l3_uses_its_own_statement() -> None:
    obligations, errors = lean_l3.collect_cell_obligations(REPO_ROOT)
    assert errors == []
    hist = [o for o in obligations if o["pointer"].startswith("/history/") and o["direction"] == "lower"]
    tuples = {(o["cell_id"], o["lean_decl"], o["statement"], o["value"]) for o in hist}
    assert ("q4-n11-k3", SUPERSEDED_DECL, SUPERSEDED_STMT, 5) in tuples
    # Superseded L3 d >= 2 replay record where active bound is still L3 LinearReplay at d = 3:
    assert ("q4-n9-k4", REPLAY_DECL, REPLAY_STMT, 2) in tuples
    # Superseded L3 d >= 2 replay record where active bound is now strictly larger L2 at d = 3:
    assert ("q4-n5-k0", "CertBounds.LinearReplay.q4_n5_k0_f4_linear", "CertBounds.F4Linear.LinearPureLowerBound 5 0 2", 2) in tuples
    # The two stronger table witnesses supersede the old statements at their original values.
    assert ("q3-n14-k4", "CertBounds.Replay.q3_n14_k4_d_lower", "CertBounds.Spec.LowerBound 3 1 14 4 4", 4) in tuples
    assert ("q3-n28-k23", "CertBounds.Replay.q3_n28_k23_d_lower", "CertBounds.Spec.LowerBound 3 1 28 23 2", 2) in tuples
    assert len(hist) == 537


def _replay_obligation(
    decl: str,
    value: int,
    active: Any,
    *,
    superseded: bool = True,
    family: str = "additive_stabilizer",
    mode: str = "degenerate",
) -> dict[str, Any]:
    return lean_l3.l3_obligation(
        cert_ptr={"certificate_kind": "lean_theorem", "lean_decl": decl},
        scope={"code_family": family, "distance_mode": mode, "assumptions": []},
        bound_value=value,
        direction="lower",
        q=4,
        n=9,
        k=4,
        superseded=superseded,
        active_lower_value=active,
    )


def test_superseded_replay_export_is_checked_at_the_active_value() -> None:
    replay = REPLAY_DECL
    # A superseded replay-export record is checked against the regenerated (stronger) statement.
    assert _replay_obligation(replay, 2, 3)["statement"] == REPLAY_STMT
    # Never weaker than the recorded value, and unchanged without an active value.
    assert _replay_obligation(replay, 3, 2)["statement"] == REPLAY_STMT
    assert _replay_obligation(replay, 2, None)["statement"] == "CertBounds.Spec.LowerBound 2 2 9 4 2"
    assert _replay_obligation(replay, 2, "3")["statement"] == "CertBounds.Spec.LowerBound 2 2 9 4 2"
    # Active records and witness seeds are always checked at their own value.
    assert _replay_obligation(replay, 2, 3, superseded=False)["statement"] == "CertBounds.Spec.LowerBound 2 2 9 4 2"
    witness = "CertBounds.Witnesses.q4_n9_k4_d_lower"
    assert _replay_obligation(witness, 2, 3)["statement"] == "CertBounds.Spec.LowerBound 2 2 9 4 2"


@pytest.mark.parametrize("family,mode", [("fq2_hermitian", "pure"), ("fq_linear_stabilizer", "degenerate")])
def test_superseded_additive_replay_rejects_narrower_scope(family: str, mode: str) -> None:
    with pytest.raises(lean_l3.L3Unsupported, match=f"proves the additive family.*{family!r}") as exc:
        _replay_obligation(REPLAY_DECL, 2, 3, family=family, mode=mode)
    assert REPLAY_DECL in str(exc.value)


@pytest.mark.parametrize("decl,family,mode,statement", [
    (
        "CertBounds.LinearReplay.q4_n9_k4_f4_linear",
        "additive_stabilizer", "degenerate", "CertBounds.F4Linear.LinearLowerBound 9 4 3",
    ),
    (
        "CertBounds.Witnesses.q4_n9_k4_hermitian",
        "fq_linear_stabilizer", "pure", "CertBounds.F4Linear.HermitianPureLowerBound 9 4 3",
    ),
])
def test_superseded_declaration_can_prove_broader_scope(
    decl: str, family: str, mode: str, statement: str
) -> None:
    assert _replay_obligation(decl, 3, 3, family=family, mode=mode)["statement"] == statement


@pytest.mark.parametrize("value,mode", [(4, "degenerate"), (2, "pure")], ids=["above-active", "pure"])
def test_superseded_replay_requires_matching_report_statement(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, value: int, mode: str
) -> None:
    cell = yaml.safe_load((REPO_ROOT / "cells/q=04/n=0009/k=0004.yaml").read_text(encoding="utf-8"))
    report = _report(tmp_path, [
        (REPLAY_DECL, REPLAY_STMT, "ok"),
        ("CertBounds.LinearReplay.q4_n9_k4_f4_linear", "CertBounds.F4Linear.LinearLowerBound 9 4 3", "ok"),
        ("CertBounds.Cells.q4_n9_k4_d_upper", "CertBounds.Spec.UpperBound 2 2 9 4 3", "ok"),
    ])
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(report))
    assert _codes(cell, schema_bundle) == set()

    history = next(h["bound"] for h in cell["history"] if h["bound"]["certificate"].get("lean_decl") == REPLAY_DECL)
    history["value"] = value
    history["scope"]["distance_mode"] = mode
    assert "l3_comparator_not_passed" in _codes(cell, schema_bundle)


def test_superseded_replay_by_l2_uses_own_bound_value(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """When an L3 replay bound is superseded by an L2 bound, check history at its own value."""
    cell = yaml.safe_load((REPO_ROOT / "cells/q=04/n=0005/k=0000.yaml").read_text(encoding="utf-8"))
    assert cell["certified"]["d_lower"]["trust_level"] == "L2"
    assert cell["certified"]["d_lower"]["value"] == 3
    assert lean_l3.regenerated_replay_lower_value(cell) is None
    report = _report(tmp_path, [
        ("CertBounds.LinearReplay.q4_n5_k0_f4_linear", "CertBounds.F4Linear.LinearPureLowerBound 5 0 2", "ok"),
        ("CertBounds.Cells.q4_n5_k0_d_upper", "CertBounds.Pure.PureUpperBound 2 2 5 3", "ok"),
    ])
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(report))
    assert _codes(cell, schema_bundle) == set()

    # Mutant: altering the historical L3 value in history must fail closed against the report.
    cell["history"][-1]["bound"]["value"] = 3
    assert "l3_comparator_not_passed" in _codes(cell, schema_bundle)
