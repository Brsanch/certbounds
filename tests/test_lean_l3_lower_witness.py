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
DECL = "CertBounds.Witnesses.q4_n11_k3_d_lower"
STMT = "CertBounds.Pure.PureLowerBound 2 2 11 3 5"
DEG_STMT = "CertBounds.Spec.LowerBound 2 2 11 3 5"
UPPER = ("CertBounds.Cells.q4_n11_k3_d_upper", "CertBounds.Spec.UpperBound 2 2 11 3 5", "ok")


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
    assert len(hist) == 1
    assert hist[0]["bound"]["trust_level"] == "L2"
    assert hist[0]["bound"]["certificate"]["certificate_kind"] == "stabilizer_and_lrat"


def test_lower_witness_obligation_is_collected_and_cells_module_unchanged() -> None:
    obligations, errors = lean_l3.collect_cell_obligations(REPO_ROOT)
    assert errors == []
    lower = [o for o in obligations if o["direction"] == "lower"]
    assert [(o["cell_id"], o["lean_decl"], o["statement"]) for o in lower] == [("q4-n11-k3", DECL, STMT)]
    rendered = lean_l3.render_cells_module(obligations)
    assert (REPO_ROOT / lean_l3.CELLS_MODULE_REL).read_text(encoding="utf-8") == rendered
    assert DECL not in rendered


def test_lower_witness_passes_with_matching_report(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [UPPER, (DECL, STMT, "ok")])))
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
    """Real pure k = 0 cell q4-n6-k0 (L2 subcode) rewritten as an L3 lean_theorem record."""
    cell = yaml.safe_load((REPO_ROOT / "cells/q=04/n=0006/k=0000.yaml").read_text(encoding="utf-8"))
    old = copy.deepcopy(cell["certified"]["d_lower"])
    lower = cell["certified"]["d_lower"]
    lower["trust_level"] = "L3"
    lower["verification_id"] = f"lean:{decl}"
    lower["certificate"] = {
        "certificate_kind": "lean_theorem",
        "lean_decl": decl,
        "lean_commit": "0" * 40,
    }
    lower["scope"]["distance_mode"] = mode
    lower["credits"] = {"verification": [{"name": "CertBounds L3 Lean comparator", "role": "system"}]}
    cell["history"] = [
        {"direction": "lower", "superseded_at": "2026-12-04T00:00:00Z", "bound": old}
    ]
    return cell


def test_lower_replay_k0_pure_accepted(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    decl = "CertBounds.Replay.q4_n6_k0_d_lower"
    stmt = "CertBounds.Pure.PureLowerBound 2 2 6 0 2"
    assert lean_l3.canonical_statement(4, 6, 0, "lower", 2, "pure") == stmt
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [(decl, stmt, "ok")])))
    assert _codes(_k0_cell("pure", decl), schema_bundle) == set()


def test_lower_replay_k0_vacuous_degenerate_statement_rejected(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A k = 0 pure cell cannot pass on the vacuous Spec.LowerBound statement."""
    decl = "CertBounds.Replay.q4_n6_k0_d_lower"
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(_report(tmp_path, [(decl, "CertBounds.Spec.LowerBound 2 2 6 0 2", "ok")])),
    )
    assert "l3_comparator_not_passed" in _codes(_k0_cell("pure", decl), schema_bundle)


def test_lower_witness_k0_degenerate_scope_rejected(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    decl = "CertBounds.Witnesses.q4_n6_k0_d_lower"
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(_report(tmp_path, [(decl, "CertBounds.Spec.LowerBound 2 2 6 0 2", "ok")])),
    )
    assert "l3_lean_verifier_unimplemented" in _codes(_k0_cell("degenerate", decl), schema_bundle)


def test_lower_replay_declaration_must_match_cell(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    decl = "CertBounds.Replay.q4_n7_k0_d_lower"
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(_report(tmp_path, [(decl, "CertBounds.Pure.PureLowerBound 2 2 6 0 2", "ok")])),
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
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_report(tmp_path, [UPPER, (DECL, DEG_STMT, "ok")])))
    cell = _cell()
    cell["certified"]["d_lower"]["scope"]["distance_mode"] = "degenerate"
    cell["certified"]["d_lower"]["scope"]["code_family"] = "additive_stabilizer"
    cell["history"] = []
    assert _codes(cell, schema_bundle) == set()
