"""L3 bound certificate and replay purity regressions."""

from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
from typing import Any

import pytest

from certbounds.diagnostics import Diagnostic
from certbounds.propagation import validate_propagation_graph
from certbounds.schemas import SchemaBundle, load_structured_file, validate_record_schema
from certbounds.semantics import validate_cell_semantics


CELL_PATH = Path("cells/q=04/n=0011/k=0004.yaml")
GUARD_CODE = "l3_propagation_step_not_allowed"
GUARD_MESSAGE = "L3 cell bounds cannot use propagation_step certificates. Use a Lean-backed certificate."


@pytest.fixture
def q4_n11_k4(repo_root: Path) -> dict[str, Any]:
    cell, diagnostics = load_structured_file(repo_root / CELL_PATH)
    assert not diagnostics
    assert cell is not None
    return cell


@pytest.fixture
def leaf_l3_propagation_mutant(q4_n11_k4: dict[str, Any]) -> dict[str, Any]:
    cell = deepcopy(q4_n11_k4)
    active = cell["certified"]["d_lower"]
    # The superseded L2 lengthening step is the replacement used by the mutant.
    former = deepcopy(cell["history"][2]["bound"])
    assert active["trust_level"] == "L3"
    assert active["certificate"]["certificate_kind"] == "lean_theorem"
    assert former["trust_level"] == "L2"
    assert former["value"] == active["value"] == 4
    assert former["certificate"] == {
        "certificate_kind": "propagation_step",
        "propagation": {"rule": "lengthening", "direction": "lower", "parent_cell_id": "q4-n10-k4"},
    }
    cell["certified"]["d_lower"] = {**former, "trust_level": "L3"}
    return cell


def test_q4_n11_k4_passes_cell_validation(q4_n11_k4, schema_bundle):
    label = CELL_PATH.as_posix()
    assert validate_record_schema(q4_n11_k4, "cell", label, schema_bundle) == []
    assert validate_cell_semantics(q4_n11_k4, label, schema_bundle) == []


def test_leaf_l3_propagation_step_is_rejected(leaf_l3_propagation_mutant, tmp_path, schema_bundle):
    path = tmp_path / "q4-n11-k4.json"
    path.write_text(json.dumps(leaf_l3_propagation_mutant), encoding="utf-8")
    mutant = json.loads(path.read_text(encoding="utf-8"))
    label = str(path)
    assert validate_cell_semantics(mutant, label, schema_bundle) == [
        Diagnostic(label, "/certified/d_lower/certificate/certificate_kind", GUARD_CODE, GUARD_MESSAGE),
    ]


def test_schema_rejects_l3_propagation_step(leaf_l3_propagation_mutant, schema_bundle):
    diagnostics = validate_record_schema(
        leaf_l3_propagation_mutant, "cell", CELL_PATH.as_posix(), schema_bundle,
    )
    assert any(
        d.location == "/certified/d_lower/certificate/certificate_kind"
        and d.code == "schema"
        for d in diagnostics
    ), diagnostics


@pytest.mark.parametrize("location", ["active_upper", "subfamily_lower", "history_lower"])
def test_l3_propagation_step_is_rejected_in_other_bound_locations(
    q4_n11_k4: dict[str, Any], schema_bundle: SchemaBundle, location: str,
):
    if location == "active_upper":
        bound = q4_n11_k4["certified"]["d_upper"]
        bound["verification_id"] = "prop:lengthen-q4-n12-k4-to-q4-n11-k4"
        bound["certificate"] = {
            "certificate_kind": "propagation_step",
            "propagation": {"rule": "lengthening", "direction": "upper", "parent_cell_id": "q4-n12-k4"},
        }
        pointer = "/certified/d_upper"
    elif location == "subfamily_lower":
        bound = deepcopy(q4_n11_k4["history"][2]["bound"])
        q4_n11_k4["subfamily_bounds"] = [{"direction": "lower", "bound": bound}]
        pointer = "/subfamily_bounds/0/bound"
    else:
        bound = q4_n11_k4["history"][2]["bound"]
        pointer = "/history/2/bound"
    bound["trust_level"] = "L3"

    label = CELL_PATH.as_posix()
    assert validate_cell_semantics(q4_n11_k4, label, schema_bundle) == [
        Diagnostic(label, pointer + "/certificate/certificate_kind", GUARD_CODE, GUARD_MESSAGE),
    ]


@pytest.mark.parametrize(
    ("history_family", "expected_purity"),
    [("fq_linear_stabilizer", 1), ("additive_stabilizer", 2)],
    ids=["different_family", "same_family"],
)
def test_lean_replay_borrows_purity_only_from_same_family(history_family, expected_purity):
    parent_id = "q4-n7-k3"
    cell_id = "q4-n7-k2"
    parent = {
        "value": 2,
        "trust_level": "L2",
        "scope": {"code_family": "fq_linear_stabilizer", "distance_mode": "pure", "assumptions": []},
    }
    promoted = {
        "value": 2,
        "trust_level": "L3",
        "scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate", "assumptions": []},
        "certificate": {"certificate_kind": "lean_theorem", "lean_decl": "CertBounds.Replay.q4_n7_k2_d_lower"},
    }
    historical = {
        "value": 2,
        "trust_level": "L2",
        "scope": {"code_family": history_family, "distance_mode": "degenerate", "assumptions": []},
        "certificate": {
            "certificate_kind": "propagation_step",
            "propagation": {"rule": "subcode", "direction": "lower", "parent_cell_id": parent_id},
        },
    }
    cells = {
        parent_id: (parent_id + ".yaml", {
            "cell_id": parent_id,
            "parameters": {"q": 4, "n": 7, "k": 3},
            "certified": {"d_lower": parent},
        }),
        cell_id: (cell_id + ".yaml", {
            "cell_id": cell_id,
            "parameters": {"q": 4, "n": 7, "k": 2},
            "certified": {"d_lower": promoted},
            "history": [{"direction": "lower", "bound": historical}],
        }),
    }
    purity = {}
    assert validate_propagation_graph(cells, lower_purity_out=purity) == []
    assert purity[cell_id] == expected_purity
