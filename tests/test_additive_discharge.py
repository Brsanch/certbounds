"""Replay the supplement on a private two-cell registry, including changed reviews."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys

import pytest
import yaml

from certbounds.schemas import validate_record_schema
from certbounds.semantics import cell_discharge_verification_id, validate_record_semantics


LOWER = Path("claims/arxiv/2101.00001/lower.yaml")
UPPER = LOWER.with_name("upper.yaml")
SECOND = Path("cells/q=02/n=0007/k=0001.yaml")


def _put(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(yaml.safe_dump(obj, sort_keys=False), encoding="utf-8")


def _get(path):
    return yaml.safe_load(path.read_text(encoding="utf-8"))


@pytest.fixture
def supplement(tmp_path, monkeypatch, repo_root):
    spec = spec_from_file_location("index_additive", repo_root / "scripts/index_additive.py")
    index = module_from_spec(spec)
    spec.loader.exec_module(index)
    index.ROOT = tmp_path
    monkeypatch.setattr(sys, "argv", ["index_additive.py", "--write"])
    source = {"arxiv": "2101.00001", "version": "v1", "title": "Synthetic additive bounds",
              "authors": ["Ada One"], "year": 2021}
    groups = [
        {"slug": side, "q": 2, "direction": side, "mode": mode, "locator": "Table 1",
         "evidence": "Synthetic finite distance bounds.", "rows": rows}
        for side, mode, rows in [
            ("lower", "pure", [[5, 1, 2, "first row"], [7, 1, 3, "second row"]]),
            ("upper", "degenerate", [[7, 1, 4]]),
        ]
    ]
    _put(tmp_path / index.INPUT, {"accessed": "2026-12-13", "papers": [
        {"source": source, "groups": groups},
    ]})
    for n, stamp in [(5, "2026-12-12T18:00:00-07:00"), (7, "2026-12-13T00:00:00Z")]:
        cell = {"cell_id": f"q2-n{n}-k1", "parameters": {"q": 2, "n": n, "k": 1},
                "certified": {}}
        for side, mode in [("lower", "pure"), ("upper", "degenerate")]:
            cell["certified"]["d_" + side] = {
                "value": 3, "trust_level": "L3", "verified_at": stamp,
                "verification_id": f"lean:Synthetic.n{n}_{side}",
                "scope": {"code_family": "additive_stabilizer", "distance_mode": mode,
                          "assumptions": []},
            }
        _put(tmp_path / index.cell_path(cell["parameters"]), cell)
    return index


def test_complete_table_with_secondary_pure_proof(supplement, tmp_path, schema_bundle):
    cell = _get(tmp_path / SECOND)
    primary = cell["certified"]["d_lower"]
    cell["subfamily_bounds"] = [{"direction": "lower", "bound": {
        **primary, "trust_level": "L2", "verification_id": "sha256:" + "a" * 64,
    }}]
    primary["scope"] = {**primary["scope"], "distance_mode": "degenerate"}
    _put(tmp_path / SECOND, cell)
    original = dict(supplement.claims(_get(tmp_path / supplement.INPUT)))
    assert supplement.main() == 0
    records = {str(p): _get(p) for p in (tmp_path / "cells").rglob("*.yaml")}
    cells = {rec["cell_id"]: (p, rec) for p, rec in records.items()}
    for path, level, values in [(LOWER, "L2", [(2, 3), (3, 3)]), (UPPER, "L3", [(4, 3)])]:
        claim = _get(tmp_path / path)
        assert claim["statement"] == original[path]["statement"]
        assert (claim["status"], claim["highest_trust_level"]) == ("certified", level)
        verification, = claim["verifications"]
        manifest = verification["certificate"]["discharged_cells"]
        assert [(r["claimed_value"], r["certified_value"]) for r in manifest] == values
        assert verification["verification_id"] == cell_discharge_verification_id(manifest)
        assert validate_record_schema(claim, "claim", str(path), schema_bundle) == []
        assert validate_record_semantics("claim", claim, str(path), schema_bundle, cells=cells) == []
    lower = _get(tmp_path / LOWER)["verifications"][0]
    assert lower["verified_at"] == "2026-12-12T18:00:00-07:00"
    assert lower["scope"]["distance_mode"] == "pure"
    assert lower["certificate"]["discharged_cells"][1]["cell_verification_id"] == "sha256:" + "a" * 64
    sys.argv[1] = "--check"
    assert supplement.main() == 0


@pytest.mark.parametrize("path,side,scope", [
    (LOWER, "d_lower", {"distance_mode": "degenerate"}),
    (LOWER, "d_lower", {"assumptions": ["extra premise"]}),
    (UPPER, "d_upper", {"code_family": "css"}),
    (UPPER, "d_upper", {"distance_mode": "pure"}),
])
def test_matching_number_alone_is_insufficient(supplement, tmp_path, path, side, scope):
    cell = _get(tmp_path / SECOND)
    cell["certified"][side]["scope"].update(scope)
    _put(tmp_path / SECOND, cell)
    assert supplement.main() == 0
    claim = _get(tmp_path / path)
    assert (claim["status"], claim["highest_trust_level"]) == ("literature-cited", "L0")
    assert claim["verifications"] == []


def test_rebind_and_reject_downgrades(supplement, tmp_path):
    assert supplement.main() == 0
    before = _get(tmp_path / LOWER)
    cell = _get(tmp_path / SECOND)
    bound = cell["certified"]["d_lower"]
    bound["verification_id"] = "lean:Synthetic.replacement"
    _put(tmp_path / SECOND, cell)
    assert supplement.main() == 0
    after = _get(tmp_path / LOWER)
    assert before["verifications"][0]["verification_id"] != after["verifications"][0]["verification_id"]
    bound.update(trust_level="L2", verification_id="sha256:" + "b" * 64)
    for value in [3, 2]:
        bound["value"] = value
        _put(tmp_path / SECOND, cell)
        with pytest.raises(ValueError, match="Preserve existing review"):
            supplement.main()
        assert _get(tmp_path / LOWER) == after


@pytest.mark.parametrize("edit", ["dispute", "reviewer", "hash", "locator"])
def test_never_replace_an_edited_review(supplement, tmp_path, edit):
    assert supplement.main() == 0
    prior = _get(tmp_path / UPPER)
    ver = prior["verifications"][0]
    if edit == "dispute":
        prior["disputes"].append({"linked_verification_id": ver["verification_id"]})
    elif edit == "reviewer":
        ver["credits"]["verification"] = [{"name": "Manual review", "role": "human"}]
    elif edit == "hash":
        ver["verification_id"] = "cells:" + "0" * 64
    else:
        prior["statement"]["cell_bounds"][0]["locator"] = "Table 2"
    _put(tmp_path / UPPER, prior)
    with pytest.raises(ValueError, match="Preserve existing review"):
        supplement.main()
    assert _get(tmp_path / UPPER) == prior
