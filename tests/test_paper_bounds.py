"""Check the linear-family ceiling, the proof binding and both paper denominators."""
from copy import deepcopy
import json
from pathlib import Path

import pytest
import yaml

from certbounds import ququart_linear as linear
from certbounds.semantics import (
    _check_scope_vs_cert, find_discharging_cell_bound, validate_certificate_semantics,
)
from certbounds.site.data import compute_claim_bound_progress, summarize_cell

ROOT = Path(__file__).resolve().parents[1]
F4 = "fq_linear_stabilizer"
ADD = "additive_stabilizer"


def cell(q, n, k):
    path = ROOT / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"
    return yaml.safe_load(path.read_bytes())


def test_scoped_arcs_and_rank_duals():
    positive = {(9, 1), (10, 0), (11, 3), (17, 9)}
    assert linear.TARGETS == {
        (n, k, 1 + (n-k)//2)
        for n in range(9, 18) for k in range(n-8, -1, -2)
        if (n, k) not in positive
    }
    for n, k, d in linear.TARGETS:
        record = cell(4, n, k)
        kwargs = dict(direction="upper", claimed_value=d-1,
                      distance_mode="degenerate" if k else "pure")
        proof = find_discharging_cell_bound(record, code_family=F4, **kwargs)
        assert proof and proof["value"] < d
        if proof["scope"]["code_family"] != F4:
            continue
        assert not find_discharging_cell_bound(record, code_family=ADD, **kwargs)
        assert find_discharging_cell_bound(record, code_family="fq2_hermitian", **kwargs)
        digest = proof["verification_id"].split(":")[1]
        path = ROOT / f"certificates/sha256/{digest[:2]}/{digest}.cert.json"
        cert = json.loads(path.read_bytes())
        assert cert["lp_farkas"]["encoding_profile"] == linear.PROFILE
        assert not validate_certificate_semantics(cert, str(path), expected_artifact_id=proof["verification_id"])
        for family in (ADD, "general_quantum"):
            errors = _check_scope_vs_cert(
                dict(proof["scope"], code_family=family), cert, record["parameters"],
                "lp_farkas_exact", str(path), "/scope",
            )
            assert "nonexistence_family_mismatch" in {e.code for e in errors}
        mutant = deepcopy(cert)
        mutant["lp_farkas"]["y_ub"][1] = "0"
        errors = validate_certificate_semantics(mutant, str(path))
        assert "lp_farkas_invalid" in {e.code for e in errors}
    assert cell(4, 12, 4)["certified"]["d_lower"]["value"] == 5


@pytest.mark.parametrize("target", [(11, 3, 5), (10, 0, 6), (10, 2, 4), (12, 4, True), (18, 10, 5)])
def test_out_of_profile_rejected(target):
    with pytest.raises(ValueError, match="unsupported"):
        linear.build_cases(*target)


def test_incomplete_census_fails(monkeypatch):
    from types import SimpleNamespace
    result = SimpleNamespace(stdout="3 10372 18 2045 44673025\n")
    monkeypatch.setattr(linear.subprocess, "run", lambda *a, **kw: result)
    with pytest.raises(ValueError, match="census"):
        linear.check_arcs.__wrapped__()


def test_classifications_are_scored_by_the_required_side():
    for slug, q, positive, negative in [
        ("24603361/thm-2-ame-classification-q3", 3, 8, 14),
        ("24613225/thm-3-qmds-classification-q4", 4, 4, 25),
    ]:
        path = ROOT / f"claims/doi/10.5281/zenodo.{slug}.yaml"
        claim = yaml.safe_load(path.read_bytes())
        assert claim["status"] == "literature-cited" and not claim["verifications"]
        stmt = claim["statement"]
        bounds = stmt["cell_bounds"]
        assert sum(b["direction"] == "lower" for b in bounds) == positive
        assert sum(b["direction"] == "upper" for b in bounds) == negative
        cells = {}
        for b in bounds:
            assert b["q"] == q
            n, k = b["n"], b["k"]
            cells[b["cell_id"]] = summarize_cell(q, n, k, cell(q, n, k))
        assert compute_claim_bound_progress(claim, cells)["certified"] == positive + negative
        if q == 4:
            # The claim covers existence in *both* families. The F4-only primary
            # proof at length nine cannot replace the additional Hermitian one.
            assert all(b["code_family"] == ("fq2_hermitian" if b["direction"] == "lower" else F4)
                       for b in bounds)
            cells["q4-n9-k1"].record.pop("subfamily_bounds")
            assert compute_claim_bound_progress(claim, cells)["literature-cited"] == 1
            cells["q4-n9-k1"] = summarize_cell(4, 9, 1, cell(4, 9, 1))
            # The additive cell is exact at 5 but cannot prove the F4-only upper 4.
            cells["q4-n12-k4"].record.pop("subfamily_bounds")
            assert compute_claim_bound_progress(claim, cells)["literature-cited"] == 1
        del stmt["cell_bounds"]
        assert compute_claim_bound_progress(claim, cells)["certified"] == 0


def test_exact_code_has_two_sides():
    path = ROOT / "claims/doi/10.5281/zenodo.24613225/thm-1-non-grs-11-3-5.yaml"
    claim = yaml.safe_load(path.read_bytes())
    progress = compute_claim_bound_progress(claim, {})
    assert progress["certified"] == progress["total"] == 2


def test_paper_export_reconciles_every_index_entry(site_dataset):
    from runpy import run_path
    module = run_path(str(ROOT / "scripts/paper_bound_accounting.py"))
    rows = list(module["accounting"](site_dataset))
    summaries = {r["paper"]: r for r in module["summarize"](rows, "paper", False)}
    for paper in site_dataset.papers:
        data = summaries[paper.paper_key]
        assert data["claims"] == len(paper.claims)
        assert data["certified_claims"] == paper.counts["certified"]
        assert data["covered_lower"] + data["covered_upper"] == paper.bound_counts["certified"]
        assert data["lower"] + data["upper"] == paper.bound_counts["total"]
        tables = [c for c in paper.claims if c["statement"]["kind"] == "bound_table"
                  and c["status"] == "certified"]
        assert data["discharge_claims"] == len(tables)
        assert data["discharge_rows"] == sum(len(c["statement"]["cell_bounds"]) for c in tables)


def test_atomic_exclusions_match_their_scope(site_dataset):
    for identifier in (
        "arxiv:0908.1348#nonexistence-q2-n13-k5-d4",
        "arxiv:2610.37894#nonexistence-q2-n14-k3-d5",
        "arxiv:2610.37894#nonexistence-q3-n11-k3-d5",
        "arxiv:2610.37894#nonexistence-q3-n11-k5-d4",
        "doi:10.5281/zenodo.24603361#thm-1-nonexistence-11-2-5",
        "doi:10.5281/zenodo.24603361#thm-2-nonexistence-ame-15-3",
        "doi:10.5281/zenodo.24613225#thm-2-nonexistence-10-2-5",
        "doi:10.5281/zenodo.24613225#thm-3-nonexistence-12-4-5",
        "doi:10.5281/zenodo.24613225#thm-3-nonexistence-ame-14-4",
    ):
        claim = site_dataset.claims_by_id[identifier][1]
        assert claim["status"] == "certified" and claim["highest_trust_level"] == "L2"
        stmt = claim["statement"]
        rec = site_dataset.cells_by_id[stmt["linked_cells"][0]].record
        bound = find_discharging_cell_bound(
            rec, direction="upper", claimed_value=stmt["parameters"]["d_upper"],
            code_family=stmt["declared_scope"]["code_family"],
            distance_mode=stmt["declared_scope"]["distance_mode"], exact_scope=True,
        )
        assert bound and claim["verifications"][0]["verification_id"] == bound["verification_id"]
        assert claim["verifications"][0]["scope"] == bound["scope"]


@pytest.mark.parametrize("n,k", [(10, 2), (14, 0)])
def test_atomic_linear_proof_survives_broader_discharge(n, k):
    from runpy import run_path
    record = cell(4, n, k)
    kwargs = dict(direction="upper", code_family=F4, claimed_value=(n-k)//2,
                  distance_mode="degenerate" if k else "pure")
    # The default discharge for a numeric table is still the grid proof.
    broad = record["certified"]["d_upper"]
    assert broad["scope"]["code_family"] == ADD
    assert find_discharging_cell_bound(record, **kwargs) == broad
    scoped = find_discharging_cell_bound(record, exact_scope=True, **kwargs)
    assert scoped and scoped["scope"]["code_family"] == F4
    assert scoped["verification_id"] != broad["verification_id"]
    # Rebuilding an atomic paper link must continue to use its own scope.
    module = run_path(str(ROOT / "scripts/certify_paper_bounds.py"))
    row = dict(q=4, n=n, k=k, value=kwargs["claimed_value"], direction="upper",
               code_family=F4, distance_mode=kwargs["distance_mode"])
    assert module["lookup"](row, exact_scope=True) == scoped
    record.pop("subfamily_bounds")
    assert find_discharging_cell_bound(record, exact_scope=True, **kwargs) is None
    assert find_discharging_cell_bound(record, **kwargs) == broad


def test_witness_cap_reported_separately_without_a_grid_ceiling(site_dataset, built_repo_site):
    from certbounds.site.data import build_index_feed
    from certbounds.site.render import _papers_index_dataset_description

    caps = sum(p.witness_caps for p in site_dataset.papers)
    assert caps >= 4
    totals = build_index_feed(site_dataset)["totals"]
    assert totals["paper_witness_caps"] == caps
    assert totals["paper_bound_unit"] == "directional occurrence"
    assert f"{caps} witness-specific upper caps" in _papers_index_dataset_description(site_dataset)
    page = (built_repo_site / "papers/index.html").read_text()
    assert f"{caps} witness-specific upper caps" in page
    assert "only to the named code" in page
    assert "cell bounds certified" not in page.lower()
    claim = site_dataset.claims_by_id["doi:10.5281/zenodo.24613225#thm-1-non-grs-11-3-5"][1]
    record = cell(4, 11, 3)
    del record["certified"]["d_upper"]
    cells = {"q4-n11-k3": summarize_cell(4, 11, 3, record)}
    assert compute_claim_bound_progress(claim, cells)["certified"] == 2
    assert not find_discharging_cell_bound(record, direction="upper", claimed_value=5,
                                           code_family=ADD, distance_mode="degenerate")
    assert "remains open" not in cell(4, 12, 4)["claimed"]["d_upper"]["scope"]["proves"]
