"""A checked upper excludes distances within a cell's scope."""

from pathlib import Path

import pytest

from certbounds.schemas import load_structured_file
from certbounds.site.data import SiteDataset, build_records_feed, summarize_cell, upper_exclusion
from certbounds.site.highlights import collect_highlights
from certbounds.site.left_to_certify import BestBound, SlotProblem
from certbounds.site.render import render_cell_drawer_section

ROOT = Path(__file__).resolve().parents[1]


def _read(n=21, k=7):
    record, diagnostics = load_structured_file(ROOT / f"cells/q=02/n={n:04}/k={k:04}.yaml")
    assert not diagnostics and record
    return record


def _drawer(cell, **kwargs):
    problem = SlotProblem(
        cell.cell_id, cell.q, cell.n, cell.k, "exact_certified",
        BestBound(cell.certified_d_lower, "certified", "L2"),
        BestBound(cell.certified_d_upper, "certified", "L2"), (), "",
    )
    return render_cell_drawer_section(cell, linked_claims=(), base="../", problem=problem, **kwargs)


def test_binary_exclusion_matches_record_and_profile():
    cell = summarize_cell(2, 21, 7, _read())
    dataset = SiteDataset(ROOT, {cell.cell_id: cell}, (), {}, {}, (), (), {})
    group, = collect_highlights(dataset).obstruction_groups
    doc = group.spec.doc_relpath
    assert doc == "docs/design/binary_singleton_phase.md"
    feed = build_records_feed(dataset, 2, proof_docs={cell.cell_id: doc})
    assert "upper_exclusion" not in feed["records"][cell.cell_id]
    exclusion = feed["upper_exclusions"][cell.cell_id]
    assert exclusion["min_distance"] == 6
    assert exclusion["proof_url"].endswith("/blob/main/" + doc)
    digest = cell.record["certified"]["d_upper"]["certificate"]["artifact_id"].split(":")[1]
    assert exclusion["certificate_url"].endswith(f"/raw/main/certificates/sha256/{digest[:2]}/{digest}.cert.json")
    drawer = _drawer(cell, proof_doc=doc)
    assert "EXACT d = 5" in drawer
    assert "d &ge; 6 is impossible</strong> for additive stabilizer codes." in drawer
    assert exclusion["proof_url"] in drawer and exclusion["certificate_url"] in drawer
    assert "is impossible" not in _drawer(cell, proof_doc=doc, repo_url="javascript:bad")


def test_combined_proof_label_and_links():
    cell = summarize_cell(2, 25, 11, _read(25, 11))
    dataset = SiteDataset(ROOT, {cell.cell_id: cell}, (), {}, {}, (), (), {})
    group, = collect_highlights(dataset).obstruction_groups
    doc = group.spec.doc_relpath
    assert doc == "docs/design/binary_cubic.md"
    feed = build_records_feed(dataset, 2, proof_docs={cell.cell_id: doc})
    exclusion = feed["upper_exclusions"][cell.cell_id]
    assert exclusion["finite_census"] is True
    assert exclusion["min_distance"] == 6
    drawer = _drawer(cell, proof_doc=doc)
    assert drawer.count("L2 LP dual + finite checks") == 1
    assert exclusion["proof_url"] in drawer and exclusion["certificate_url"] in drawer
    assert "finite_census" not in upper_exclusion(summarize_cell(2, 21, 7, _read()))


def test_pure_distance_for_stabilizer_states():
    state = summarize_cell(2, 1, 0, _read(1, 0))
    drawer = _drawer(state)
    assert "Pure distance d &ge; 2 is impossible</strong> for stabilizer states." in drawer
    assert "/blob/main/lean/CertBounds/Pure.lean" in drawer
    assert upper_exclusion(summarize_cell(2, 7, 0, _read(7, 0)))["certificate_url"]


def test_certified_upper_alone_suffices_but_claims_do_not():
    record = _read()
    record["certified"].pop("d_lower")
    assert upper_exclusion(summarize_cell(2, 21, 7, record))["min_distance"] == 6
    record["certified"].pop("d_upper")
    assert record["claimed"]["d_upper"]
    assert upper_exclusion(summarize_cell(2, 21, 7, record)) is None


@pytest.mark.parametrize("section,changes", [
    ("scope", {"code_family": "fq_linear_stabilizer"}),
    ("scope", {"subfamily": "CSS"}),
    ("scope", {"assumptions": ["extra"]}),
    ("scope", {"distance_mode": "pure"}),
    ("certificate", {"certificate_kind": "stabilizer_and_logical_cap"}),
    ("certificate", {"artifact_id": "sha256:../bad"}),
    (None, {"trust_level": "L1"}),
])
def test_nonuniversal_or_untrusted_upper_does_not_exclude(section, changes):
    record = _read()
    bound = record["certified"]["d_upper"]
    (bound[section] if section else bound).update(changes)
    assert upper_exclusion(summarize_cell(2, 21, 7, record)) is None
