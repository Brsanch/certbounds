"""Full-range display invariants and adversarial scope/provenance examples."""

from __future__ import annotations

import csv
import io
import json
from pathlib import Path
import shutil
import subprocess
from urllib.parse import unquote

import pytest

from certbounds.site.data import (
    build_cells_csv, build_gaps_feed, build_grid_feed, build_left_to_certify_csv, build_records_feed,
    citation_ids, load_site_dataset,
)
from certbounds.site.left_to_certify import (
    PROBLEM_STATUS_LABELS, PinnedAuthorArtifact, compute_left_to_certify, status_counts,
)
from certbounds.site.render import render_cell_drawer_section

ROOT = Path(__file__).resolve().parents[1]
ORIGINAL = {"doi": "10.5281/zenodo.24613225", "authors": ["Bryan Sanchez"],
            "title": "Existence and Sporadic Non-GRS Construction of F16- and F4-Linear Ququart Quantum MDS Codes", "year": 2026}


def record(n=5, k=1, q=2, *, lower=None, upper=None, certified=False,
           family="additive_stabilizer", mode=None, sources=None):
    bounds = {}
    for side, value in (("d_lower", lower), ("d_upper", upper)):
        if value is not None:
            bounds[side] = {"value": value, "trust_level": "L2" if certified else "L0",
                            "scope": {"code_family": family, "distance_mode": mode or ("pure" if k == 0 else "degenerate"),
                                      "assumptions": []},
                            "sources": sources if sources is not None else [ORIGINAL]}
    cid = f"q{q}-n{n}-k{k}"
    return {cid: {"cell_id": cid, "parameters": {"q": q, "n": n, "k": k},
                  "default_family": "additive_stabilizer", "certified" if certified else "claimed": bounds}}


def test_full_range_feed_and_csv_bounds_agree():
    dataset = load_site_dataset(ROOT)
    rows = list(csv.DictReader(io.StringIO(build_cells_csv(dataset))))
    assert len(rows) == len({row["cell_id"] for row in rows}) == 3465
    assert [(int(r["q"]), int(r["n"]), int(r["k"])) for r in rows] == [
        (q, n, k) for q in (2, 3, 4, 5, 7, 8, 9) for n in range(1, 31) for k in range(n + 1)]
    csv_by_id = {r["cell_id"]: r for r in rows}
    citations_on_disk = set()
    for path in [*ROOT.glob("cells/**/*.yaml"), *ROOT.glob("claims/**/*.yaml")]:
        import yaml

        def identifiers(value):
            if isinstance(value, dict):
                citations_on_disk.update((key, str(v)) for key, v in value.items() if key in {"doi", "arxiv"})
                for child in value.values():
                    identifiers(child)
            elif isinstance(value, list):
                for child in value:
                    identifiers(child)
        identifiers(yaml.safe_load(path.read_text()))
    for q in (2, 3, 4, 5, 7, 8, 9):
        grid = build_grid_feed(dataset, q)
        assert sum(grid["summary"]["counts_by_problem_status"].values()) == len(grid["cells"]) == 495
        for cell in grid["cells"]:
            assert cell["problem_status"] in PROBLEM_STATUS_LABELS
            assert cell["problem_status"] != "runnable_unchecked"
            lower, upper = (cell["best_bounds"][side] for side in ("d_lower", "d_upper"))
            assert lower["value"] >= 1
            assert cell["gap_size"] == (upper["value"] - lower["value"] if upper else None)
            assert upper is None or lower["value"] <= upper["value"]
            if cell["k"] == 0:
                assert upper is None or upper["basis"] != "quantum Singleton"
            for citation in cell["literature_citations"]:
                assert citation.get("doi") or citation.get("arxiv")
                assert all((key, str(citation[key])) in citations_on_disk for key in ("doi", "arxiv") if key in citation)
            csv_row = csv_by_id[cell["cell_id"]]
            assert csv_row["problem_status"] == cell["problem_status"]
            assert csv_row["gap_size"] == (str(cell["gap_size"]) if upper else "")
            assert csv_row["best_d_lower"] == str(lower["value"])
            assert csv_row["best_d_lower_kind"] == lower["kind"]
            assert csv_row["best_d_upper"] == (str(upper["value"]) if upper else "")
            if not cell["has_record"]:
                assert csv_row["default_family"] == "additive_stabilizer"
                assert csv_row["state"] == "empty"
                assert csv_row["yaml_path"] == csv_row["cell_html_url"] == ""
    # q4-n9-k0 and q4-n10-k0 now carry a certified L3 pure-distance Singleton upper bound.
    assert {s.cell_id for s in dataset.left_to_certify.values() if s.d_lower.value > 1 and s.d_upper is None} == set()
    assert dataset.left_to_certify["q4-n10-k0"].problem_status == "exact_certified"


def test_certify_queue_preserves_legacy_gaps_and_orders_nulls_last():
    dataset = load_site_dataset(ROOT)
    feed = build_gaps_feed(dataset)
    assert {g["cell_id"] for g in feed["gaps"]} == {c.cell_id for c in dataset.cells_by_id.values() if c.has_gap}
    rows = feed["left_to_certify"]
    assert feed["left_to_certify_count"] == len(rows) == 3465 - feed["counts_by_problem_status"]["exact_certified"]
    assert all(r["problem_status"] != "exact_certified" for r in rows)
    keys = [(r["gap_size"] is None, r["gap_size"] or 0, *(r["parameters"][p] for p in ("q", "n", "k"))) for r in rows]
    assert keys == sorted(keys)
    for row in rows:
        assert row["grid_anchor_url"] == f'/q{row["parameters"]["q"]}/index.html#cell={row["cell_id"]}'
    csv_rows = list(csv.DictReader(io.StringIO(build_left_to_certify_csv(dataset))))
    assert [r["cell_id"] for r in csv_rows] == [r["cell_id"] for r in rows]
    assert [r["gap_size"] for r in csv_rows] == [str(r["gap_size"]) if r["gap_size"] is not None else "" for r in rows]


def test_citation_lists_round_trip_against_both_json_feeds(site_dataset):
    def decode(field):
        return [unquote(item) for item in field.split(";") if item]

    assert decode(citation_ids([{"doi": "a%3B;b"}, {"arxiv": "c"}])) == ["doi:a%3B;b", "arxiv:c"]
    grid = [cell for q in (2, 3, 4, 5, 7, 8, 9) for cell in build_grid_feed(site_dataset, q)["cells"]]
    queue = build_gaps_feed(site_dataset)["left_to_certify"]
    for feed, export in [(grid, build_cells_csv), (queue, build_left_to_certify_csv)]:
        rows = {r["cell_id"]: r["literature_citations"]
                for r in csv.DictReader(io.StringIO(export(site_dataset)))}
        assert set(rows) == {r["cell_id"] for r in feed}
        for cell in feed:
            expected = [f"{key}:{ref[key]}" for ref in cell["literature_citations"]
                        for key in ("doi", "arxiv") if ref.get(key)]
            assert decode(rows[cell["cell_id"]]) == expected
        for cid in ("q2-n22-k5", "q3-n27-k13"):
            assert any(item.endswith("3.0.CO;2-T") for item in decode(rows[cid]))


def test_tied_table_rows_count_as_prior_publications(site_dataset):
    slots = site_dataset.left_to_certify
    # The linked floor of five beats the propagated four and ties the certificate.
    ternary = slots["q3-n16-k6"]
    assert (ternary.d_lower.value, ternary.d_lower.kind) == (5, "certified")
    assert not ternary.record_improvement
    ququart = slots["q4-n23-k7"]
    assert ququart.source_status == "original source identified"
    assert ququart.d_lower.kind == "certified" and ququart.record_side != "d_lower"


def test_table_publication_requires_link_matching_parameters_and_applicable_scope():
    cid = "q2-n5-k1"
    scope = {"code_family": "additive_stabilizer", "distance_mode": "degenerate", "assumptions": []}
    row = dict(cell_id=cid, q=2, n=5, k=1, direction="upper", value=2,
               code_family="additive_stabilizer", distance_mode="degenerate")

    def slot(bound, links=(cid,), declared=scope):
        claim = {"claim_id": "test", "source": ORIGINAL,
                 "statement": {"kind": "bound_table", "linked_cells": links,
                               "cell_bounds": [bound], "declared_scope": declared}}
        return compute_left_to_certify({}, [claim], q_values=(2,), n_max=5)[cid]

    assert slot(row).d_upper.kind == "literature"
    for excluded in (slot(row, links=()), slot(dict(row, cell_id="q2-n5-k0")),
                     slot(row, declared=dict(scope, assumptions=["conditional"])),
                     slot(dict(row, distance_mode="pure")),
                     slot(dict(row, code_family="fq_linear_stabilizer"))):
        assert excluded.d_upper.kind == "computed"
        assert excluded.source_status == "no literature bound recorded"


def test_empty_slots_use_trivial_lower_and_singleton_upper_including_pure_k0():
    slots = compute_left_to_certify({}, [], q_values=(2,), n_max=8)
    for s in slots.values():
        assert s.d_lower.value == 1
        assert not s.literature_citations
        assert s.source_status == "no literature bound recorded"
        if s.k == 0:
            # Pure-distance quantum Singleton ceiling (Lean CertBounds.Pure).
            assert s.d_upper is not None
            assert s.d_upper.value == s.n // 2 + 1
            assert s.d_upper.mode == "pure"
            assert s.d_upper.basis == "pure-distance quantum Singleton"
            expected = "closed_computed_needs_result" if s.gap_size == 0 else "open_gap"
            assert s.problem_status == expected
        else:
            assert s.d_upper.value == (s.n - s.k) // 2 + 1
            expected = "closed_computed_needs_result" if s.gap_size == 0 else "open_gap"
            assert s.problem_status == expected


def test_codetables_only_is_not_a_stand_behind_bound_or_citation():
    records = record(lower=3, upper=3, sources=[{"codetables_url": "https://www.codetables.de/QECC.php?q=4&n=5&k=1"}])
    slot = compute_left_to_certify(records, [], n_max=5)["q2-n5-k1"]
    assert (slot.d_lower.value, slot.d_upper.value, slot.gap_size) == (1, 3, 2)
    assert slot.problem_status == "open_gap"
    assert slot.literature_citations == ()
    assert slot.source_status == "bound known, original source not identified"


def test_original_paper_closure_and_citation_survive_propagation():
    slots = compute_left_to_certify(record(lower=3), [], n_max=6)
    parent = slots["q2-n5-k1"]
    assert parent.problem_status == "closed_literature_needs_result"
    child = slots["q2-n6-k1"]
    assert child.d_lower.kind == "literature"
    assert child.d_lower.basis == "propagation lengthening from q2-n5-k1"
    assert child.literature_citations == (ORIGINAL,)


def test_certified_propagation_does_not_certify_children():
    slots = compute_left_to_certify(record(lower=3, upper=3, certified=True), [], n_max=7)
    assert slots["q2-n5-k1"].problem_status == "exact_certified"
    assert slots["q2-n6-k1"].d_lower.value == 3
    assert slots["q2-n6-k1"].d_lower.kind == "computed"
    assert slots["q2-n6-k1"].problem_status == "closed_computed_needs_result"
    assert slots["q2-n4-k1"].d_lower.value == 2  # puncturing
    assert slots["q2-n5-k0"].d_lower.value == 1  # degenerate k=1 cannot subcode into pure k=0


@pytest.mark.parametrize("certified", [False, True])
def test_narrow_and_pure_upper_bounds_do_not_cover_additive(certified):
    slots = compute_left_to_certify(record(lower=3, upper=3, certified=certified,
                                         family="fq2_hermitian", mode="pure"), [], n_max=6)
    assert slots["q2-n5-k1"].d_lower.value == 3
    assert slots["q2-n5-k1"].d_upper.kind == "computed"
    assert slots["q2-n5-k1"].problem_status != "exact_certified"


def test_equal_value_pure_linear_premise_is_retained_for_q4_rules():
    records = record(n=9, k=1, q=4, lower=5, certified=True)
    claim = {"claim_id": "doi:10.5281/zenodo.24613225#pure", "source": ORIGINAL,
             "statement": {"linked_cells": ["q4-n9-k1"], "parameters": {"q": 4, "n": 9, "k": 1, "d_lower": 5},
                           "declared_scope": {"code_family": "fq2_hermitian", "distance_mode": "pure"}}}
    slots = compute_left_to_certify(records, [claim], n_max=10)
    assert slots["q4-n9-k1"].d_lower.kind == "certified"
    assert slots["q4-n8-k1"].d_lower.value == 4
    assert slots["q4-n8-k1"].d_lower.kind == "literature"
    assert slots["q4-n9-k0"].d_lower.value == 5
    assert slots["q4-n9-k0"].d_upper.value == 5
    assert slots["q4-n9-k0"].d_upper.kind == "computed"
    # The lower side is the literature-derived pure subcode bound, so closure is literature.
    assert slots["q4-n9-k0"].problem_status == "closed_literature_needs_result"


def test_linked_claim_requires_matching_explicit_parameters_and_covering_scope():
    claim = {"claim_id": "doi:10.5281/zenodo.24613225#bound", "source": ORIGINAL,
             "statement": {"linked_cells": ["q2-n5-k1"], "parameters": {"q": 2, "n": 5, "k": 1, "d_lower": 3},
                           "declared_scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate"}}}
    assert compute_left_to_certify({}, [claim], n_max=5)["q2-n5-k1"].problem_status == "closed_literature_needs_result"
    claim["statement"]["linked_cells"] = ["q2-n4-k1"]
    assert compute_left_to_certify({}, [claim], n_max=5)["q2-n5-k1"].d_lower.value == 1
    claim["statement"]["parameters"].pop("k")
    assert compute_left_to_certify({}, [claim], n_max=5)["q2-n4-k1"].d_lower.value == 1


def test_runnable_requires_explicit_vetted_artifact_and_loses_to_certification():
    artifact = PinnedAuthorArtifact("q2-n5-k1", "d_lower", "https://example.org/original", "a" * 40,
                                    "python verify.py", "doi:10.5281/zenodo.24613225")
    slots = compute_left_to_certify(record(lower=3), [], runnable_artifacts=[artifact], n_max=5)
    assert slots[artifact.cell_id].problem_status == "runnable_unchecked"
    slots = compute_left_to_certify(record(lower=2, certified=True), [], runnable_artifacts=[artifact], n_max=5)
    assert slots[artifact.cell_id].problem_status == "certified"
    # A certified lower that meets the computed (unrecorded) Singleton upper 3 still needs
    # the upper side recorded.
    slots = compute_left_to_certify(record(lower=3, certified=True), [], runnable_artifacts=[artifact], n_max=5)
    assert slots[artifact.cell_id].problem_status == "closed_computed_needs_result"
    with pytest.raises(ValueError):
        PinnedAuthorArtifact(artifact.cell_id, "d_lower", artifact.repo_url, "main", artifact.command, artifact.original_identifier)


def test_contradictory_original_bounds_fail_closed():
    with pytest.raises(ValueError, match="Inconsistent stand-behind bounds"):
        compute_left_to_certify(record(lower=4), [], n_max=5)


def test_empty_slot_server_drawer_includes_status_and_computations():
    from certbounds.site.data import summarize_cell

    dataset = load_site_dataset(ROOT)
    # All 3,465 live n <= 30 slots now carry certified records; exercise the empty-slot
    # server drawer on synthetic unpopulated slots (both trivial d >= 1 floor and literature
    # propagation + computed quantum Singleton ceiling).
    assert len(dataset.cells_by_id) == 3465
    trivial = compute_left_to_certify({}, [], q_values=(2,), n_max=5)["q2-n5-k1"]
    singleton = compute_left_to_certify(record(n=6, k=1, q=2, lower=2), [], q_values=(2,), n_max=8)["q2-n7-k1"]
    for slot, computed in ((trivial, "trivial d &gt;= 1"), (singleton, "quantum Singleton")):
        cell = summarize_cell(slot.q, slot.n, slot.k, None)
        html = render_cell_drawer_section(cell, linked_claims=(), base="../", problem=slot)
        assert "Left-to-certify status" in html, slot.cell_id
        assert f"Open, gap = {slot.d_upper.value - slot.d_lower.value}" in html, slot.cell_id
        assert computed in html, slot.cell_id
        assert "codetables.de/QECC.php" not in html
        assert "codetables-bar" not in html


@pytest.mark.skipif(shutil.which("node") is None, reason="Node is needed to exercise browser JavaScript")
def test_browser_filters_and_empty_drawer(tmp_path):
    dataset = load_site_dataset(ROOT)
    grid = build_grid_feed(dataset, 4)
    records = build_records_feed(dataset, 4)["records"]
    assert all(c["has_record"] for c in grid["cells"])
    # Exercise both an unpopulated slot from an empty dataset and source-list suppression on q4-n11-k3.
    empty_root = tmp_path / "empty_repo"
    (empty_root / "cells").mkdir(parents=True)
    (empty_root / "claims").mkdir(parents=True)
    empty_entry = build_grid_feed(load_site_dataset(empty_root), 4)["cells"][0]
    payload = {"cells": [empty_entry, next(c for c in grid["cells"] if c["cell_id"] == "q4-n11-k3")],
               "records": {"q4-n11-k3": records["q4-n11-k3"]}}
    assert not payload["cells"][0]["has_record"] and "record" not in payload["cells"][1]
    payload_path = tmp_path / "grid.json"
    payload_path.write_text(json.dumps(payload))
    script = r'''
const fs = require("fs"), vm = require("vm"), assert = require("assert");
const payload = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
function node(attrs = {}) {
  const classes = new Set(), handlers = {};
  return {attrs, handlers, classes, value: "any", innerHTML: "",
    getAttribute: k => attrs[k] ?? null, setAttribute: (k,v) => attrs[k] = v,
    addEventListener: (k,fn) => handlers[k] = fn, scrollIntoView() {},
    classList: {toggle: (k,on) => on ? classes.add(k) : classes.delete(k),
      add: k => classes.add(k), remove: k => classes.delete(k)}};
}
const specs = [["exact_certified", "0"], ["certified", "2"], ["open_gap", "3"],
  ["open_nothing_known", ""], ["closed_computed_needs_result", "0"],
  ["closed_literature_needs_result", "0"], ["open_upper_unknown", ""], ["runnable_unchecked", "1"]];
const links = specs.map(([s,g],k) => node({"data-problem-status":s,"data-gap-size":g,"data-k":String(k)}));
const tds = links.map((a,k) => node({"data-k":String(k)}));
const row = node(); row.querySelectorAll = s => s === "a.grid-cell" ? links : tds;
const headers = tds.map(td => node(td.attrs));
const table = node(); table.querySelectorAll = s => s.startsWith("tbody") ? [row] : headers;
table.querySelector = () => null;
const drawer = node(), gapSelect = node();
const buttons = ["all","left-to-certify","open","closed","certified"].map(s => node({"data-grid-filter":s}));
let ready;
const document = {body:node({"data-q":"4","data-base":"../"}),
  getElementById: id => ({"qec-grid":table,"cell-drawer-region":drawer,"gap-size-filter":gapSelect})[id],
  querySelectorAll: s => s === "[data-grid-filter]" ? buttons : [],
  addEventListener: (event,fn) => ready = fn};
const window = {location:{hash:""}, history:{replaceState(){}}, addEventListener(){}};
vm.runInNewContext(fs.readFileSync(process.argv[1], "utf8"), {document,window,
  fetch: async url => ({ok:true, json:async () => (/records-q4[.]json$/.test(url)
    ? {records: payload.records} : {cells: payload.cells})})});
ready();
function select(mode) { buttons.find(b => b.attrs["data-grid-filter"] === mode).handlers.click(); }
function visible() { return links.filter(a => !a.classes.has("is-hidden")).map(a => a.attrs["data-problem-status"]); }
select("open"); assert.deepStrictEqual(visible(), ["open_gap","open_nothing_known","open_upper_unknown"]);
gapSelect.value="2"; gapSelect.handlers.change(); assert.deepStrictEqual(visible(), ["open_gap"]);
select("certified"); assert.deepStrictEqual(visible(), ["certified"]);
gapSelect.value="0"; gapSelect.handlers.change(); assert.deepStrictEqual(visible(), ["exact_certified"]);
select("left-to-certify"); assert.deepStrictEqual(visible(), ["closed_computed_needs_result","closed_literature_needs_result"]);
gapSelect.value="any"; gapSelect.handlers.change();
select("closed"); assert.deepStrictEqual(visible(), ["closed_computed_needs_result","closed_literature_needs_result"]);
select("all"); assert.strictEqual(visible().length, specs.length);
(async () => {
  for (const entry of payload.cells) {
    const link = node({"data-cell-id":entry.cell_id});
    table.handlers.click({target:{closest:()=>link}, preventDefault(){}});
    await new Promise(resolve => setImmediate(resolve));
    assert(drawer.innerHTML.includes("Left-to-certify status"));
    assert(drawer.innerHTML.includes(entry.problem_status_label));
    assert(drawer.innerHTML.includes("Best lower"));
    assert(!drawer.innerHTML.includes("codetables-bar"));
    assert(!drawer.innerHTML.includes("codetables.de/QECC.php"));
  }
  assert(drawer.innerHTML.includes("https://doi.org/10.5281/zenodo.24613225"));
})().catch(err => { console.error(err); process.exitCode = 1; });
'''
    result = subprocess.run([shutil.which("node"), "-e", script, str(ROOT / "site/assets/app.js"), str(payload_path)],
                            capture_output=True, text=True)
    assert result.returncode == 0, result.stdout + result.stderr


def test_certified_lower_meeting_literature_upper_is_closed_literature():
    """A certified lower that meets an uncertified literature upper (< Singleton) is not Certified L2/L3."""
    cid = "q2-n7-k1"
    records = {
        cid: {
            "cell_id": cid,
            "parameters": {"q": 2, "n": 7, "k": 1},
            "default_family": "additive_stabilizer",
            "claimed": {
                "d_upper": {
                    "value": 3,
                    "trust_level": "L0",
                    "scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate", "assumptions": []},
                    "sources": [ORIGINAL],
                }
            },
            "certified": {
                "d_lower": {
                    "value": 3,
                    "trust_level": "L2",
                    "scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate", "assumptions": []},
                }
            },
        }
    }
    slot = compute_left_to_certify(records, [], n_max=7)[cid]
    assert slot.d_lower.kind == "certified" and slot.d_lower.value == 3
    assert slot.d_upper.kind == "literature" and slot.d_upper.value == 3
    assert slot.problem_status == "closed_literature_needs_result"


def test_q3_literature_closure_and_singleton_tie_break():
    dataset = load_site_dataset(ROOT)
    slot = dataset.left_to_certify["q3-n11-k2"]
    assert slot.problem_status == "exact_certified"
    assert slot.d_lower.kind == slot.d_upper.kind == "certified"
    assert slot.d_lower.value == slot.d_upper.value == 4

    # Reviewer list plus the three additional q=3 slots where a propagated
    # literature upper equals the quantum Singleton bound.
    # Literature import (/tmp/cblit/CONTRACT.md, cell rules): four of the original twelve
    # slots now have an original-paper upper strictly below the Singleton value. They are
    # pinned to that tighter literature upper below instead of being dropped.
    singleton_ties = (
        (8, 2), (9, 2), (10, 3), (10, 4), (11, 4),
        (12, 3), (13, 2),
    )
    tighter_lp_upper = {
        (9, 3): (3, "exact_certified"),
        (11, 3): (4, "exact_certified"),
        (11, 5): (3, "exact_certified"),
        (12, 4): (4, "exact_certified"),
        (13, 3): (5, "exact_certified"),
        (14, 2): (6, "exact_certified"),
    }
    for (n, k), (value, status) in tighter_lp_upper.items():
        slot = dataset.left_to_certify[f"q3-n{n}-k{k}"]
        assert value < (n - k) // 2 + 1, slot.cell_id
        assert (slot.d_upper.value, slot.d_upper.kind, slot.d_upper.basis) == (
            value, "certified", "L2 lp_farkas_exact"
        )
        assert slot.problem_status == status, slot.cell_id
    for n, k in singleton_ties:
        cid = f"q3-n{n}-k{k}"
        slot = dataset.left_to_certify[cid]
        expected = (n - k) // 2 + 1
        assert slot.d_upper is not None
        assert slot.d_upper.value == expected
        assert slot.d_upper.kind == "certified", cid
        assert "closed_form" in slot.d_upper.basis or "Singleton" in slot.d_upper.basis or "L3" in slot.d_upper.basis

    # Neither literature ceiling >= Singleton nor literature floor <= 1 may ever be
    # displayed: equal-value ties follow certified (L3 > L2) > computed (c) > literature (lit).
    for slot in dataset.left_to_certify.values():
        singleton = slot.n // 2 + 1 if slot.k == 0 else (slot.n - slot.k) // 2 + 1
        if slot.d_upper and slot.d_upper.kind == "literature":
            assert slot.d_upper.value < singleton, slot.cell_id
        if slot.d_lower.kind == "literature":
            assert slot.d_lower.value > 1, slot.cell_id


def _bound(value, mode="degenerate", trust="L2"):
    return {"value": value, "trust_level": trust,
            "scope": {"code_family": "additive_stabilizer", "distance_mode": mode, "assumptions": []}}


def test_certified_side_meeting_a_computed_side_is_closed_computed():
    # q2-n5-k1 has a certified lower 2 and a certified upper 3; the computed shortening of a
    # certified pure [[6, 0, 4]] lower beats the certified lower and meets the certified upper,
    # so the gap is closed by a computed side and the slot needs a result.
    records = {
        "q2-n6-k0": {"cell_id": "q2-n6-k0", "parameters": {"q": 2, "n": 6, "k": 0},
                     "certified": {"d_lower": _bound(4, "pure")}},
        "q2-n5-k1": {"cell_id": "q2-n5-k1", "parameters": {"q": 2, "n": 5, "k": 1},
                     "certified": {"d_lower": _bound(2), "d_upper": _bound(3, trust="L3")}},
    }
    slot = compute_left_to_certify(records, [], q_values=(2,), n_max=6)["q2-n5-k1"]
    assert (slot.d_lower.value, slot.d_lower.kind) == (3, "computed")
    assert (slot.d_upper.value, slot.d_upper.kind) == (3, "certified")
    assert slot.problem_status == "closed_computed_needs_result"


def test_literature_side_takes_precedence_when_both_certified_sides_exist():
    # q3-n10-k2 shape: certified lower 4, certified upper 5, propagated literature upper 4.
    records = {
        "q2-n5-k1": {"cell_id": "q2-n5-k1", "parameters": {"q": 2, "n": 5, "k": 1},
                     "certified": {"d_lower": _bound(2), "d_upper": _bound(3, trust="L3")},
                     "claimed": {"d_upper": {**_bound(2, trust="L0"), "sources": [ORIGINAL]}}},
    }
    slot = compute_left_to_certify(records, [], q_values=(2,), n_max=5)["q2-n5-k1"]
    assert (slot.d_upper.value, slot.d_upper.kind) == (2, "literature")
    assert slot.problem_status == "closed_literature_needs_result"


def test_trivial_computed_lower_wins_a_tie_against_a_literature_one():
    records = {"q2-n5-k3": {"cell_id": "q2-n5-k3", "parameters": {"q": 2, "n": 5, "k": 3},
                            "claimed": {"d_lower": {**_bound(1, trust="L0"), "sources": [ORIGINAL]},
                                        "d_upper": {**_bound(2, trust="L0"), "sources": [ORIGINAL]}}}}
    slot = compute_left_to_certify(records, [], q_values=(2,), n_max=5)["q2-n5-k3"]
    assert (slot.d_lower.value, slot.d_lower.kind, slot.d_lower.basis) == (1, "computed", "trivial d >= 1")
    # Singleton on (5, 3) is also 2, so computed quantum Singleton wins the equal-value upper tie too;
    # source_status still notes the recorded original source on claimed.
    assert (slot.d_upper.value, slot.d_upper.kind, slot.d_upper.basis) == (2, "computed", "quantum Singleton")
    assert slot.source_status == "original source identified"
    # A strictly tighter literature upper (1 < Singleton 2) is displayed as literature with its citation.
    records["q2-n5-k3"]["claimed"]["d_upper"]["value"] = 1
    tighter = compute_left_to_certify(records, [], q_values=(2,), n_max=5)["q2-n5-k3"]
    assert (tighter.d_upper.value, tighter.d_upper.kind) == (1, "literature")
    assert tighter.literature_citations == (ORIGINAL,)
    records["q2-n5-k3"]["certified"] = {"d_lower": _bound(1)}
    assert compute_left_to_certify(records, [], q_values=(2,), n_max=5)["q2-n5-k3"].d_lower.kind == "certified"


def test_tie_break_order_certified_l3_over_l2_over_computed_over_literature():
    # Equal-value lower tie: computed propagation from certified q4-n9-k5 beats literature lengthening.
    records = {
        "q4-n9-k5": {
            "cell_id": "q4-n9-k5",
            "parameters": {"q": 4, "n": 9, "k": 5},
            "certified": {"d_lower": _bound(3, trust="L3"), "d_upper": _bound(3, trust="L3")},
            "claimed": {"d_lower": {**_bound(3, trust="L0"), "sources": [ORIGINAL]}},
        },
        "q4-n10-k5": {
            "cell_id": "q4-n10-k5",
            "parameters": {"q": 4, "n": 10, "k": 5},
            "certified": {"d_upper": _bound(3, trust="L3")},
            "claimed": {"d_lower": {**_bound(3, trust="L0"), "sources": [ORIGINAL]}},
        },
    }
    slots = compute_left_to_certify(records, [], q_values=(4,), n_max=10)
    s = slots["q4-n10-k5"]
    assert (s.d_lower.value, s.d_lower.kind, s.d_lower.basis) == (
        3, "computed", "propagation lengthening from q4-n9-k5"
    )
    assert (s.d_upper.value, s.d_upper.kind) == (3, "certified")
    assert s.problem_status == "closed_computed_needs_result"

    # Symmetric d_upper equal-value hierarchy on (8, 2) where Singleton = 4, and on (8, 3) where Singleton = 3:
    # 1) literature direct > literature propagated at d_upper = 2 (< Singleton 4)
    up_lit = compute_left_to_certify(
        {
            "q2-n8-k1": {"cell_id": "q2-n8-k1", "parameters": {"q": 2, "n": 8, "k": 1},
                         "claimed": {"d_upper": {**_bound(2, trust="L0"), "sources": [ORIGINAL]}}},
            "q2-n8-k2": {"cell_id": "q2-n8-k2", "parameters": {"q": 2, "n": 8, "k": 2},
                         "claimed": {"d_upper": {**_bound(2, trust="L0"), "sources": [ORIGINAL]}}},
        },
        [], q_values=(2,), n_max=8,
    )["q2-n8-k2"]
    assert (up_lit.d_upper.value, up_lit.d_upper.kind, up_lit.d_upper.basis) == (2, "literature", "original paper")

    # 2) computed propagated (from certified q2-n8-k1 d_upper = 2) > literature direct at d_upper = 2
    up_cmp_prop = compute_left_to_certify(
        {
            "q2-n8-k1": {"cell_id": "q2-n8-k1", "parameters": {"q": 2, "n": 8, "k": 1},
                         "certified": {"d_upper": _bound(2, trust="L2")}},
            "q2-n8-k2": {"cell_id": "q2-n8-k2", "parameters": {"q": 2, "n": 8, "k": 2},
                         "claimed": {"d_upper": {**_bound(2, trust="L0"), "sources": [ORIGINAL]}}},
        },
        [], q_values=(2,), n_max=8,
    )["q2-n8-k2"]
    assert (up_cmp_prop.d_upper.value, up_cmp_prop.d_upper.kind, up_cmp_prop.d_upper.basis) == (
        2, "computed", "propagation subcode from q2-n8-k1"
    )

    # 3) computed direct (quantum Singleton = 3 on (8, 3)) > computed propagated at d_upper = 3
    up_cmp_dir = compute_left_to_certify(
        {
            "q2-n8-k2": {"cell_id": "q2-n8-k2", "parameters": {"q": 2, "n": 8, "k": 2},
                         "certified": {"d_upper": _bound(3, trust="L2")}},
        },
        [], q_values=(2,), n_max=8,
    )["q2-n8-k3"]
    assert (up_cmp_dir.d_upper.value, up_cmp_dir.d_upper.kind, up_cmp_dir.d_upper.basis) == (
        3, "computed", "quantum Singleton"
    )

    # 4) certified L3 > certified L2 > computed direct at d_upper = 3 on (8, 3)
    up_cert = compute_left_to_certify(
        {
            "q2-n8-k3": {"cell_id": "q2-n8-k3", "parameters": {"q": 2, "n": 8, "k": 3},
                         "certified": {"d_upper": _bound(3, trust="L3")}},
        },
        [], q_values=(2,), n_max=8,
    )["q2-n8-k3"]
    assert (up_cert.d_upper.value, up_cert.d_upper.kind, up_cert.d_upper.trust_level) == (3, "certified", "L3")

    # 5) source_status edge cases: tied linked claim, scope-rejected claimed, sources=None, and empty claimed dict.
    linked_tied = compute_left_to_certify(
        {},
        [{
            "claim_id": "doi:10.5281/zenodo.24613225#tied-singleton",
            "source": ORIGINAL,
            "statement": {
                "linked_cells": ["q2-n5-k3"],
                "parameters": {"q": 2, "n": 5, "k": 3, "d_upper": 2},
                "declared_scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate"},
            },
        }],
        q_values=(2,), n_max=5,
    )["q2-n5-k3"]
    assert linked_tied.d_upper.kind == "computed" and linked_tied.source_status == "original source identified"

    rejected = compute_left_to_certify(
        {
            "q2-n5-k1": {
                "cell_id": "q2-n5-k1",
                "parameters": {"q": 2, "n": 5, "k": 1},
                "claimed": {
                    "d_upper": {"value": 2, "trust_level": "L0", "sources": [ORIGINAL],
                                "scope": {"code_family": "additive_stabilizer", "distance_mode": "pure"}},
                },
            },
            "q2-n5-k2": {
                "cell_id": "q2-n5-k2",
                "parameters": {"q": 2, "n": 5, "k": 2},
                "claimed": {"d_lower": None},
            },
            "q2-n5-k3": {
                "cell_id": "q2-n5-k3",
                "parameters": {"q": 2, "n": 5, "k": 3},
                "claimed": {"d_lower": {**_bound(1, trust="L0"), "sources": None}},
            },
        },
        [], q_values=(2,), n_max=5,
    )
    assert rejected["q2-n5-k1"].source_status == "bound known, original source not identified"
    assert rejected["q2-n5-k2"].source_status == "no literature bound recorded"
    assert rejected["q2-n5-k3"].source_status == "bound known, original source not identified"


def test_registry_status_counts_and_lower_kinds():
    dataset = load_site_dataset(ROOT)
    slots = dataset.left_to_certify
    counts = {q: status_counts([s for s in slots.values() if s.q == q]) for q in (2, 3, 4, 5, 7, 8, 9)}
    # After cut-rank replay, propagation and the additional literature ceilings,
    # all 3,465 cells carry certified d_lower and d_upper, eliminating open_gap and closed_computed_needs_result.
    assert {q: {k: v for k, v in c.items() if v} for q, c in counts.items()} == {
        2: {"exact_certified": 375, "certified": 120},
        3: {"exact_certified": 276, "certified": 219},
        4: {"exact_certified": 304, "certified": 191},
        5: {"exact_certified": 273, "certified": 222},
        7: {"exact_certified": 314, "certified": 181},
        8: {"exact_certified": 304, "certified": 191},
        9: {"exact_certified": 328, "certified": 167},
    }
    for q in (2, 3, 4):
        for n in range(1, 12):
            for k in range(n + 1):
                cid = f"q{q}-n{n}-k{k}"
                assert slots[cid].problem_status == "exact_certified", cid
    for n in range(1, 10):
        for k in range(n + 1):
            cid = f"q5-n{n}-k{k}"
            assert slots[cid].problem_status == "exact_certified", cid
    for q in (7, 8, 9):
        for n in range(1, 13):
            for k in range(n + 1):
                cid = f"q{q}-n{n}-k{k}"
                assert slots[cid].problem_status == "exact_certified", cid
    for cid, expected in (
        ("q5-n10-k0", 6), ("q5-n11-k0", 6), ("q5-n13-k1", 7), ("q5-n17-k1", 9),
        ("q5-n26-k16", 6), ("q5-n29-k21", 4), ("q5-n30-k22", 4),
        ("q7-n12-k0", 7), ("q7-n15-k0", 8), ("q7-n17-k1", 9), ("q7-n25-k13", 7),
        ("q8-n12-k0", 7), ("q8-n13-k1", 7), ("q8-n17-k0", 9), ("q8-n24-k12", 7),
        ("q9-n12-k0", 7), ("q9-n16-k2", 8), ("q9-n20-k8", 7), ("q9-n30-k18", 7),
    ):
        assert slots[cid].problem_status == "exact_certified", cid
        assert slots[cid].d_lower.value == slots[cid].d_upper.value == expected, cid
    # Direct trace evaluation now certifies the former computed lengthening
    # without reversing the historical puncturing edge.
    direct = slots["q4-n26-k13"].d_lower
    assert (direct.value, direct.kind, direct.basis) == (6, "certified", "L2 stabilizer_cut_rank")
    # q4-n10-k5 is now exact_certified (certified L2 propagation_step d_lower = 3 + L3 d_upper = 3).
    assert [
        (s.cell_id, s.d_lower.value)
        for s in slots.values()
        if s.d_lower.kind == "computed" and s.d_lower.value > 1
    ] == []
    assert slots["q4-n25-k13"].d_lower.value == 6
    n10k5 = slots["q4-n10-k5"]
    assert (n10k5.d_lower.value, n10k5.d_lower.kind, n10k5.d_lower.basis) == (
        3, "certified", "L2 propagation_step"
    )
    assert n10k5.problem_status == "exact_certified"
    # q=2, n=26..30, k=24..28 beyond Table III's printed k <= 23 columns now have both d_lower and
    # d_upper machine-certified (d = 1 for odd n, k = n - 2; d = 2 otherwise), closing as exact_certified.
    for n in range(26, 31):
        for k in range(24, n - 1):
            cid = f"q2-n{n}-k{k}"
            slot = slots[cid]
            expected_d = 1 if (n % 2 == 1 and k == n - 2) else 2
            assert slot.problem_status == "exact_certified", cid
            assert (slot.d_lower.value, slot.d_lower.kind) == (expected_d, "certified"), cid
            assert (slot.d_upper.value, slot.d_upper.kind) == (expected_d, "certified"), cid
    tie_cells = ("q2-n3-k1 q2-n5-k3 q2-n7-k5".split())
    for cid in tie_cells:
        assert (slots[cid].d_lower.value, slots[cid].d_lower.kind, slots[cid].d_lower.basis) == (
            1, "certified", "L2 stabilizer_and_lrat"
        ), cid
        assert slots[cid].d_upper is not None
        assert (slots[cid].d_upper.value, slots[cid].d_upper.kind) == (1, "certified"), cid
        assert slots[cid].problem_status == "exact_certified", cid
    assert not [s.cell_id for s in slots.values() if s.d_lower.kind == "literature" and s.d_lower.value == 1]


def test_tied_original_citations_survive_certification_without_inheriting_trust():
    key = "q2-n5-k1"
    rec = record(lower=3, upper=3, certified=True, sources=[])
    rec[key]["claimed"] = {
        "d_lower": {**_bound(3, trust="L0"), "sources": [ORIGINAL]},
        "d_upper": {**_bound(4, trust="L0"), "sources": [{"arxiv": "2101.11111"}]},
    }
    slot = compute_left_to_certify(rec, [], n_max=5)[key]
    assert (slot.d_lower.kind, slot.d_upper.kind) == ("certified", "certified")
    assert slot.literature_citations == (ORIGINAL,)
