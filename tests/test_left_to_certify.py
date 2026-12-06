"""Full-range display invariants and adversarial scope/provenance examples."""

from __future__ import annotations

import csv
import io
import json
from pathlib import Path
import shutil
import subprocess

import pytest

from certbounds.site.data import (
    build_cells_csv, build_gaps_feed, build_grid_feed, build_left_to_certify_csv, build_records_feed, load_site_dataset,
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
    assert len(rows) == len({row["cell_id"] for row in rows}) == 1485
    assert [(int(r["q"]), int(r["n"]), int(r["k"])) for r in rows] == [
        (q, n, k) for q in (2, 3, 4) for n in range(1, 31) for k in range(n + 1)]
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
    for q in (2, 3, 4):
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
    assert feed["left_to_certify_count"] == len(rows) == 1485 - feed["counts_by_problem_status"]["exact_certified"]
    assert all(r["problem_status"] != "exact_certified" for r in rows)
    keys = [(r["gap_size"] is None, r["gap_size"] or 0, *(r["parameters"][p] for p in ("q", "n", "k"))) for r in rows]
    assert keys == sorted(keys)
    for row in rows:
        assert row["grid_anchor_url"] == f'/q{row["parameters"]["q"]}/index.html#cell={row["cell_id"]}'
    csv_rows = list(csv.DictReader(io.StringIO(build_left_to_certify_csv(dataset))))
    assert [r["cell_id"] for r in csv_rows] == [r["cell_id"] for r in rows]
    assert [r["gap_size"] for r in csv_rows] == [str(r["gap_size"]) if r["gap_size"] is not None else "" for r in rows]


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
    # Every remaining unpopulated open_gap slot in the registry has d_lower >= 2 from
    # literature propagation alongside a computed quantum Singleton ceiling; exercise the
    # trivial d >= 1 computed floor on an empty synthetic slot as well.
    empty = [s for s in dataset.left_to_certify.values()
             if s.cell_id not in dataset.cells_by_id and s.problem_status == "open_gap"]
    assert empty and not [s for s in empty if s.d_lower.basis == "trivial d >= 1"]
    trivial = compute_left_to_certify({}, [], q_values=(2,), n_max=5)["q2-n5-k1"]
    singleton = next(s for s in empty if s.d_upper.basis == "quantum Singleton")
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
    # Real entries exercise empty slots and source-list suppression on a record; the
    # drawer joins the grid shard with the records feed (api/records-q4.json).
    # Literature import (/tmp/cblit/CONTRACT.md, cell rules) created a record at q4-n4-k2, so
    # the empty slot is the first q4 grid cell without a record.
    empty_id = next(c["cell_id"] for c in grid["cells"] if not c["has_record"])
    payload = {"cells": [next(c for c in grid["cells"] if c["cell_id"] == cid)
                         for cid in (empty_id, "q4-n11-k3")],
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
    for cid in ("q3-n11-k2", "q3-n15-k0"):
        slot = dataset.left_to_certify[cid]
        assert slot.problem_status == "closed_literature_needs_result", cid
        assert slot.d_lower.kind == "certified"
        assert slot.d_upper.kind == "literature"
        assert slot.d_lower.value == slot.d_upper.value

    # Reviewer list plus the three additional q=3 slots where a propagated
    # literature upper equals the quantum Singleton bound.
    # Literature import (/tmp/cblit/CONTRACT.md, cell rules): four of the original twelve
    # slots now have an original-paper upper strictly below the Singleton value. They are
    # pinned to that tighter literature upper below instead of being dropped.
    singleton_ties = (
        (8, 2), (9, 2), (10, 3), (10, 4), (11, 4), (11, 5),
        (12, 3), (13, 2),
    )
    tighter_literature_upper = {
        (9, 3): (3, "closed_literature_needs_result"),
        (12, 4): (4, "closed_literature_needs_result"),
        (13, 3): (5, "certified"),
        (14, 2): (6, "certified"),
    }
    for (n, k), (value, status) in tighter_literature_upper.items():
        slot = dataset.left_to_certify[f"q3-n{n}-k{k}"]
        assert value < (n - k) // 2 + 1, slot.cell_id
        assert (slot.d_upper.value, slot.d_upper.kind, slot.d_upper.basis) == (value, "literature", "original paper")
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
    counts = {q: status_counts([s for s in slots.values() if s.q == q]) for q in (2, 3, 4)}
    # Post literature import (/tmp/cblit/CONTRACT.md): L0 literature never counts as certified,
    # so exact_certified is unchanged from df2f7c3 (70/86/105); the other statuses follow the
    # displayed best bounds.
    assert {q: c["exact_certified"] for q, c in counts.items()} == {2: 70, 3: 86, 4: 105}
    assert {q: {k: v for k, v in c.items() if v} for q, c in counts.items()} == {
        2: {"exact_certified": 70, "certified": 147, "closed_literature_needs_result": 265, "open_gap": 13},
        3: {"exact_certified": 86, "certified": 265, "closed_literature_needs_result": 90, "open_gap": 54},
        4: {
            "exact_certified": 105,
            "certified": 294,
            "closed_literature_needs_result": 88,
            "closed_computed_needs_result": 1,
            "open_gap": 7,
        },
    }
    assert slots["q3-n10-k2"].problem_status == "closed_literature_needs_result"
    # q4-n10-k5 >= 3 by lengthening certified q4-n9-k5 (L3 3-3) beats the equal-value literature 3
    # (computed > literature on ties), keeping q4-n10-k5 at L3 3^c-3 (closed_computed_needs_result).
    assert [(s.cell_id, s.d_lower.value) for s in slots.values()
            if s.d_lower.kind == "computed" and s.d_lower.value > 1] == [("q4-n10-k5", 3)]
    n10k5 = slots["q4-n10-k5"]
    assert (n10k5.d_lower.value, n10k5.d_lower.kind, n10k5.d_lower.basis) == (
        3, "computed", "propagation lengthening from q4-n9-k5")
    assert n10k5.problem_status == "closed_computed_needs_result"
    # q=2, n=26..30, k=24..28 beyond CRSS Table III's printed k <= 23 columns are all closed in literature.
    for n in range(26, 31):
        for k in range(24, n - 1):
            cid = f"q2-n{n}-k{k}"
            slot = slots[cid]
            assert slot.problem_status == "closed_literature_needs_result", cid
            if n % 2 == 1 and k == n - 2:
                assert (slot.d_lower.value, slot.d_lower.kind) == (1, "computed"), cid
                assert (slot.d_upper.value, slot.d_upper.kind) == (1, "literature"), cid
            elif n - k <= 3:
                assert (slot.d_lower.value, slot.d_lower.kind) == (2, "literature"), cid
                assert (slot.d_upper.value, slot.d_upper.kind) == (2, "computed"), cid
            else:
                assert (slot.d_lower.value, slot.d_lower.kind) == (2, "literature"), cid
                assert (slot.d_upper.value, slot.d_upper.kind) == (2, "literature"), cid
    # 1^lit no longer shadows the trivial 1^c on the lower side. Literature import
    # (/tmp/cblit/CONTRACT.md): several former open-gap examples now have a literature
    # lower > 1, or close against a literature upper of 1. The cells that still show
    # the trivial lower keep it; those close in literature against an upper of 1.
    # No displayed literature lower of 1 remains.
    tie_cells = ("q2-n3-k1 q2-n5-k3 q2-n7-k5".split())
    for cid in tie_cells:
        assert (slots[cid].d_lower.value, slots[cid].d_lower.kind, slots[cid].d_lower.basis) == (
            1, "computed", "trivial d >= 1"), cid
        assert slots[cid].d_upper is not None
        assert (slots[cid].d_upper.value, slots[cid].d_upper.kind) == (1, "literature"), cid
        assert slots[cid].problem_status == "closed_literature_needs_result", cid
    assert not [s.cell_id for s in slots.values() if s.d_lower.kind == "literature" and s.d_lower.value == 1]
