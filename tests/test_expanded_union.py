"""Regression tests for the standalone tables/expanded/ archive, 3-way monotone union, and site UX."""

from __future__ import annotations

import csv
import gzip
import hashlib
import importlib.util
import json
import re
from pathlib import Path
import sys
from typing import Any

import pytest

from certbounds.site.builder import build_site
from certbounds.site.data import load_site_dataset
from certbounds.site.expanded import (
    PAPER,
    PAPER_DATA,
    _paper_bounds,
    build_expanded_union,
    expanded_paper_feeds,
    load_expanded_table,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
EXPANDED_DIR = REPO_ROOT / "tables" / "expanded"


def _load_expanded_verify_module() -> Any:
    verify_py = EXPANDED_DIR / "verify.py"
    spec = importlib.util.spec_from_file_location("expanded_verify", verify_py)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["expanded_verify"] = mod
    prev = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec.loader.exec_module(mod)
    finally:
        sys.dont_write_bytecode = prev
    return mod


def test_expanded_manifest_integrity() -> None:
    exp_verify = _load_expanded_verify_module()
    hashed_count = exp_verify.verify_manifest(EXPANDED_DIR)
    manifest = json.loads((EXPANDED_DIR / "manifest.json").read_bytes())
    assert hashed_count == len(manifest["files"])
    assert {"data/bounds_table.json", "data/seed_bounds_table.json", "horizon/shadow/verify.py",
            "horizon/shadow/data/comparison.csv", "horizon/shadow/data/matrices.jsonl.gz",
            "horizon/shadow/data/31-q2.jsonl.gz", "horizon/shadow/data/32-q2.jsonl.gz",
            "horizon/shadow/data/33-q2.jsonl.gz", "horizon/shadow/data/33-q3.jsonl.gz"} <= manifest["files"].keys()


def test_expanded_monotone_union_zero_conflicts_and_zero_regressions() -> None:
    dataset = load_site_dataset(REPO_ROOT)
    assert len(dataset.cells_by_id) == 3465

    raw_table = json.loads((EXPANDED_DIR / "data" / "bounds_table.json").read_text(encoding="utf-8"))
    exp_summary = raw_table["summary"]
    exp_cells = raw_table["cells"]

    expected_qs = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32]
    assert exp_summary["qs"] == expected_qs
    assert exp_summary["max_n"] == 256
    expected_maxima = [256, 160, 160, 160, 130, 130, 130, 130, 180] + [100] * 9
    expected_by_q = dict(zip(map(str, expected_qs), expected_maxima, strict=True))
    assert exp_summary["max_n_by_q"] == expected_by_q
    assert exp_summary["total_cells"] == len(exp_cells) == 169672
    assert exp_summary["conflicts"] == 0
    assert exp_summary["exact_cells"] == 47692
    assert exp_summary["open_cells"] == 121980
    seed = json.loads((EXPANDED_DIR / "data" / "seed_bounds_table.json").read_bytes())
    for key in ("lower_witnesses", "algebraic_witnesses", "upper_certificates", "propagation_edges"):
        assert exp_summary[key] > seed["summary"][key]
    for cid, (lo, hi) in seed["cells"].items():
        assert lo <= exp_cells[cid][0] <= exp_cells[cid][1] <= hi, cid

    for cid, (e_lo, e_hi) in exp_cells.items():
        assert e_lo <= e_hi, f"Expanded internal conflict at {cid}: {e_lo} > {e_hi}"

    union_pair = build_expanded_union(REPO_ROOT, dataset)
    assert union_pair is not None
    summary_feed, bounds_feed = union_pair
    assert summary_feed["total_cells"] == 169672
    assert summary_feed["expanded_standalone_exact"] == 47692
    assert summary_feed["atlas_cells"] == 34020
    assert summary_feed["atlas_exact"] == 20656
    assert summary_feed["lower_improved_over_atlas"] == 6461
    assert summary_feed["upper_improved_over_atlas"] == 15
    assert summary_feed["all_union_exact"] == 48264
    assert summary_feed["all_union_open"] == 169672 - 48264
    for key in ("lower_witnesses", "algebraic_witnesses", "upper_certificates", "propagation_edges"):
        assert summary_feed[key] == exp_summary[key]
    assert summary_feed["max_n_by_q"] == expected_by_q
    assert [summary_feed["by_q"][str(q)]["union_exact"] for q in expected_qs] == [
        3795, 1806, 1653, 1518, 1310, 2399, 2550, 2405, 3935, 3650,
        2236, 2315, 2598, 2779, 3248, 3022, 3187, 3858,
    ]
    assert summary_feed["n_31_60_cells"] == 9765
    assert summary_feed["n_gt_60_cells"] == 135652
    assert summary_feed["n_gt_60_exact"] == 27286
    assert summary_feed["q_ge_11_cells"] == 71465
    assert summary_feed["conflicts"] == 0
    assert len(bounds_feed["cells"]) == 169672
    assert bounds_feed["cells"]["q3-n90-k82"] == [3, 3, "expanded_tier1"]
    assert len(bounds_feed["paper_bounds"]) == summary_feed["paper"]["bounds"] == 82
    assert summary_feed["paper"]["attained"] == 32

    # Zero regressions over v1.2 cells/
    for cid, cs in dataset.cells_by_id.items():
        u_lo, u_hi, _ = bounds_feed["cells"][cid]
        assert cs.certified_d_lower is not None and cs.certified_d_upper is not None
        assert u_lo >= cs.certified_d_lower
        assert u_hi <= cs.certified_d_upper
        assert u_lo <= u_hi

    # Zero regressions and zero conflicts over tables/atlas.csv
    with (REPO_ROOT / "tables" / "atlas.csv").open(encoding="ascii") as f:
        for row in csv.DictReader(f):
            cid = f"q{row['q']}-n{row['n']}-k{row['k']}"
            a_lo, a_hi = int(row["lower"]), int(row["upper"])
            u_lo, u_hi, _ = bounds_feed["cells"][cid]
            assert u_lo >= a_lo, f"Lower regression vs atlas at {cid}: {u_lo} < {a_lo}"
            assert u_hi <= a_hi, f"Upper regression vs atlas at {cid}: {u_hi} > {a_hi}"
            assert u_lo <= u_hi


def test_expanded_seed_witness_8way_shard_partition_exact_and_disjoint() -> None:
    exp_verify = _load_expanded_verify_module()
    witness_path = EXPANDED_DIR / "data" / "lower_witnesses.jsonl"
    meta = []
    seen_ids: set[str] = set()
    for line in witness_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        rec = json.loads(line)
        assert rec["id"] not in seen_ids
        seen_ids.add(rec["id"])
        meta.append({"id": rec["id"], "q": rec["q"], "m": rec["m"], "n": rec["n"], "d": rec["d"]})
    assert len(meta) == 2058
    for retired_id in ("w-0078", "w-0293", "w-0298", "w-0577", "w-0598"):
        assert retired_id not in seen_ids

    buckets = exp_verify.assign_shard_indices(meta, 8)
    assert len(buckets) == 8
    covered = [idx for bucket in buckets for idx in bucket]
    assert sorted(covered) == list(range(len(meta)))
    assert len(covered) == len(set(covered))
    assert sorted(len(bucket) for bucket in buckets) == [257] * 6 + [258] * 2


def test_build_site_emits_expanded_union_view_and_feeds(tmp_path: Path) -> None:
    out_dir = tmp_path / "site_out"
    build_site(REPO_ROOT, out_dir, validate=False)
    assert (out_dir / "expanded" / "index.html").is_file()
    assert (out_dir / "api" / "expanded" / "summary.json").is_file()
    assert (out_dir / "api" / "expanded" / "bounds.json").is_file()
    assert (out_dir / "api" / "expanded" / "q2.json").is_file()
    assert (out_dir / "assets" / "expanded.js").is_file()

    summary = json.loads((out_dir / "api" / "expanded" / "summary.json").read_text(encoding="utf-8"))
    assert summary["total_cells"] == 169672
    assert summary["all_union_exact"] == 48264
    assert summary["conflicts"] == 0

    bounds = json.loads((out_dir / "api" / "expanded" / "bounds.json").read_text(encoding="utf-8"))
    assert len(bounds["cells"]) == 169672
    assert set(bounds["source_tags"]) == {"v1_core", "atlas", "expanded_tier1", "union"}

    partition_cells: dict[str, Any] = {}
    partition_paper: dict[str, Any] = {}
    for q in summary["qs"]:
        qf_path = out_dir / "api" / "expanded" / f"q{q}.json"
        assert qf_path.is_file(), f"Missing per-q feed {qf_path}"
        payload = qf_path.read_bytes()
        assert len(payload) < 1_500_000
        assert len(gzip.compress(payload)) < 128 * 1024
        q_feed = json.loads(payload)
        assert q_feed["generation"] == summary["generation"] == bounds["generation"]
        assert q_feed.get("paper_bounds", {}).keys() <= q_feed["cells"].keys()
        partition_paper.update(q_feed.get("paper_bounds", {}))
        q_max_n = int(summary["max_n_by_q"][str(q)])
        assert q_feed["q"] == q
        assert q_feed["max_n"] == q_max_n
        assert len(q_feed["cells"]) == q_max_n * (q_max_n + 3) // 2
        for cid, val in q_feed["cells"].items():
            assert cid not in partition_cells
            assert bounds["cells"][cid] == val
            partition_cells[cid] = val
    assert len(partition_cells) == len(bounds["cells"]) == 169672
    assert len(partition_paper) == 82 and partition_paper == bounds["paper_bounds"]

    # Verify compact flat-array grid feeds match bounds.json, atlas.csv, and paper_bounds cell-for-cell.
    atlas_by_cid: dict[str, list[int]] = {}
    with (REPO_ROOT / "tables" / "atlas.csv").open(encoding="ascii") as f:
        for row in csv.DictReader(f):
            atlas_by_cid[f"q{row['q']}-n{row['n']}-k{row['k']}"] = [int(row["lower"]), int(row["upper"])]
    grid_cells_checked = 0
    grid_paper_checked = 0
    for q in summary["qs"]:
        gf_path = out_dir / "api" / "expanded" / f"grid-q{q}.json"
        assert gf_path.is_file(), f"Missing compact grid feed {gf_path}"
        g_payload = gf_path.read_bytes()
        assert len(gzip.compress(g_payload)) < 24 * 1024
        g_feed = json.loads(g_payload)
        q_max_n = int(summary["max_n_by_q"][str(q)])
        expected_n = q_max_n * (q_max_n + 3) // 2
        assert g_feed["generation"] == summary["generation"]
        assert g_feed["q"] == q and g_feed["max_n"] == q_max_n
        assert g_feed["atlas_max_n"] == 60
        assert len(g_feed["lo"]) == len(g_feed["hi"]) == len(g_feed["tag"]) == expected_n
        deltas = g_feed.get("atlas_deltas", {})
        g_paper = g_feed.get("paper", {})
        idx = 0
        for n_i in range(1, q_max_n + 1):
            for k_i in range(0, n_i + 1):
                cid = f"q{q}-n{n_i}-k{k_i}"
                lo_i, hi_i = g_feed["lo"][idx], g_feed["hi"][idx]
                tag_i = g_feed["tags"][ord(g_feed["tag"][idx]) - 48]
                assert bounds["cells"][cid] == [lo_i, hi_i, tag_i]
                if n_i <= g_feed["atlas_max_n"]:
                    a_pair = deltas.get(str(idx), [lo_i, hi_i])
                    assert atlas_by_cid[cid] == a_pair
                if str(idx) in g_paper:
                    pb = bounds["paper_bounds"][cid]
                    assert g_paper[str(idx)] == [pb["upper"], int(pb["matched"]), pb["batch"], pb["line"]]
                    grid_paper_checked += 1
                else:
                    assert cid not in bounds["paper_bounds"]
                idx += 1
                grid_cells_checked += 1
    assert grid_cells_checked == 169672
    assert grid_paper_checked == 82
    paper_dir = out_dir / "api" / "expanded" / "paper"
    assert {f.stem for f in paper_dir.glob("*.json")} == set(partition_paper)
    assert sum(entry["matched"] for entry in partition_paper.values()) == 32
    for cid, entry in partition_paper.items():
        proof = json.loads((paper_dir / f"{cid}.json").read_bytes())
        assert proof["source"] == PAPER
        assert proof["cell"] == cid
        cert = proof["certificate"]
        assert "q{q}-n{n}-k{k}".format(**cert) == cid
        assert cert["d"] - 1 == entry["upper"] == partition_cells[cid][1]
        if entry["matched"]:
            assert "q{q}-n{n}-k{k}".format(**proof["matrix"]) == cid
            assert proof["matrix"]["d"] == partition_cells[cid][0] == entry["upper"]
        else:
            assert proof["matrix"] is None
    assert partition_paper["q3-n90-k82"] == {"upper": 3, "matched": True, "batch": 33, "line": 81}

    home_html = (out_dir / "index.html").read_text(encoding="utf-8")
    assert len(home_html.encode("utf-8")) < 60_000
    assert 'href="expanded/"' in home_html
    assert 'href="expanded/current.csv"' in home_html
    assert '<noscript><link rel="stylesheet" href="assets/style.css"></noscript>' in home_html
    assert 'src="assets/app.js"' not in home_html
    assert "window.__dxPreload" in home_html
    assert "169,672 cells" in home_html
    assert "lengths 1&ndash;256" in home_html
    assert "Stabilizer code distances through length 256" in home_html
    assert 'id="dx-band"' in home_html
    assert 'id="dx-expanded"' in home_html
    assert 'id="dx-provenance"' in home_html
    assert 'id="dx-table-link"' in home_html
    assert "@@" not in home_html
    atlas_html = (out_dir / "atlas" / "index.html").read_text(encoding="utf-8")
    assert "169,672 cells, 48,264 exact" in atlas_html
    assert "Current bounds through length 256" in (out_dir / "q2" / "index.html").read_text(encoding="utf-8")
    assert "Current bounds through length 160" in (out_dir / "q3" / "index.html").read_text(encoding="utf-8")
    assert "Current bounds through length 130" in (out_dir / "q7" / "index.html").read_text(encoding="utf-8")
    generation = summary["generation"]
    assert re.fullmatch("[0-9a-f]{64}", generation)
    assert generation in home_html
    for rel_asset in ("assets/explorer.css", "assets/evidence.js", "assets/explorer.js"):
        asset_v = hashlib.sha256((out_dir / rel_asset).read_bytes()).hexdigest()[:12]
        assert f"{rel_asset}?v={asset_v}" in home_html

    exp_csv_path = out_dir / "expanded" / "current.csv"
    assert exp_csv_path.is_file()
    exp_csv_rows = list(csv.reader(exp_csv_path.read_text(encoding="ascii").splitlines()))
    assert exp_csv_rows[0] == ["q", "n", "k", "lower", "upper"]
    assert len(exp_csv_rows) - 1 == 169672
    for row in exp_csv_rows[1:]:
        q_i, n_i, k_i, lo_i, hi_i = map(int, row)
        assert bounds["cells"][f"q{q_i}-n{n_i}-k{k_i}"][:2] == [lo_i, hi_i]

    explorer_js = (out_dir / "assets" / "explorer.js").read_text(encoding="utf-8")
    evidence_js = (out_dir / "assets" / "evidence.js").read_text(encoding="utf-8")
    assert "innerHTML" not in explorer_js
    assert "innerHTML" not in evidence_js
    assert "data.generation !== expandedSummary.generation" in explorer_js
    assert 'fetch("api/expanded/grid-q"' in explorer_js
    assert "window.__dxPreload" in explorer_js
    assert "api/expanded/paper/" in evidence_js

    exp_html = (out_dir / "expanded" / "index.html").read_text(encoding="utf-8")
    assert "169,672" in exp_html
    assert "48,264" in exp_html
    digest = hashlib.sha256((out_dir / "assets/expanded.js").read_bytes()).hexdigest()
    assert f'src="../assets/expanded.js?v={digest}"' in exp_html
    assert f'data-generation="{generation}"' in exp_html
    assert bounds["cells"]["q2-n149-k138"][:2] == [3, 3]
    assert bounds["paper_bounds"]["q2-n149-k138"]["matched"]
    assert 'id="exp-status-filter"' in exp_html
    assert 'id="exp-source-filter"' in exp_html
    assert 'id="exp-alphabet-summary"' in exp_html
    assert "Deferred beyond current scope" not in exp_html
    assert 'value="1-60"' in exp_html
    for q in summary["qs"]:
        assert f'href="?q={q}"' in exp_html
    assert 'href="?q=3&amp;n=90&amp;k=82#evidence"' in exp_html
    assert 'id="exp-n-filter"' in exp_html and 'id="exp-page"' in exp_html
    assert 'id="evidence"' in exp_html
    assert 'href="https://doi.org/10.5281/zenodo.25784456"' in exp_html
    assert summary["paper"]["version"] == "v1.1.0"
    assert summary["paper"]["commit"] == "baad3fa96df8f5355d745755c40f69fcd256d2df"
    main = exp_html.split("<main", 1)[1].split("</main>", 1)[0]
    source = f"{PAPER['repo_url']}/blob/{PAPER['commit']}"
    assert set(re.findall(r'href="(https://[^"]+)"', main)) == {
        f"https://doi.org/{PAPER['doi']}", f"{source}/data/comparison.csv", f"{source}/verify.py",
        "https://github.com/Brsanch/certbounds/tree/main/tables/expanded",
    }

    exp_js = (out_dir / "assets" / "expanded.js").read_text(encoding="utf-8")
    assert "URLSearchParams" in exp_js
    assert "history.replaceState" in exp_js
    assert "exp-source-filter" in exp_js
    assert "showPlaceholderRow" in exp_js
    assert "activeFetchToken" in exp_js
    assert "data.generation !== generation" in exp_js
    assert 'key + ".json" + version' in exp_js
    assert "innerHTML" not in exp_js
    assert "api/expanded/bounds.json" not in exp_js
    assert "api/expanded/paper/" in exp_js


def test_published_inputs_are_pinned_and_must_agree_with_union(tmp_path: Path) -> None:
    directory = tmp_path / PAPER_DATA
    directory.mkdir(parents=True)
    original = REPO_ROOT / PAPER_DATA
    comparison = (original / "comparison.csv").read_bytes()
    (directory / "comparison.csv").write_bytes(comparison.replace(b"33,3,90,82,", b"33,3,90,81,"))
    with pytest.raises(ValueError, match="SHA-256"):
        _paper_bounds(tmp_path, {})
    (directory / "comparison.csv").write_bytes(comparison)
    cells = json.loads((EXPANDED_DIR / "data/bounds_table.json").read_bytes())["cells"]
    index = _paper_bounds(tmp_path, cells)
    for pair in ([3, 4], [2, 3]):
        cells["q3-n90-k82"] = pair
        with pytest.raises(ValueError, match="published result at q3-n90-k82"):
            _paper_bounds(tmp_path, cells)
    for path in original.glob("*.gz"):
        (directory / path.name).write_bytes(path.read_bytes())
    for name in ("33-q3.jsonl.gz", "matrices.jsonl.gz"):
        target = directory / name
        target.write_bytes(target.read_bytes()[:-1])
        with pytest.raises(ValueError, match="SHA-256"):
            list(expanded_paper_feeds(tmp_path, {"paper_bounds": index}))
        target.write_bytes((original / name).read_bytes())


def test_load_expanded_table_verifies_manifest_digest(tmp_path: Path) -> None:
    fake_exp = tmp_path / "tables" / "expanded"
    (fake_exp / "data").mkdir(parents=True)
    bt = fake_exp / "data" / "bounds_table.json"
    bt.write_text('{"summary":{},"cells":{}}\n', encoding="utf-8")
    # Missing manifest fails closed with FileNotFoundError.
    with pytest.raises(FileNotFoundError):
        load_expanded_table(tmp_path)
    (fake_exp / "manifest.json").write_text(
        json.dumps({"files": {"data/bounds_table.json": "0" * 64}}) + "\n",
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="SHA-256 mismatch"):
        load_expanded_table(tmp_path)


def test_expanded_fallbacks_and_conflict_rejection(tmp_path: Path) -> None:
    from certbounds.site.expanded import _load_atlas_bounds

    # 1. Absent tables/expanded/ returns None cleanly and emits no broken expanded/ links.
    dataset = load_site_dataset(REPO_ROOT)
    assert build_expanded_union(tmp_path, dataset) is None
    assert _load_atlas_bounds(tmp_path) == {}

    # 2. Tampered tables/atlas.csv fails closed on SHA-256 mismatch.
    (tmp_path / "tables").mkdir(parents=True, exist_ok=True)
    (tmp_path / "tables" / "atlas.csv").write_text("q,n,k,public_lower,public_upper,pr8_lower,lower,upper\n", encoding="ascii")
    with pytest.raises(ValueError, match="SHA-256 mismatch"):
        _load_atlas_bounds(tmp_path)
    (tmp_path / "tables" / "atlas.csv").unlink()

    # 3. Valid tiny tables/expanded/ without tables/atlas.csv works cleanly, and conflicts raise ValueError.
    exp_dir = tmp_path / "tables" / "expanded"
    (exp_dir / "data").mkdir(parents=True)
    bt_obj = {
        "summary": {
            "qs": [2], "max_n": 1, "max_n_by_q": {"2": 1},
            "lower_witnesses": 0, "algebraic_witnesses": 0, "upper_certificates": 0, "propagation_edges": 0,
        },
        "cells": {"q2-n1-k0": [1, 1], "q2-n1-k1": [1, 1]},
    }
    bt_bytes = (json.dumps(bt_obj) + "\n").encode("utf-8")
    (exp_dir / "data" / "bounds_table.json").write_bytes(bt_bytes)
    (exp_dir / "manifest.json").write_text(
        json.dumps({"files": {"data/bounds_table.json": hashlib.sha256(bt_bytes).hexdigest()}}) + "\n",
        encoding="utf-8",
    )
    pair = build_expanded_union(tmp_path, dataset)
    assert pair is not None
    assert pair[0]["atlas_cells"] == 0
    assert pair[0]["total_cells"] == 2

    # Mutations with a recomputed manifest must still fail semantic checks.
    for change in (
        {"cells": {"q2-n1-k0": [True, 1], "q2-n1-k1": [1, 1]}},
        {"cells": {"q2-n1-k0": [1, 1.0], "q2-n1-k1": [1, 1]}},
        {"cells": {**bt_obj["cells"], "q2-n2-k0": [1, 1]}},
        {"summary": {**bt_obj["summary"], "max_n_by_q": {"2": 2}}},
        {"summary": {**bt_obj["summary"], "conflicts": 1}},
        {"summary": {**bt_obj["summary"], "exact_cells": 1}},
    ):
        changed = json.dumps({**bt_obj, **change}).encode()
        (exp_dir / "data/bounds_table.json").write_bytes(changed)
        (exp_dir / "manifest.json").write_text(
            json.dumps({"files": {"data/bounds_table.json": hashlib.sha256(changed).hexdigest()}}),
            encoding="utf-8",
        )
        with pytest.raises(ValueError):
            build_expanded_union(tmp_path, dataset)

    # Even an internally consistent interval can conflict with the v1.2 registry.
    bt_obj["summary"].update(max_n=2, max_n_by_q={"2": 2})
    bt_obj["cells"].update({"q2-n2-k0": [1, 1], "q2-n2-k1": [1, 1], "q2-n2-k2": [1, 1]})
    bt_bytes = (json.dumps(bt_obj) + "\n").encode("utf-8")
    (exp_dir / "data" / "bounds_table.json").write_bytes(bt_bytes)
    (exp_dir / "manifest.json").write_text(
        json.dumps({"files": {"data/bounds_table.json": hashlib.sha256(bt_bytes).hexdigest()}}) + "\n",
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="conflict"):
        build_expanded_union(tmp_path, dataset)


def test_explorer_omits_expanded_links_when_tables_expanded_absent(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    import certbounds.site.builder as site_builder

    monkeypatch.setattr(site_builder, "build_expanded_union", lambda _root, _ds: None)
    out_dir = tmp_path / "site_no_exp"
    site_builder.build_site(REPO_ROOT, out_dir, validate=False)
    assert not (out_dir / "expanded").exists()
    home_html = (out_dir / "index.html").read_text(encoding="utf-8")
    assert 'href="expanded/"' not in home_html
    assert 'href="expanded/current.csv"' not in home_html
    assert 'href="atlas/current.csv"' in home_html
    assert "34,020 cells" in home_html
    assert "Stabilizer code distances through length 60" in home_html
    assert '<script type="application/json" id="dx-expanded">{}</script>' in home_html
    assert "window.__dxPreload" not in home_html
    assert (out_dir / "atlas" / "intervals.csv").read_text(encoding="ascii") in home_html
    assert "@@" not in home_html
    for html_path in sorted(out_dir.rglob("*.html")):
        text = html_path.read_text(encoding="utf-8")
        assert "expanded/" not in text, f"Unexpected expanded/ link in {html_path.relative_to(out_dir)}"
        assert "@@" not in text, f"Unreplaced template marker in {html_path.relative_to(out_dir)}"
    atlas_html = (out_dir / "atlas" / "index.html").read_text(encoding="utf-8")
    assert "169,672" not in atlas_html and "n = 256" not in atlas_html


def test_expanded_archive_and_site_code_have_zero_external_table_names() -> None:
    paths_to_check = [
        EXPANDED_DIR / "README.md",
        EXPANDED_DIR / "verify.py",
        EXPANDED_DIR / "verify.sh",
        EXPANDED_DIR / "algebraic_verifier.py",
        EXPANDED_DIR / "distance_checker.cpp",
        EXPANDED_DIR / "tests" / "test_tamper.py",
        EXPANDED_DIR / "tests" / "test_algebraic_verifier.py",
        EXPANDED_DIR / "tests" / "test_algebraic_verifier_v2.py",
        REPO_ROOT / "scripts" / "build_expanded_bounds.py",
        REPO_ROOT / "src" / "certbounds" / "site" / "expanded.py",
        REPO_ROOT / "site" / "assets" / "expanded.js",
        REPO_ROOT / "site" / "assets" / "explorer.js",
        REPO_ROOT / "site" / "assets" / "evidence.js",
        REPO_ROOT / "site" / "explorer.html",
    ]
    for path in paths_to_check:
        text = path.read_text(encoding="utf-8").lower()
        assert "grassl" not in text, f"Unexpected external table name in {path}"
        assert "codetables" not in text, f"Unexpected external table name in {path}"
