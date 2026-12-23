"""Regression tests for the standalone tables/expanded/ archive, 3-way monotone union, and site UX."""

from __future__ import annotations

import csv
import importlib.util
import json
from pathlib import Path
import sys
from typing import Any

import pytest

from certbounds.site.builder import build_site
from certbounds.site.data import load_site_dataset
from certbounds.site.expanded import build_expanded_union, load_expanded_table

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
    assert hashed_count == 13


def test_expanded_monotone_union_zero_conflicts_and_zero_regressions() -> None:
    dataset = load_site_dataset(REPO_ROOT)
    assert len(dataset.cells_by_id) == 3465

    raw_table = json.loads((EXPANDED_DIR / "data" / "bounds_table.json").read_text(encoding="utf-8"))
    exp_summary = raw_table["summary"]
    exp_cells = raw_table["cells"]

    expected_qs = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32]
    assert exp_summary["qs"] == expected_qs
    assert exp_summary["max_n"] == 256
    assert exp_summary["max_n_by_q"]["2"] == 256
    assert exp_summary["max_n_by_q"]["3"] == 100
    assert exp_summary["max_n_by_q"]["9"] == 100
    assert exp_summary["max_n_by_q"]["11"] == 60
    assert exp_summary["total_cells"] == 84842
    assert exp_summary["conflicts"] == 0
    assert exp_summary["lower_witnesses"] == 2040
    assert exp_summary["algebraic_witnesses"] == 4825
    assert exp_summary["upper_certificates"] == 17688
    assert exp_summary["propagation_edges"] == 106325
    assert exp_summary["exact_cells"] == 20768
    assert len(exp_cells) == 84842

    for cid, (e_lo, e_hi) in exp_cells.items():
        assert e_lo <= e_hi, f"Expanded internal conflict at {cid}: {e_lo} > {e_hi}"

    union_pair = build_expanded_union(REPO_ROOT, dataset)
    assert union_pair is not None
    summary_feed, bounds_feed = union_pair
    assert summary_feed["total_cells"] == 84842
    assert summary_feed["expanded_standalone_exact"] == 20768
    assert summary_feed["atlas_cells"] == 34020
    assert summary_feed["atlas_exact"] == 20656
    assert summary_feed["lower_improved_over_atlas"] == 1625
    assert summary_feed["upper_improved_over_atlas"] == 0
    assert summary_feed["all_union_exact"] == 24844
    assert summary_feed["all_union_open"] == 84842 - 24844
    assert summary_feed["algebraic_witnesses"] == 4825
    assert summary_feed["n_31_60_cells"] == 9765
    assert summary_feed["n_gt_60_cells"] == 50822
    assert summary_feed["q_ge_11_cells"] == 20790
    assert summary_feed["conflicts"] == 0
    assert len(bounds_feed["cells"]) == 84842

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


def test_expanded_witness_8way_shard_partition_exact_and_disjoint() -> None:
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
    assert len(meta) == 2040
    for retired_id in ("w-0078", "w-0293", "w-0298", "w-0577", "w-0598"):
        assert retired_id not in seen_ids

    buckets = exp_verify.assign_shard_indices(meta, 8)
    assert len(buckets) == 8
    covered = [idx for bucket in buckets for idx in bucket]
    assert sorted(covered) == list(range(len(meta)))
    assert len(covered) == len(set(covered))
    assert sorted(len(bucket) for bucket in buckets) == [255, 255, 255, 255, 255, 255, 255, 255]


def test_build_site_emits_expanded_union_view_and_feeds(tmp_path: Path) -> None:
    out_dir = tmp_path / "site_out"
    build_site(REPO_ROOT, out_dir, validate=False)
    assert (out_dir / "expanded" / "index.html").is_file()
    assert (out_dir / "api" / "expanded" / "summary.json").is_file()
    assert (out_dir / "api" / "expanded" / "bounds.json").is_file()
    assert (out_dir / "api" / "expanded" / "q2.json").is_file()
    assert (out_dir / "assets" / "expanded.js").is_file()

    summary = json.loads((out_dir / "api" / "expanded" / "summary.json").read_text(encoding="utf-8"))
    assert summary["total_cells"] == 84842
    assert summary["all_union_exact"] == 24844
    assert summary["conflicts"] == 0

    bounds = json.loads((out_dir / "api" / "expanded" / "bounds.json").read_text(encoding="utf-8"))
    assert len(bounds["cells"]) == 84842
    assert set(bounds["source_tags"]) == {"v1_core", "atlas", "expanded_tier1", "union"}

    partition_cells: dict[str, Any] = {}
    for q in summary["qs"]:
        qf_path = out_dir / "api" / "expanded" / f"q{q}.json"
        assert qf_path.is_file(), f"Missing per-q feed {qf_path}"
        q_feed = json.loads(qf_path.read_text(encoding="utf-8"))
        q_max_n = int(summary["max_n_by_q"][str(q)])
        assert q_feed["q"] == q
        assert q_feed["max_n"] == q_max_n
        assert len(q_feed["cells"]) == q_max_n * (q_max_n + 3) // 2
        for cid, val in q_feed["cells"].items():
            assert cid not in partition_cells
            assert bounds["cells"][cid] == val
            partition_cells[cid] = val
    assert len(partition_cells) == len(bounds["cells"]) == 84842

    home_html = (out_dir / "index.html").read_text(encoding="utf-8")
    assert 'href="expanded/"' in home_html

    exp_html = (out_dir / "expanded" / "index.html").read_text(encoding="utf-8")
    assert "84,842" in exp_html
    assert "24,844" in exp_html
    assert "expanded.js" in exp_html
    assert 'id="exp-status-filter"' in exp_html
    assert 'id="exp-source-filter"' in exp_html
    assert 'id="exp-alphabet-summary"' in exp_html
    assert "Deferred beyond current scope" not in exp_html
    assert 'value="1-60"' in exp_html
    for q in summary["qs"]:
        assert f'href="?q={q}"' in exp_html
    assert "https://" not in exp_html.split("<main", 1)[1].split("</main>", 1)[0]

    exp_js = (out_dir / "assets" / "expanded.js").read_text(encoding="utf-8")
    assert "URLSearchParams" in exp_js
    assert "history.replaceState" in exp_js
    assert "exp-source-filter" in exp_js
    assert "showPlaceholderRow" in exp_js
    assert "activeFetchToken" in exp_js
    assert "innerHTML" not in exp_js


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
    import hashlib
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

    # Force a conflict with v1.2 cell q2-n1-k0 (certified d = 1) by claiming d_lower = 2.
    bt_obj["cells"]["q2-n1-k0"] = [2, 2]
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
    assert "@@EXPANDED_NAV@@" not in home_html
    assert "@@EXPANDED_FOOTER@@" not in home_html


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
    ]
    for path in paths_to_check:
        text = path.read_text(encoding="utf-8").lower()
        assert "grassl" not in text, f"Unexpected external table name in {path}"
        assert "codetables" not in text, f"Unexpected external table name in {path}"
