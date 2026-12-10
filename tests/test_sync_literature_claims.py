"""Tests for literature-claim cell-registry synchronization and live /papers/ bound counts."""

from __future__ import annotations

import csv
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
from typing import Any

import yaml

from certbounds.schemas import load_schema_bundle, validate_record_schema
from certbounds.semantics import validate_record_semantics
from certbounds.site import build_site
from certbounds.site.data import compute_claim_bound_progress, load_site_dataset

REPO_ROOT = Path(__file__).resolve().parents[1]
SYNC_SCRIPT = REPO_ROOT / "scripts" / "sync_literature_claims.py"
IMPORT_SCRIPT = REPO_ROOT / "scripts" / "import_literature.py"


def _load_script_fn(script_path: Path, fn_name: str):
    spec = importlib.util.spec_from_file_location(script_path.stem, script_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return getattr(mod, fn_name)


def _dump(obj: Any) -> str:
    return yaml.safe_dump(obj, sort_keys=False, allow_unicode=True, width=100)


def test_committed_literature_claims_in_sync_with_cells() -> None:
    """Committed claims/arxiv/ records must always match cells/ under sync_literature_claims --check."""
    sync_fn = _load_script_fn(SYNC_SCRIPT, "sync_literature_claims")
    res = sync_fn(REPO_ROOT, write=False)
    assert res["changed_files"] == [], f"Stale claim files: {res['changed_files']}"
    assert len(res["claim_files"]) == 29
    assert len(res["certified_claims"]) >= 23
    assert res["bounds_certified"] >= 1618
    assert res["bounds_total"] == 1706
    assert "arxiv:1306.2879#fig-7-lower-bounds" in res["certified_claims"]

    fig7 = yaml.safe_load(
        (REPO_ROOT / "claims/arxiv/1306.2879/fig-7-lower-bounds.yaml").read_text(encoding="utf-8")
    )
    assert fig7["status"] == "certified"
    assert fig7["highest_trust_level"] == "L3"

    cli = subprocess.run(
        [sys.executable, str(SYNC_SCRIPT), "--root", str(REPO_ROOT), "--check"],
        capture_output=True,
        text=True,
    )
    assert cli.returncode == 0, cli.stderr


def test_sync_literature_claims_synthetic_promotion_and_partial_tables(tmp_path: Path) -> None:
    """Verify full L3 promotion, weakest-link L2 promotion, partial-table L0 retention, and idempotence."""
    import_fn = _load_script_fn(IMPORT_SCRIPT, "import_literature")
    sync_fn = _load_script_fn(SYNC_SCRIPT, "sync_literature_claims")
    bundle = load_schema_bundle(REPO_ROOT / "schemas")

    root = tmp_path / "repo"
    shutil.copytree(REPO_ROOT / "schemas", root / "schemas")
    (root / "claims").mkdir(parents=True)
    lit_dir = root / "evidence" / "literature"
    lit_dir.mkdir(parents=True)

    papers = [
        {
            "key": "P1",
            "arxiv": "2101.00001",
            "title": "Synthetic stabilizer bounds paper",
            "authors": ["Ada One"],
            "year": 2021,
            "claims": [
                {
                    "slug": "thm-l3-only",
                    "direction": "lower",
                    "kind": "general_bound_theorem",
                    "locator": "Theorem 1",
                    "summary": "Theorem 1: lower bounds on 1 cell(s), cited at L0 (not rechecked).",
                    "proves": "As stated in Theorem 1 of arXiv:2101.00001: lower bound. Literature-cited only, never counted as certified.",
                },
                {
                    "slug": "table-mixed-l2-l3",
                    "direction": "upper",
                    "kind": "general_bound_theorem",
                    "locator": "Table 2",
                    "summary": "Table 2: upper bounds on 2 cell(s), cited at L0 (not rechecked).",
                    "proves": "As stated in Table 2 of arXiv:2101.00001: upper bounds. Literature-cited only, never counted as certified.",
                },
                {
                    "slug": "table-partial",
                    "direction": "lower",
                    "kind": "general_bound_theorem",
                    "locator": "Table 3",
                    "summary": "Table 3: lower bounds on 2 cell(s), cited at L0 (not rechecked).",
                    "proves": "As stated in Table 3 of arXiv:2101.00001: lower bounds. Literature-cited only, never counted as certified.",
                },
            ],
        }
    ]
    (lit_dir / "papers.yaml").write_text(
        _dump({"schema": "certbounds-literature-papers-v1", "accessed": "2026-12-05", "papers": papers}),
        encoding="utf-8",
    )

    row_fields = [
        "record_id",
        "paper_key",
        "q",
        "n",
        "k",
        "direction",
        "value",
        "distance_mode",
        "code_family",
        "locator",
        "note",
        "claim_slug",
        "action",
        "skip_reason",
    ]
    rows = [
        {
            "record_id": "R1",
            "paper_key": "P1",
            "q": "2",
            "n": "4",
            "k": "0",
            "direction": "lower",
            "value": "2",
            "distance_mode": "pure",
            "code_family": "additive_stabilizer",
            "locator": "Theorem 1",
            "note": "",
            "claim_slug": "thm-l3-only",
            "action": "import",
            "skip_reason": "",
        },
        {
            "record_id": "R2",
            "paper_key": "P1",
            "q": "2",
            "n": "4",
            "k": "0",
            "direction": "upper",
            "value": "2",
            "distance_mode": "pure",
            "code_family": "additive_stabilizer",
            "locator": "Table 2, n=4",
            "note": "",
            "claim_slug": "table-mixed-l2-l3",
            "action": "import",
            "skip_reason": "",
        },
        {
            "record_id": "R3",
            "paper_key": "P1",
            "q": "2",
            "n": "6",
            "k": "1",
            "direction": "upper",
            "value": "4",
            "distance_mode": "degenerate",
            "code_family": "additive_stabilizer",
            "locator": "Table 2, n=6",
            "note": "",
            "claim_slug": "table-mixed-l2-l3",
            "action": "import",
            "skip_reason": "",
        },
        {
            "record_id": "R4",
            "paper_key": "P1",
            "q": "2",
            "n": "6",
            "k": "1",
            "direction": "lower",
            "value": "3",
            "distance_mode": "degenerate",
            "code_family": "additive_stabilizer",
            "locator": "Table 3, n=6",
            "note": "",
            "claim_slug": "table-partial",
            "action": "import",
            "skip_reason": "",
        },
        {
            "record_id": "R5",
            "paper_key": "P1",
            "q": "2",
            "n": "8",
            "k": "1",
            "direction": "lower",
            "value": "3",
            "distance_mode": "degenerate",
            "code_family": "additive_stabilizer",
            "locator": "Table 3, n=8",
            "note": "",
            "claim_slug": "table-partial",
            "action": "import",
            "skip_reason": "",
        },
    ]
    with (lit_dir / "records.csv").open("w", encoding="utf-8", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=row_fields)
        w.writeheader()
        w.writerows(rows)

    cells = [
        {
            "schema_version": "1.2",
            "record_type": "cell",
            "cell_id": "q2-n4-k0",
            "parameters": {"q": 2, "n": 4, "k": 0},
            "default_family": "additive_stabilizer",
            "certified": {
                "d_lower": {
                    "value": 2,
                    "trust_level": "L3",
                    "verification_id": "lean:CertBounds.Witnesses.q2_n4_k0_d_lower",
                    "scope": {
                        "code_family": "graph_state",
                        "distance_mode": "pure",
                        "assumptions": [],
                        "proves": "Synthetic Lean kernel lower bound witness for [[4, 0, 2]]_2.",
                    },
                    "certificate": {
                        "certificate_kind": "lean_theorem",
                        "lean_decl": "CertBounds.Witnesses.q2_n4_k0_d_lower",
                        "lean_commit": "0" * 40,
                    },
                    "credits": {"verification": [{"name": "Tester", "role": "system"}]},
                    "verified_at": "2026-12-05T00:00:00Z",
                },
                "d_upper": {
                    "value": 2,
                    "trust_level": "L3",
                    "verification_id": "lean:CertBounds.Cells.q2_n4_k0_d_upper",
                    "scope": {
                        "code_family": "additive_stabilizer",
                        "distance_mode": "pure",
                        "assumptions": [],
                        "proves": "Synthetic Singleton ceiling for [[4, 0]]_2.",
                    },
                    "certificate": {
                        "certificate_kind": "closed_form_bound",
                        "bound_formula": "quantum_singleton",
                        "lean_decl": "CertBounds.Cells.q2_n4_k0_d_upper",
                    },
                    "credits": {"verification": [{"name": "Tester", "role": "system"}]},
                    "verified_at": "2026-12-05T00:00:00Z",
                },
            },
        },
        {
            "schema_version": "1.2",
            "record_type": "cell",
            "cell_id": "q2-n6-k1",
            "parameters": {"q": 2, "n": 6, "k": 1},
            "default_family": "additive_stabilizer",
            "certified": {
                "d_lower": {
                    "value": 3,
                    "trust_level": "L2",
                    "verification_id": "sha256:" + "1" * 64,
                    "scope": {
                        "code_family": "additive_stabilizer",
                        "distance_mode": "degenerate",
                        "assumptions": [],
                        "proves": "Synthetic stabilizer and LRAT proof for [[6, 1, 3]]_2.",
                    },
                    "certificate": {
                        "certificate_kind": "stabilizer_and_lrat",
                        "artifact_id": "sha256:" + "1" * 64,
                        "lrat_sha256": "sha256:" + "2" * 64,
                    },
                    "credits": {"verification": [{"name": "Tester", "role": "system"}]},
                    "verified_at": "2026-12-06T00:00:00Z",
                },
                "d_upper": {
                    # Strictly stronger certified upper bound (3 <= claimed 4) over broader general_quantum!
                    "value": 3,
                    "trust_level": "L2",
                    "verification_id": "sha256:" + "3" * 64,
                    "scope": {
                        "code_family": "general_quantum",
                        "distance_mode": "degenerate",
                        "assumptions": [],
                        "proves": "Synthetic LP Farkas dual proof capping d_upper <= 3.",
                    },
                    "certificate": {
                        "certificate_kind": "lp_farkas_exact",
                        "artifact_id": "sha256:" + "3" * 64,
                    },
                    "credits": {"verification": [{"name": "Tester", "role": "system"}]},
                    "verified_at": "2026-12-06T12:00:00Z",
                },
            },
        },
    ]
    for c in cells:
        p = c["parameters"]
        cpath = root / "cells" / f"q={p['q']:02d}" / f"n={p['n']:04d}" / f"k={p['k']:04d}.yaml"
        cpath.parent.mkdir(parents=True, exist_ok=True)
        cpath.write_text(_dump(c), encoding="utf-8")

    import_fn(root, write=True)
    # Before sync, --check must detect out-of-sync claims.
    check_before = subprocess.run([sys.executable, str(SYNC_SCRIPT), "--root", str(root), "--check"], capture_output=True)
    assert check_before.returncode == 1

    res = sync_fn(root, write=True)
    assert res["certified_claims"] == [
        "arxiv:2101.00001#table-mixed-l2-l3",
        "arxiv:2101.00001#thm-l3-only",
    ]
    assert res["partial_claims"] == ["arxiv:2101.00001#table-partial"]
    assert res["bounds_certified"] == 4
    assert res["bounds_total"] == 5

    # Second run and import_literature(write=False) must both be no-ops.
    assert sync_fn(root, write=False)["changed_files"] == []
    assert import_fn(root, write=False)["changed_files"] == []

    ds = load_site_dataset(root)
    cells_map = {cid: (cid, s.record) for cid, s in ds.cells_by_id.items() if s.record is not None}
    by_id = {c["claim_id"]: c for pb in ds.papers for c in pb.claims}

    c_l3 = by_id["arxiv:2101.00001#thm-l3-only"]
    assert c_l3["status"] == "certified" and c_l3["highest_trust_level"] == "L3"
    assert validate_record_schema(c_l3, "claim", "c1.yaml", bundle) == []
    assert validate_record_semantics("claim", c_l3, "c1.yaml", bundle, cells=cells_map) == []

    c_mix = by_id["arxiv:2101.00001#table-mixed-l2-l3"]
    assert c_mix["status"] == "certified" and c_mix["highest_trust_level"] == "L2"
    assert validate_record_schema(c_mix, "claim", "c2.yaml", bundle) == []
    assert validate_record_semantics("claim", c_mix, "c2.yaml", bundle, cells=cells_map) == []

    c_part = by_id["arxiv:2101.00001#table-partial"]
    assert c_part["status"] == "literature-cited" and c_part["highest_trust_level"] == "L0"
    assert "1/2 claimed bound(s) certified in cells/" in c_part["statement"]["summary"]
    assert compute_claim_bound_progress(c_part, ds.cells_by_id) == {
        "total": 2,
        "certified": 1,
        "reproduced": 0,
        "literature-cited": 1,
        "could-not-reproduce": 0,
    }


def test_papers_index_and_scorecards_reflect_live_certified_counts(tmp_path: Path) -> None:
    """Built /papers/ index, paper scorecards, and JSON feeds reflect synced certified claims and live bound counts."""
    out_dir = tmp_path / "site"
    build_site(REPO_ROOT, out_dir=out_dir)

    idx = json.loads((out_dir / "api" / "index.json").read_text(encoding="utf-8"))
    assert idx["totals"]["claims_by_status"]["certified"] >= 32
    assert idx["totals"]["paper_bounds_by_status"]["certified"] >= 1630
    assert idx["totals"]["paper_bounds_total"] >= 1720

    papers_html = (out_dir / "papers" / "index.html").read_text(encoding="utf-8")
    top, _ = papers_html.split('<main class="paper-list">', 1)
    assert f"{idx['totals']['claims_by_status']['certified']} certified" in papers_html
    assert "Cell bounds certified:" in papers_html
    assert "Claims (theorems/tables):" in top
    assert "Individual [[n, k]] bounds:" in papers_html
    assert "Cell chip colors (grid key):" in papers_html
    assert "Claims vs. cell bounds:" in papers_html
    assert "168/168 cell bounds certified" in papers_html  # arXiv:quant-ph/0508070
    assert "868/937 cell bounds certified" in papers_html  # arXiv:quant-ph/9608006
    assert "1/1 cited bounds certified" in papers_html  # cited classic 1996 single-code papers
    assert 'class="paper-cell-chip cell-closed" data-cell-swatch="cell-closed"' in papers_html
    assert 'class="paper-cell-chip cell-gap-1" data-cell-swatch="cell-gap-1"' in papers_html

    crss_html = (out_dir / "papers" / "arxiv" / "quant-ph" / "9608006" / "index.html").read_text(
        encoding="utf-8"
    )
    assert "403/462 bounds certified" in crss_html
    assert "452/462 bounds certified" in crss_html
    assert "13/13 bounds certified" in crss_html
    assert '<div class="paper-claims"><span class="counts-row-label">Claims:</span>' in crss_html
    assert "Individual [[n, k]] bounds:" in crss_html
    assert "Cell chip colors (grid key):" in crss_html
    assert 'class="paper-cell-chip cell-closed" data-cell-swatch="cell-closed"' in crss_html
    assert 'class="cell-badge cell-closed" data-cell-swatch="cell-closed"' in crss_html
    assert 'class="cell-badge cell-gap-1" data-cell-swatch="cell-gap-1"' in crss_html
