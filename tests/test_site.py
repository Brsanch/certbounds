"""Milestone 4 static site generator tests: views, feeds, schemas, policy, determinism, and honesty."""

from __future__ import annotations

from collections.abc import Iterable
from typing import Any

import csv
import gzip
import hashlib
import html
import io
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import threading
import tomllib
from urllib.request import urlopen
import xml.etree.ElementTree as ET

import pytest
import yaml

from certbounds.certify_cli import main as certify_main
from certbounds.cli import main as gate_main
from certbounds.policy import hash_venue_phrase, lint_html_text, lint_record_policy, load_venue_hashes
from certbounds.schemas import SCHEMA_FILES, SchemaBundle, validate_record_schema
from certbounds.site import (
    CELLS_CSV_COLUMNS,
    CLAIM_STATUSES,
    CLAIMS_CSV_COLUMNS,
    DEFAULT_DATA_LICENSE_URL,
    DEFAULT_SITE_BASE_URL,
    DEFAULT_SITE_BASE_URL_IS_PLACEHOLDER,
    GAPS_CSV_COLUMNS,
    SITE_KEYWORDS,
    V1_N_MAX,
    V1_N_MIN,
    V1_Q_VALUES,
    SiteConfig,
    build_site,
    cell_pretty_relpath,
    cell_pretty_url_path,
    create_preview_server,
    normalize_base_url,
)
from certbounds.site.builder import _clean_managed_entries
from certbounds.site.citations import collect_citations
from certbounds.site.data import grid_fill, load_site_dataset, summarize_cell, weakest_trust_level
from certbounds.site.left_to_certify import PROBLEM_STATUS_CLASSES, PROBLEM_STATUS_LABELS

REPO_ROOT = Path(__file__).resolve().parents[1]
EXPECTED_GRID_SLOTS_PER_Q = sum(n + 1 for n in range(V1_N_MIN, V1_N_MAX + 1))  # 495
MAX_GRID_GZIP_BYTES = 40 * 1024  # Protocol §1.1: < 40 KB gzipped
# Literature-import contract, rule 9 (2026-12-06): the built site cites original papers, and
# Markus Grassl is an author of three of them (arXiv quant-ph/0312164, 1502.05267, 1907.07733).
# Built-site and cell-page checks therefore ban catalog-credit phrases instead of the bare
# name; "codetables" stays banned everywhere, and the repo-doc checks still ban both words.
CATALOG_CREDIT_RE = re.compile(r"grassl['’]s|grassl,?\s+codetables|codetables|grassl\s+table", re.I)
CATALOG_CREDIT_BYTES_RE = re.compile(CATALOG_CREDIT_RE.pattern.encode("utf-8"), re.I)


def _tree_hashes(root: Path) -> dict[str, str]:
    digests: dict[str, str] = {}
    for p in sorted(root.rglob("*")):
        if p.is_file():
            rel = p.relative_to(root).as_posix()
            digests[rel] = hashlib.sha256(p.read_bytes()).hexdigest()
    return digests


def _load_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))



def _all_sitemap_locs(out_dir: Path) -> list[str]:
    """Return every page URL, following a sitemap index when sitemap.xml is one."""
    root_el = ET.parse(out_dir / "sitemap.xml").getroot()
    if root_el.tag.endswith("sitemapindex"):
        locs: list[str] = []
        for sm in root_el.findall("{*}sitemap"):
            child = (sm.find("{*}loc").text or "").rsplit("/", 1)[-1]
            assert re.fullmatch(r"sitemap-[1-9][0-9]*\.xml", child)
            locs.extend(el.text or "" for el in ET.parse(out_dir / child).findall(".//{*}loc"))
        return locs
    return [el.text or "" for el in root_el.findall("{*}url/{*}loc")]


def test_rebuild_cleans_numbered_sitemaps_only(tmp_path: Path) -> None:
    legacy = tmp_path / "sitemaps"
    legacy.mkdir()
    directory = tmp_path / "sitemap-2.xml"
    directory.mkdir()
    stale = [tmp_path / "sitemap-1.xml", tmp_path / "sitemap-48.xml", legacy / "sitemap-1.xml"]
    unrelated = [tmp_path / "sitemap-notes.xml", tmp_path / "sitemap-1.xml.bak", legacy / "notes.txt"]
    for file in stale + unrelated:
        file.write_text("sample", encoding="utf-8")

    _clean_managed_entries(tmp_path)

    assert all(not file.exists() for file in stale)
    assert all(file.read_text(encoding="utf-8") == "sample" for file in unrelated)
    assert directory.is_dir()


def test_rebuild_cleans_only_generated_checker_files(tmp_path: Path) -> None:
    check = tmp_path / "check"
    check.mkdir()
    for name in ("index.html", "current.csv", "notes.html"):
        (check / name).write_text("sample", encoding="utf-8")

    _clean_managed_entries(tmp_path)

    assert [path.name for path in check.iterdir()] == ["notes.html"]
    assert (check / "notes.html").read_text(encoding="utf-8") == "sample"


def test_build_leaves_unrelated_output_files_untouched(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    for name in ("LICENSE", "LICENSE-DATA", "llms.txt"):
        shutil.copy2(REPO_ROOT / name, repo / name)
    assets = repo / "site" / "assets"
    assets.mkdir(parents=True)
    (assets / "style.css").write_text("body { color: black; }\n", encoding="utf-8")
    out = tmp_path / "out"
    unrelated = {
        "other/index.html": (
            b'<html><body><script type="application/ld+json">'
            b'{"@type":"Dataset","name":"External data"}</script></body></html>'
        ),
        "other/data.csv": b"key,value\n1,2\n",
        "sitemap-notes.xml": b"<notes/>\n",
        "sitemaps/notes.txt": b"external notes\n",
    }
    for relative, data in unrelated.items():
        path = out / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    stale_sitemap = out / "sitemaps/sitemap-8.xml"
    stale_sitemap.write_text("stale sitemap", encoding="utf-8")

    result = build_site(repo, out_dir=out)

    assert set(result.files_written).isdisjoint(unrelated)
    assert result.to_dict()["files_written_count"] == len(set(result.files_written))
    assert {relative: (out / relative).read_bytes() for relative in unrelated} == unrelated
    assert not stale_sitemap.exists()
    routes = ("", "highlights/", "papers/", "check/", *(f"q{q}/" for q in V1_Q_VALUES))
    assert set(_all_sitemap_locs(out)) == {DEFAULT_SITE_BASE_URL + route for route in routes}
    assert f"Sitemap: {DEFAULT_SITE_BASE_URL}sitemap.xml" in (out / "robots.txt").read_text(encoding="utf-8")
    assert "Source code and README on GitHub" in (out / "index.html").read_text(encoding="utf-8")
    css = (out / "assets/style.css").read_text(encoding="utf-8")
    assert css.startswith("body { color: black; }")
    assert ".record-answer" in css
    assert "## Generated coverage" in (out / "llms.txt").read_text(encoding="utf-8")


def test_site_build_emits_required_paths_and_excludes_deferred_q(
    built_repo_site_bundle: tuple[Path, Any], site_dataset: Any
) -> None:
    out_dir, result = built_repo_site_bundle

    expected_cells = len(list((REPO_ROOT / "cells").rglob("*.yaml")))
    expected_papers = len(list((REPO_ROOT / "claims").rglob("paper.yaml")))
    expected_claims = len(list((REPO_ROOT / "claims").rglob("*.yaml"))) - expected_papers
    dataset = site_dataset
    scored = sum(1 for pb in dataset.papers if pb.entry_kind == "scored")
    cited = sum(1 for pb in dataset.papers if pb.entry_kind == "cited")
    assert result.cells_total == expected_cells >= 29
    assert scored == expected_papers >= 2
    assert cited >= 0
    assert result.papers_total == scored + cited == len(dataset.papers)
    assert result.claims_total == expected_claims >= 16
    assert result.literature_cited_total == sum(
        c["status"] == "literature-cited" for _, c in dataset.claims_by_id.values()
    )

    required_paths = [
        "index.html",
        "llms.txt",
        "robots.txt",
        "sitemap.xml",
        "LICENSE",
        "LICENSE-DATA",
        "q2/index.html",
        "q3/index.html",
        "q4/index.html",
        "q5/index.html",
        "q7/index.html",
        "q8/index.html",
        "q9/index.html",
        "highlights/index.html",
        "papers/index.html",
        "papers/doi/10.5281/zenodo.24603361/index.html",
        "papers/doi/10.5281/zenodo.24613225/index.html",
        "api/index.json",
        "api/highlights.json",
        "api/gaps.json",
        "api/literature-cited-claims.json",
        "api/cells.csv",
        "api/claims.csv",
        "api/gaps.csv",
        "api/left-to-certify.csv",
        "api/grid-q2.json",
        "api/grid-q3.json",
        "api/grid-q4.json",
        "api/grid-q5.json",
        "api/grid-q7.json",
        "api/grid-q8.json",
        "api/grid-q9.json",
        "api/records-q2.json",
        "api/records-q3.json",
        "api/records-q4.json",
        "api/records-q5.json",
        "api/records-q7.json",
        "api/records-q8.json",
        "api/records-q9.json",
        "api/papers/doi/10.5281/zenodo.24603361.json",
        "api/papers/doi/10.5281/zenodo.24613225.json",
        "q9/n16/k2/index.html",
        "q8/n17/k0/index.html",
        "q7/n17/k1/index.html",
        "q5/n17/k1/index.html",
        "q4/n11/k3/index.html",
        "q3/n11/k2/index.html",
        "q3/n15/k0/index.html",
        "cells/q9-n16-k2/index.html",
        "cells/q8-n17-k0/index.html",
        "cells/q7-n17-k1/index.html",
        "cells/q5-n17-k1/index.html",
        "cells/q4-n11-k3/index.html",
        "cells/q3-n11-k2/index.html",
        "cells/q3-n15-k0/index.html",
        "assets/style.css",
        "assets/app.js",
        "assets/og-card.svg",
        "assets/og-card.png",
    ] + [f"schemas/{fname}" for fname in SCHEMA_FILES.values()]

    for rel in required_paths:
        assert (out_dir / rel).is_file(), f"Missing expected site artifact: {rel}"

    # Deferred q values (11, 13, 16) must not have emitted grids
    for deferred_q in (11, 13, 16):
        # Deferred alphabets have no grid page; per-length search pages may exist.
        assert not (out_dir / f"q{deferred_q}" / "index.html").exists()
        assert not (out_dir / "api" / f"grid-q{deferred_q}.json").exists()
        assert not (out_dir / "api" / f"records-q{deferred_q}.json").exists()

    # Apart from generated coverage, only documented count summaries may change.
    from certbounds.site import search_pages
    from certbounds.site.data import load_site_dataset
    from certbounds.site.expanded import _load_atlas_bounds

    root_llms = search_pages._llms_current_counts(
        (REPO_ROOT / "llms.txt").read_text(encoding="utf-8"),
        rows=search_pages._read_bounds(out_dir / "expanded/current.csv"),
        atlas=_load_atlas_bounds(REPO_ROOT),
        dataset=load_site_dataset(REPO_ROOT),
        has_expanded=True,
        out_dir=out_dir,
        emitted={"api/extended/summary.json"} if (out_dir / "api/extended/summary.json").is_file() else set(),
    )
    built_llms = (out_dir / "llms.txt").read_text(encoding="utf-8")
    without_coverage, sections = re.subn(r"^## Generated coverage\n.*?(?=^## |\Z)", "", built_llms, flags=re.M | re.S)
    assert sections == 1
    assert without_coverage == root_llms
    assert "/api/literature-cited-claims.json" in built_llms
    assert "/api/cells.csv" in built_llms
    assert "/api/claims.csv" in built_llms
    assert "/api/left-to-certify.csv" in built_llms
    assert "/q<q>/n<n>/k<k>/" in built_llms
    assert "unchecked" not in built_llms.lower()
    # Enforce the official < 1,500 token cap from the agent-protocol spec
    approx_tokens = len(re.findall(r"\S+", built_llms))
    assert approx_tokens < 1500

    # Grid JSON payloads stay strictly under 40 KB gzipped
    for q in V1_Q_VALUES:
        raw = (out_dir / "api" / f"grid-q{q}.json").read_bytes()
        gz_len = len(gzip.compress(raw, mtime=0))
        assert gz_len == result.grid_gzip_bytes[q]
        assert gz_len < MAX_GRID_GZIP_BYTES, f"grid-q{q}.json gzipped size {gz_len} >= 40 KB"


def test_no_codetables_or_grassl_credit_anywhere_in_built_site_or_docs(built_repo_site: Path) -> None:
    """Bryan, 2026-12-03: no site-wide CodeTables.de / Grassl credit; cells cite original papers."""
    out_dir = built_repo_site
    offenders = []
    for path in out_dir.rglob("*"):
        if not path.is_file():
            continue
        rel = path.relative_to(out_dir).as_posix()
        # Machine-readable schema vocabulary (source_type/codetables_url field names) is internal.
        if rel.startswith("schemas/"):
            continue
        data = path.read_bytes().lower()
        # Literature-import contract, rule 9: catalog-credit phrases, not the author name.
        if b"codetables" in data or CATALOG_CREDIT_BYTES_RE.search(data):
            offenders.append(rel)
    assert offenders == [], offenders
    for rel in (
        "README.md", "llms.txt", "CITATION.cff", "pyproject.toml", ".zenodo.json", "AGENTS.md",
        "CONTRIBUTING.md", "docs/LAUNCH_CHECKLIST.md", "site/assets/og-card.svg",
    ):
        text = (REPO_ROOT / rel).read_text(encoding="utf-8").lower()
        assert "codetables" not in text and "grassl" not in text, rel


def test_footer_and_llms_txt_mention_both_licenses(built_repo_site: Path) -> None:
    out_dir = built_repo_site

    footer = (out_dir / "index.html").read_text(encoding="utf-8")
    assert 'class="site-footer"' in footer
    assert "MIT" in footer
    assert "CC BY 4.0" in footer
    assert 'href="./LICENSE"' in footer or 'href="LICENSE"' in footer
    assert "LICENSE-DATA" in footer
    assert "cite CertBounds and the original papers" in footer

    llms = (out_dir / "llms.txt").read_text(encoding="utf-8")
    assert "MIT" in llms
    assert "CC BY 4.0" in llms
    assert "LICENSE-DATA" in llms
    assert "cite CertBounds" in llms
    assert "codetables" not in llms.lower() and "grassl" not in llms.lower()

    built_license = (out_dir / "LICENSE").read_bytes()
    built_data = (out_dir / "LICENSE-DATA").read_bytes()
    assert built_license == (REPO_ROOT / "LICENSE").read_bytes()
    assert built_data == (REPO_ROOT / "LICENSE-DATA").read_bytes()
    assert b"SPDX-License-Identifier: MIT" in built_license
    assert b"SPDX-License-Identifier: CC-BY-4.0" in built_data
    assert b"Attribution 4.0 International" in built_data


def test_site_feeds_validate_against_v12_schemas_and_protocol_structure(
    built_repo_site: Path, site_dataset: Any, schema_bundle: SchemaBundle
) -> None:
    out_dir = built_repo_site

    # 1. /api/index.json structural invariants
    idx = _load_json(out_dir / "api" / "index.json")
    assert idx["schema_version"] == "1.2"
    assert idx["site_scope"]["q_values"] == list(V1_Q_VALUES)
    assert idx["site_scope"]["n_min"] == 1
    assert idx["site_scope"]["n_max"] == 30
    assert "baseline_credit" not in idx
    assert set(idx["totals"]["claims_by_status"].keys()) == set(CLAIM_STATUSES)
    expected_cells = len(list((REPO_ROOT / "cells").rglob("*.yaml")))
    expected_papers = len(list((REPO_ROOT / "claims").rglob("paper.yaml")))
    expected_claims = len(list((REPO_ROOT / "claims").rglob("*.yaml"))) - expected_papers
    assert idx["totals"]["cells_total"] == expected_cells >= 29
    assert idx["totals"]["cells_with_certified_lower"] >= 20
    assert idx["totals"]["cells_with_certified_upper"] >= 15
    assert idx["totals"]["cells_exact_certified"] >= 11
    # Literature import contract (/tmp/cblit/CONTRACT.md): imported L0 literature creates
    # literature-only cells and adds L0 claims, so the claimed-only and gap totals are no longer
    # fixed numbers. They are pinned against an independent count from the cell YAML, where only
    # L2/L3 entries count as certified (L0 literature is never certified).
    yaml_claimed_only = 0
    yaml_gap_cells: set[str] = set()
    for cell_summary in site_dataset.cells_by_id.values():
        rec = cell_summary.record or {}
        claimed_map = rec.get("claimed") or {}
        cert_map = rec.get("certified") or {}

        def _side_value(mapping: dict[str, Any], side: str, *, certified: bool) -> int | None:
            entry = mapping.get(side)
            if not isinstance(entry, dict):
                return None
            if certified and entry.get("trust_level") not in ("L2", "L3"):
                return None
            return entry["value"]

        cl_lo = _side_value(claimed_map, "d_lower", certified=False)
        cl_up = _side_value(claimed_map, "d_upper", certified=False)
        ce_lo = _side_value(cert_map, "d_lower", certified=True)
        ce_up = _side_value(cert_map, "d_upper", certified=True)
        if ce_lo is None and ce_up is None and (cl_lo is not None or cl_up is not None):
            yaml_claimed_only += 1
        if (cl_lo is not None and (ce_lo is None or cl_lo > ce_lo)) or (
            cl_up is not None and (ce_up is None or cl_up < ce_up)
        ):
            yaml_gap_cells.add(rec["cell_id"])
    assert idx["totals"]["cells_claimed_only"] == yaml_claimed_only
    assert idx["totals"]["papers_total"] == len(site_dataset.papers)
    assert sum(1 for pb in site_dataset.papers if pb.entry_kind == "scored") == expected_papers >= 2
    assert idx["totals"]["claims_total"] == expected_claims >= 16
    assert set(idx["by_q"].keys()) == {"2", "3", "4", "5", "7", "8", "9"}
    assert idx["by_q"]["2"]["cells_total"] >= 0
    assert idx["by_q"]["3"]["cells_total"] >= 15
    assert idx["by_q"]["4"]["cells_total"] >= 14
    for q_hi in ("5", "7", "8", "9"):
        assert idx["by_q"][q_hi]["cells_total"] == 495
    assert (
        sum(idx["by_q"][str(q)]["cells_total"] for q in V1_Q_VALUES)
        == expected_cells
    )
    assert isinstance(idx["latest_merged_prs"], list)
    assert isinstance(idx["recent_commits"], list)

    # 2. /api/gaps.json schema validation + ascending (q^n, n, k) sort order
    gaps = _load_json(out_dir / "api" / "gaps.json")
    assert gaps["schema_version"] == "1.2"
    assert gaps["count"] == len(gaps["gaps"])
    # Gaps are cells whose claimed bound beats the certified one (literature import contract,
    # /tmp/cblit/CONTRACT.md: claimed L0 literature that exceeds a certified bound is a gap by
    # design). The set must equal the independent YAML derivation above.
    assert gaps["count"] == idx["totals"]["cells_with_gap"] == len(yaml_gap_cells)
    assert {g["cell_id"] for g in gaps["gaps"]} == yaml_gap_cells
    # Every imported side has a certified bound at least as strong.
    assert not yaml_gap_cells
    sort_keys = []
    for entry in gaps["gaps"]:
        p = entry["parameters"]
        sort_keys.append((p["q"] ** p["n"], p["n"], p["k"]))
        assert entry["hilbert_dim"] == p["q"] ** p["n"]
        assert entry["gap_sides"], f"Gap entry {entry['cell_id']} must specify at least one gap side"
        diags = validate_record_schema(entry["record"], "cell", entry["cell_id"], schema_bundle)
        assert diags == [], [d.format() for d in diags]
    assert sort_keys == sorted(sort_keys)

    # 3. /api/literature-cited-claims.json schema validation + ascending (q, n, d), desc year order
    lit = _load_json(out_dir / "api" / "literature-cited-claims.json")
    assert lit["schema_version"] == "1.2"
    assert lit["status_filter"] == "literature-cited"
    assert lit["count"] == len(lit["claims"]) == idx["totals"]["claims_by_status"]["literature-cited"]
    assert {item["record"]["claim_id"] for item in lit["claims"]} == {
        cid for cid, (_, c) in site_dataset.claims_by_id.items() if c["status"] == "literature-cited"
    }
    full_sort_keys = []
    for item in lit["claims"]:
        rec = item["record"]
        assert rec["status"] == "literature-cited"
        diags = validate_record_schema(rec, "claim", rec["claim_id"], schema_bundle)
        assert diags == [], [d.format() for d in diags]
        sk = item["sort_key"]
        full_sort_keys.append(
            (
                sk["q"] if sk["q"] is not None else 10**9,
                sk["n"] if sk["n"] is not None else 10**9,
                sk["d"] if sk["d"] is not None else 10**9,
                -sk["year"],
                rec["claim_id"],
            )
        )
    assert full_sort_keys == sorted(full_sort_keys)

    # 4. /api/grid-q{2,3,4}.json coverage; full records in /api/records-q{q}.json validate
    # against the cell schema, CodeTables links & credit
    for q in V1_Q_VALUES:
        grid = _load_json(out_dir / "api" / f"grid-q{q}.json")
        records_feed = _load_json(out_dir / "api" / f"records-q{q}.json")
        assert records_feed["schema_version"] == "1.2" and records_feed["q"] == q
        records = records_feed["records"]
        assert records_feed["count"] == len(records) == grid["summary"]["cells_populated"]
        assert set(records) == {c["cell_id"] for c in grid["cells"] if c["has_record"]}
        assert idx["endpoints"]["records"][str(q)] == f"/api/records-q{q}.json"
        assert grid["schema_version"] == "1.2"
        assert grid["q"] == q
        assert grid["n_min"] == V1_N_MIN
        assert grid["n_max"] == V1_N_MAX
        assert len(grid["cells"]) == EXPECTED_GRID_SLOTS_PER_Q
        coords = [(c["n"], c["k"]) for c in grid["cells"]]
        expected_coords = [(n, k) for n in range(V1_N_MIN, V1_N_MAX + 1) for k in range(0, n + 1)]
        assert coords == expected_coords
        for c in grid["cells"]:
            assert "codetables_url" not in c and "codetables_credit" not in c
            assert "record" not in c
            if c["has_record"]:
                assert "history" not in records[c["cell_id"]]
                diags = validate_record_schema(records[c["cell_id"]], "cell", c["cell_id"], schema_bundle)
                assert diags == [], [d.format() for d in diags]
            else:
                assert c["state"] == "empty"
                assert c["claimed"] is None
                assert c["certified"] is None
                assert c["is_exact_certified"] is False
        if q == 2:
            # All 495 q=2 cells now carry certified d_lower and certified d_upper.
            assert grid["summary"]["cells_populated"] == len(list((REPO_ROOT / "cells" / "q=02").rglob("*.yaml"))) == 495
            assert all(c["has_record"] for c in grid["cells"] if c["k"] in (c["n"], c["n"] - 1))
            certified_q2 = sum(
                1 for c in grid["cells"]
                if c["has_record"] and "d_lower" in (records[c["cell_id"]].get("certified") or {})
            )
            assert certified_q2 == 495

    # 5. /api/papers/<kind>/<id>.json schema validation for paper + claims
    for paper_rel in (
        "api/papers/doi/10.5281/zenodo.24603361.json",
        "api/papers/doi/10.5281/zenodo.24613225.json",
    ):
        pdoc = _load_json(out_dir / paper_rel)
        assert pdoc["schema_version"] == "1.2"
        assert set(pdoc["counts"].keys()) == {"total", *CLAIM_STATUSES}
        assert pdoc["counts"]["total"] == len(pdoc["claims"])
        p_diags = validate_record_schema(pdoc["paper"], "paper", paper_rel, schema_bundle)
        assert p_diags == [], [d.format() for d in p_diags]
        for claim in pdoc["claims"]:
            c_diags = validate_record_schema(claim, "claim", claim["claim_id"], schema_bundle)
            assert c_diags == [], [d.format() for d in c_diags]


def test_site_generation_is_byte_deterministic_and_free_of_local_paths(
    tmp_path: Path, built_repo_site: Path, site_dataset: Any
) -> None:
    out_a = tmp_path / "build_a"
    build_site(REPO_ROOT, out_dir=out_a)

    hashes_a = _tree_hashes(out_a)
    hashes_b = _tree_hashes(built_repo_site)
    assert hashes_a == hashes_b
    assert len(hashes_a) >= 50

    # Stale file inside a managed subdirectory must be cleaned on rebuild
    stale = out_a / "api" / "stale-old-feed.json"
    stale.write_text('{"stale": true}\n', encoding="utf-8")
    build_site(REPO_ROOT, out_dir=out_a, dataset=site_dataset, validate=False)
    assert not stale.exists()
    assert _tree_hashes(out_a) == hashes_b

    # Zero absolute host paths in any generated artifact (binary-safe for PNG assets)
    vol_prefix = "/Vol" + "umes/"
    usr_prefix = "/Us" + "ers/"
    vol_bytes = vol_prefix.encode("utf-8")
    usr_bytes = usr_prefix.encode("utf-8")
    tmp_bytes = str(tmp_path).encode("utf-8")
    for rel in hashes_a:
        raw = (out_a / rel).read_bytes()
        if rel.endswith(".png"):
            assert vol_bytes not in raw, f"Local volume path leaked into {rel}"
            assert usr_bytes not in raw, f"Local user path leaked into {rel}"
            assert tmp_bytes not in raw, f"Temp path leaked into {rel}"
        else:
            text = raw.decode("utf-8")
            assert vol_prefix not in text, f"Local volume path leaked into {rel}"
            assert usr_prefix not in text, f"Local user path leaked into {rel}"
            assert str(tmp_path) not in text, f"Temp path leaked into {rel}"


def test_site_policy_linter_passes_on_generated_tree_and_catches_html_violations(
    tmp_path: Path, built_repo_site: Path
) -> None:
    out_dir = built_repo_site

    # Whole generated output (HTML, JSON, llms.txt, schemas, CSS, JS) must pass policy linter
    rc = gate_main(["--root", str(REPO_ROOT), str(out_dir)])
    assert rc == 0

    # Negative tests: HTML policy scanner must NOT weaken venue or tone rules
    synthetic_hashes = frozenset({hash_venue_phrase("example periodical of widgets")})

    bad_html_cases = [
        ("<html><body><p>Appeared in Example Venue in 2026.</p></body></html>", "policy_venue_leadin"),
        ("<html><body><p>Example Periodical of <em>Widgets</em></p></body></html>", "policy_venue_hash"),
        ('<html><body><span title="Published in Quarterly Widgets">cell</span></body></html>', "policy_venue_leadin"),
        ("<html><body><!-- Submitted to Example Conference --></body></html>", "policy_venue_leadin"),
        ("<html><body><p>The authors made a careless algebra mistake.</p></body></html>", "policy_accusatory_vocab"),
        ("<html><body><script>const note = 'Journal of Widgets';</script></body></html>", "policy_journal_leadin"),
    ]
    for snippet, expected_code in bad_html_cases:
        diags = lint_html_text(snippet, display_path="bad.html", venue_hashes=synthetic_hashes)
        codes = {d.code for d in diags}
        assert expected_code in codes, f"Expected {expected_code} for {snippet!r}, got {codes!r}"

    # Verify CLI fails non-zero on a bad HTML file inside a build directory
    bad_html_file = tmp_path / "bad_venue_test.html"
    bad_html_file.write_text(
        "<!DOCTYPE html><html><body><p>Published in Quarterly Widgets, Vol. 10, pp. 1-9.</p></body></html>\n",
        encoding="utf-8",
    )
    assert gate_main(["--root", str(REPO_ROOT), str(bad_html_file)]) != 0


def test_seeded_honesty_and_site_level_baseline_credit_in_html_drawers(
    built_repo_site: Path, site_dataset: Any
) -> None:
    out_dir = built_repo_site

    # q4-n11-k3: Lean-kernel-checked L3 lean_theorem d_lower=5 and L3 Singleton d_upper=5 -> Exact
    drawer_11_3 = (out_dir / "cells" / "q4-n11-k3" / "index.html").read_text(encoding="utf-8")
    assert "Cell [[11, 3, d]]<sub>4</sub>" in drawer_11_3
    assert "q4-n11-k3" in drawer_11_3
    assert "EXACT d = 5" in drawer_11_3
    assert "L3 Singleton" in drawer_11_3
    assert "lean:CertBounds.Cells.q4_n11_k3_d_upper" in drawer_11_3
    assert "UPPER UNCERTIFIED" not in drawer_11_3
    assert "L3 Lean 4" in drawer_11_3
    assert "lean:CertBounds.Witnesses.q4_n11_k3_hermitian" in drawer_11_3
    assert "Claimed d_lower scope (uncertified):" not in drawer_11_3
    # Literature-import contract, rule 9: catalog-credit phrases, not the author name.
    assert "codetables" not in drawer_11_3.lower() and not CATALOG_CREDIT_RE.search(drawer_11_3)
    assert "Left-to-certify status" in drawer_11_3
    assert "lean:CertBounds.Witnesses.q4_n11_k3_hermitian &middot; CertBounds.Witnesses.q4_n11_k3_hermitian" not in drawer_11_3
    assert "lean:CertBounds.Cells.q4_n11_k3_d_upper &middot; CertBounds.Cells.q4_n11_k3_d_upper" not in drawer_11_3

    # q2-n30-k29: Lean footer is not printed twice; Proves: uses qubit, not qudit, at q=2
    drawer_30_29 = (out_dir / "cells" / "q2-n30-k29" / "index.html").read_text(encoding="utf-8")
    assert "lean:CertBounds.Cells.q2_n30_k29_d_upper" in drawer_30_29
    assert "lean:CertBounds.Cells.q2_n30_k29_d_upper &middot; CertBounds.Cells.q2_n30_k29_d_upper" not in drawer_30_29
    assert "on qubit 1" in drawer_30_29
    assert "on qudit 1" not in drawer_30_29

    # q4-n12-k4: the binary-additive matrix attains the L3 Singleton upper bound
    drawer_12_4 = (out_dir / "cells" / "q4-n12-k4" / "index.html").read_text(encoding="utf-8")
    assert "EXACT d = 5" in drawer_12_4
    # Literature-import contract, rule 9: catalog-credit phrases, not the author name.
    assert "codetables" not in drawer_12_4.lower() and not CATALOG_CREDIT_RE.search(drawer_12_4)
    assert "imported_baseline" not in drawer_12_4
    assert "quant-ph/9703048" in drawer_12_4

    # q3-n11-k0: paper_claim provenance (no codetables_import source_type); L3 lower 5
    # and L2 coupled plane ceiling 5.
    drawer_8_0 = (out_dir / "cells" / "q3-n11-k0" / "index.html").read_text(encoding="utf-8")
    assert "EXACT d = 5" in drawer_8_0
    assert "Left-to-certify status" in drawer_8_0
    assert "codetables_import" not in drawer_8_0

    # q4-n10-k2: the L2 additive ceiling meets the L3 linear witness at distance four.
    drawer_10_2 = (out_dir / "cells" / "q4-n10-k2" / "index.html").read_text(encoding="utf-8")
    assert "codetables_import" not in drawer_10_2
    assert "EXACT d = 4" in drawer_10_2
    assert "L2 LP dual" in drawer_10_2
    assert "Claimed d_upper scope (uncertified):" not in drawer_10_2
    # A synthetic cell with no certified upper still renders its claimed d_upper scope
    import copy
    from certbounds.site.render import render_cell_drawer_section

    dataset = site_dataset
    uncert_upper_rec = copy.deepcopy(dataset.cells_by_id["q3-n15-k0"].record)
    uncert_upper_rec["certified"].pop("d_upper", None)
    drawer_uncert_up = render_cell_drawer_section(
        summarize_cell(3, 15, 0, uncert_upper_rec),
        linked_claims=(),
        base="../../",
        problem=dataset.left_to_certify["q3-n15-k0"],
    )
    assert "Claimed d_upper scope (uncertified):" in drawer_uncert_up
    assert "codetables.de/QECC.php" not in drawer_10_2

    # Grid HTML: q=3 has Exact L2 cells (AME n=2..7), q=4 has Exact L2/L3 cells (Singleton); q=2 none.
    for q in V1_Q_VALUES:
        grid_html = (out_dir / f"q{q}" / "index.html").read_text(encoding="utf-8")
        assert "codetables.de/QECC.php" not in grid_html
        assert "data-codetables-url" not in grid_html
        assert 'class="grid-cell cell-empty"' not in grid_html
        assert "Cell format: best lower–upper · basis" in grid_html
        assert 'data-grid-filter="left-to-certify">Left to certify</button>' in grid_html
        assert 'id="gap-size-filter"' in grid_html
        assert len(re.findall('data-problem-status=', grid_html)) == EXPECTED_GRID_SLOTS_PER_Q
        if q in (3, 4):
            assert "grid-cell cell-closed cell-exact" in grid_html
        else:
            # q=2 now has exact diagonal cells (k = n, k = n - 1) with trivial L2 + L3 Singleton.
            assert "grid-cell cell-closed cell-exact" in grid_html
        assert f'data-q="{q}"' in grid_html
        # All 495 valid (n, k) links present in grid HTML
        cell_links = re.findall(r'class="grid-cell[^"]*"', grid_html)
        assert len(cell_links) == EXPECTED_GRID_SLOTS_PER_Q

    # Derive all exact-certified cells independently from raw YAML and verify every cell page
    # renders EXACT d = v iff its certified d_lower and d_upper match (and keep historical anchors pinned).
    yaml_exact: dict[str, int] = {}
    for cell_summary in site_dataset.cells_by_id.values():
        rec = cell_summary.record or {}
        cert = rec.get("certified") or {}
        lo_e, up_e = cert.get("d_lower"), cert.get("d_upper")
        if (
            isinstance(lo_e, dict)
            and isinstance(up_e, dict)
            and lo_e.get("trust_level") in {"L2", "L3"}
            and up_e.get("trust_level") in {"L2", "L3"}
            and lo_e.get("value") == up_e.get("value")
        ):
            yaml_exact[rec["cell_id"]] = lo_e["value"]
    assert len(yaml_exact) == 2174
    assert {
        "q2-n21-k7": 5, "q2-n22-k9": 5, "q2-n23-k9": 5, "q4-n16-k2": 7,
        "q2-n16-k4": 5, "q3-n14-k4": 5, "q3-n26-k15": 5, "q3-n28-k23": 3,
        "q5-n13-k1": 7, "q5-n17-k1": 9, "q5-n26-k16": 6, "q5-n29-k21": 4, "q5-n30-k22": 4,
    }.items() <= yaml_exact.items()

    # No CodeTables/Grassl credit or deep links anywhere on cell pages (Bryan, 2026-12-03).
    cell_pages = sorted((out_dir / "cells").glob("*/index.html"))
    assert len(cell_pages) == len(list((REPO_ROOT / "cells").rglob("*.yaml"))) == (
        EXPECTED_GRID_SLOTS_PER_Q * len(V1_Q_VALUES)
    )
    for cell_page in cell_pages:
        cell_id = cell_page.parent.name
        m = re.fullmatch(r"q(\d+)-n(\d+)-k(\d+)", cell_id)
        assert m is not None
        html_text = cell_page.read_text(encoding="utf-8")
        assert "codetables.de/QECC.php" not in html_text
        assert 'class="codetables-bar"' not in html_text
        # Literature-import contract, rule 9: "Grassl" may appear as an author name.
        assert not CATALOG_CREDIT_RE.search(html_text), f"Grassl catalog credit in {cell_id}"
        assert "codetables" not in html_text.lower(), f"CodeTables mention in {cell_id}"
        exact_uppers = {
            "q3-n2-k0": 2,
            "q3-n3-k0": 2,
            "q3-n4-k0": 3,
            "q3-n5-k0": 3,
            "q3-n6-k0": 4,
            "q3-n7-k0": 4,
            "q3-n9-k0": 5,
            "q3-n10-k0": 6, "q3-n11-k0": 5, "q3-n14-k7": 4, "q3-n15-k0": 7,
            "q3-n13-k1": 6, "q3-n18-k10": 4, "q3-n19-k9": 5, "q3-n19-k11": 4, "q3-n20-k10": 5,
            # Item D: L2 lowers propagated from the certified k = 0 anchors meet the L3 Singleton
            # (or the L2 LP Farkas upper at q3-n8-k0).
            "q3-n3-k1": 2, "q3-n4-k1": 2, "q3-n4-k2": 2, "q3-n5-k1": 3, "q3-n5-k2": 2, "q3-n6-k1": 3,
            "q3-n6-k3": 2, "q3-n6-k4": 2, "q3-n7-k2": 3, "q3-n7-k3": 3, "q3-n7-k4": 2, "q3-n8-k0": 4,
            "q3-n8-k1": 4, "q3-n8-k2": 4, "q3-n8-k3": 3, "q3-n9-k1": 5, "q3-n9-k2": 4, "q3-n10-k1": 5,
            "q4-n9-k1": 5,
            "q4-n11-k2": 5,
            "q4-n11-k3": 5,
            "q4-n12-k3": 5,
            "q4-n17-k9": 5,
            # Pure-distance Singleton (k = 0) and tight Singleton uppers wired at L3.
            "q4-n4-k0": 3,
            # Item B: [[2,0,2]]_4 seed, pure k = 0 puncturing and shortening of [[4,0,3]]_4,
            # and one lengthening, each meeting the L3 Singleton upper.
            "q4-n2-k0": 2,
            "q4-n3-k0": 2,
            "q4-n3-k1": 2,
            "q4-n4-k1": 2,
            # Item C: backfill (direct sums, shortening, lengthening) meets the L3 Singleton upper.
            "q4-n6-k3": 2, "q4-n7-k2": 3, "q4-n10-k4": 4, "q4-n11-k4": 4, "q4-n14-k11": 2,
            "q4-n14-k12": 2, "q4-n15-k10": 3, "q4-n15-k11": 3, "q4-n15-k12": 2, "q4-n16-k10": 4,
            "q4-n16-k11": 3, "q4-n17-k10": 4,
            "q4-n6-k4": 2,
            "q4-n7-k3": 3,
            "q4-n7-k4": 2,
            "q4-n8-k1": 4,
            "q4-n8-k2": 4,
            "q4-n8-k3": 3,
            "q4-n9-k0": 5,
            "q4-n9-k2": 4,
            # CB-18: shortening chain of [[11, 2, 5]]_4 (L3 lower, L3 Singleton upper).
            "q4-n9-k4": 3,
            "q4-n8-k5": 2,
            "q4-n9-k5": 3,
            "q4-n8-k6": 2,
            "q4-n9-k6": 2,
            "q4-n10-k0": 6,
            "q4-n10-k1": 5,
            "q4-n10-k3": 4,
            "q4-n11-k6": 3,
            "q4-n12-k5": 4,
            "q4-n12-k6": 4,
            "q4-n13-k6": 4,
            "q4-n16-k9": 4,
            "q4-n17-k8": 5,
            "q4-n18-k9": 5,
            # q = 2 seeds and propagated children whose certified lower meets the L3 Singleton upper.
            "q2-n2-k0": 2,
            "q2-n4-k1": 2,
            "q2-n4-k2": 2,
            "q2-n5-k0": 3,
            "q2-n5-k1": 3,
            "q2-n5-k2": 2,
            "q2-n6-k0": 4,
            "q2-n6-k1": 3,
            "q2-n7-k4": 2,
            "q2-n8-k3": 3,
        # Diagonal trivial codes: L2 stabilizer_and_lrat d >= 1 and L3 Singleton d <= 1.
            "q2-n1-k0": 1,
            "q2-n1-k1": 1,
            "q2-n2-k1": 1,
            "q2-n2-k2": 1,
            "q2-n3-k2": 1,
            "q2-n3-k3": 1,
            "q2-n4-k3": 1,
            "q2-n4-k4": 1,
            "q2-n5-k4": 1,
            "q2-n5-k5": 1,
            "q2-n6-k5": 1,
            "q2-n6-k6": 1,
            "q2-n7-k6": 1,
            "q2-n7-k7": 1,
            "q2-n8-k7": 1,
            "q2-n8-k8": 1,
            "q2-n9-k8": 1,
            "q2-n9-k9": 1,
            "q2-n10-k9": 1,
            "q2-n10-k10": 1,
            "q2-n11-k10": 1,
            "q2-n11-k11": 1,
            "q2-n12-k11": 1,
            "q2-n12-k12": 1,
            "q2-n13-k12": 1,
            "q2-n13-k13": 1,
            "q2-n14-k13": 1,
            "q2-n14-k14": 1,
            "q2-n15-k14": 1,
            "q2-n15-k15": 1,
            "q2-n16-k15": 1,
            "q2-n16-k16": 1,
            "q2-n17-k16": 1,
            "q2-n17-k17": 1,
            "q2-n18-k17": 1,
            "q2-n18-k18": 1,
            "q2-n19-k18": 1,
            "q2-n19-k19": 1,
            "q2-n20-k19": 1,
            "q2-n20-k20": 1,
            "q2-n21-k20": 1,
            "q2-n21-k21": 1,
            "q2-n22-k21": 1,
            "q2-n22-k22": 1,
            "q2-n23-k22": 1,
            "q2-n23-k23": 1,
            "q2-n24-k23": 1,
            "q2-n24-k24": 1,
            "q2-n25-k24": 1,
            "q2-n25-k25": 1,
            "q2-n26-k25": 1,
            "q2-n26-k26": 1,
            "q2-n27-k26": 1,
            "q2-n27-k27": 1,
            "q2-n28-k27": 1,
            "q2-n28-k28": 1,
            "q2-n29-k28": 1,
            "q2-n29-k29": 1,
            "q2-n30-k29": 1,
            "q2-n30-k30": 1,
            "q3-n1-k0": 1,
            "q3-n1-k1": 1,
            "q3-n2-k1": 1,
            "q3-n2-k2": 1,
            "q3-n3-k2": 1,
            "q3-n3-k3": 1,
            "q3-n4-k3": 1,
            "q3-n4-k4": 1,
            "q3-n5-k4": 1,
            "q3-n5-k5": 1,
            "q3-n6-k5": 1,
            "q3-n6-k6": 1,
            "q3-n7-k6": 1,
            "q3-n7-k7": 1,
            "q3-n8-k7": 1,
            "q3-n8-k8": 1,
            "q3-n9-k8": 1,
            "q3-n9-k9": 1,
            "q3-n10-k9": 1,
            "q3-n10-k10": 1,
            "q3-n11-k10": 1,
            "q3-n11-k11": 1,
            "q3-n12-k11": 1,
            "q3-n12-k12": 1,
            "q3-n13-k12": 1,
            "q3-n13-k13": 1,
            "q3-n14-k13": 1,
            "q3-n14-k14": 1,
            "q3-n15-k14": 1,
            "q3-n15-k15": 1,
            "q3-n16-k15": 1,
            "q3-n16-k16": 1,
            "q3-n17-k16": 1,
            "q3-n17-k17": 1,
            "q3-n18-k17": 1,
            "q3-n18-k18": 1,
            "q3-n19-k18": 1,
            "q3-n19-k19": 1,
            "q3-n20-k19": 1,
            "q3-n20-k20": 1,
            "q3-n21-k20": 1,
            "q3-n21-k21": 1,
            "q3-n22-k21": 1,
            "q3-n22-k22": 1,
            "q3-n23-k22": 1,
            "q3-n23-k23": 1,
            "q3-n24-k23": 1,
            "q3-n24-k24": 1,
            "q3-n25-k24": 1,
            "q3-n25-k25": 1,
            "q3-n26-k25": 1,
            "q3-n26-k26": 1,
            "q3-n27-k26": 1,
            "q3-n27-k27": 1,
            "q3-n28-k27": 1,
            "q3-n28-k28": 1,
            "q3-n29-k28": 1,
            "q3-n29-k29": 1,
            "q3-n30-k29": 1,
            "q3-n30-k30": 1,
            "q4-n1-k0": 1,
            "q4-n1-k1": 1,
            "q4-n2-k1": 1,
            "q4-n2-k2": 1,
            "q4-n3-k2": 1,
            "q4-n3-k3": 1,
            "q4-n4-k3": 1,
            "q4-n4-k4": 1,
            "q4-n5-k4": 1,
            "q4-n5-k5": 1,
            "q4-n6-k5": 1,
            "q4-n6-k6": 1,
            "q4-n7-k6": 1,
            "q4-n7-k7": 1,
            "q4-n8-k7": 1,
            "q4-n8-k8": 1,
            "q4-n9-k8": 1,
            "q4-n9-k9": 1,
            "q4-n10-k9": 1,
            "q4-n10-k10": 1,
            "q4-n11-k10": 1,
            "q4-n11-k11": 1,
            "q4-n12-k11": 1,
            "q4-n12-k12": 1,
            "q4-n13-k12": 1,
            "q4-n13-k13": 1,
            "q4-n14-k13": 1,
            "q4-n14-k14": 1,
            "q4-n15-k14": 1,
            "q4-n15-k15": 1,
            "q4-n16-k15": 1,
            "q4-n16-k16": 1,
            "q4-n17-k16": 1,
            "q4-n17-k17": 1,
            "q4-n18-k17": 1,
            "q4-n18-k18": 1,
            "q4-n19-k18": 1,
            "q4-n19-k19": 1,
            "q4-n20-k19": 1,
            "q4-n20-k20": 1,
            "q4-n21-k20": 1,
            "q4-n21-k21": 1,
            "q4-n22-k21": 1,
            "q4-n22-k22": 1,
            "q4-n23-k22": 1,
            "q4-n23-k23": 1,
            "q4-n24-k23": 1,
            "q4-n24-k24": 1,
            "q4-n25-k24": 1,
            "q4-n25-k25": 1,
            "q4-n26-k25": 1,
            "q4-n26-k26": 1,
            "q4-n27-k26": 1,
            "q4-n27-k27": 1,
            "q4-n28-k27": 1,
            "q4-n28-k28": 1,
            "q4-n29-k28": 1,
            "q4-n29-k29": 1,
            "q4-n30-k29": 1,
            "q4-n30-k30": 1,
            # General LP Farkas upper bounds meeting already-certified L2/L3 lower bounds:
            "q2-n4-k0": 2, "q2-n6-k2": 2, "q2-n7-k1": 3, "q2-n7-k2": 2, "q2-n7-k3": 2,
            "q2-n8-k1": 3, "q2-n8-k2": 3, "q2-n8-k4": 2, "q2-n9-k1": 3, "q2-n9-k2": 3,
            "q2-n9-k3": 3, "q2-n9-k4": 2, "q2-n10-k3": 3, "q2-n11-k3": 3, "q2-n11-k6": 2,
            "q3-n7-k1": 3, "q3-n9-k3": 3, "q3-n10-k2": 4, "q3-n11-k1": 5, "q3-n12-k1": 5,
            "q3-n12-k8": 2,
            "q4-n11-k1": 5, "q4-n20-k16": 2, "q4-n22-k18": 2, "q4-n28-k24": 2,
        }
        assert exact_uppers.items() <= yaml_exact.items()
        assert {"q4-n20-k13": 4, "q4-n22-k15": 4, "q4-n24-k17": 4}.items() <= yaml_exact.items()
        if cell_id in yaml_exact:
            assert f"EXACT d = {yaml_exact[cell_id]}" in html_text, f"{cell_id} should be Exact"
        else:
            assert "EXACT d =" not in html_text, f"Seeded cell {cell_id} must not be marked EXACT without certified d_upper"

    # Paper scorecards: exact four statuses, never "unchecked"
    for rel in (
        "papers/index.html",
        "papers/doi/10.5281/zenodo.24603361/index.html",
        "papers/doi/10.5281/zenodo.24613225/index.html",
    ):
        text = (out_dir / rel).read_text(encoding="utf-8")
        assert "unchecked" not in text.lower()
        for st in CLAIM_STATUSES:
            assert st in text


def test_grid_fill_legend_badges_and_record_disclosure(
    built_repo_site: Path, site_dataset: Any
) -> None:
    """Grid pages use closed/gap fills, drop zero-count legend and summary entries, and badge records."""
    out_dir = built_repo_site
    dataset = site_dataset

    for q in V1_Q_VALUES:
        grid_html = (out_dir / f"q{q}" / "index.html").read_text(encoding="utf-8")
        q_slots = [s for s in dataset.left_to_certify.values() if s.q == q]
        populated = [c for c in dataset.cells_by_id.values() if c.q == q]
        counts = {status: sum(1 for s in q_slots if s.problem_status == status) for status in PROBLEM_STATUS_LABELS}

        # No zero-count status labels in the summary strip (the legend shows a fixed key).
        legend = html.unescape(grid_html.split('aria-label="Grid legend"', 1)[1].split('class="stats-strip"', 1)[0])
        summary = html.unescape(grid_html.split('class="stats-strip"', 1)[1].split("</div>", 1)[0])
        for status, label in PROBLEM_STATUS_LABELS.items():
            if counts[status] == 0:
                assert f"{label}:" not in summary, f"q={q} summary still shows zero {label}"
            else:
                assert f"{label}: <strong>{counts[status]}</strong>" in summary

        # The legend is a fixed canonical key plus any other observed (swatch, label) pairs and the accent entry.
        assert "The L0–L3 badge is the weakest recorded or certified trust" in grid_html
        assert "A computed side is marked c and does not set the badge." in grid_html
        assert "L0 literature, L1 reproduced, L2 independent checker, L3 Lean kernel" in grid_html
        assert "Trust tiers:" not in grid_html
        assert f"Show {len(populated)} cells with records" in grid_html
        assert "populated cells" not in grid_html

        # Every slot's rendered class is the single-source grid_fill of its classifier status and
        # gap; gap 0 is green only when exact; the legend lists exactly the swatches in use.
        grid_feed = json.loads((out_dir / "api" / f"grid-q{q}.json").read_text(encoding="utf-8"))
        feed_fill = {e["cell_id"]: (e["grid_fill"], e["problem_status"]) for e in grid_feed["cells"]}
        canonical_key = [
            ("cell-closed", "Exact, machine-checked (L2/L3)"),
            ("cell-closed-literature", "Closed in literature only, needs result"),
            ("cell-closed-computed", "Closed (computed), needs result"),
            ("cell-gap-1", "Gap 1"), ("cell-gap-2", "Gap 2"), ("cell-gap-3-4", "Gap 3-4"), ("cell-gap-5plus", "Gap 5+"),
        ]
        rendered = {cid: cls for cls, cid in re.findall(
            r'<a class="grid-cell ([^"]+)" href="[^"]*" data-cell-id="([^"]+)"', grid_html)}
        assert len(rendered) == len(q_slots) == 495
        used_swatches = {}
        for slot in q_slots:
            fill = grid_fill(slot)
            assert rendered[slot.cell_id] == fill.classes, slot.cell_id
            assert feed_fill[slot.cell_id] == (
                {"classes": fill.classes, "swatch": fill.swatch, "label": fill.label,
                 "lower_class": fill.lower_class, "upper_class": fill.upper_class},
                slot.problem_status), slot.cell_id
            status_attr = re.search(rf'data-cell-id="{slot.cell_id}"[^>]*data-problem-status="([a-z_]+)"', grid_html)
            assert status_attr is not None and status_attr.group(1) == slot.problem_status
            if slot.gap_size is not None and slot.gap_size >= 1:
                assert fill.classes.startswith("cell-gap "), slot.cell_id
            elif slot.gap_size == 0:
                assert ("cell-exact" in fill.classes) == (slot.problem_status == "exact_certified"), slot.cell_id
            else:
                assert fill.classes == PROBLEM_STATUS_CLASSES[slot.problem_status]
            used_swatches[(fill.swatch, fill.label)] = None
        legend_pairs = [(k, html.unescape(v)) for k, v in re.findall(
            r'<span class="status-swatch ([^"]+)" aria-hidden="true"></span>([^<]+)</span>',
            grid_html.split('aria-label="Grid legend"', 1)[1].split('class="stats-strip"', 1)[0])]
        expected_pairs = list(canonical_key) + [p for p in used_swatches if p not in canonical_key]
        expected_pairs.append(("side-accent-swatch", "Dark green bar and bold: side is machine-checked (L2/L3)"))
        assert legend_pairs == expected_pairs

        # Every slot carries a tier badge iff at least one displayed side is certified or
        # literature (direct or propagated); purely computed slots stay unbadged.
        # Derive expected badges independently of weakest_trust_level.
        badges = re.findall(
            r'data-cell-id="([^"]+)"[^>]*data-trust-level="(L[0-3])"',
            grid_html,
        )
        badge_map = dict(badges)
        rank_map = {"L0": 0, "L1": 1, "L2": 2, "L3": 3}
        expected_badges: dict[str, str] = {}
        unbadged_ids: list[str] = []
        for slot in q_slots:
            cell = dataset.cells_by_id.get(slot.cell_id) or summarize_cell(slot.q, slot.n, slot.k, None)
            tiers = []
            for bnd, cert_t in (
                (slot.d_lower, cell.certified_d_lower_trust),
                (slot.d_upper, cell.certified_d_upper_trust),
            ):
                if bnd is None or bnd.kind == "computed":
                    continue
                if bnd.kind == "certified":
                    tiers.append(bnd.trust_level or cert_t or "L2")
                else:
                    tiers.append(bnd.trust_level or "L0")
            expected = min(tiers, key=rank_map.__getitem__) if tiers else None
            assert weakest_trust_level(cell, slot) == expected, slot.cell_id
            if expected is not None:
                assert expected in {"L0", "L1", "L2", "L3"}
                expected_badges[slot.cell_id] = expected
            else:
                assert slot.d_lower.kind == "computed" and (slot.d_upper is None or slot.d_upper.kind == "computed")
                unbadged_ids.append(slot.cell_id)
        assert len(badges) == len(badge_map) == len(expected_badges)
        assert grid_html.count('class="tier-badge ') == len(expected_badges)
        assert badge_map == expected_badges
        for cid in unbadged_ids:
            snippet = re.search(rf'data-cell-id="{re.escape(cid)}"[^>]*>', grid_html)
            assert snippet is not None
            assert "data-trust-level" not in snippet.group(0)

    # The main page contains a single current table with per-cell evidence.
    home = (out_dir / "index.html").read_text(encoding="utf-8")
    assert 'id="dx-grid"' in home and 'id="qec-grid"' not in home
    assert 'id="dx-proof"' in home and 'href="#registry"' not in home
    assert "assets/evidence.js" in home

    # The historical L0 examples now have checked witnesses on both sides.
    for q_idx, pair in (
        (4, ("q4-n17-k14", "q4-n17-k15", "q4-n7-k1", "q4-n8-k0")),
        (3, ("q3-n28-k6", "q3-n10-k7", "q3-n10-k8", "q3-n16-k2", "q3-n11-k2")),
        (2, ("q2-n28-k12", "q2-n27-k8", "q2-n26-k24", "q2-n27-k24", "q2-n28-k24", "q2-n15-k4", "q2-n13-k5")),
    ):
        page_html = (out_dir / f"q{q_idx}" / "index.html").read_text(encoding="utf-8")
        for cid in pair:
            m = re.search(rf'<a [^>]*data-cell-id="{cid}"[^>]*>(.*?)</a>', page_html)
            assert m is not None, cid
            assert re.search(r'data-trust-level="L[23]"', m.group(0)), cid
            assert "<sup>lit</sup>" not in m.group(1), cid


def test_historical_gaps_keep_sorted_links_and_literature_badges(schema_bundle: SchemaBundle) -> None:
    """Reconstruct three older ceilings in memory independently of the live gap list."""
    from certbounds.site.data import SiteDataset, build_gaps_feed
    from certbounds.site.left_to_certify import compute_left_to_certify
    from certbounds.site.render import render_grid_page

    records, cells = {}, {}
    for n, k in [(15, 0), (11, 2), (11, 0)]:
        path = REPO_ROOT / f"cells/q=03/n={n:04d}/k={k:04d}.yaml"
        record = yaml.safe_load(path.read_bytes())
        old = next(h["bound"] for h in record.pop("history") if h["direction"] == "upper")
        record["certified"]["d_upper"] = old
        cid = record["cell_id"]
        records[cid] = record
        cells[cid] = summarize_cell(3, n, k, record)
    slots = compute_left_to_certify(records, [], q_values=(3,), n_max=30)
    dataset = SiteDataset(repo_root=REPO_ROOT, cells_by_id=cells, left_to_certify=slots,
                          papers=(), claims_by_id={}, linked_claims_by_cell={}, recent_commits=(),
                          latest_merged_prs=())
    feed = build_gaps_feed(dataset)
    assert feed["count"] == 3
    assert [g["cell_id"] for g in feed["gaps"]] == ["q3-n11-k0", "q3-n11-k2", "q3-n15-k0"]
    grid = render_grid_page(dataset, 3, base="../")
    for gap in feed["gaps"]:
        cid = gap["cell_id"]
        cell = cells[cid]
        assert gap["hilbert_dim"] == 3**cell.n
        assert gap["gap_sides"] == ["d_upper"]
        assert not validate_record_schema(gap["record"], "cell", cid, schema_bundle)
        assert gap["cell_html_url"] == cell_pretty_url_path(3, cell.n, cell.k)
        assert gap["cell_html_url_legacy"] == f"/cells/{cid}/index.html"
        assert slots[cid].problem_status == "closed_literature_needs_result"
        assert slots[cid].d_upper.kind == "literature"
        match = re.search(rf'<a [^>]*data-cell-id="{cid}"[^>]*>(.*?)</a>', grid)
        assert match and 'data-trust-level="L0"' in match.group(0)
        assert '<span class="tier-badge tier-L0"' in match.group(1)
        assert "<sup>lit</sup>" in match.group(1)


def test_computed_only_slots_stay_unbadged_and_l1_claims_preserve_l1(site_dataset: Any) -> None:
    """Synthetic dataset exercising None badges on purely computed slots and L1 on reproduced claims."""
    from dataclasses import replace as dc_replace
    from certbounds.site.left_to_certify import compute_left_to_certify
    from certbounds.site.render import render_grid_page

    base_ds = site_dataset
    # 1. Populated cell whose claimed bounds tie trivial 1 and Singleton 2 on (5, 3) -> both computed -> no badge.
    rec_tied = {
        "cell_id": "q2-n5-k3",
        "parameters": {"q": 2, "n": 5, "k": 3},
        "default_family": "additive_stabilizer",
        "claimed": {
            "d_lower": {
                "value": 1,
                "trust_level": "L0",
                "scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate", "assumptions": []},
                "sources": [{"arxiv": "quant-ph/9608006", "authors": ["A. R. Calderbank"], "title": "GF(4)", "year": 1996}],
            },
            "d_upper": {
                "value": 2,
                "trust_level": "L0",
                "scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate", "assumptions": []},
                "sources": [{"arxiv": "quant-ph/9608006", "authors": ["A. R. Calderbank"], "title": "GF(4)", "year": 1996}],
            },
        },
    }
    # 2. Reproduced L1 linked paper_claim on (5, 1) with d_lower = 3 (< Singleton? Singleton is 3, so d_lower = 3 > trivial 1).
    claim_l1 = {
        "claim_id": "arxiv:quant-ph/9602019#reproduced-5-1-3",
        "status": "reproduced",
        "highest_trust_level": "L1",
        "source": {"arxiv": "quant-ph/9602019", "authors": ["R. Laflamme"], "title": "Perfect QECC", "year": 1996},
        "statement": {
            "linked_cells": ["q2-n5-k1"],
            "parameters": {"q": 2, "n": 5, "k": 1, "d_lower": 3},
            "declared_scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate", "assumptions": []},
        },
    }
    slots = compute_left_to_certify({"q2-n5-k3": rec_tied}, [claim_l1], q_values=(2,), n_max=30)
    cells_by_id = {"q2-n5-k3": summarize_cell(2, 5, 3, rec_tied)}
    syn_ds = dc_replace(base_ds, cells_by_id=cells_by_id, left_to_certify=slots)
    html_q2 = render_grid_page(syn_ds, 2, base="../")

    # Populated tied cell q2-n5-k3 and unpopulated purely-computed cell q2-n10-k4 must both be unbadged.
    for cid in ("q2-n5-k3", "q2-n10-k4"):
        cell = cells_by_id.get(cid) or summarize_cell(2, int(cid.split("-")[1][1:]), int(cid.split("-")[2][1:]), None)
        assert weakest_trust_level(cell, slots[cid]) is None, cid
        m = re.search(rf'<a [^>]*data-cell-id="{cid}"[^>]*>(.*?)</a>', html_q2)
        assert m is not None, cid
        assert "data-trust-level" not in m.group(0), cid
        assert "tier-badge" not in m.group(1), cid

    # Reproduced L1 claim on q2-n5-k1 renders L1 badge (not downgraded to L0).
    cell_51 = summarize_cell(2, 5, 1, None)
    assert weakest_trust_level(cell_51, slots["q2-n5-k1"]) == "L1"
    m51 = re.search(r'<a [^>]*data-cell-id="q2-n5-k1"[^>]*>(.*?)</a>', html_q2)
    assert m51 is not None
    assert 'data-trust-level="L1"' in m51.group(0)
    assert '<span class="tier-badge tier-L1"' in m51.group(1)


def test_grid_singleton_l3_badges_tier_key_and_table_before_details(
    built_repo_site: Path, site_dataset: Any
) -> None:
    """Singleton-backed uppers do not show L0; every q page has the key; table precedes details."""
    out_dir = built_repo_site
    dataset = site_dataset

    # Literature import contract (/tmp/cblit/CONTRACT.md): the certified sides stay L2/L3 with the
    # Singleton upper, but a cell takes its weakest link, so the badge is L2 for cut rank
    # (q4-n17-k0) and when an L2 stabilizer_and_lrat lower meets the
    # L3 Singleton upper (q4-n9-k3), and L3 when both sides are L3 (q4-n9-k1).
    expected_badge: dict[str, str] = {}
    for cid in ("q4-n9-k1", "q4-n9-k3", "q4-n17-k0"):
        cell = dataset.cells_by_id[cid]
        problem = dataset.left_to_certify[cid]
        assert cell.certified_d_lower_trust in {"L2", "L3"}
        assert cell.certified_d_upper_trust == "L3"
        assert (cell.record or {}).get("certified", {}).get("d_upper", {}).get("certificate", {}).get("bound_formula") == "quantum_singleton"
        lo, up = problem.d_lower, problem.d_upper
        l0_beats = (
            lo is not None and lo.kind == "literature" and lo.value > cell.certified_d_lower
        ) or (up is not None and up.kind == "literature" and up.value < cell.certified_d_upper)
        expected_badge[cid] = "L0" if l0_beats else cell.certified_d_lower_trust
        assert weakest_trust_level(cell, problem) == expected_badge[cid], cid
    assert expected_badge["q4-n9-k1"] == "L3"
    assert expected_badge["q4-n9-k3"] == "L2"
    assert expected_badge["q4-n17-k0"] == "L2"

    q4 = (out_dir / "q4" / "index.html").read_text(encoding="utf-8")
    for cid in ("q4-n9-k1", "q4-n9-k3", "q4-n17-k0"):
        m = re.search(rf'data-cell-id="{cid}"[^>]*>', q4)
        assert m is not None, cid
        assert f'data-trust-level="{expected_badge[cid]}"' in m.group(0), cid

    # L3 lower bounds and L2 upper proofs display the weaker L2 badge.
    q3 = (out_dir / "q3" / "index.html").read_text(encoding="utf-8")
    for cid in ("q3-n10-k2", "q3-n11-k2", "q3-n11-k3", "q3-n11-k5"):
        cell = dataset.cells_by_id[cid]
        assert cell.certified_d_lower_trust == "L3", cid
        assert weakest_trust_level(cell, dataset.left_to_certify[cid]) == "L2", cid
        m = re.search(rf'<a [^>]*data-cell-id="{cid}"[^>]*>(.*?)</a>', q3)
        assert m is not None, cid
        assert 'data-trust-level="L2"' in m.group(0), cid
        assert "<sup>lit</sup>" not in m.group(1), cid

    # A stronger L2 witness can supersede an L3 replay.
    cell = dataset.cells_by_id["q3-n12-k2"]
    assert cell.certified_d_lower_trust == "L2" and cell.certified_d_lower == 5
    assert weakest_trust_level(cell, dataset.left_to_certify["q3-n12-k2"]) == "L2"

    # No cell with an L3 lower and a theorem-backed upper shows L0.
    for cell in dataset.cells_by_id.values():
        if not cell.has_record or cell.certified_d_lower_trust != "L3":
            continue
        problem = dataset.left_to_certify[cell.cell_id]
        cert = (cell.record or {}).get("certified") or {}
        upper_cert = (cert.get("d_upper") or {})
        formula = (upper_cert.get("certificate") or {}).get("bound_formula")
        theorem_backed = (
            cell.certified_d_upper_trust in {"L2", "L3"}
            or formula == "quantum_singleton"
        )
        if not theorem_backed:
            continue
        badge = weakest_trust_level(cell, problem)
        # Literature import contract (/tmp/cblit/CONTRACT.md): a cell takes its weakest link, so
        # an L0 literature bound (claimed or propagated) that beats a certified side makes the
        # badge L0; otherwise such a cell never shows L0.
        lo, up = problem.d_lower, problem.d_upper
        lit_beats = (
            lo is not None and lo.kind == "literature" and lo.value > cell.certified_d_lower
        ) or (
            up is not None
            and up.kind == "literature"
            and (cell.certified_d_upper is None or up.value < cell.certified_d_upper)
        )
        if lit_beats:
            assert badge == "L0", cell.cell_id
            continue
        assert badge != "L0", f"{cell.cell_id} has L3 lower and a theorem-backed upper but badge {badge}"
        assert badge in {"L2", "L3"}

    for q in V1_Q_VALUES:
        html = (out_dir / f"q{q}" / "index.html").read_text(encoding="utf-8")
        assert 'class="tier-key-compact"' in html
        assert "L0 literature, L1 reproduced, L2 independent checker, L3 Lean kernel" in html
        table_at = html.find("<table")
        details_at = html.find("<details")
        assert table_at != -1
        assert table_at < details_at, f"q={q} <table> must precede <details> in the DOM"

    # (a) q=3: L2 certified upper; the lower is the L2 propagated bound from the certified
    # k = 0 anchors (pure k = 0 puncturing of [[9,0,5]]_3 and [[14,0,>=6]]_3, and the direct
    # sum [[6,0,4]]_3 + [[6,0,4]]_3), so the badge is L2.
    q3 = (out_dir / "q3" / "index.html").read_text(encoding="utf-8")
    # Literature import contract (/tmp/cblit/CONTRACT.md): an L0 literature lower that beats the
    # certified lower is displayed and sets the badge to L0 (weakest link); the certified L2
    # lower itself is unchanged.
    for cid, lower in (("q3-n8-k0", 4), ("q3-n12-k0", 6), ("q3-n13-k0", 6), ("q3-n14-k0", 6)):
        cell = dataset.cells_by_id[cid]
        problem = dataset.left_to_certify[cid]
        assert cell.certified_d_lower == lower, cid
        assert cell.certified_d_lower_trust == "L3"
        assert problem.d_upper.kind == "certified"
        if problem.d_lower.kind == "certified":
            assert problem.d_lower.value == lower, cid
            expected = "L2"
        else:
            assert problem.d_lower.kind == "literature" and problem.d_lower.value > lower, cid
            expected = "L0"
        assert weakest_trust_level(cell, problem) == expected, cid
        m = re.search(rf'data-cell-id="{cid}"[^>]*>', q3)
        assert m is not None, cid
        assert f'data-trust-level="{expected}"' in m.group(0), cid
    assert weakest_trust_level(dataset.cells_by_id["q3-n8-k0"], dataset.left_to_certify["q3-n8-k0"]) == "L2"
    problem = dataset.left_to_certify["q3-n11-k2"]
    assert weakest_trust_level(dataset.cells_by_id["q3-n11-k2"], problem) == "L2"
    assert problem.d_upper.kind == "certified"
    assert problem.problem_status == "exact_certified"

    # (c) Singleton-tied and LP-tightened q=3 ceilings are recorded and displayed as certified (no ^lit).
    for n, k in (
        (8, 2), (9, 2), (9, 3), (10, 3), (10, 4), (12, 4), (13, 3), (14, 2),
        (11, 4), (12, 3), (13, 2),
    ):
        cid = f"q3-n{n}-k{k}"
        problem = dataset.left_to_certify[cid]
        singleton = (n - k) // 2 + 1
        assert problem.d_upper.kind == "certified", cid
        assert dataset.cells_by_id[cid].certified_d_upper == problem.d_upper.value <= singleton, cid
        m = re.search(rf'data-cell-id="{cid}"[^>]*>.*?</a>', q3, re.S)
        assert m is not None, cid
        snippet = m.group(0)
        upper = re.search(r'<span class="cell-upper side-chk">(.*?)</span>', snippet)
        assert upper is not None, cid
        assert "<sup>lit</sup>" not in upper.group(1), cid
        # The weakest recorded side sets the badge: a literature side (L0), else min of certified trusts.
        if "literature" in (problem.d_lower.kind, problem.d_upper.kind):
            expected_badge = "L0"
        elif "L2" in (
            dataset.cells_by_id[cid].certified_d_lower_trust if problem.d_lower.kind == "certified" else None,
            dataset.cells_by_id[cid].certified_d_upper_trust,
        ):
            expected_badge = "L2"
        else:
            expected_badge = "L3"
        assert f'data-trust-level="{expected_badge}"' in snippet, cid


def test_legacy_doi_uses_one_portable_scorecard(built_repo_site: Path) -> None:
    doi = "10.1002/(SICI)1520-6610(2000)8:3<174::AID-JCD3>3.0.CO;2-T"
    key = "doi/10.1002/~28SICI~291520-6610~282000~298~3A3~3C174~3A~3AAID-JCD3~3E3.0.CO~3B2-T"
    index = json.loads((built_repo_site / "api/index.json").read_text())
    paper, = [p for p in index["papers"] if p["identifier"] == doi]
    assert paper["paper_key"] == key
    assert paper["api_url"] == f"/api/papers/{key}.json"
    assert paper["html_url"] == f"/papers/{key}/index.html"
    feed = json.loads((built_repo_site / paper["api_url"].lstrip("/")).read_text())
    assert feed["identifier"] == feed["paper"]["source"]["doi"] == doi
    page = (built_repo_site / paper["html_url"].lstrip("/")).read_text()
    assert html.escape(doi) in page
    assert "https://doi.org/" + key[4:].replace("~", "%") in page
    locs = _all_sitemap_locs(built_repo_site)
    assert sum(loc.endswith(f"/papers/{key}/") for loc in locs) == 1


def test_papers_page_lists_every_citation_in_the_data(
    built_repo_site: Path, site_dataset: Any
) -> None:
    """Every structured DOI / arXiv / ISBN in the committed data has a Papers page entry."""
    dataset = site_dataset
    scored_papers = [pb for pb in dataset.papers if pb.entry_kind == "scored"]
    citations = collect_citations(
        {cid: c.record for cid, c in dataset.cells_by_id.items() if c.record is not None},
        [pb.paper_record for pb in scored_papers]
        + [claim for pb in scored_papers for claim in pb.claims],
    )
    assert "arxiv:quant-ph/9703048" in citations
    assert "arxiv:0801.3773" in citations
    assert "doi:10.5281/zenodo.24603361" in citations
    assert "doi:10.5281/zenodo.24613225" in citations
    # Version archive DOIs mentioned only in credit-note prose are not separate papers.
    assert "doi:10.5281/zenodo.24600109" not in citations
    assert "doi:10.5281/zenodo.24615741" not in citations

    out_dir = built_repo_site
    papers_html = (out_dir / "papers" / "index.html").read_text(encoding="utf-8")
    index = json.loads((out_dir / "api" / "index.json").read_text(encoding="utf-8"))
    index_ids = {row["paper_key"]: row["display_id"] for row in index["papers"]}
    assert len(index_ids) == len(index["papers"])
    versions = {p.paper_key: p.paper_record["source"].get("version", "") for p in scored_papers}

    for citation in citations.values():
        # Citation keys deliberately omit arXiv versions. The display ID retains them.
        display = citation.display_id + versions.get(citation.paper_key, "")
        assert html.escape(display) in papers_html, f"Papers page missing {display}"
        assert index_ids[citation.paper_key] == display
        api_path = out_dir / "api" / "papers" / f"{citation.paper_key}.json"
        html_path = out_dir / "papers" / citation.paper_key / "index.html"
        assert api_path.is_file(), f"missing {api_path}"
        assert html_path.is_file(), f"missing {html_path}"
        api = json.loads(api_path.read_text(encoding="utf-8"))
        page = html_path.read_text(encoding="utf-8")
        assert api["entry_kind"] in {"scored", "cited"}
        for cell_id in citation.cell_ids:
            assert cell_id in papers_html
            assert cell_id in page
        if api["entry_kind"] == "cited":
            assert api["counts"]["total"] == 0
            assert "Not yet scored" in papers_html
            assert "not yet scored" in page
            assert "Open scorecard (0 claims)" not in papers_html

    from dataclasses import replace as dc_replace
    from certbounds.site.render import render_paper_scorecard_page, render_papers_index_page

    syn_cited = dc_replace(
        dataset.papers[0],
        entry_kind="cited",
        claims=(),
        counts={"total": 0, "certified": 0, "reproduced": 0, "literature-cited": 0, "could-not-reproduce": 0},
    )
    syn_ds = dc_replace(dataset, papers=(syn_cited,))
    syn_index = render_papers_index_page(syn_ds, base="../")
    syn_page = render_paper_scorecard_page(syn_ds, syn_cited, base="../../../")
    assert "Not yet scored" in syn_index
    assert "not yet scored" in syn_page
    assert "Open scorecard (0 claims)" not in syn_index
    assert {pb.display_id for pb in dataset.papers} == set(index_ids.values())


def test_synthetic_fixture_exact_cell_and_all_four_claim_statuses(
    tmp_path: Path, schema_bundle: SchemaBundle
) -> None:
    """Verify honest rendering of exact L2+L3 cells, claimed-only cells, reproduced, and could-not-reproduce claims."""
    repo = tmp_path / "fixture_repo"
    shutil.copytree(REPO_ROOT / "schemas", repo / "schemas")
    shutil.copytree(REPO_ROOT / "site" / "assets", repo / "site" / "assets")
    shutil.copy2(REPO_ROOT / "llms.txt", repo / "llms.txt")
    shutil.copy2(REPO_ROOT / "LICENSE", repo / "LICENSE")
    shutil.copy2(REPO_ROOT / "LICENSE-DATA", repo / "LICENSE-DATA")

    # 1. Exact L2+L3 cell q2-n5-k1
    exact_cell = {
        "schema_version": "1.2",
        "record_type": "cell",
        "cell_id": "q2-n5-k1",
        "parameters": {"q": 2, "n": 5, "k": 1},
        "default_family": "additive_stabilizer",
        "claimed": {
            "d_lower": {
                "value": 3,
                "trust_level": "L0",
                "source_type": "codetables_import",
                "sources": [
                    {
                        "codetables_url": "https://www.codetables.de/QECC.php?q=4&n=5&k=1",
                        "accessed": "2026-12-01",
                    }
                ],
            },
            "d_upper": {
                "value": 3,
                "trust_level": "L0",
                "source_type": "codetables_import",
                "sources": [
                    {
                        "codetables_url": "https://www.codetables.de/QECC.php?q=4&n=5&k=1",
                        "accessed": "2026-12-01",
                    }
                ],
            },
        },
        "certified": {
            "d_lower": {
                "value": 3,
                "trust_level": "L2",
                "verification_id": "sha256:" + "1" * 64,
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Five-qubit stabilizer tableau with cake_lpr UNSAT proof that no logical operator has weight <= 2.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_lrat",
                    "artifact_id": "sha256:" + "1" * 64,
                    "lrat_sha256": "sha256:" + "2" * 64,
                },
                "credits": {"verification": [{"name": "Fixture Verifier", "role": "system"}]},
                "verified_at": "2026-12-01T12:00:00Z",
            },
            "d_upper": {
                "value": 3,
                "trust_level": "L3",
                "verification_id": "lean:QuantumBounds.singleton_bound",
                "scope": {
                    "code_family": "general_quantum",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Quantum Singleton bound k <= n - 2d + 2 implies d <= 3 for (n=5, k=1).",
                },
                "certificate": {
                    "certificate_kind": "closed_form_bound",
                    "bound_formula": "quantum_singleton",
                    "lean_decl": "QuantumBounds.singleton_bound",
                },
                "credits": {"verification": [{"name": "Fixture Lean Checker", "role": "system"}]},
                "verified_at": "2026-12-01T12:00:00Z",
            },
        },
        "history": [],
        "disputes": [],
    }
    assert validate_record_schema(exact_cell, "cell", "exact", schema_bundle) == []

    # 2. Claimed-only cell q2-n7-k1 (must NOT appear as exact)
    claimed_only_cell = {
        "schema_version": "1.2",
        "record_type": "cell",
        "cell_id": "q2-n7-k1",
        "parameters": {"q": 2, "n": 7, "k": 1},
        "default_family": "additive_stabilizer",
        "claimed": {
            "d_lower": {
                "value": 3,
                "trust_level": "L0",
                "source_type": "paper_claim",
                "sources": [{"arxiv": "2610.36700", "version": "v1"}],
            },
            "d_upper": {
                "value": 3,
                "trust_level": "L0",
                "source_type": "paper_claim",
                "sources": [{"arxiv": "2610.36700", "version": "v1"}],
            },
        },
        "history": [],
        "disputes": [],
    }
    assert validate_record_schema(claimed_only_cell, "cell", "claimed", schema_bundle) == []

    (repo / "cells" / "q=02" / "n=0005").mkdir(parents=True)
    (repo / "cells" / "q=02" / "n=0005" / "k=0001.yaml").write_text(yaml.safe_dump(exact_cell), encoding="utf-8")
    (repo / "cells" / "q=02" / "n=0007").mkdir(parents=True)
    (repo / "cells" / "q=02" / "n=0007" / "k=0001.yaml").write_text(yaml.safe_dump(claimed_only_cell), encoding="utf-8")

    # 3. Synthetic paper with reproduced, could-not-reproduce (with dispute + author_response), and 2 literature-cited claims of different years
    paper_dir = repo / "claims" / "arxiv" / "2610.36700"
    paper_dir.mkdir(parents=True)
    paper_meta = {
        "schema_version": "1.2",
        "record_type": "paper_metadata",
        "source": {
            "arxiv": "2610.36700",
            "version": "v1",
            "title": "Fixture Qubit Stabilizer Code Constructions",
            "authors": ["A. Researcher", "B. Researcher"],
            "year": 2026,
        },
    }
    assert validate_record_schema(paper_meta, "paper", "paper", schema_bundle) == []
    (paper_dir / "paper.yaml").write_text(yaml.safe_dump(paper_meta), encoding="utf-8")

    claim_repro = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.36700v1#table-1-repro",
        "source": {
            "arxiv": "2610.36700",
            "version": "v1",
            "locator": "Table 1, row [[7, 1, 3]]_2",
            "authors": ["A. Researcher"],
            "year": 2026,
        },
        "statement": {
            "kind": "code_construction",
            "linked_cells": ["q2-n7-k1"],
            "parameters": {"q": 2, "n": 7, "k": 1, "d_lower": 3},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "assumptions": [],
                "proves": "Candidate [[7, 1, 3]]_2 stabilizer code reproduced in a pinned container run.",
            },
            "summary": "Reproduced [[7, 1, 3]]_2 candidate stabilizer construction.",
        },
        "status": "reproduced",
        "highest_trust_level": "L1",
        "verifications": [
            {
                "verification_id": "sha256:" + "3" * 64,
                "outcome": "confirmed",
                "trust_level": "L1",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Pinned container enumeration confirmed no logical operator of weight <= 2.",
                },
                "certificate": {"certificate_kind": "reproducible_run"},
                "rerun_spec": {
                    "container_digest": "ghcr.io/example/qec-runner:v1@sha256:" + "4" * 64,
                    "command": "python check_q7.py",
                    "output_sha256": "sha256:" + "5" * 64,
                    "compute_seconds": 12.5,
                },
                "credits": {"verification": [{"name": "Independent Runner", "role": "human"}]},
                "verified_at": "2026-12-01T12:00:00Z",
            }
        ],
        "disputes": [],
    }
    claim_cnr = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.36700v1#table-2-cnr",
        "source": {
            "arxiv": "2610.36700",
            "version": "v1",
            "locator": "Table 2, row [[7, 1, 4]]_2",
            "authors": ["A. Researcher"],
            "year": 2026,
        },
        "statement": {
            "kind": "code_construction",
            "linked_cells": ["q2-n7-k1"],
            "parameters": {"q": 2, "n": 7, "k": 1, "d_lower": 4},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "assumptions": [],
                "proves": "Literal v1 generator polynomial transcription for [[7, 1]]_2.",
            },
            "summary": "Literal v1 transcription claiming [[7, 1, 4]]_2.",
        },
        "status": "could-not-reproduce",
        "highest_trust_level": "L2",
        "verifications": [
            {
                "verification_id": "sha256:" + "6" * 64,
                "outcome": "upper_capped",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "CI-checked explicit logical operator outside S of weight 3 on literal v1 matrix.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_logical_cap",
                    "artifact_id": "sha256:" + "6" * 64,
                },
                "credits": {"verification": [{"name": "CertBounds Checker", "role": "system"}]},
                "verified_at": "2026-12-01T12:00:00Z",
            }
        ],
        "disputes": [
            {
                "opened_at": "2026-12-01T12:00:00Z",
                "opened_by": {"name": "CertBounds Checker", "role": "system"},
                "linked_verification_id": "sha256:" + "6" * 64,
                "category": "parameter_mismatch",
                "diagnostic_note": "Literal v1 generator matrix admits weight 3 logical operator outside S (sha256:66666666).",
                "status": "superseded_by_new_version",
                "author_response": {
                    "responded_at": "2026-12-01T13:00:00Z",
                    "responder": {"name": "A. Researcher", "orcid": "0009-0000-0000-0001"},
                    "verified_author": True,
                    "verification_method": "orcid_oauth",
                    "note": "Entry in v1 had a typographical shift; corrected in v2.",
                    "updated_claim_id": "arxiv:2610.36700v2#table-2-cnr",
                },
            }
        ],
    }
    claim_lit_old = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.36700v1#lit-2024",
        "source": {
            "arxiv": "2610.36700",
            "version": "v1",
            "locator": "Section 3 (2024 entry)",
            "authors": ["A. Researcher"],
            "year": 2024,
        },
        "statement": {
            "kind": "code_construction",
            "linked_cells": ["q2-n7-k1"],
            "parameters": {"q": 2, "n": 7, "k": 1, "d_lower": 3},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "assumptions": [],
                "proves": "Literature-cited 2024 construction for [[7, 1, 3]]_2 awaiting certification.",
            },
            "summary": "Literature-cited 2024 [[7, 1, 3]]_2 entry.",
        },
        "status": "literature-cited",
        "highest_trust_level": "L0",
        "verifications": [],
        "disputes": [],
    }
    claim_lit_new = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.36700v1#lit-2026",
        "source": {
            "arxiv": "2610.36700",
            "version": "v1",
            "locator": "Section 4 (2026 entry)",
            "authors": ["A. Researcher"],
            "year": 2026,
        },
        "statement": {
            "kind": "code_construction",
            "linked_cells": ["q2-n7-k1"],
            "parameters": {"q": 2, "n": 7, "k": 1, "d_lower": 3},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "assumptions": [],
                "proves": "Literature-cited 2026 construction for [[7, 1, 3]]_2 awaiting certification.",
            },
            "summary": "Literature-cited 2026 [[7, 1, 3]]_2 entry.",
        },
        "status": "literature-cited",
        "highest_trust_level": "L0",
        "verifications": [],
        "disputes": [],
    }

    for fname, obj in (
        ("table-1-repro.yaml", claim_repro),
        ("table-2-cnr.yaml", claim_cnr),
        ("lit-2024.yaml", claim_lit_old),
        ("lit-2026.yaml", claim_lit_new),
    ):
        assert validate_record_schema(obj, "claim", fname, schema_bundle) == []
        (paper_dir / fname).write_text(yaml.safe_dump(obj), encoding="utf-8")

    out_dir = tmp_path / "fixture_out"
    build_site(repo, out_dir=out_dir)

    # Policy linter must pass on fixture output too
    assert gate_main(["--root", str(REPO_ROOT), str(out_dir)]) == 0

    grid_q2 = _load_json(out_dir / "api" / "grid-q2.json")
    by_id = {c["cell_id"]: c for c in grid_q2["cells"]}
    assert by_id["q2-n5-k1"]["state"] == "exact"
    assert by_id["q2-n5-k1"]["is_exact_certified"] is True
    assert by_id["q2-n5-k1"]["display_certified"] == "3 L2"
    assert by_id["q2-n7-k1"]["state"] == "gap"
    assert by_id["q2-n7-k1"]["is_exact_certified"] is False
    assert by_id["q2-n7-k1"]["display_certified"] == ""

    exact_html = (out_dir / "cells" / "q2-n5-k1" / "index.html").read_text(encoding="utf-8")
    assert "EXACT d = 3" in exact_html
    assert "L3 Singleton" in exact_html

    claimed_html = (out_dir / "cells" / "q2-n7-k1" / "index.html").read_text(encoding="utf-8")
    assert "UNCERTIFIED (CLAIMED L0 ONLY)" in claimed_html
    assert "EXACT d =" not in claimed_html

    # Literature-cited feed sorts identical (q, n, d) by newest year first (2026 before 2024)
    lit = _load_json(out_dir / "api" / "literature-cited-claims.json")
    assert [c["claim_id"] for c in lit["claims"]] == [
        "arxiv:2610.36700v1#lit-2026",
        "arxiv:2610.36700v1#lit-2024",
    ]

    # Scorecard renders reproduced, could-not-reproduce, factual diagnostic, and author response
    scorecard_html = (out_dir / "papers" / "arxiv" / "2610.36700" / "index.html").read_text(encoding="utf-8")
    assert "REPRODUCED &middot; L1" in scorecard_html
    assert "COULD-NOT-REPRODUCE &middot; L2" in scorecard_html
    assert "Diagnostic (parameter_mismatch" in scorecard_html
    assert "sha256:66666666" in scorecard_html
    assert "Author response (verified via orcid_oauth" in scorecard_html
    assert "arxiv:2610.36700v2#table-2-cnr" in scorecard_html

    # Synthetic arXiv paper scorecard JSON-LD carries https://arxiv.org/abs/... identifier
    art_blocks = _extract_json_ld_blocks(scorecard_html)
    art_by_type = {b["@type"]: b for b in art_blocks if isinstance(b, dict)}
    assert "ScholarlyArticle" in art_by_type
    assert "https://arxiv.org/abs/2610.36700v1" in art_by_type["ScholarlyArticle"]["identifier"]


def test_certify_site_cli_makefile_and_localhost_preview_server(tmp_path: Path) -> None:
    cli_out = tmp_path / "cli_out"
    rc = certify_main(["--root", str(REPO_ROOT), "site", "--out", str(cli_out)])
    assert rc == 0
    assert (cli_out / "index.html").is_file()
    assert (cli_out / "api" / "index.json").is_file()

    # Verify Makefile thin wrapper builds cleanly into an alternate output dir
    make_out = tmp_path / "make_out"
    proc = subprocess.run(
        ["make", "site", f"OUT={make_out}"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    assert _tree_hashes(cli_out) == _tree_hashes(make_out)

    # Smoke-test localhost preview server (ephemeral port, shut down before test ends)
    server = create_preview_server(cli_out, host="127.0.0.1", port=0)
    port = server.server_address[1]
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        base_url = f"http://127.0.0.1:{port}"
        endpoints = [
            ("/", "text/html"),
            ("/q2/index.html", "text/html"),
            ("/q3/index.html", "text/html"),
            ("/q4/index.html", "text/html"),
            ("/q5/index.html", "text/html"),
            ("/q7/index.html", "text/html"),
            ("/q8/index.html", "text/html"),
            ("/q9/index.html", "text/html"),
            ("/q9/n16/k2/", "text/html"),
            ("/q7/n17/k1/", "text/html"),
            ("/q5/n17/k1/", "text/html"),
            ("/q4/n11/k3/", "text/html"),
            ("/q4/n11/k3/index.html", "text/html"),
            ("/cells/q4-n11-k3/index.html", "text/html"),
            ("/highlights/index.html", "text/html"),
            ("/papers/index.html", "text/html"),
            ("/papers/doi/10.5281/zenodo.24603361/index.html", "text/html"),
            ("/llms.txt", "text/plain"),
            ("/robots.txt", "text/plain"),
            ("/sitemap.xml", "application/xml"),
            ("/LICENSE", "text/plain"),
            ("/LICENSE-DATA", "text/plain"),
            ("/api/index.json", "application/json"),
            ("/api/highlights.json", "application/json"),
            ("/api/gaps.json", "application/json"),
            ("/api/literature-cited-claims.json", "application/json"),
            ("/api/cells.csv", "text/csv"),
            ("/api/claims.csv", "text/csv"),
            ("/api/gaps.csv", "text/csv"),
            ("/api/grid-q4.json", "application/json"),
            ("/api/grid-q5.json", "application/json"),
            ("/api/grid-q7.json", "application/json"),
            ("/api/grid-q8.json", "application/json"),
            ("/api/grid-q9.json", "application/json"),
            ("/api/papers/doi/10.5281/zenodo.24603361.json", "application/json"),
            ("/schemas/cell.schema.json", "application/json"),
            ("/assets/style.css", "text/css"),
            ("/assets/app.js", "application/javascript"),
            ("/assets/og-card.svg", "image/svg+xml"),
            ("/assets/og-card.png", "image/png"),
        ]
        for path, expected_ct in endpoints:
            with urlopen(base_url + path, timeout=5) as resp:
                assert resp.status == 200, f"GET {path} returned {resp.status}"
                ct = resp.headers.get("Content-Type", "")
                assert expected_ct in ct, f"GET {path} Content-Type={ct!r}, expected {expected_ct!r}"
                body = resp.read()
                assert len(body) > 0
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=5)


def _extract_json_ld_blocks(html_text: str) -> list[dict | list]:
    pattern = re.compile(
        r'<script\s+type="application/ld\+json">\s*(.*?)\s*</script>',
        re.DOTALL,
    )
    blocks: list[dict | list] = []
    for match in pattern.finditer(html_text):
        parsed = json.loads(match.group(1))
        assert isinstance(parsed, (dict, list))
        blocks.append(parsed)
    return blocks


def _extract_meta(html_text: str, attr_name: str, key: str) -> str | None:
    pattern = re.compile(
        rf'<meta\s+{attr_name}="{re.escape(key)}"\s+content="([^"]*)"',
        re.IGNORECASE,
    )
    m = pattern.search(html_text)
    return m.group(1) if m else None


def _extract_canonical(html_text: str) -> str | None:
    m = re.search(r'<link\s+rel="canonical"\s+href="([^"]*)"', html_text, re.IGNORECASE)
    return m.group(1) if m else None


def _extract_title(html_text: str) -> str | None:
    m = re.search(r"<title>(.*?)</title>", html_text, re.DOTALL | re.IGNORECASE)
    return m.group(1) if m else None


def test_configurable_base_url_normalization_placeholder_and_override(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    built_repo_site_bundle: tuple[Path, Any],
    site_dataset: Any,
) -> None:
    import certbounds.site.config as site_config_mod
    from certbounds.site.render import _serialize_json_ld

    assert DEFAULT_SITE_BASE_URL == "https://brsanch.github.io/certbounds/"
    assert DEFAULT_SITE_BASE_URL_IS_PLACEHOLDER is False

    default_cfg = SiteConfig()
    assert default_cfg.base_url == "https://brsanch.github.io/certbounds/"
    assert default_cfg.is_placeholder_base_url is False
    assert default_cfg.abs_url("") == "https://brsanch.github.io/certbounds/"
    assert default_cfg.abs_url("/q4/") == "https://brsanch.github.io/certbounds/q4/"
    assert default_cfg.abs_url("//q4//n11/k3/") == "https://brsanch.github.io/certbounds/q4/n11/k3/"

    # Direct SiteConfig(base_url=...) derives is_placeholder_base_url=False for non-placeholder URLs
    custom_cfg = SiteConfig(base_url="https://custom.example.org/cb")
    assert custom_cfg.base_url == "https://custom.example.org/cb/"
    assert custom_cfg.is_placeholder_base_url is False

    # Setting DEFAULT_SITE_BASE_URL_IS_PLACEHOLDER to True marks the default URL as a placeholder again
    monkeypatch.setattr(site_config_mod, "DEFAULT_SITE_BASE_URL_IS_PLACEHOLDER", True)
    assert site_config_mod.make_site_config(DEFAULT_SITE_BASE_URL).is_placeholder_base_url is True
    monkeypatch.undo()

    # Script-tag breakout safety in JSON-LD serializer
    script_html = _serialize_json_ld({"name": "Test </script><!-- comment --> value"})
    assert "</script>" in script_html
    assert script_html.count("</script>") == 1
    assert "<!--" not in script_html
    parsed_blocks = _extract_json_ld_blocks(script_html)
    assert parsed_blocks == [{"name": "Test </script><!-- comment --> value"}]

    assert normalize_base_url("https://example.org/cb") == "https://example.org/cb/"
    assert normalize_base_url("https://example.org/cb///") == "https://example.org/cb/"
    assert normalize_base_url("https://example.org") == "https://example.org/"
    with pytest.raises(ValueError):
        normalize_base_url("ftp://example.org/")
    with pytest.raises(ValueError):
        normalize_base_url("/relative/path/")
    with pytest.raises(ValueError):
        normalize_base_url("https://example.org/cb?x=1")
    with pytest.raises(ValueError):
        normalize_base_url("https://example.org/a\nb")
    with pytest.raises(ValueError):
        normalize_base_url("https://example.org/a b")

    # Default build uses the public Pages base URL
    out_default, res_default = built_repo_site_bundle
    assert res_default.site_base_url == "https://brsanch.github.io/certbounds/"
    assert res_default.site_base_url_is_placeholder is False
    assert "Sitemap: https://brsanch.github.io/certbounds/sitemap.xml" in (
        out_default / "robots.txt"
    ).read_text(encoding="utf-8")

    # Custom base URL without trailing slash propagates cleanly across canonical, OG, JSON-LD, sitemap, robots
    custom_base = "https://bounds.example.org/table"
    out_custom = tmp_path / "custom_site"
    res_custom = build_site(
        REPO_ROOT, out_dir=out_custom, base_url=custom_base, dataset=site_dataset, validate=False
    )
    assert res_custom.site_base_url == "https://bounds.example.org/table/"
    assert res_custom.site_base_url_is_placeholder is False

    robots = (out_custom / "robots.txt").read_text(encoding="utf-8")
    assert "User-agent: *" in robots
    assert "Allow: /" in robots
    assert "Sitemap: https://bounds.example.org/table/sitemap.xml" in robots
    assert "brsanch.github.io" not in robots

    sitemap_text = (out_custom / "sitemap.xml").read_text(encoding="utf-8")
    locs = _all_sitemap_locs(out_custom)
    assert locs
    assert all(loc.startswith("https://bounds.example.org/table/") for loc in locs)
    assert all("//" not in loc.removeprefix("https://") for loc in locs)
    assert "https://bounds.example.org/table/" in locs
    assert "https://bounds.example.org/table/q4/n11/k3/" in locs
    assert "https://bounds.example.org/table/papers/doi/10.5281/zenodo.24613225/" in locs
    assert "brsanch.github.io" not in sitemap_text

    home_html = (out_custom / "index.html").read_text(encoding="utf-8")
    assert _extract_canonical(home_html) == "https://bounds.example.org/table/"
    assert _extract_meta(home_html, "property", "og:url") == "https://bounds.example.org/table/"
    assert _extract_meta(home_html, "property", "og:image") == "https://bounds.example.org/table/assets/og-card.png"
    assert _extract_meta(home_html, "name", "twitter:image") == "https://bounds.example.org/table/assets/og-card.png"
    assert _extract_meta(home_html, "name", "twitter:image:alt")
    home_ld = _extract_json_ld_blocks(home_html)[0]
    assert isinstance(home_ld, dict)
    assert home_ld["url"] == "https://bounds.example.org/table/"
    assert home_ld["@id"] == "https://bounds.example.org/table/"
    assert all(
        d["contentUrl"].startswith("https://bounds.example.org/table/")
        for d in home_ld["distribution"]
    )

    cell_pretty = (out_custom / "q4" / "n11" / "k3" / "index.html").read_text(encoding="utf-8")
    cell_legacy = (out_custom / "cells" / "q4-n11-k3" / "index.html").read_text(encoding="utf-8")
    assert _extract_canonical(cell_pretty) == "https://bounds.example.org/table/q4/n11/k3/"
    assert _extract_canonical(cell_legacy) == "https://bounds.example.org/table/q4/n11/k3/"

    # CLI --base-url flag matches build_site(..., base_url=...)
    cli_custom = tmp_path / "cli_custom"
    rc = certify_main(
        ["--root", str(REPO_ROOT), "site", "--out", str(cli_custom), "--base-url", custom_base]
    )
    assert rc == 0
    assert _tree_hashes(cli_custom) == _tree_hashes(out_custom)


def test_seo_meta_og_twitter_card_json_ld_sitemap_and_robots(built_repo_site: Path) -> None:
    out_dir = built_repo_site

    # Preview image exists, starts with PNG magic bytes, and has 1200x630 IHDR dimensions
    png_bytes = (out_dir / "assets" / "og-card.png").read_bytes()
    assert png_bytes.startswith(b"\x89PNG\r\n\x1a\n")
    assert png_bytes[12:16] == b"IHDR"
    png_w, png_h = struct.unpack(">II", png_bytes[16:24])
    assert (png_w, png_h) == (1200, 630)
    assert len(png_bytes) > 1000
    assert (out_dir / "assets" / "og-card.svg").is_file()

    # Sitemap XML well-formed, sorted, canonical, omits legacy /cells/
    sitemap_xml = (out_dir / "sitemap.xml").read_text(encoding="utf-8")
    locs = _all_sitemap_locs(out_dir)
    assert len(locs) == len(set(locs))
    assert "https://brsanch.github.io/certbounds/" in locs
    for q in V1_Q_VALUES:
        assert f"https://brsanch.github.io/certbounds/q{q}/" in locs
    assert "https://brsanch.github.io/certbounds/q4/n11/k3/" in locs
    assert "https://brsanch.github.io/certbounds/q3/n6/k0/" in locs
    assert "https://brsanch.github.io/certbounds/papers/" in locs
    assert "https://brsanch.github.io/certbounds/papers/doi/10.5281/zenodo.24603361/" in locs
    assert "https://brsanch.github.io/certbounds/papers/doi/10.5281/zenodo.24613225/" in locs
    assert all("/cells/" not in loc for loc in locs)

    # Robots.txt well-formed
    robots_txt = (out_dir / "robots.txt").read_text(encoding="utf-8")
    assert "User-agent: *" in robots_txt
    assert "Allow: /" in robots_txt
    assert "Sitemap: https://brsanch.github.io/certbounds/sitemap.xml" in robots_txt

    # Every HTML page has unique title/desc (for canonical pages), canonical, OG, Twitter, valid policy-clean JSON-LD
    shipped_hashes = load_venue_hashes(REPO_ROOT / "checkers" / "venue_hashes.txt")
    html_files = sorted(out_dir.rglob("*.html"))
    assert len(html_files) >= 60

    canonical_titles: dict[str, str] = {}
    canonical_descs: dict[str, str] = {}
    all_ld_types: set[str] = set()

    for html_path in html_files:
        rel = html_path.relative_to(out_dir).as_posix()
        text = html_path.read_text(encoding="utf-8")
        title = _extract_title(text)
        desc = _extract_meta(text, "name", "description")
        canonical = _extract_canonical(text)
        assert title and len(title) > 10, f"Missing/short <title> in {rel}"
        assert desc and len(desc) > 20, f"Missing/short description in {rel}"
        assert canonical and canonical.startswith(DEFAULT_SITE_BASE_URL), f"Bad canonical in {rel}"
        assert "//" not in canonical.removeprefix("https://"), f"Double slash in canonical of {rel}: {canonical}"

        # Open Graph & Twitter card meta
        assert _extract_meta(text, "property", "og:title") == title
        assert _extract_meta(text, "property", "og:description") == desc
        assert _extract_meta(text, "property", "og:type") in {"website", "article"}
        assert _extract_meta(text, "property", "og:url") == canonical
        assert _extract_meta(text, "property", "og:image") == f"{DEFAULT_SITE_BASE_URL}assets/og-card.png"
        assert _extract_meta(text, "property", "og:image:alt")
        assert _extract_meta(text, "name", "twitter:card") == "summary_large_image"
        assert _extract_meta(text, "name", "twitter:title") == title
        assert _extract_meta(text, "name", "twitter:description") == desc
        assert _extract_meta(text, "name", "twitter:image") == f"{DEFAULT_SITE_BASE_URL}assets/og-card.png"
        assert _extract_meta(text, "name", "twitter:image:alt")

        if not rel.startswith("cells/"):
            assert title not in canonical_titles.values(), f"Duplicate title on canonical page {rel}: {title}"
            assert desc not in canonical_descs.values(), f"Duplicate description on canonical page {rel}: {desc}"
            canonical_titles[rel] = title
            canonical_descs[rel] = desc

        blocks = _extract_json_ld_blocks(text)
        assert blocks, f"Expected JSON-LD block in {rel}"
        for blk in blocks:
            objs = blk if isinstance(blk, list) else [blk]
            for obj in objs:
                assert obj["@context"] == "https://schema.org"
                assert isinstance(obj.get("@type"), str) and obj["@type"]
                all_ld_types.add(obj["@type"])
                if obj["@type"] == "Dataset":
                    assert obj["license"] == DEFAULT_DATA_LICENSE_URL
                    assert obj["creator"]["name"] == "Bryan Sanchez"
                    assert obj["creator"]["identifier"] == "https://orcid.org/0009-0000-6080-5407"
                # Focused venue-free policy assertion on every JSON-LD object
                ld_diags = lint_record_policy(obj, display_path=f"{rel}#json-ld", venue_hashes=shipped_hashes)
                assert ld_diags == [], [d.format() for d in ld_diags]

    assert {"Dataset", "ScholarlyArticle"}.issubset(all_ld_types)

    # Check home Dataset JSON-LD specifics
    home_ld = _extract_json_ld_blocks((out_dir / "index.html").read_text(encoding="utf-8"))[0]
    assert isinstance(home_ld, dict)
    assert home_ld["@type"] == "Dataset"
    for kw in SITE_KEYWORDS:
        assert kw in home_ld["keywords"]
    assert "isBasedOn" not in home_ld and "creditText" not in home_ld
    dist_urls = {d["contentUrl"] for d in home_ld["distribution"]}
    assert f"{DEFAULT_SITE_BASE_URL}api/index.json" in dist_urls
    assert f"{DEFAULT_SITE_BASE_URL}api/cells.csv" in dist_urls
    assert f"{DEFAULT_SITE_BASE_URL}api/claims.csv" in dist_urls
    assert f"{DEFAULT_SITE_BASE_URL}api/gaps.csv" in dist_urls
    assert f"{DEFAULT_SITE_BASE_URL}api/left-to-certify.csv" in dist_urls

    # Check honest cell JSON-LD on q4-n11-k3 (L2 lower + L3 Singleton upper -> Exact) and q3-n6-k0 (Exact L2)
    cell_11_3_html = (out_dir / "q4" / "n11" / "k3" / "index.html").read_text(encoding="utf-8")
    title_11_3 = (_extract_title(cell_11_3_html) or "").lower()
    assert "upper uncertified" not in title_11_3
    assert "exact" in title_11_3
    assert "best known distance: 5" in title_11_3
    cell_11_3_ld = _extract_json_ld_blocks(cell_11_3_html)[0]
    assert isinstance(cell_11_3_ld, dict)
    assert cell_11_3_ld["@type"] == "Dataset"
    assert cell_11_3_ld["url"] == f"{DEFAULT_SITE_BASE_URL}q4/n11/k3/"
    assert not any("codetables.de/QECC.php" in identifier for identifier in cell_11_3_ld["identifier"])
    vm_11_3 = {item["name"]: item["value"] for item in cell_11_3_ld["variableMeasured"]}
    assert (vm_11_3["q"], vm_11_3["n"], vm_11_3["k"]) == (4, 11, 3)
    assert vm_11_3["certified_d_lower"] == 5
    assert vm_11_3["certified_d_upper"] == 5
    assert vm_11_3["is_exact_certified"] is True

    cell_6_0_ld = _extract_json_ld_blocks(
        (out_dir / "q3" / "n6" / "k0" / "index.html").read_text(encoding="utf-8")
    )[0]
    assert isinstance(cell_6_0_ld, dict)
    vm_6_0 = {item["name"]: item["value"] for item in cell_6_0_ld["variableMeasured"]}
    assert (vm_6_0["q"], vm_6_0["n"], vm_6_0["k"]) == (3, 6, 0)
    assert vm_6_0["certified_d_lower"] == 4
    assert vm_6_0["certified_d_upper"] == 4
    assert vm_6_0["is_exact_certified"] is True

    # q4-n12-k4 has a pure additive construction meeting Singleton
    cell_12_4_html = (out_dir / "q4" / "n12" / "k4" / "index.html").read_text(encoding="utf-8")
    cell_12_4_desc = _extract_meta(cell_12_4_html, "name", "description") or ""
    assert "official record uncertified (no L2/L3 certificate)" not in cell_12_4_desc
    assert "official record claimed" not in cell_12_4_desc
    assert "official record exact L2 d = 5" in cell_12_4_desc

    # An L0 claim is never called an official record. Check q3-n11-k0's certified interval description.
    cell_14_0_html = (out_dir / "q3" / "n11" / "k0" / "index.html").read_text(encoding="utf-8")
    cell_14_0_desc = _extract_meta(cell_14_0_html, "name", "description") or ""
    assert "official record exact L2 d = 5" in cell_14_0_desc
    assert "official record claimed" not in cell_14_0_desc

    # Propagation parent link in a derived cell page uses pretty URL (not legacy /cells/)
    cell_12_3_html = (out_dir / "q4" / "n12" / "k3" / "index.html").read_text(encoding="utf-8")
    assert 'href="../../../q4/n11/k3/"' in cell_12_3_html
    assert 'href="../../../cells/q4-n11-k3/' not in cell_12_3_html

    # Check paper scorecard ScholarlyArticle JSON-LD carries Zenodo DOIs and no venues
    for doi in ("10.5281/zenodo.24603361", "10.5281/zenodo.24613225"):
        paper_html = (out_dir / "papers" / "doi" / doi / "index.html").read_text(encoding="utf-8")
        assert f"doi:{doi}" in (_extract_title(paper_html) or "")
        blocks = _extract_json_ld_blocks(paper_html)
        by_type = {b["@type"]: b for b in blocks if isinstance(b, dict)}
        assert "ScholarlyArticle" in by_type
        assert "Dataset" in by_type
        art = by_type["ScholarlyArticle"]
        assert f"https://doi.org/{doi}" in art["identifier"]
        assert art["author"] and art["author"][0]["name"] == "Bryan Sanchez"
        assert art["datePublished"] == "2026"
        assert art["url"] == f"{DEFAULT_SITE_BASE_URL}papers/doi/{doi}/"


def test_pretty_cell_urls_legacy_compatibility_and_csv_exports(built_repo_site: Path) -> None:
    out_dir = built_repo_site

    # Pretty URLs exist for every seeded cell alongside legacy /cells/<id>/ copies
    legacy_pages = sorted((out_dir / "cells").glob("*/index.html"))
    for legacy_path in legacy_pages:
        cell_id = legacy_path.parent.name
        m = re.fullmatch(r"q(\d+)-n(\d+)-k(\d+)", cell_id)
        assert m is not None
        q_i, n_i, k_i = int(m.group(1)), int(m.group(2)), int(m.group(3))
        pretty_path = out_dir / cell_pretty_relpath(q_i, n_i, k_i)
        assert pretty_path.is_file(), f"Missing pretty page for {cell_id}: {pretty_path}"
        expected_canon = f"{DEFAULT_SITE_BASE_URL}q{q_i}/n{n_i}/k{k_i}/"
        assert _extract_canonical(pretty_path.read_text(encoding="utf-8")) == expected_canon
        assert _extract_canonical(legacy_path.read_text(encoding="utf-8")) == expected_canon

    # Internal links in grid HTML and app.js prefer pretty URLs
    q4_html = (out_dir / "q4" / "index.html").read_text(encoding="utf-8")
    assert 'href="../q4/n11/k3/"' in q4_html
    assert 'href="../cells/q4-n11-k3/' not in q4_html
    app_js = (out_dir / "assets" / "app.js").read_text(encoding="utf-8")
    assert "cellPageHref" in app_js
    assert 'entry.cell_html_url' in app_js

    # JSON feeds advertise pretty cell_html_url + legacy fallback and CSV endpoints
    idx = _load_json(out_dir / "api" / "index.json")
    assert idx["endpoints"]["cells_csv"] == "/api/cells.csv"
    assert idx["endpoints"]["claims_csv"] == "/api/claims.csv"
    assert idx["endpoints"]["gaps_csv"] == "/api/gaps.csv"
    assert idx["endpoints"]["left_to_certify_csv"] == "/api/left-to-certify.csv"
    assert idx["endpoints"]["sitemap_xml"] == "/sitemap.xml"
    assert idx["endpoints"]["robots_txt"] == "/robots.txt"

    gaps_json = _load_json(out_dir / "api" / "gaps.json")
    by_gap_id = {g["cell_id"]: g for g in gaps_json["gaps"]}
    assert "q3-n11-k2" not in by_gap_id
    assert "q4-n7-k1" not in by_gap_id
    grid_q3 = _load_json(out_dir / "api" / "grid-q3.json")
    resolved = next(c for c in grid_q3["cells"] if c["cell_id"] == "q3-n11-k2")
    assert resolved["cell_html_url"] == cell_pretty_url_path(3, 11, 2)
    assert resolved["cell_html_url_legacy"] == "/cells/q3-n11-k2/index.html"

    grid_q4 = _load_json(out_dir / "api" / "grid-q4.json")
    q4_cells = {c["cell_id"]: c for c in grid_q4["cells"]}
    assert q4_cells["q4-n7-k1"]["cell_html_url"] == cell_pretty_url_path(4, 7, 1)
    assert q4_cells["q4-n7-k1"]["cell_html_url_legacy"] == "/cells/q4-n7-k1/index.html"
    assert q4_cells["q4-n11-k3"]["cell_html_url"] == "/q4/n11/k3/"
    assert q4_cells["q4-n11-k3"]["cell_html_url_legacy"] == "/cells/q4-n11-k3/index.html"

    # CSV exports: stable headers, UTF-8, deterministic order, honest seed values
    cells_rows = list(csv.reader(io.StringIO((out_dir / "api" / "cells.csv").read_text(encoding="utf-8"))))
    assert tuple(cells_rows[0]) == CELLS_CSV_COLUMNS
    cells_dicts = [dict(zip(cells_rows[0], row)) for row in cells_rows[1:]]
    assert len(cells_dicts) == idx["totals"]["v1_grid_slots_total"] == (
        EXPECTED_GRID_SLOTS_PER_Q * len(V1_Q_VALUES)
    )
    cells_by_id = {r["cell_id"]: r for r in cells_dicts}
    assert [(int(r["q"]), int(r["n"]), int(r["k"])) for r in cells_dicts] == sorted(
        (int(r["q"]), int(r["n"]), int(r["k"])) for r in cells_dicts
    )
    assert cells_by_id["q4-n11-k3"]["certified_d_lower"] == "5"
    assert cells_by_id["q4-n11-k3"]["certified_d_upper"] == "5"
    assert cells_by_id["q4-n11-k3"]["is_exact_certified"] == "true"
    assert cells_by_id["q4-n11-k3"]["cell_html_url"] == "/q4/n11/k3/"
    assert cells_by_id["q3-n6-k0"]["certified_d_lower"] == "4"
    assert cells_by_id["q3-n6-k0"]["certified_d_upper"] == "4"
    assert cells_by_id["q3-n6-k0"]["is_exact_certified"] == "true"
    assert cells_by_id["q4-n12-k4"]["certified_d_lower"] == "5"
    assert cells_by_id["q4-n12-k4"]["certified_d_upper"] == "5"

    claims_rows = list(csv.reader(io.StringIO((out_dir / "api" / "claims.csv").read_text(encoding="utf-8"))))
    assert tuple(claims_rows[0]) == CLAIMS_CSV_COLUMNS
    claims_dicts = [dict(zip(claims_rows[0], row)) for row in claims_rows[1:]]
    assert len(claims_dicts) == idx["totals"]["claims_total"]
    assert [(r["paper_key"], r["claim_id"]) for r in claims_dicts] == sorted(
        (r["paper_key"], r["claim_id"]) for r in claims_dicts
    )
    claim_ids = {r["claim_id"] for r in claims_dicts}
    assert "doi:10.5281/zenodo.24613225#thm-1-non-grs-11-3-5" in claim_ids
    assert "doi:10.5281/zenodo.24603361#thm-3-graph-states-15-0-7" in claim_ids

    gaps_rows = list(csv.reader(io.StringIO((out_dir / "api" / "gaps.csv").read_text(encoding="utf-8"))))
    assert tuple(gaps_rows[0]) == GAPS_CSV_COLUMNS
    gaps_dicts = [dict(zip(gaps_rows[0], row)) for row in gaps_rows[1:]]
    assert [r["cell_id"] for r in gaps_dicts] == [g["cell_id"] for g in gaps_json["gaps"]]


def test_repo_metadata_keywords_and_launch_checklist_present() -> None:
    expected_keywords = {
        "quantum codes",
        "stabilizer codes",
        "qudit",
        "minimum distance bounds",
        "Lean",
        "SAT/LRAT",
    }

    cff = yaml.safe_load((REPO_ROOT / "CITATION.cff").read_text(encoding="utf-8"))
    assert cff["cff-version"] == "1.2.0"
    assert cff["authors"][0]["orcid"] == "https://orcid.org/0009-0000-6080-5407"
    assert expected_keywords.issubset(set(cff.get("keywords", [])))

    pyproj = tomllib.loads((REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    assert expected_keywords.issubset(set(pyproj["project"].get("keywords", [])))

    readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
    first_para = readme.split("\n\n", 2)[1]
    for kw in ("quantum codes", "stabilizer codes", "qudit", "minimum distance bounds", "Lean", "SAT/LRAT"):
        assert kw.lower() in first_para.lower(), f"Missing keyword {kw!r} in README first paragraph"

    checklist = (REPO_ROOT / "docs" / "LAUNCH_CHECKLIST.md").read_text(encoding="utf-8")
    assert "APPROVED AND BEING EXECUTED" in checklist
    assert "Not approved" in checklist
    assert "private" in checklist.lower()
    assert "https://brsanch.github.io/certbounds/" in checklist
    assert "@Branchez7" in checklist
    assert "Software Heritage" in checklist
    assert "Zenodo" in checklist
    assert "Google Search Console" in checklist
    assert "Bing Webmaster Tools" in checklist

    import json as _json

    zen = _json.loads((REPO_ROOT / ".zenodo.json").read_text(encoding="utf-8"))
    assert zen["license"] == "CC-BY-4.0"
    assert zen["creators"][0]["orcid"] == "0009-0000-6080-5407"
    assert cff["url"] == "https://brsanch.github.io/certbounds/"
    assert cff["version"] == "1.1.0"
    assert cff["doi"] == "10.5281/zenodo.24740076"
    ids = {(i.get("description"), i.get("value")) for i in cff.get("identifiers", [])}
    assert ("The concept DOI for all versions", "10.5281/zenodo.24740076") in ids
    assert ("The version DOI for v1.1.0", "10.5281/zenodo.25200278") in ids
    assert "https://doi.org/10.5281/zenodo.24740076" in readme
    assert "https://doi.org/10.5281/zenodo.25200278" in readme

    pages = yaml.safe_load((REPO_ROOT / ".github" / "workflows" / "pages.yml").read_text(encoding="utf-8"))
    assert pages[True]["workflow_run"]["workflows"] == ["Verify PR and Main"]
    assert pages["permissions"] == {"contents": "read"}


def _walk_json_ld(node: Any, path: str = "$") -> Iterable[tuple[str, dict[str, Any]]]:
    if isinstance(node, dict):
        yield path, node
        for key, value in node.items():
            yield from _walk_json_ld(value, f"{path}.{key}")
    elif isinstance(node, list):
        for index, value in enumerate(node):
            yield from _walk_json_ld(value, f"{path}[{index}]")


def test_every_dataset_json_ld_node_has_name_description_and_license(built_repo_site: Path) -> None:
    """Search Console checks every node typed Dataset, including nested isPartOf/hasPart refs."""
    out_dir = built_repo_site
    cc_by_4 = "https://creativecommons.org/licenses/by/4.0/"
    dataset_nodes = 0
    nested_nodes = 0
    problems: list[str] = []
    descriptions_by_id: dict[str, dict[str, list[str]]] = {}
    for html_path in sorted(out_dir.rglob("*.html")):
        for block in _extract_json_ld_blocks(html_path.read_text(encoding="utf-8")):
            for path, node in _walk_json_ld(block):
                node_type = node.get("@type")
                types = node_type if isinstance(node_type, list) else [node_type]
                if "Dataset" not in types:
                    continue
                dataset_nodes += 1
                if path != "$":
                    nested_nodes += 1
                for key in ("name", "description", "license"):
                    value = node.get(key)
                    if not (isinstance(value, str) and value.strip()):
                        problems.append(f"{html_path.relative_to(out_dir)} {path}: missing {key}")
                if node.get("license") != cc_by_4:
                    problems.append(
                        f"{html_path.relative_to(out_dir)} {path}: license {node.get('license')!r}"
                    )
                node_id = node.get("@id")
                if isinstance(node_id, str):
                    descriptions_by_id.setdefault(node_id, {}).setdefault(
                        str(node.get("description")), []
                    ).append(f"{html_path.relative_to(out_dir)} {path}")
    # Nodes that share an @id describe the same Dataset, so they must carry one description.
    for node_id, by_desc in sorted(descriptions_by_id.items()):
        if len(by_desc) > 1:
            problems.append(f"{node_id}: {len(by_desc)} different descriptions across nodes")
    assert not problems, "\n".join(problems[:20])
    assert dataset_nodes > 0
    assert nested_nodes > 0, "expected nested Dataset references (isPartOf/hasPart) in the site"


def test_public_proves_text_uses_qubit_at_q2() -> None:
    from certbounds.site.data import local_system_word, public_proves_text

    assert local_system_word(2) == "qubit"
    assert local_system_word(2, plural=True) == "qubits"
    assert local_system_word(4) == "qudit"
    assert local_system_word(4, plural=True) == "qudits"
    assert local_system_word(3) == "qudit"
    src = (
        "Trivial [[30, 29, 1]]_2 code: stabilizer generated by a single weight-1 Pauli Z on qudit 1. "
        "Every nonzero Pauli operator has qudit weight at least 1."
    )
    q2 = public_proves_text(src, 2)
    assert "on qubit 1" in q2
    assert "qubit weight" in q2
    assert "qudit" not in q2
    assert public_proves_text(src, 4) == src
    assert public_proves_text(src, None) == src


def test_lean_decl_is_redundant_when_verification_id_names_the_same_symbol() -> None:
    from certbounds.site.render import lean_decl_is_redundant

    decl = "CertBounds.Cells.q2_n30_k29_d_upper"
    assert lean_decl_is_redundant(f"lean:{decl}", decl)
    assert lean_decl_is_redundant(decl, decl)
    assert not lean_decl_is_redundant("sha256:c4d831b7c65e4699bf3ad7691ddd2067777eb5b5ac006927b72257ec2600edad", decl)
    assert not lean_decl_is_redundant("lean:CertBounds.Cells.q2_n30_k29_d_lower", decl)


def test_highlights_page_homepage_summary_and_zenodo_findability(built_repo_site: Path) -> None:
    """Homepage, /highlights/, /api/highlights.json, README, and .zenodo.json expose key parameters."""
    out_dir = built_repo_site

    idx = _load_json(out_dir / "api" / "index.json")
    assert idx["endpoints"]["highlights"] == "/highlights/"
    assert idx["endpoints"]["highlights_json"] == "/api/highlights.json"

    hl_json = _load_json(out_dir / "api" / "highlights.json")
    assert hl_json["schema_version"] == "1.2"
    assert hl_json["totals"]["cells_total"] == idx["totals"]["cells_in_v1_grid"]
    assert hl_json["totals"]["cells_total"] == sum(q["cells_total"] for q in hl_json["by_q"])
    assert hl_json["totals"]["cells_exact_certified"] == sum(q["exact_certified"] for q in hl_json["by_q"])
    obs_by_id = {g["profile_id"]: g for g in hl_json["obstruction_groups"]}
    for name, total, closed in (
        ("binary_cubic", 7, 5), ("ternary_rank7", 7, 7), ("ternary_rank11", 2, 2),
    ):
        group = obs_by_id[name + "_v1"]
        assert (group["count"], group["exact_count"]) == (total, closed)
        assert group["doc_relpath"] == f"docs/design/{name}.md"
    rank13 = obs_by_id["ternary_rank13_v1"]
    assert (rank13["count"], rank13["exact_count"]) == (9, 2)
    assert rank13["doc_relpath"] == "docs/design/ternary_rank13.md"
    assert {e["cell_id"] for e in rank13["entries"]} == {
        f"q3-n{n}-k{n-13}" for n in (14, 16, *range(18, 25))
    }
    phase = obs_by_id["binary_singleton_phase_v1"]
    assert (phase["count"], phase["exact_count"]) == (1, 1)
    assert phase["doc_relpath"] == "docs/design/binary_singleton_phase.md"
    assert phase["entries"][0]["parameter"] == "[[21, 7, 5]]_2"
    assert phase["entries"][0]["distance_mode"] == "degenerate"
    split = obs_by_id["binary_projection_split_v1"]
    assert (split["count"], split["exact_count"]) == (1, 1)
    assert split["doc_relpath"] == "docs/design/binary_projection_split.md"
    assert split["entries"][0]["parameter"] == "[[23, 9, 5]]_2"
    assert split["entries"][0]["distance_mode"] == "degenerate"
    spectrum = obs_by_id["ququart_additive_spectrum_v1"]
    assert spectrum["doc_relpath"] == "docs/design/ququart_spectrum.md"
    assert spectrum["is_subfamily"] is False
    assert (spectrum["count"], spectrum["exact_count"]) == (27, 17)
    spectrum_by_id = {e["cell_id"]: e for e in spectrum["entries"]}
    assert len(spectrum_by_id) == 27
    for entry in spectrum_by_id.values():
        assert (entry["q"], entry["code_family"], entry["trust_level"]) == (4, "additive_stabilizer", "L2")
        assert entry["distance_mode"] == ("pure" if entry["k"] == 0 else "degenerate")
        assert 2 * entry["d_upper"] == entry["n"] - entry["k"]
    assert spectrum_by_id["q4-n10-k2"]["parameter"] == "[[10, 2, 4]]_4"
    assert spectrum_by_id["q4-n14-k0"]["parameter"] == "[[14, 0, 7]]_4"
    assert spectrum_by_id["q4-n16-k2"]["parameter"] == "[[16, 2, 7]]_4"
    assert "ququart_binary_arc_v1" in obs_by_id
    arc_group = obs_by_id["ququart_binary_arc_v1"]
    assert arc_group["count"] >= 13
    assert 7 <= arc_group["exact_count"] <= arc_group["count"]
    arc_ids = {e["cell_id"] for e in arc_group["entries"]}
    assert {"q4-n18-k10", "q4-n21-k7", "q4-n26-k4"}.issubset(arc_ids)
    assert "ququart_short_projection_v1" in obs_by_id
    assert {e["cell_id"] for e in obs_by_id["ququart_short_projection_v1"]["entries"]} >= {"q4-n7-k1", "q4-n8-k0"}
    assert "ternary_three_site_shortening_v1" in obs_by_id
    assert "ternary_coupled_planes_v1" in obs_by_id

    sub_by_id = {g["profile_id"]: g for g in hl_json["subfamily_groups"]}
    assert "ququart_linear_arcs_v1" in sub_by_id
    lin_group = sub_by_id["ququart_linear_arcs_v1"]
    assert lin_group["count"] >= 19
    assert "exact_count" not in lin_group
    lin_by_id = {e["cell_id"]: e for e in lin_group["entries"]}
    assert "q4-n12-k4" in lin_by_id
    # Even when the additive cell closes, the linear exclusion is a one-sided bound.
    assert lin_by_id["q4-n10-k2"]["is_exact_certified"] is False
    # Subfamily upper entries must never inherit a conflicting additive d_lower or exact flag
    assert lin_by_id["q4-n12-k4"]["d_lower"] is None
    assert lin_by_id["q4-n12-k4"]["d_upper"] == 4
    assert lin_by_id["q4-n12-k4"]["is_exact_certified"] is False

    # Sitemap includes canonical /highlights/ URL
    assert f"{DEFAULT_SITE_BASE_URL}highlights/" in _all_sitemap_locs(out_dir)

    # Homepage renders crawlable highlights below the interactive grid and exposes exact parameters
    home_html = (out_dir / "index.html").read_text(encoding="utf-8")
    assert home_html.index('id="dx-grid"') < home_html.index('id="registry-highlights"')
    assert 'href="highlights/index.html"' in home_html
    assert 'href="https://brsanch.github.io/publications/">Related preprints by Bryan Sanchez</a>' in home_html
    for param, rel_href in (
        ("[[10, 2, 4]]_4", 'href="q4/n10/k2/"'),
        ("[[18, 10, 4]]_4", 'href="q4/n18/k10/"'),
        ("[[21, 7, 7]]_4", 'href="q4/n21/k7/"'),
        ("[[11, 2, 4]]_3", 'href="q3/n11/k2/"'),
        ("[[11, 0, 5]]_3", 'href="q3/n11/k0/"'),
        ("[[15, 0, 7]]_3", 'href="q3/n15/k0/"'),
        ("[[27, 15, 4]]_2", 'href="q2/n27/k15/"'),
    ):
        assert param in home_html, f"Missing {param} on homepage"
        assert rel_href in home_html, f"Missing {rel_href} on homepage"

    # Dedicated /highlights/ page lists obstructions, scoped subfamilies, and direct exact witnesses
    hl_html = (out_dir / "highlights" / "index.html").read_text(encoding="utf-8")
    assert _extract_canonical(hl_html) == f"{DEFAULT_SITE_BASE_URL}highlights/"
    for token in (
        "ququart_additive_spectrum_v1",
        'blob/main/docs/design/ququart_spectrum.md"',
        "[[10, 2, 4]]_4",
        'href="../q4/n10/k2/"',
        "ququart_binary_arc_v1",
        "ququart_linear_arcs_v1",
        "[[18, 10, 4]]_4",
        "[[21, 7, 7]]_4",
        "[[11, 3, 5]]_4",
        "[[30, 18, 6]]_4",
        "[[11, 2, 4]]_3",
        "[[15, 0, 7]]_3",
        'href="../q4/n18/k10/"',
        'href="../q4/n11/k3/"',
    ):
        assert token in hl_html, f"Missing {token!r} in highlights/index.html"

    # README.md and .zenodo.json expose the verified headline parameters without venue/catalog leaks
    readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
    assert "https://brsanch.github.io/certbounds/highlights/" in readme
    for param in ("[[18, 10, 4]]_4", "[[21, 7, 7]]_4", "[[11, 2, 4]]_3", "[[15, 0, 7]]_3"):
        assert param in readme, f"Missing {param} in README.md"

    zen = _load_json(REPO_ROOT / ".zenodo.json")
    exact_total = hl_json["totals"]["cells_exact_certified"]
    assert exact_total == idx["totals"]["cells_exact_certified"]
    for text in (readme, zen["description"]):
        assert re.findall(r"\b(\d+) exact distances\b", text) == [str(exact_total)]
    for token in ("[[18, 10, 4]]_4", "[[21, 7, 7]]_4", "[[11, 2, 4]]_3", "binary subspace arc"):
        assert token in zen["description"], f"Missing {token!r} in .zenodo.json description"
    assert {"ququart", "qutrit", "qubit", "additive stabilizer codes"}.issubset(set(zen["keywords"]))


def test_collect_highlights_synthetic_edge_cases(tmp_path: Path) -> None:
    """Synthetic edge cases: empty dataset, subfamily isolation, has_gap, out-of-v1 cells, bad digest."""
    from certbounds.site.data import SiteDataset, summarize_cell
    from certbounds.site.highlights import build_highlights_feed, collect_highlights
    from certbounds.site.render import render_highlights_page

    # 1. Empty dataset renders cleanly with zero totals
    empty_ds = SiteDataset(
        repo_root=tmp_path,
        cells_by_id={},
        papers=(),
        claims_by_id={},
        linked_claims_by_cell={},
        recent_commits=(),
        latest_merged_prs=(),
        left_to_certify={},
    )
    empty_hl = collect_highlights(empty_ds)
    assert empty_hl.cells_total == 0
    assert empty_hl.exact_certified_total == 0
    assert empty_hl.obstruction_groups == ()
    assert empty_hl.subfamily_groups == ()
    empty_html = render_highlights_page(empty_ds, base="../")
    assert "Verified Highlights" in empty_html

    # 2. Subfamily isolation + has_gap exactness + out-of-v1 filtering + bad digest rejection
    good_digest = "a" * 64
    cert_dir = tmp_path / "certificates" / "sha256" / "aa"
    cert_dir.mkdir(parents=True)
    (cert_dir / f"{good_digest}.cert.json").write_text(
        json.dumps({"lp_farkas": {"encoding_profile": "ququart_linear_arcs_v1"}}),
        encoding="utf-8",
    )

    rec_v1 = {
        "parameters": {"q": 4, "n": 12, "k": 4},
        "cell_id": "q4-n12-k4",
        "default_family": "additive_stabilizer",
        "claimed": {
            # Overclaiming L0 lower bound creates has_gap=True despite certified d_lower == d_upper == 5
            "d_lower": {"value": 6, "trust_level": "L0", "source_type": "literature", "sources": []},
        },
        "certified": {
            "d_lower": {
                "value": 5,
                "trust_level": "L2",
                "scope": {"code_family": "additive_stabilizer", "distance_mode": "pure"},
                "certificate": {"certificate_kind": "stabilizer_and_lrat", "artifact_id": "sha256:../../bad"},
            },
            "d_upper": {
                "value": 5,
                "trust_level": "L3",
                "scope": {"code_family": "general_quantum", "distance_mode": "degenerate"},
                "certificate": {"certificate_kind": "lp_farkas_exact", "artifact_id": "sha256:../../bad"},
            },
        },
        "subfamily_bounds": [
            {
                "direction": "upper",
                "bound": {
                    "value": 4,
                    "trust_level": "L2",
                    "scope": {"code_family": "fq_linear_stabilizer", "distance_mode": "degenerate"},
                    "certificate": {"certificate_kind": "lp_farkas_exact", "artifact_id": f"sha256:{good_digest}"},
                },
            }
        ],
    }
    rec_out_of_v1 = {
        "parameters": {"q": 11, "n": 6, "k": 0},
        "cell_id": "q11-n6-k0",
        "default_family": "additive_stabilizer",
        "certified": {
            "d_lower": {"value": 4, "trust_level": "L2", "scope": {}, "certificate": {"certificate_kind": "stabilizer_and_lrat"}},
            "d_upper": {"value": 4, "trust_level": "L3", "scope": {}, "certificate": {"certificate_kind": "closed_form_bound"}},
        },
    }
    syn_ds = SiteDataset(
        repo_root=tmp_path,
        cells_by_id={
            "q4-n12-k4": summarize_cell(4, 12, 4, rec_v1),
            "q11-n6-k0": summarize_cell(11, 6, 0, rec_out_of_v1),
        },
        papers=(),
        claims_by_id={},
        linked_claims_by_cell={},
        recent_commits=(),
        latest_merged_prs=(),
        left_to_certify={},
    )
    feed = build_highlights_feed(syn_ds)
    # Out-of-v1 cell (q=11) is excluded from v1 totals; has_gap cell is not counted as exact
    assert feed["totals"]["cells_total"] == 1
    assert feed["totals"]["cells_exact_certified"] == 0
    assert feed["obstruction_groups"] == []
    assert len(feed["subfamily_groups"]) == 1
    sub_g = feed["subfamily_groups"][0]
    assert "exact_count" not in sub_g
    entry = sub_g["entries"][0]
    assert entry["d_lower"] is None
    assert entry["d_upper"] == 4
    assert entry["is_exact_certified"] is False
    assert entry["parameter"] == "[[12, 4, <= 4]]_4"
