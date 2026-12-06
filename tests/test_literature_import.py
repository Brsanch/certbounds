"""Specification tests for the literature import (L0, literature-cited claimed bounds).

Contract: scripts/import_literature.py imports evidence/literature/records.csv into cell
claimed bounds and writes claims/arxiv/<id>/ paper and claim files. Certified data never
changes and literature values are never counted as certified.

The real-data tests run the importer on the pre-import tree of baseline commit df2f7c3
(cells/ claims/ schemas/ from git, evidence/ from the working tree). Branches that the
real data do not reach (replacement, fail-closed) run on small synthetic trees.
"""

from __future__ import annotations

from collections import defaultdict
import csv
import hashlib
import html
import importlib.util
import io
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
from types import SimpleNamespace
from typing import Any

import pytest
import yaml

from certbounds.cli import main as gate_main
from certbounds.policy import lint_text, load_venue_hashes
from certbounds.site import build_site
from certbounds.site.citations import collect_citations
from certbounds.site.data import load_site_dataset, public_record, public_text, summarize_cell

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "import_literature.py"
BASELINE = "df2f7c3"
ACCESSED = "2026-12-05"
LIT_SOURCE_KEYS = ["arxiv", "title", "authors", "year", "accessed", "credit_note"]
FRESH_KEYS = ["value", "trust_level", "source_type", "source_claim_id", "sources", "scope"]
RESULT_KEYS = {
    "records_total", "imported", "dominated", "skipped", "replaced", "cells_created",
    "cells_updated", "claim_files", "paper_files", "changed_files",
}
GRASSL_ARXIV = ("quant-ph/0312164", "1502.05267", "1907.07733")
BASELINE_EXACT = {2: 70, 3: 86, 4: 105}
SIDES = {"lower": "d_lower", "upper": "d_upper"}
CATALOG_CREDIT_RE = re.compile(r"grassl['’]s|grassl,?\s+codetables|codetables|grassl\s+table", re.I)


# ---------------------------------------------------------------- helpers


def _load_importer():
    spec = importlib.util.spec_from_file_location("import_literature", SCRIPT)
    assert spec is not None and spec.loader is not None, f"cannot load {SCRIPT}"
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.import_literature


def _dump(obj: Any) -> str:
    return yaml.safe_dump(obj, sort_keys=False, allow_unicode=True, width=100)


def _cell_path(root: Path, q: int, n: int, k: int) -> Path:
    return root / "cells" / f"q={q:02d}" / f"n={n:04d}" / f"k={k:04d}.yaml"


def _tree_hashes(root: Path, subdirs: tuple[str, ...] = ("cells", "claims", "evidence", "schemas")) -> dict[str, str]:
    out: dict[str, str] = {}
    for sub in subdirs:
        base = root / sub
        if not base.exists():
            continue
        for p in sorted(base.rglob("*")):
            if p.is_file():
                out[p.relative_to(root).as_posix()] = hashlib.sha256(p.read_bytes()).hexdigest()
    return out


def _read_cells(root: Path) -> dict[str, dict[str, Any]]:
    cells: dict[str, dict[str, Any]] = {}
    for p in sorted((root / "cells").rglob("*.yaml")):
        rec = yaml.safe_load(p.read_text(encoding="utf-8"))
        cells[rec["cell_id"]] = rec
    return cells


def _cell_id(q: int, n: int, k: int) -> str:
    return f"q{q}-n{n}-k{k}"


def _read_rows(root: Path) -> list[dict[str, str]]:
    with (root / "evidence" / "literature" / "records.csv").open(encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


def _read_papers(root: Path) -> dict[str, dict[str, Any]]:
    doc = yaml.safe_load((root / "evidence" / "literature" / "papers.yaml").read_text(encoding="utf-8"))
    return {p["key"]: p for p in doc["papers"]}


def _surname(src: dict[str, Any]) -> str:
    authors = src.get("authors") or [""]
    return str(authors[0]).split()[-1] if str(authors[0]).split() else ""


def _order_key(src: dict[str, Any]) -> tuple[int, int, str]:
    zen = 1 if str(src.get("doi", "")).startswith("10.5281/zenodo.") else 0
    return (zen, int(src.get("year") or 0), _surname(src))


def _src_id(src: dict[str, Any]) -> str:
    return f"arxiv:{src['arxiv']}" if src.get("arxiv") else f"doi:{src.get('doi')}"


def _credit(row: dict[str, str]) -> str:
    text = row["locator"] + (f"; {row['note']}" if row["note"] else "")
    return text[:300]


def _oracle(rows: list[dict[str, str]], cells: dict[str, dict[str, Any]]) -> SimpleNamespace:
    """Contract rule 4 on values only: per-row outcome and per-side action."""
    by_side: dict[tuple[str, str], list[dict[str, str]]] = defaultdict(list)
    for r in rows:
        if r["action"] == "import":
            by_side[(_cell_id(int(r["q"]), int(r["n"]), int(r["k"])), SIDES[r["direction"]])].append(r)
    outcome: dict[str, str] = {}
    sides: dict[tuple[str, str], dict[str, Any]] = {}
    replaced = []
    for (cid, side), group in sorted(by_side.items()):
        lower = side == "d_lower"
        vals = [int(r["value"]) for r in group]
        lit = max(vals) if lower else min(vals)
        rec = cells.get(cid) or {}
        entry = (rec.get("claimed") or {}).get(side)
        cert = (rec.get("certified") or {}).get(side)
        C = cert["value"] if cert else None
        weaker = (lambda a, b: a < b) if lower else (lambda a, b: a > b)
        attaining = [r for r in group if int(r["value"]) == lit]
        if C is not None and weaker(lit, C):
            action, reason_all = "skip", "weaker than certified"
        elif entry is not None and weaker(lit, entry["value"]):
            action, reason_all = "keep", "weaker than existing claimed bound"
        elif entry is not None and entry["source_type"] == "analytic_bound" and entry["value"] == lit:
            action, reason_all = "keep", "equal to existing analytic bound"
        elif entry is not None and entry["value"] == lit:
            action, reason_all = "merge", None
        else:
            action, reason_all = "fresh", None
            if entry is not None:
                replaced.append({"cell_id": cid, "side": side, "old_value": entry["value"], "new_value": lit})
        for r in group:
            if reason_all is not None:
                outcome[r["record_id"]] = reason_all
            elif int(r["value"]) == lit:
                outcome[r["record_id"]] = "imported"
            else:
                outcome[r["record_id"]] = "weaker literature value"
        sides[(cid, side)] = {"action": action, "lit": lit, "entry": entry, "attaining": attaining}
    for r in rows:
        if r["action"] != "import":
            outcome[r["record_id"]] = "skipped:" + r["skip_reason"]
    return SimpleNamespace(outcome=outcome, sides=sides, replaced=replaced)


def _baseline_tree(dest: Path) -> Path:
    """cells/ claims/ schemas/ at the baseline commit, evidence/ from the working tree."""
    try:
        blob = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "archive", "--format=tar", BASELINE, "cells", "claims", "schemas"],
            check=True, capture_output=True,
        ).stdout
    except (OSError, subprocess.CalledProcessError) as exc:  # pragma: no cover - environment
        pytest.skip(f"baseline {BASELINE} not available: {exc}")
    dest.mkdir(parents=True)
    with tarfile.open(fileobj=io.BytesIO(blob)) as tar:
        tar.extractall(dest, filter="data")
    shutil.copytree(REPO_ROOT / "evidence", dest / "evidence")
    return dest


def _lit_sources(entry: dict[str, Any], lit_ids: set[str]) -> list[dict[str, Any]]:
    return [s for s in entry.get("sources", []) if s.get("arxiv") in lit_ids and s.get("accessed") == ACCESSED]


# ---------------------------------------------------------------- fixtures


@pytest.fixture(scope="module")
def import_literature():
    return _load_importer()


@pytest.fixture(scope="module")
def snap(tmp_path_factory, import_literature) -> SimpleNamespace:
    root = _baseline_tree(tmp_path_factory.mktemp("lit_snap") / "repo")
    pre_hashes = _tree_hashes(root)
    pre_cells = _read_cells(root)
    pre_bytes = {p.relative_to(root).as_posix(): p.read_bytes() for p in (root / "cells").rglob("*.yaml")}
    rows = _read_rows(root)
    papers = _read_papers(root)
    result = import_literature(root, write=True)
    return SimpleNamespace(
        root=root, pre_hashes=pre_hashes, pre_cells=pre_cells, pre_bytes=pre_bytes, rows=rows,
        papers=papers, result=result, post_hashes=_tree_hashes(root), post_cells=_read_cells(root),
        oracle=_oracle(rows, pre_cells),
        lit_ids={p["arxiv"] for p in papers.values() if p.get("arxiv")},
        paper_by_key=papers,
    )


@pytest.fixture(scope="module")
def site_out(tmp_path_factory) -> Path:
    out = tmp_path_factory.mktemp("lit_site") / "site"
    build_site(REPO_ROOT, out_dir=out)
    return out


# ---------------------------------------------------------------- rule 1: interface


def test_result_keys_and_every_record_in_exactly_one_bucket(snap) -> None:
    res = snap.result
    assert RESULT_KEYS <= set(res), sorted(RESULT_KEYS - set(res))
    assert res["records_total"] == len(snap.rows) == 1799
    imported = list(res["imported"])
    dominated = [d["record_id"] for d in res["dominated"]]
    skipped = [d["record_id"] for d in res["skipped"]]
    everything = imported + dominated + skipped
    assert len(everything) == len(set(everything)), "a record_id is in two buckets"
    assert set(everything) == {r["record_id"] for r in snap.rows}
    expected_skips = {r["record_id"]: r["skip_reason"] for r in snap.rows if r["action"] == "skip"}
    assert {d["record_id"]: d["reason"] for d in res["skipped"]} == expected_skips
    assert len(expected_skips) == 93


def test_classification_matches_contract_rules(snap) -> None:
    res, want = snap.result, snap.oracle.outcome
    assert set(res["imported"]) == {rid for rid, o in want.items() if o == "imported"}
    got_dom = {d["record_id"]: d["reason"] for d in res["dominated"]}
    want_dom = {rid: o for rid, o in want.items() if o != "imported" and not o.startswith("skipped:")}
    assert got_dom == want_dom
    assert sorted(res["replaced"], key=lambda d: (d["cell_id"], d["side"])) == snap.oracle.replaced


def test_repo_is_committed_in_post_import_state(import_literature) -> None:
    before = _tree_hashes(REPO_ROOT, ("cells", "claims", "evidence"))
    res = import_literature(REPO_ROOT, write=False)
    assert res["changed_files"] == []
    assert res["cells_created"] == [] and res["cells_updated"] == []
    assert _tree_hashes(REPO_ROOT, ("cells", "claims", "evidence")) == before


def test_write_false_and_cli_check(tmp_path: Path, import_literature) -> None:
    root = _baseline_tree(tmp_path / "repo")
    before = _tree_hashes(root)
    res = import_literature(root, write=False)
    assert res["changed_files"], "pre-import tree must need changes"
    assert _tree_hashes(root) == before, "write=False wrote files"
    cli = [sys.executable, str(SCRIPT), "--root", str(root), "--check"]
    assert subprocess.run(cli, capture_output=True).returncode == 1
    assert _tree_hashes(root) == before, "--check wrote files"
    on_repo = subprocess.run([sys.executable, str(SCRIPT), "--root", str(REPO_ROOT), "--check"], capture_output=True)
    assert on_repo.returncode == 0, on_repo.stderr.decode()


# ---------------------------------------------------------------- rule 2: idempotence and minimal writes


def test_second_run_is_byte_identical(tmp_path: Path, snap, import_literature) -> None:
    copy = tmp_path / "again"
    for sub in ("cells", "claims", "evidence", "schemas"):
        shutil.copytree(snap.root / sub, copy / sub)
    res = import_literature(copy, write=True)
    assert res["changed_files"] == []
    assert _tree_hashes(copy) == snap.post_hashes


def test_unchanged_cells_are_not_rewritten_and_changed_cells_use_safe_dump(snap) -> None:
    updated = set()
    for rel, old in snap.pre_bytes.items():
        new = (snap.root / rel).read_bytes()
        rec_old, rec_new = yaml.safe_load(old), yaml.safe_load(new)
        if rec_old.get("claimed") == rec_new.get("claimed"):
            assert new == old, f"{rel} rewritten without a claimed change"
        else:
            updated.add(rec_new["cell_id"])
            assert new.decode("utf-8") == _dump(rec_new), f"{rel} not in safe_dump format"
    assert set(snap.result["cells_updated"]) == updated
    for cid in snap.result["cells_created"]:
        q, n, k = (int(x) for x in re.fullmatch(r"q(\d+)-n(\d+)-k(\d+)", cid).groups())
        text = _cell_path(snap.root, q, n, k).read_text(encoding="utf-8")
        assert text == _dump(yaml.safe_load(text))


# ---------------------------------------------------------------- rule 3: certified untouched


def test_only_cells_and_arxiv_claims_change(snap) -> None:
    changed = {p for p in set(snap.pre_hashes) | set(snap.post_hashes)
               if snap.pre_hashes.get(p) != snap.post_hashes.get(p)}
    assert changed, "importer changed nothing"
    bad = sorted(p for p in changed if not (p.startswith("cells/") or p.startswith("claims/arxiv/")))
    assert bad == []
    assert all(p in snap.post_hashes for p in snap.pre_hashes), "importer deleted files"
    assert set(snap.result["changed_files"]) == changed


def test_certified_and_other_top_level_keys_are_identical(snap) -> None:
    for cid, before in snap.pre_cells.items():
        after = snap.post_cells[cid]
        for key in set(before) | set(after):
            if key != "claimed":
                assert before.get(key) == after.get(key), f"{cid}.{key} changed"
        if "claimed" not in before and "claimed" in after and "certified" in after:
            keys = list(after)
            assert keys.index("claimed") == keys.index("certified") - 1, f"{cid}: claimed not before certified"


def test_created_cells_have_exact_shape_and_imported_records(snap) -> None:
    created = set(snap.post_cells) - set(snap.pre_cells)
    assert set(snap.result["cells_created"]) == created
    imported_cells = {_cell_id(int(r["q"]), int(r["n"]), int(r["k"])) for r in snap.rows
                      if r["record_id"] in set(snap.result["imported"])}
    assert created <= imported_cells
    for cid in created:
        rec = snap.post_cells[cid]
        q, n, k = (int(x) for x in re.fullmatch(r"q(\d+)-n(\d+)-k(\d+)", cid).groups())
        assert q in (2, 3, 4) and 1 <= n <= 30 and 0 <= k <= n
        assert _cell_path(snap.root, q, n, k).is_file()
        assert list(rec) == ["schema_version", "record_type", "cell_id", "parameters", "default_family", "claimed"]
        assert rec["schema_version"] == "1.2" and rec["record_type"] == "cell"
        assert rec["parameters"] == {"q": q, "n": n, "k": k}
        assert rec["default_family"] == "additive_stabilizer"


# ---------------------------------------------------------------- rule 4: values, sources, scope


def test_claimed_values_follow_best_literature_or_stay(snap) -> None:
    for (cid, side), info in snap.oracle.sides.items():
        before = ((snap.pre_cells.get(cid) or {}).get("claimed") or {}).get(side)
        after = ((snap.post_cells.get(cid) or {}).get("claimed") or {}).get(side)
        if info["action"] in ("skip", "keep"):
            assert after == before, f"{cid}.{side} changed though dominated"
        else:
            assert after is not None and after["value"] == info["lit"], f"{cid}.{side}"
            assert after["trust_level"] == "L0"


def _expected_lit_sources(snap, info) -> list[dict[str, Any]]:
    by_paper: dict[str, dict[str, str]] = {}
    for r in sorted(info["attaining"], key=lambda r: r["record_id"]):
        by_paper.setdefault(r["paper_key"], r)
    out = []
    for key, row in by_paper.items():
        p = snap.paper_by_key[key]
        out.append({"arxiv": p["arxiv"], "title": p["title"], "authors": p["authors"], "year": p["year"],
                    "accessed": ACCESSED, "credit_note": _credit(row)})
    return out


def test_written_sides_have_exact_literature_sources_in_order(snap) -> None:
    for (cid, side), info in snap.oracle.sides.items():
        if info["action"] not in ("fresh", "merge"):
            continue
        entry = snap.post_cells[cid]["claimed"][side]
        sources = entry["sources"]
        ids = [_src_id(s) for s in sources]
        assert len(ids) == len(set(ids)), f"{cid}.{side} duplicate sources"
        assert sources == sorted(sources, key=_order_key), f"{cid}.{side} source order"
        expected = _expected_lit_sources(snap, info)
        got = _lit_sources(entry, snap.lit_ids)
        assert sorted(got, key=_src_id) == sorted(expected, key=_src_id), f"{cid}.{side}"
        for s in got:
            assert list(s) == LIT_SOURCE_KEYS and len(s["credit_note"]) <= 300
        if info["action"] == "merge":
            old_ids = {_src_id(s) for s in info["entry"]["sources"]}
            assert set(ids) == old_ids | {f"arxiv:{s['arxiv']}" for s in expected}


def test_fresh_entries_have_contract_shape(snap) -> None:
    fresh = [(k, v) for k, v in snap.oracle.sides.items() if v["action"] == "fresh"]
    assert len(fresh) > 1000
    for (cid, side), info in fresh:
        entry = snap.post_cells[cid]["claimed"][side]
        assert list(entry) == FRESH_KEYS, f"{cid}.{side} keys {list(entry)}"
        assert entry["source_type"] == "paper_claim"
        first = entry["sources"][0]
        slug = min((r for r in info["attaining"] if snap.paper_by_key[r["paper_key"]]["arxiv"] == first["arxiv"]),
                   key=lambda r: r["record_id"])["claim_slug"]
        assert entry["source_claim_id"] == f"arxiv:{first['arxiv']}#{slug}"
        k = int(cid.rsplit("-k", 1)[1])
        assert entry["scope"]["code_family"] == "additive_stabilizer"
        assert entry["scope"]["distance_mode"] == ("pure" if k == 0 else "degenerate")
        proves = entry["scope"]["proves"]
        assert 20 <= len(proves) <= 1200
        assert str(info["lit"]) in proves and "literature-cited" in proves.lower() and "not certified" in proves
        for s in entry["sources"]:
            assert f"arXiv:{s['arxiv']}" in proves


def test_merged_entries_keep_existing_scope_and_claim_id(snap) -> None:
    merged = [(k, v) for k, v in snap.oracle.sides.items() if v["action"] == "merge"]
    assert merged, "baseline data has merges (21 sides)"
    for (cid, side), info in merged:
        old, new = info["entry"], snap.post_cells[cid]["claimed"][side]
        for key in ("value", "trust_level", "source_type", "source_claim_id"):
            assert new.get(key) == old.get(key), f"{cid}.{side}.{key}"
        assert new["scope"]["code_family"] == old["scope"]["code_family"]
        assert new["scope"]["distance_mode"] == old["scope"]["distance_mode"]
        assert len(new["scope"]["proves"]) <= 1200
        for s in _lit_sources(new, snap.lit_ids):
            assert f"arXiv:{s['arxiv']}" in new["scope"]["proves"]


# ---------------------------------------------------------------- rule 4: synthetic branches


def _syn_paper(key, arxiv, year, authors, slugs):
    return {"key": key, "arxiv": arxiv, "title": f"Synthetic paper {key} on quantum codes", "authors": authors,
            "year": year, "claims": [
                {"slug": s, "direction": d, "kind": "general_bound_theorem", "locator": f"Theorem {key}",
                 "summary": f"Theorem {key}: {d} bounds for synthetic cells.",
                 "proves": f"As stated in Theorem {key}: synthetic {d} bounds. Literature-cited only, never certified."}
                for s, d in slugs]}


ZEN_SOURCE = {"doi": "10.5281/zenodo.24603361", "title": "Synthetic own paper on graph states",
              "authors": ["Bryan Sanchez"], "year": 2026, "accessed": "2026-12-01", "credit_note": "Theorem 2"}


def _syn_cell(q, n, k, claimed=None, certified=None, extra=None):
    rec: dict[str, Any] = {"schema_version": "1.2", "record_type": "cell", "cell_id": _cell_id(q, n, k),
                           "parameters": {"q": q, "n": n, "k": k}, "default_family": "additive_stabilizer"}
    if claimed:
        rec["claimed"] = claimed
    if certified:
        rec["certified"] = certified
    rec.update(extra or {})
    rec["disputes"] = []
    return rec


def _cert(value, level="L2"):
    return {"value": value, "trust_level": level, "verification_id": "sha256:" + "0" * 64,
            "scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate", "assumptions": [],
                      "proves": "Synthetic certified entry for the importer tests."}}


def _claim(value, stype, sources, mode="degenerate", family="additive_stabilizer", scid=None):
    e: dict[str, Any] = {"value": value, "trust_level": "L0", "source_type": stype}
    if scid:
        e["source_claim_id"] = scid
    e["sources"] = sources
    e["scope"] = {"code_family": family, "distance_mode": mode, "proves": "Synthetic existing claimed entry text."}
    return e


ROW_FIELDS = ["record_id", "paper_key", "q", "n", "k", "direction", "value", "distance_mode", "code_family",
              "locator", "note", "claim_slug", "action", "skip_reason"]


def _row(rid, paper, q, n, k, d, v, slug, locator="Table 1", note="", action="import", skip=""):
    return {"record_id": rid, "paper_key": paper, "q": q, "n": n, "k": k, "direction": d, "value": v,
            "distance_mode": "pure" if k == 0 else "degenerate", "code_family": "additive_stabilizer",
            "locator": locator, "note": note, "claim_slug": slug, "action": action, "skip_reason": skip}


def _write_tree(root: Path, papers: list[dict], rows: list[dict], cells: list[dict]) -> None:
    shutil.copytree(REPO_ROOT / "schemas", root / "schemas")
    (root / "claims").mkdir(parents=True)
    lit = root / "evidence" / "literature"
    lit.mkdir(parents=True)
    (lit / "papers.yaml").write_text(_dump({"schema": "certbounds-literature-papers-v1", "accessed": ACCESSED,
                                            "papers": papers}), encoding="utf-8")
    with (lit / "records.csv").open("w", encoding="utf-8", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=ROW_FIELDS)
        w.writeheader()
        w.writerows(rows)
    for rec in cells:
        p = rec["parameters"]
        path = _cell_path(root, p["q"], p["n"], p["k"])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(_dump(rec), encoding="utf-8")


SYN_PAPERS = [
    _syn_paper("PA", "2001.00001", 2001, ["Alice Zed", "Dan Ray"], [("thm-a-lower", "lower"), ("thm-a-upper", "upper")]),
    _syn_paper("PB", "1101.0002", 2011, ["Bob Young"], [("thm-b-lower", "lower"), ("thm-b-upper", "upper")]),
    _syn_paper("PC", "quant-ph/0001001", 2000, ["Carol Able"], [("thm-c-lower", "lower")]),
    {"key": "PN", "arxiv": None, "title": "Synthetic paper without identifier", "authors": ["Nora Null"],
     "year": 2002, "claims": []},
    _syn_paper("PS", "1201.0003", 2012, ["Sam Skip"], [("thm-s-lower", "lower")]),
]

SYN_ROWS = [
    _row("S01", "PA", 2, 5, 1, "lower", 2, "thm-a-lower"),
    _row("S02", "PA", 2, 5, 1, "upper", 3, "thm-a-upper"),
    _row("S03", "PA", 2, 6, 0, "lower", 3, "thm-a-lower", locator="Table 6"),
    _row("S04", "PC", 2, 6, 0, "lower", 3, "thm-c-lower", locator="Lemma 2", note="see remark"),
    _row("S05", "PB", 2, 6, 0, "lower", 2, "thm-b-lower"),
    _row("S06", "PA", 2, 7, 1, "upper", 3, "thm-a-upper"),
    _row("S07", "PB", 2, 7, 1, "lower", 2, "thm-b-lower"),
    _row("S08", "PB", 2, 8, 2, "lower", 3, "thm-b-lower"),
    _row("S09", "PB", 2, 9, 0, "lower", 3, "thm-b-lower"),
    _row("S10", "PA", 2, 9, 0, "upper", 4, "thm-a-upper", locator="Table 9, row 9"),
    _row("S11", "PA", 2, 9, 0, "upper", 4, "thm-a-upper", locator="Table 10"),
    _row("S12", "PS", 2, 10, 0, "lower", 4, "thm-s-lower", action="skip", skip="duplicate of another source"),
]


def _syn_cells() -> list[dict]:
    return [
        _syn_cell(2, 5, 1, certified={"d_lower": _cert(3), "d_upper": _cert(3, "L3")},
                  extra={"history": [{"direction": "upper", "note": "synthetic"}]}),
        _syn_cell(2, 6, 0, claimed={"d_lower": _claim(3, "paper_claim", [dict(ZEN_SOURCE)], mode="pure",
                                                      family="graph_state",
                                                      scid="doi:10.5281/zenodo.24603361#thm-x")},
                  certified={"d_lower": _cert(2)}),
        _syn_cell(2, 7, 1, claimed={
            "d_lower": _claim(3, "paper_claim", [{"arxiv": "1501.00009", "title": "Synthetic older claim",
                                                  "authors": ["Eve Old"], "year": 2015}]),
            "d_upper": _claim(3, "analytic_bound", [{"arxiv": "quant-ph/9703048", "title": "Nonbinary quantum codes",
                                                     "authors": ["Eric M. Rains"], "year": 1997}])},
                  certified={"d_lower": _cert(2)}),
        _syn_cell(2, 8, 2, claimed={"d_lower": _claim(2, "paper_claim", [{"arxiv": "1601.00008", "title": "Synthetic weaker claim",
                                                                         "authors": ["Fay Low"], "year": 2016}])},
                  certified={"d_upper": _cert(3, "L3")}),
    ]


@pytest.fixture()
def syn(tmp_path: Path, import_literature) -> SimpleNamespace:
    root = tmp_path / "syn"
    _write_tree(root, SYN_PAPERS, SYN_ROWS, _syn_cells())
    pre = {p.relative_to(root).as_posix(): p.read_bytes() for p in (root / "cells").rglob("*.yaml")}
    res = import_literature(root, write=True)
    return SimpleNamespace(root=root, res=res, pre=pre, cells=_read_cells(root))


def _lit(paper_idx: int, credit: str) -> dict[str, Any]:
    p = SYN_PAPERS[paper_idx]
    return {"arxiv": p["arxiv"], "title": p["title"], "authors": p["authors"], "year": p["year"],
            "accessed": ACCESSED, "credit_note": credit}


def test_synthetic_buckets_and_reasons(syn) -> None:
    res = syn.res
    assert res["records_total"] == 12
    assert sorted(res["imported"]) == ["S02", "S03", "S04", "S08", "S09", "S10", "S11"]
    assert {d["record_id"]: d["reason"] for d in res["dominated"]} == {
        "S01": "weaker than certified",
        "S05": "weaker literature value",
        "S06": "equal to existing analytic bound",
        "S07": "weaker than existing claimed bound",
    }
    assert res["skipped"] == [{"record_id": "S12", "reason": "duplicate of another source"}]
    assert res["replaced"] == [{"cell_id": "q2-n8-k2", "side": "d_lower", "old_value": 2, "new_value": 3}]
    assert res["cells_created"] == ["q2-n9-k0"]
    assert sorted(res["cells_updated"]) == ["q2-n5-k1", "q2-n6-k0", "q2-n8-k2"]


def test_synthetic_untouched_and_inserted_claimed(syn) -> None:
    rel71 = "cells/q=02/n=0007/k=0001.yaml"
    assert (syn.root / rel71).read_bytes() == syn.pre[rel71]
    c51 = syn.cells["q2-n5-k1"]
    assert list(c51) == ["schema_version", "record_type", "cell_id", "parameters", "default_family",
                         "claimed", "certified", "history", "disputes"]
    assert set(c51["claimed"]) == {"d_upper"}
    up = c51["claimed"]["d_upper"]
    assert up["value"] == 3 and up["sources"] == [_lit(0, "Table 1")]
    assert c51["certified"] == {"d_lower": _cert(3), "d_upper": _cert(3, "L3")}


def test_synthetic_merge_orders_sources_and_keeps_scope(syn) -> None:
    e = syn.cells["q2-n6-k0"]["claimed"]["d_lower"]
    assert e["value"] == 3 and e["source_type"] == "paper_claim"
    assert e["source_claim_id"] == "doi:10.5281/zenodo.24603361#thm-x"
    assert e["sources"] == [_lit(2, "Lemma 2; see remark"), _lit(0, "Table 6"), ZEN_SOURCE]
    assert e["scope"]["code_family"] == "graph_state" and e["scope"]["distance_mode"] == "pure"
    assert "arXiv:quant-ph/0001001" in e["scope"]["proves"] and "arXiv:2001.00001" in e["scope"]["proves"]


def test_synthetic_replacement_and_new_cell(syn) -> None:
    e = syn.cells["q2-n8-k2"]["claimed"]["d_lower"]
    assert list(e) == FRESH_KEYS
    assert e["value"] == 3 and e["sources"] == [_lit(1, "Table 1")]
    assert e["source_claim_id"] == "arxiv:1101.0002#thm-b-lower"
    assert e["scope"]["code_family"] == "additive_stabilizer" and e["scope"]["distance_mode"] == "degenerate"
    new = syn.cells["q2-n9-k0"]
    assert list(new) == ["schema_version", "record_type", "cell_id", "parameters", "default_family", "claimed"]
    assert list(new["claimed"]) == ["d_lower", "d_upper"]
    assert new["claimed"]["d_upper"]["sources"] == [_lit(0, "Table 9, row 9")]
    assert new["claimed"]["d_upper"]["source_claim_id"] == "arxiv:2001.00001#thm-a-upper"
    assert new["claimed"]["d_upper"]["scope"]["distance_mode"] == "pure"
    assert new["claimed"]["d_lower"]["sources"] == [_lit(1, "Table 1")]


def test_synthetic_paper_and_claim_files(syn) -> None:
    arx = syn.root / "claims" / "arxiv"
    files = sorted(p.relative_to(syn.root).as_posix() for p in arx.rglob("*.yaml"))
    assert files == sorted([
        "claims/arxiv/2001.00001/paper.yaml", "claims/arxiv/2001.00001/thm-a-lower.yaml",
        "claims/arxiv/2001.00001/thm-a-upper.yaml", "claims/arxiv/1101.0002/paper.yaml",
        "claims/arxiv/1101.0002/thm-b-lower.yaml", "claims/arxiv/quant-ph/0001001/paper.yaml",
        "claims/arxiv/quant-ph/0001001/thm-c-lower.yaml",
    ])
    assert sorted(syn.res["paper_files"]) == [f for f in files if f.endswith("paper.yaml")]
    assert sorted(syn.res["claim_files"]) == [f for f in files if not f.endswith("paper.yaml")]
    paper = yaml.safe_load((arx / "2001.00001" / "paper.yaml").read_text(encoding="utf-8"))
    assert paper == {"schema_version": "1.2", "record_type": "paper_metadata", "source": {
        "arxiv": "2001.00001", "title": SYN_PAPERS[0]["title"], "authors": ["Alice Zed", "Dan Ray"],
        "year": 2001, "accessed": ACCESSED}}
    up = yaml.safe_load((arx / "2001.00001" / "thm-a-upper.yaml").read_text(encoding="utf-8"))
    claim_meta = SYN_PAPERS[0]["claims"][1]
    assert up == {
        "schema_version": "1.2", "record_type": "paper_claim", "claim_id": "arxiv:2001.00001#thm-a-upper",
        "source": {"arxiv": "2001.00001", "title": SYN_PAPERS[0]["title"], "authors": ["Alice Zed", "Dan Ray"],
                   "year": 2001, "accessed": ACCESSED, "locator": claim_meta["locator"]},
        "statement": {"kind": "general_bound_theorem", "linked_cells": ["q2-n5-k1", "q2-n7-k1", "q2-n9-k0"],
                      "declared_scope": {"code_family": "additive_stabilizer", "distance_mode": "degenerate",
                                         "assumptions": [], "proves": claim_meta["proves"]},
                      "summary": claim_meta["summary"]},
        "status": "literature-cited", "highest_trust_level": "L0", "verifications": [], "disputes": [],
    }
    c = yaml.safe_load((arx / "quant-ph" / "0001001" / "thm-c-lower.yaml").read_text(encoding="utf-8"))
    assert c["statement"]["linked_cells"] == ["q2-n6-k0"]
    assert c["statement"]["declared_scope"]["distance_mode"] == "pure"
    b = yaml.safe_load((arx / "1101.0002" / "thm-b-lower.yaml").read_text(encoding="utf-8"))
    assert b["statement"]["linked_cells"] == ["q2-n6-k0", "q2-n7-k1", "q2-n8-k2", "q2-n9-k0"]


FAIL_CASES = {
    "lower-above-certified-upper": ([_row("F01", "PA", 2, 5, 1, "lower", 4, "thm-a-lower")],
                                    [_syn_cell(2, 5, 1, certified={"d_upper": _cert(3, "L3")})], ("F01",)),
    "upper-below-certified-lower": ([_row("F02", "PA", 2, 5, 1, "upper", 2, "thm-a-upper")],
                                    [_syn_cell(2, 5, 1, certified={"d_lower": _cert(3)})], ("F02",)),
    "literature-lower-above-literature-upper": (
        [_row("F03", "PA", 2, 9, 0, "lower", 4, "thm-a-lower"), _row("F04", "PB", 2, 9, 0, "upper", 3, "thm-b-upper")],
        [], ("F03", "F04")),
}


@pytest.mark.parametrize("case", sorted(FAIL_CASES))
def test_fail_closed_on_contradiction(tmp_path: Path, import_literature, case: str) -> None:
    rows, cells, ids = FAIL_CASES[case]
    root = tmp_path / "fail"
    _write_tree(root, SYN_PAPERS, rows, cells)
    before = _tree_hashes(root)
    with pytest.raises(ValueError) as info:
        import_literature(root, write=True)
    assert any(i in str(info.value) for i in ids), str(info.value)
    assert _tree_hashes(root) == before, "files written before failing closed"


# ---------------------------------------------------------------- rule 5: paper and claim files


def _expected_claim_files(rows, papers) -> dict[str, set[str]]:
    want: dict[str, set[str]] = defaultdict(set)
    for r in rows:
        p = papers[r["paper_key"]]
        if r["action"] == "skip" or not p.get("arxiv"):
            continue
        want[f"claims/arxiv/{p['arxiv']}/{r['claim_slug']}.yaml"].add(_cell_id(int(r["q"]), int(r["n"]), int(r["k"])))
    return want


def _cell_sort_key(cid: str) -> tuple[int, int, int]:
    return tuple(int(x) for x in re.fullmatch(r"q(\d+)-n(\d+)-k(\d+)", cid).groups())  # type: ignore[return-value]


def test_claim_and_paper_files_from_real_data(snap) -> None:
    want = _expected_claim_files(snap.rows, snap.papers)
    want_papers = {f"claims/arxiv/{p['arxiv']}/paper.yaml" for p in snap.papers.values()
                   if p.get("arxiv") and any(r["paper_key"] == p["key"] and r["action"] != "skip" for r in snap.rows)}
    assert sorted(snap.result["claim_files"]) == sorted(want)
    assert sorted(snap.result["paper_files"]) == sorted(want_papers)
    assert not any("Feng" in f for f in snap.result["paper_files"])
    claims_meta = {(p["arxiv"], c["slug"]): (p, c) for p in snap.papers.values() if p.get("arxiv") for c in p["claims"]}
    for rel, cells in want.items():
        rec = yaml.safe_load((snap.root / rel).read_text(encoding="utf-8"))
        arxiv, slug = rel.removeprefix("claims/arxiv/").rsplit("/", 1)
        slug = slug.removesuffix(".yaml")
        paper, meta = claims_meta[(arxiv, slug)]
        assert rec["claim_id"] == f"arxiv:{arxiv}#{slug}"
        assert rec["source"] == {"arxiv": arxiv, "title": paper["title"], "authors": paper["authors"],
                                 "year": paper["year"], "accessed": ACCESSED, "locator": meta["locator"]}
        st = rec["statement"]
        assert st["linked_cells"] == sorted(cells, key=_cell_sort_key)
        assert all(c in snap.post_cells for c in st["linked_cells"])
        assert st["kind"] == meta["kind"] and st["summary"] == meta["summary"]
        mode = "pure" if all(c.endswith("-k0") for c in cells) else "degenerate"
        assert st["declared_scope"] == {"code_family": "additive_stabilizer", "distance_mode": mode,
                                        "assumptions": [], "proves": meta["proves"]}
        assert (rec["status"], rec["highest_trust_level"], rec["verifications"], rec["disputes"]) == (
            "literature-cited", "L0", [], [])
    for rel in want_papers:
        rec = yaml.safe_load((snap.root / rel).read_text(encoding="utf-8"))
        assert rec["record_type"] == "paper_metadata" and rec["schema_version"] == "1.2"
        assert set(rec["source"]) == {"arxiv", "title", "authors", "year", "accessed"}


def test_repo_schema_and_policy_gate_passes() -> None:
    want = _expected_claim_files(_read_rows(REPO_ROOT), _read_papers(REPO_ROOT))
    for rel in want:
        assert (REPO_ROOT / rel).is_file(), rel
    assert gate_main(["--root", str(REPO_ROOT), "--all"]) == 0


# ---------------------------------------------------------------- rule 6: counting


def test_exact_counts_unchanged_by_import(snap) -> None:
    def exact(cells):
        out = {}
        for cid, rec in cells.items():
            p = rec["parameters"]
            out[cid] = summarize_cell(p["q"], p["n"], p["k"], rec).is_exact_certified
        return out

    pre, post = exact(snap.pre_cells), exact(snap.post_cells)
    for cid, flag in post.items():
        assert flag == pre.get(cid, False), f"{cid} exactness changed"
    totals = {q: sum(1 for cid, f in post.items() if f and cid.startswith(f"q{q}-")) for q in (2, 3, 4)}
    assert totals == BASELINE_EXACT


def test_grid_feeds_report_only_yaml_certified_values(site_out: Path) -> None:
    import json

    cells = _read_cells(REPO_ROOT)
    for q in (2, 3, 4):
        feed = json.loads((site_out / "api" / f"grid-q{q}.json").read_text(encoding="utf-8"))
        exact = 0
        for entry in feed["cells"]:
            rec = cells.get(entry["cell_id"])
            cert = (rec or {}).get("certified") or {}
            want = {s: (cert[s]["value"] if s in cert and cert[s]["trust_level"] in ("L2", "L3") else None)
                    for s in ("d_lower", "d_upper")}
            got = entry.get("certified")
            if got is None:
                assert want == {"d_lower": None, "d_upper": None}, entry["cell_id"]
            else:
                assert {s: got[s] for s in want} == want, entry["cell_id"]
                assert {got["d_lower_trust"], got["d_upper_trust"]} <= {"L2", "L3", None}
            if rec is not None:
                p = rec["parameters"]
                assert entry["is_exact_certified"] == summarize_cell(p["q"], p["n"], p["k"], rec).is_exact_certified
            exact += bool(entry["is_exact_certified"])
        assert feed["summary"]["cells_exact_certified"] == exact


# ---------------------------------------------------------------- rule 7 and 8: papers pages, Grassl


def _page_text(path: Path) -> str:
    return html.unescape(path.read_text(encoding="utf-8"))


def _papers_with_files() -> list[dict[str, Any]]:
    rows = _read_rows(REPO_ROOT)
    return [p for p in _read_papers(REPO_ROOT).values()
            if p.get("arxiv") and any(r["paper_key"] == p["key"] and r["action"] != "skip" for r in rows)]


def test_every_literature_paper_has_index_entry_and_page(site_out: Path) -> None:
    index = _page_text(site_out / "papers" / "index.html")
    want = _expected_claim_files(_read_rows(REPO_ROOT), _read_papers(REPO_ROOT))
    papers = _papers_with_files()
    assert len(papers) >= 10
    for p in papers:
        assert p["title"] in index, p["key"]
        assert f"arxiv/{p['arxiv']}/" in index, p["key"]
        page = site_out / "papers" / "arxiv" / p["arxiv"] / "index.html"
        assert page.is_file(), page
        text = _page_text(page)
        for author in p["authors"]:
            assert author in text, (p["key"], author)
        for rel in want:
            if rel.startswith(f"claims/arxiv/{p['arxiv']}/"):
                assert rel.rsplit("/", 1)[1].removesuffix(".yaml") in text, (p["key"], rel)


def test_grassl_authored_papers_are_cited_with_author(site_out: Path) -> None:
    dataset = load_site_dataset(REPO_ROOT)
    keys = {pb.paper_key for pb in dataset.papers}
    for arxiv in GRASSL_ARXIV:
        assert f"arxiv/{arxiv}" in keys, arxiv
        text = _page_text(site_out / "papers" / "arxiv" / arxiv / "index.html")
        assert "Markus Grassl" in text, arxiv
        assert not CATALOG_CREDIT_RE.search(text), arxiv


def test_collect_citations_keeps_grassl_authored_sources() -> None:
    cells = {"q3-n5-k1": {"claimed": {"d_lower": {"value": 3, "sources": [
        {"arxiv": "1502.05267", "title": "Quantum MDS Codes over Small Fields",
         "authors": ["Markus Grassl", "Martin Roetteler"], "year": 2015, "credit_note": "Section VI-B"},
        {"arxiv": "quant-ph/0312164", "title": "On optimal quantum codes",
         "authors": ["Markus Grassl", "Thomas Beth", "Martin Roetteler"], "year": 2003},
    ]}}}}
    found = collect_citations(cells)
    assert set(found) == {"arxiv:1502.05267", "arxiv:quant-ph/0312164"}
    assert found["arxiv:1502.05267"].authors == ("Markus Grassl", "Martin Roetteler")
    assert found["arxiv:1502.05267"].cell_ids == {"q3-n5-k1"}


@pytest.mark.parametrize("source", [
    {"codetables_url": "https://www.codetables.de/QECC.php?q=4&n=5&k=1", "accessed": "2026-11-30"},
    {"doi": "10.9999/fixture.1", "title": "CodeTables.de bound table"},
    {"arxiv": "2101.99999", "title": "Synthetic", "url": "https://www.codetables.de/QECC.php?q=9"},
])
def test_catalog_sources_are_still_dropped(source: dict[str, Any]) -> None:
    assert collect_citations({"q2-n5-k1": {"claimed": {"d_lower": {"sources": [source]}}}}) == {}


def test_public_record_keeps_grassl_author_and_drops_catalog_credit() -> None:
    paper = {"arxiv": "1907.07733", "title": "Quantum Codes of Maximal Distance and Highly Entangled Subspaces",
             "authors": ["Felix Huber", "Markus Grassl"], "year": 2019, "credit_note": "Table 2"}
    rec = {"claimed": {"d_lower": {"value": 3, "sources": [
        dict(paper),
        {"codetables_url": "https://www.codetables.de/QECC.php?q=4", "credit_note":
            "Imported numerical bound from Markus Grassl, CodeTables.de"},
    ], "scope": {"proves": "Imported numerical bound from Markus Grassl, CodeTables.de"}}}}
    out = public_record(rec)
    assert out["claimed"]["d_lower"]["sources"] == [paper]
    assert out["claimed"]["d_lower"]["scope"]["proves"] == "Imported numerical bound from imported baseline"


PUBLIC_TEXT_CASES = [
    ("Imported numerical bound from Markus Grassl, CodeTables.de", "Imported numerical bound from imported baseline"),
    ("Markus Grassl, Thomas Beth, Martin Roetteler", "Markus Grassl, Thomas Beth, Martin Roetteler"),
    ("Markus Grassl", "Markus Grassl"),
    ("Felix Huber and Markus Grassl, Table 3", "Felix Huber and Markus Grassl, Table 3"),
    # Review finding 3: a paper-table reference must not be rewritten as catalog credit.
    ("Huber and Grassl, Table 3", "Huber and Grassl, Table 3"),
]
CATALOG_ONLY_CASES = ["Lower bound from Grassl's table", "Grassl table entry for q=4", "Markus Grassl’s tables"]


@pytest.mark.parametrize("text,want", PUBLIC_TEXT_CASES)
def test_public_text_keeps_author_names(text: str, want: str) -> None:
    assert public_text(text) == want


@pytest.mark.parametrize("text", CATALOG_ONLY_CASES)
def test_public_text_removes_catalog_credit(text: str) -> None:
    out = public_text(text)
    assert not CATALOG_CREDIT_RE.search(out), out


def test_app_js_public_text_matches_python_rules() -> None:
    node = shutil.which("node")
    if node is None:
        pytest.skip("node not installed")
    src = (REPO_ROOT / "site" / "assets" / "app.js").read_text(encoding="utf-8")
    start = src.index("const CT =")
    fn = src.index("function publicText", start)
    end = src.index("\n  }\n", fn) + len("\n  }\n")
    script = (src[start:end] + "\nconst cases = JSON.parse(require('fs').readFileSync(0, 'utf8'));"
              "\nprocess.stdout.write(JSON.stringify(cases.map(publicText)));\n")
    import json

    cases = [t for t, _ in PUBLIC_TEXT_CASES] + CATALOG_ONLY_CASES
    proc = subprocess.run([node, "-e", script], input=json.dumps(cases), capture_output=True, text=True, check=True)
    got = json.loads(proc.stdout)
    for (text, want), out in zip(PUBLIC_TEXT_CASES, got):
        assert out == want, (text, out)
    for out in got[len(PUBLIC_TEXT_CASES):]:
        assert not CATALOG_CREDIT_RE.search(out), out


# ---------------------------------------------------------------- rule 10: policy


def test_literature_inputs_pass_policy_lint() -> None:
    hashes = load_venue_hashes(REPO_ROOT / "checkers" / "venue_hashes.txt")
    for name in ("papers.yaml", "records.csv"):
        path = REPO_ROOT / "evidence" / "literature" / name
        diags = lint_text(path.read_text(encoding="utf-8"), display_path=str(path), venue_hashes=hashes)
        assert diags == [], diags[:5]


def test_built_site_passes_policy_gate(site_out: Path) -> None:
    assert gate_main(["--root", str(REPO_ROOT), str(site_out)]) == 0
    offenders = [p.relative_to(site_out).as_posix() for p in site_out.rglob("*")
                 if p.is_file() and not p.relative_to(site_out).as_posix().startswith("schemas/")
                 and CATALOG_CREDIT_RE.search(p.read_bytes().decode("utf-8", "replace"))]
    assert offenders == []


def test_post_import_bibliography_and_q2_tail_pins(snap) -> None:
    # 1. Scott 2003 cites Section III.A, Eq. (44) and HESG 2017 cites Section IX and Fig. 2,
    # and the old misnumbered claim files are absent from disk.
    assert "claims/arxiv/quant-ph/0310137/section-iii-a-upper-bounds.yaml" in snap.result["claim_files"]
    assert "claims/arxiv/quant-ph/0310137/section-iv-a-upper-bounds.yaml" not in snap.result["claim_files"]
    assert not (REPO_ROOT / "claims/arxiv/quant-ph/0310137/section-iv-a-upper-bounds.yaml").exists()
    assert "claims/arxiv/1708.06298/section-ix-upper-bounds.yaml" in snap.result["claim_files"]
    assert "claims/arxiv/1708.06298/section-vi-upper-bounds.yaml" not in snap.result["claim_files"]
    assert not (REPO_ROOT / "claims/arxiv/1708.06298/section-vi-upper-bounds.yaml").exists()

    # 2. CRSS Table III notes match bound direction (no lower notes on d_upper or alpha/beta/gamma on d_lower),
    # and no unverified '[not read]' strings remain in cell/claim files.
    for cid, rec in snap.post_cells.items():
        claimed = rec.get("claimed") or {}
        for side in ("d_lower", "d_upper"):
            for src in (claimed.get(side) or {}).get("sources") or []:
                note = src.get("credit_note") or ""
                assert "not read" not in note.lower(), (cid, side, note)
                if src.get("arxiv") == "quant-ph/9608006":
                    if side == "d_upper":
                        assert "lower-bound construction note" not in note, (cid, note)
                    else:
                        assert not any(tag in note for tag in ("alpha:", "beta:", "gamma:")), (cid, note)

    # 3. Skipped unlocated Feng2002 records carry explicit [UNVERIFIED] marker.
    feng_rows = [r for r in snap.rows if r["paper_key"] == "Feng2002"]
    assert feng_rows and all("[UNVERIFIED]" in r["skip_reason"] for r in feng_rows)

    # 4. q=2, n=26..30, k=24..28 cells beyond CRSS Table III's k<=23 cutoff are populated from primary sources.
    assert "claims/arxiv/quant-ph/9704043/paper.yaml" in snap.result["paper_files"]
    assert "claims/arxiv/quant-ph/9608006/section-4-lower-bounds.yaml" in snap.result["claim_files"]
    for n in range(26, 31):
        for k in range(24, n - 1):
            cid = f"q2-n{n}-k{k}"
            claimed = snap.post_cells[cid]["claimed"]
            if n % 2 == 1 and k == n - 2:
                assert claimed["d_upper"]["value"] == 1
                assert any(s.get("arxiv") == "quant-ph/9704043" for s in claimed["d_upper"]["sources"])
            else:
                assert claimed["d_lower"]["value"] == 2
                assert any(s.get("arxiv") == "quant-ph/9608006" for s in claimed["d_lower"]["sources"])
                if n % 2 == 0 and k == n - 2:
                    assert any(s.get("arxiv") == "quant-ph/9704043" for s in claimed["d_lower"]["sources"])
                if n - k >= 4:
                    assert claimed["d_upper"]["value"] == 2
                    assert any(s.get("arxiv") == "0901.1968" for s in claimed["d_upper"]["sources"])
