"""Regression tests for the sidecar tables/extended/ archive, monotone union, and site UX."""

from __future__ import annotations

import csv
import importlib.util
import json
from pathlib import Path
import sys
from typing import Any

import pytest

from certbounds.lean_l3 import l3_obligation, regenerated_replay_lower_value
from certbounds.site.builder import build_site
from certbounds.site.data import V1_Q_VALUES, load_site_dataset
from certbounds.site.extended import build_extended_union, load_extended_table

REPO_ROOT = Path(__file__).resolve().parents[1]
EXTENDED_DIR = REPO_ROOT / "tables" / "extended"


def _load_extended_verify_module() -> Any:
    verify_py = EXTENDED_DIR / "verify.py"
    spec = importlib.util.spec_from_file_location("extended_verify", verify_py)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["extended_verify"] = mod
    prev = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec.loader.exec_module(mod)
    finally:
        sys.dont_write_bytecode = prev
    return mod


def test_extended_manifest_integrity() -> None:
    ext_verify = _load_extended_verify_module()
    hashed_count = ext_verify.verify_manifest(EXTENDED_DIR)
    assert hashed_count == 9


def test_extended_monotone_union_zero_conflicts_and_zero_regressions() -> None:
    dataset = load_site_dataset(REPO_ROOT)
    assert len(dataset.cells_by_id) == 3465

    raw_table = json.loads((EXTENDED_DIR / "data" / "bounds_table.json").read_text(encoding="utf-8"))
    ext_summary = raw_table["summary"]
    ext_cells = raw_table["cells"]

    expected_qs = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32]
    assert ext_summary["qs"] == expected_qs
    assert ext_summary["max_n"] == 60
    assert ext_summary["total_cells"] == 34020
    assert ext_summary["conflicts"] == 0
    assert ext_summary["lower_witnesses"] == 1446
    assert ext_summary["upper_certificates"] == 1318
    assert ext_summary["propagation_edges"] == 33750
    assert ext_summary["exact_cells"] == 13643
    assert len(ext_cells) == 34020

    # Every extended cell must satisfy e_lo <= e_hi.
    for cid, (e_lo, e_hi) in ext_cells.items():
        assert e_lo <= e_hi, f"Extended internal conflict at {cid}: {e_lo} > {e_hi}"

    # Every existing v1.2 cell must have 0 conflicts and 0 regressions under monotone union.
    n_le_30_union_exact = 0
    n_le_30_v1_exact = 0
    improved_lo = 0
    improved_hi = 0
    for cid, cs in dataset.cells_by_id.items():
        assert cid in ext_cells, f"Extended table missing v1.2 cell {cid}"
        c_lo = cs.certified_d_lower
        c_hi = cs.certified_d_upper
        assert c_lo is not None and c_hi is not None
        e_lo, e_hi = ext_cells[cid]
        u_lo = max(c_lo, e_lo)
        u_hi = min(c_hi, e_hi)
        assert u_lo <= u_hi, f"Conflict at {cid}: v1=({c_lo},{c_hi}) ext=({e_lo},{e_hi})"
        assert u_lo >= c_lo, f"Lower regression at {cid}: {u_lo} < {c_lo}"
        assert u_hi <= c_hi, f"Upper regression at {cid}: {u_hi} > {c_hi}"
        if c_lo == c_hi:
            n_le_30_v1_exact += 1
        if u_lo == u_hi:
            n_le_30_union_exact += 1
        if e_lo > c_lo:
            improved_lo += 1
        if e_hi < c_hi:
            improved_hi += 1

    assert n_le_30_v1_exact == 2174
    assert n_le_30_union_exact == 2339
    assert improved_lo == 534
    assert improved_hi == 0

    union_pair = build_extended_union(REPO_ROOT, dataset)
    assert union_pair is not None
    summary_feed, bounds_feed = union_pair
    assert summary_feed["total_cells"] == 34020
    assert summary_feed["extended_standalone_exact"] == 13643
    assert summary_feed["all_union_exact"] == 14767
    assert summary_feed["n_le_30_union_exact"] == 2339
    assert summary_feed["n_le_30_lower_improved"] == 534
    assert summary_feed["n_le_30_upper_improved"] == 0
    assert summary_feed["n_31_60_cells"] == 9765
    assert summary_feed["q_ge_11_cells"] == 20790
    assert summary_feed["conflicts"] == 0
    assert len(bounds_feed["cells"]) == 34020


def test_extended_witness_8way_shard_partition_exact_and_disjoint() -> None:
    ext_verify = _load_extended_verify_module()
    witness_path = EXTENDED_DIR / "data" / "lower_witnesses.jsonl"
    meta = []
    seen_ids: set[str] = set()
    for line in witness_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        rec = json.loads(line)
        assert rec["id"] not in seen_ids
        seen_ids.add(rec["id"])
        meta.append({"id": rec["id"], "q": rec["q"], "m": rec["m"], "n": rec["n"], "d": rec["d"]})
    assert len(meta) == 1446
    # Retired Wave 1 IDs must never be reused.
    for retired_id in ("w-0078", "w-0293", "w-0298", "w-0577", "w-0598"):
        assert retired_id not in seen_ids

    buckets = ext_verify.assign_shard_indices(meta, 8)
    assert len(buckets) == 8
    covered = [idx for bucket in buckets for idx in bucket]
    assert sorted(covered) == list(range(len(meta)))
    assert len(covered) == len(set(covered))
    assert sorted(len(bucket) for bucket in buckets) == [180, 180, 181, 181, 181, 181, 181, 181]


def test_build_site_emits_extended_union_view_and_ux(tmp_path: Path) -> None:
    out_dir = tmp_path / "site_out"
    build_site(REPO_ROOT, out_dir, validate=False)
    assert (out_dir / "extended" / "index.html").is_file()
    assert (out_dir / "api" / "extended" / "summary.json").is_file()
    assert (out_dir / "api" / "extended" / "bounds.json").is_file()
    assert (out_dir / "assets" / "extended.js").is_file()

    summary = json.loads((out_dir / "api" / "extended" / "summary.json").read_text(encoding="utf-8"))
    assert summary["total_cells"] == 34020
    assert summary["all_union_exact"] == 14767
    assert summary["conflicts"] == 0

    bounds = json.loads((out_dir / "api" / "extended" / "bounds.json").read_text(encoding="utf-8"))
    assert len(bounds["cells"]) == 34020

    comparison = (out_dir / "atlas" / "index.html").read_text(encoding="utf-8")
    intervals = (out_dir / "atlas" / "intervals.csv").read_text(encoding="ascii")
    assert intervals in comparison and "@@INTERVALS@@" not in comparison
    home = (out_dir / "index.html").read_text(encoding="utf-8")
    assert intervals in home and "@@INTERVALS@@" not in home
    assert 'id="dx-grid"' in home and 'id="qec-grid"' not in home
    assert "Stabilizer code distances through length 256" in home
    assert "Machine-checked bounds" in home
    assert "data-source=" not in home and "Preprint atlas" not in home
    assert "Version history" in comparison and "How verification works" in comparison
    assert 'href="../extended/"' in comparison
    assert 'id="dx-history"' in home
    assert "205 purity records" in comparison
    assert "purity claims" not in home + comparison
    for asset in ("assets/explorer.css", "assets/explorer.js"):
        assert asset in home and (out_dir / asset).is_file()
    assert 'href="#registry"' not in home
    assert 'href="expanded/current.csv"' in home
    assert 'href="atlas/current.csv"' in home
    assert 'href="atlas/"' in (out_dir / "index.html").read_text(encoding="utf-8")
    assert 'href="../atlas/"' in (out_dir / "extended" / "index.html").read_text(encoding="utf-8")
    rows = list(csv.reader(intervals.splitlines()))[1:]
    assert len(rows) == 34020
    current = (out_dir / "atlas" / "current.csv").read_text(encoding="ascii")
    header, *entries = csv.reader(current.splitlines())
    assert header == ["q", "n", "k", "lower", "upper"]
    assert entries == [row[:3] + row[-2:] for row in rows]
    seen = set()
    totals = [0] * 6
    for row in rows:
        q, n, k, a, b, c, d, e = map(int, row)
        key = f"q{q}-n{n}-k{k}"
        assert key not in seen
        seen.add(key)
        assert 1 <= a <= c <= d <= e <= b
        # Revision c74fc860 is the second snapshot in the paper.
        assert bounds["cells"][key][:2] == [c, b]
        flags = (a == b, c == b, d == e, c > a, d > c or e < b, d > a or e < b)
        totals = [x + y for x, y in zip(totals, flags)]
    assert totals == [14754, 14767, 20656, 554, 14639, 14929]
    assert set(bounds["source_tags"]) == {"v1_core", "extended_tier1", "union"}

    # Registry views send users to current bounds. Older snapshots live in history.
    assert 'id="dx-open-proof"' in home
    assert 'href="extended/' not in home
    for q in V1_Q_VALUES:
        q_html = (out_dir / f"q{q}" / "index.html").read_text(encoding="utf-8")
        assert 'src="../assets/legacy-grid.js"' in q_html
        assert f'href="../?q={q}"' in q_html
        assert 'href="../atlas/"' in q_html

    # /extended/ view: clean nav, separate status/source filters, zero Deferred tooltips, zero https:// in <main>.
    ext_html = (out_dir / "extended" / "index.html").read_text(encoding="utf-8")
    assert "Previous table" in ext_html
    assert "34,020" in ext_html
    assert "14,767" in ext_html
    assert "extended.js" in ext_html
    assert 'id="ext-status-filter"' in ext_html
    assert 'id="ext-source-filter"' in ext_html
    assert 'id="ext-alphabet-summary"' in ext_html
    assert "Deferred beyond current scope" not in ext_html
    for q in (11, 13, 16):
        assert f'href="../extended/?q={q}"' in ext_html
    assert 'href="#ext-alphabet-summary"' in ext_html
    for q in summary["qs"]:
        assert f'href="?q={q}"' in ext_html
    assert "https://" not in ext_html.split("<main", 1)[1].split("</main>", 1)[0]

    # extended.js deep-link support without innerHTML.
    ext_js = (out_dir / "assets" / "extended.js").read_text(encoding="utf-8")
    assert "URLSearchParams" in ext_js
    assert "history.replaceState" in ext_js
    assert "ext-source-filter" in ext_js
    assert "innerHTML" not in ext_js


def test_load_extended_table_verifies_manifest_digest(tmp_path: Path) -> None:
    fake_ext = tmp_path / "tables" / "extended"
    (fake_ext / "data").mkdir(parents=True)
    bt = fake_ext / "data" / "bounds_table.json"
    bt.write_text('{"summary":{},"cells":{}}\n', encoding="utf-8")
    (fake_ext / "manifest.json").write_text(
        json.dumps({"files": {"data/bounds_table.json": "0" * 64}}) + "\n",
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="SHA-256 mismatch"):
        load_extended_table(tmp_path)


def test_every_current_endpoint_has_traceable_evidence(tmp_path: Path) -> None:
    """Cover every selection, including exact distances with two different proofs."""
    from certbounds.site.evidence import evidence_feeds

    data = load_site_dataset(REPO_ROOT)
    table = (REPO_ROOT / "tables" / "atlas.csv").read_bytes()
    expected = {}
    for row in csv.reader(table.decode().splitlines()[1:]):
        q, n, k, _, _, _, d, e = map(int, row)
        expected[q, n, k] = (d, e)
    for name, payload in evidence_feeds(REPO_ROOT, data, table):
        (tmp_path / Path(name).name).write_bytes(payload)

    lean_files: dict[str, list[str]] = {}
    direct = shortened = covered = 0
    for q in sorted({key[0] for key in expected}):
        graph = json.loads((tmp_path / f"q{q}.json").read_bytes())
        inputs = json.loads((tmp_path / f"inputs-q{q}.json").read_bytes())
        nodes = graph["nodes"]
        checked: set[str] = set()
        active: set[str] = set()

        def trace(ref: str) -> None:
            if ref in checked:
                return
            assert ref not in active
            active.add(ref)
            node = nodes[ref]
            if ref.startswith(("w-", "u-", "e-")):
                raw = json.loads(inputs[ref])
                assert raw["id"] == ref
                assert (raw["q"], raw["n"], raw["k"]) == (node["q"], node["n"], node["k"])
                if ref.startswith("u-"):
                    assert raw["d"] - 1 == node["d"]
                if ref.startswith("e-"):
                    assert raw["parents"] == node["parents"]
            if node["rule"] == "seed":
                assert json.loads(inputs[ref])["kind"] == node["kind"]
            if node.get("tier") == "L3":
                assert node["lean"].startswith("lean/CertBounds/")
            for parent in node.get("parents", []):
                assert nodes[parent]["side"] == node["side"]
                trace(parent)
            active.remove(ref)
            checked.add(ref)

        for key, evidence in graph["cells"].items():
            n, k = map(int, key.split("-"))
            lo, hi = expected.pop((q, n, k))
            for side, value in (("lower", lo), ("upper", hi)):
                assert evidence[side]
                for ref in evidence[side]:
                    node = nodes[ref]
                    assert (node["q"], node["n"], node["k"], node["side"], node["d"]) == (q, n, k, side, value)
                    if ref.startswith("atlas-"):
                        if node["rule"] == "singleton_shortening":
                            shortened += 1
                        else:
                            direct += 1
                    trace(ref)
                covered += 1
            cell = data.cells_by_id.get(f"q{q}-n{n}-k{k}")
            assert evidence["record"] == bool(cell)
            if cell:
                for field, original in (("scoped", "subfamily_bounds"), ("history", "history")):
                    assert [r["verification"] for r in evidence[field]] == [
                        item["bound"]["verification_id"] for item in cell.record.get(original, [])
                    ]
                for old, source in zip(evidence["history"], cell.record.get("history", []), strict=True):
                    if "lean_decl" not in source["bound"]["certificate"]:
                        continue
                    bound = source["bound"]
                    expected_proof = l3_obligation(
                        cert_ptr=bound["certificate"], scope=bound["scope"], bound_value=bound["value"],
                        direction=source["direction"], q=q, n=n, k=k, superseded=True,
                        active_lower_value=regenerated_replay_lower_value(cell.record),
                    )
                    path, line = old["lean"].split("#L")
                    if path not in lean_files:
                        lean_files[path] = (REPO_ROOT / path).read_text().splitlines()
                    lines = lean_files[path][int(line) - 1:int(line) + 1]
                    header = " ".join(" ".join(lines).split(":=")[0].split())
                    assert header.endswith(expected_proof["lean_decl"].split(".")[-1] + " : " + expected_proof["statement"])
            for ref in evidence["previous"]:
                node = nodes[ref]
                assert node["d"] < lo if node["side"] == "lower" else node["d"] > hi
                trace(ref)
        assert checked == set(nodes)
        if q == 2:
            sample = graph["cells"]["5-1"]
            assert "84c3ccb4" in sample["history"][0]["artifact"]
            assert sample["history"][0]["lrat"] and sample["history"][0]["superseded"]
            assert "313ebdf4" in sample["scoped"][0]["artifact"]
            assert sample["scoped"][0]["family"] == "fq2_hermitian"
            assert all(nodes[p].get("tier") != "L2" for p in sample["lower"])
        if q == 3:
            seven = graph["cells"]["23-16"]
            assert "q3-n23-k16/upper" in seven["upper"]
            combined = nodes["q3-n23-k16/upper"]
            assert combined["d"] == 3 and combined["finite_census"]
            assert combined["proof_doc"] == "docs/design/ternary_rank7.md"
            assert "fd074a2a" in combined["artifact"]
            old_dual, = (r for r in seven["history"] if r["side"] == "upper")
            assert old_dual["d"] == 4 and "proof_doc" not in old_dual
            earlier = graph["cells"]["12-2"]["history"]
            links = {r["side"]: r["lean"] for r in earlier if r["tier"] == "L3"}
            assert "ReplayQ3.lean#L" in links["lower"]
            assert "Cells.lean#L" in links["upper"]
        if q == 4:
            assert nodes["q4-n10-k2/upper"]["proof_doc"] == "docs/design/ququart_spectrum.md"
            assert any(r.get("proof_doc") == "docs/design/ququart_linear.md"
                       for r in graph["cells"]["10-2"]["scoped"])
        if q == 5:
            assert graph["cells"]["28-19"]["lower"] == ["w-1433"]
            assert "q5-n28-k19/lower" in graph["cells"]["28-19"]["previous"]
            assert nodes["atlas-5-28-20"]["parents"] == ["atlas-5-27-21"]
    assert not expected
    assert (covered, direct, shortened) == (68040, 13, 963)
