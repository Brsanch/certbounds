"""Standalone expanded bounds archive reader, 3-way monotone union builder, and HTML renderer."""

from __future__ import annotations

from collections.abc import Iterator
import csv
import gzip
import hashlib
import html
import json
from pathlib import Path
from typing import Any

from certbounds.site.config import SiteConfig
from certbounds.site.data import SCHEMA_VERSION, SiteDataset
from certbounds.site.render import (
    _creator_json_ld,
    _data_download_ld,
    _nested_dataset_ref,
    _render_footer,
    _render_nav_chrome,
    _root_dataset_description,
    _wrap_page,
)

EXPANDED_DIR_RELPATH = "tables/expanded"
EXPANDED_TABLE_RELPATH = f"{EXPANDED_DIR_RELPATH}/data/bounds_table.json"
EXPANDED_MANIFEST_RELPATH = f"{EXPANDED_DIR_RELPATH}/manifest.json"
ATLAS_CSV_RELPATH = "tables/atlas.csv"
ATLAS_CSV_SHA256 = "d8fdb5f150fad9a2687f2362b5b0b37f3df3b5195fd7390acb7bb23f438a83c6"
EXPANDED_UNION_SCHEMA = "certbounds-expanded-union-v1"
EXPANDED_SOURCE_TAGS: tuple[str, ...] = ("v1_core", "atlas", "expanded_tier1", "union")


# Inputs pinned to the preprint release, independently of the mutable archive manifest.
PAPER_DATA = f"{EXPANDED_DIR_RELPATH}/horizon/shadow/data"
PAPER = {
    "title": "Shadow packing and quotient hyperplanes for additive quantum stabilizer codes",
    "doi": "10.5281/zenodo.25784456",
    "repo_url": "https://github.com/Brsanch/shadow-quotient-quantum-bounds",
    "version": "v1.1.0",
    "commit": "baad3fa96df8f5355d745755c40f69fcd256d2df",
}
_PAPER_SHA256 = {
    "comparison.csv": "759436cdd2a7f399e44cbde22db88f186042f6215ae81c0889c9a7ccd14990fa",
    "31-q2.jsonl.gz": "f0177ed1e6a53936fc7a2649d214b4b9ccf4a6e8c22dde25a213215822ee9238",
    "32-q2.jsonl.gz": "bc44455bc8a5bc0d4ae74e1f0de22fad887cdf2481619591f0a9d3936a85de23",
    "33-q2.jsonl.gz": "9617754d973b406a828da2334c3106ac8a1bb5ef7bdcc4025a875a53c59efd52",
    "33-q3.jsonl.gz": "e845cb77aab57d434ba4483245862089f6ed803a87eb84d81ccf994780ad02e1",
    "matrices.jsonl.gz": "d29f4f2fdf11e5e630cb6a3aae51d0de603300c8338d2e6ea3dd5e43cfedf5e8",
}


def _paper_input(repo_root: Path, name: str) -> bytes:
    path = repo_root / PAPER_DATA / name
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != _PAPER_SHA256[name]:
        raise ValueError(f"SHA-256 mismatch for {path}")
    return data


def _paper_bounds(repo_root: Path, cells: dict[str, list[Any]]) -> dict[str, dict[str, Any]]:
    """Index the released proofs. Historical comparison columns are never endpoints."""
    if not (repo_root / EXPANDED_DIR_RELPATH / "horizon").exists():
        return {}  # Legacy archive.
    raw = _paper_input(repo_root, "comparison.csv")
    out = {}
    for line, row in enumerate(csv.DictReader(raw.decode("ascii").splitlines()), start=2):
        cid = "q{q}-n{n}-k{k}".format(**row)
        upper, matched = int(row["upper"]), row["matched"] == "1"
        if cid not in cells or cells[cid][1] > upper or (matched and cells[cid][:2] != [upper, upper]):
            raise ValueError(f"Expanded bounds do not include published result at {cid}")
        out[cid] = {"line": line, "batch": int(row["batch"]), "upper": upper, "matched": matched}
    return out


def expanded_paper_feeds(
    repo_root: Path, bounds: dict[str, Any]
) -> Iterator[tuple[str, dict[str, Any]]]:
    """Extract individual proofs on demand at build time, preserving rational strings."""
    if not (index := bounds.get("paper_bounds")):
        return
    proofs: dict[str, dict[str, Any]] = {}
    matrices: dict[str, dict[str, Any]] = {}
    for name in _PAPER_SHA256:
        if not name.endswith(".gz"):
            continue
        for line in gzip.decompress(_paper_input(repo_root, name)).splitlines():
            rec = json.loads(line)
            cid = "q{q}-n{n}-k{k}".format(**rec)
            paper = index[cid]
            if name == "matrices.jsonl.gz":
                if rec["d"] != paper["upper"] or not paper["matched"]:
                    raise ValueError(f"Unexpected published matrix at {cid}")
                matrices[cid] = rec
            else:
                if name != f"{paper['batch']}-q{rec['q']}.jsonl.gz" or rec["d"] != paper["upper"] + 1:
                    raise ValueError(f"Unexpected published certificate at {cid}")
                proofs[cid] = rec
    if proofs.keys() != index.keys() or matrices.keys() != {cid for cid in index if index[cid]["matched"]}:
        raise ValueError("Incomplete published certificate or matrix coverage")
    for cid, paper in index.items():
        yield f"api/expanded/paper/{cid}.json", {
            "source": PAPER,
            "cell": cid,
            **paper,
            "certificate": proofs[cid],
            "matrix": matrices.get(cid),
        }


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out = dict(pairs)
    if len(out) != len(pairs):
        raise ValueError("Duplicate key in expanded archive")
    return out


def _e(value: Any) -> str:
    return html.escape("" if value is None else str(value), quote=True)


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def load_expanded_table(repo_root: Path) -> tuple[dict[str, Any], str] | None:
    """Load tables/expanded/data/bounds_table.json and manifest SHA-256 if present."""
    table_path = repo_root / EXPANDED_TABLE_RELPATH
    manifest_path = repo_root / EXPANDED_MANIFEST_RELPATH
    if not table_path.is_file():
        return None
    if not manifest_path.is_file():
        raise FileNotFoundError(
            f"Found {table_path} without companion manifest {manifest_path}"
        )
    manifest_bytes = manifest_path.read_bytes()
    manifest_obj = json.loads(manifest_bytes, object_pairs_hook=_unique_object)
    expected_sha = manifest_obj.get("files", {}).get("data/bounds_table.json")
    if not isinstance(expected_sha, str) or len(expected_sha) != 64:
        raise ValueError(f"Manifest {manifest_path} missing valid SHA-256 for data/bounds_table.json")
    table_bytes = table_path.read_bytes()
    got_sha = hashlib.sha256(table_bytes).hexdigest()
    if got_sha != expected_sha:
        raise ValueError(
            f"SHA-256 mismatch for {table_path}: expected {expected_sha}, got {got_sha}"
        )
    table_obj = json.loads(table_bytes, object_pairs_hook=_unique_object)
    manifest_sha256 = hashlib.sha256(manifest_bytes).hexdigest()
    return table_obj, manifest_sha256


def _load_atlas_bounds(repo_root: Path) -> dict[str, tuple[int, int]]:
    """Load verified tables/atlas.csv bounds when present in the repository."""
    atlas_path = repo_root / ATLAS_CSV_RELPATH
    if not atlas_path.is_file():
        return {}
    raw = atlas_path.read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(raw).hexdigest() != ATLAS_CSV_SHA256:
        raise ValueError(f"SHA-256 mismatch for {atlas_path}")
    out: dict[str, tuple[int, int]] = {}
    reader = csv.DictReader(raw.decode("ascii").splitlines())
    for row in reader:
        cid = f"q{int(row['q'])}-n{int(row['n'])}-k{int(row['k'])}"
        lo, hi = int(row["lower"]), int(row["upper"])
        if lo > hi:
            raise ValueError(f"Atlas conflict at {cid}: {lo} > {hi}")
        out[cid] = (lo, hi)
    return out


def build_expanded_union(
    repo_root: Path,
    dataset: SiteDataset,
) -> tuple[dict[str, Any], dict[str, Any]] | None:
    """Combine v1.2 cells, tables/atlas.csv, and tables/expanded via monotone union.

    Returns ``(summary_feed, bounds_feed)`` or ``None`` when ``tables/expanded/`` is absent.
    Raises ``ValueError`` on any conflict or malformed cell interval.
    """
    loaded = load_expanded_table(repo_root)
    if loaded is None:
        return None
    table_obj, manifest_sha256 = loaded
    atlas_cells = _load_atlas_bounds(repo_root)

    exp_summary = table_obj["summary"]
    exp_cells = table_obj["cells"]
    qs, max_n = exp_summary["qs"], exp_summary["max_n"]
    if (not isinstance(qs, list) or not qs or any(type(q) is not int or q < 2 for q in qs)
            or len(set(qs)) != len(qs)):
        raise ValueError("Invalid expanded alphabets")
    lengths = exp_summary.get("max_n_by_q", {str(q): max_n for q in qs})
    if (type(max_n) is not int or not isinstance(lengths, dict)
            or set(lengths) != {str(q) for q in qs}
            or any(type(n) is not int or n < 1 for n in lengths.values())
            or max(lengths.values()) != max_n):
        raise ValueError("Invalid expanded length limits")
    max_n_by_q = {q: lengths[str(q)] for q in qs}
    if not isinstance(exp_cells, dict) or len(exp_cells) != sum(m * (m + 3) // 2 for m in lengths.values()):
        raise ValueError("Expanded table cell count mismatch")

    union_cells: dict[str, list[Any]] = {}
    by_q: dict[str, dict[str, int]] = {}
    for q in qs:
        by_q[str(q)] = {
            "max_n": max_n_by_q[q],
            "total_cells": 0,
            "union_exact": 0,
            "union_open": 0,
            "expanded_standalone_exact": 0,
            "atlas_cells": 0,
            "atlas_exact": 0,
            "lower_improved_over_atlas": 0,
            "upper_improved_over_atlas": 0,
            "v1_cells": 0,
            "v1_exact": 0,
            "lower_improved_over_v1": 0,
            "upper_improved_over_v1": 0,
            "source_v1_core": 0,
            "source_atlas": 0,
            "source_expanded_tier1": 0,
            "source_union": 0,
        }

    exp_exact = 0
    union_exact = 0
    atlas_total = 0
    atlas_exact_total = 0
    lower_improved_over_atlas = 0
    upper_improved_over_atlas = 0
    n_le_30_cells = 0
    n_le_30_v1_exact = 0
    n_le_30_union_exact = 0
    n_le_30_lower_improved = 0
    n_le_30_upper_improved = 0
    n_31_60_cells = 0
    n_31_60_exact = 0
    n_gt_60_cells = 0
    n_gt_60_exact = 0
    q_ge_11_cells = 0
    q_ge_11_exact = 0

    for q in qs:
        q_stats = by_q[str(q)]
        q_max_n = max_n_by_q[q]
        for n in range(1, q_max_n + 1):
            for k in range(0, n + 1):
                cid = f"q{q}-n{n}-k{k}"
                if cid not in exp_cells:
                    raise ValueError(f"Expanded table missing cell {cid}")
                pair = exp_cells[cid]
                if (not isinstance(pair, list) or len(pair) != 2
                        or any(type(d) is not int or d < 1 for d in pair)):
                    raise ValueError(f"Expanded table invalid pair at {cid}: {pair!r}")
                e_lo, e_hi = pair
                if e_lo > e_hi or e_hi > _quantum_singleton(n, k):
                    raise ValueError(f"Expanded table conflict at {cid}: {pair} violates interval or Singleton limits")
                if e_lo == e_hi:
                    exp_exact += 1
                    q_stats["expanded_standalone_exact"] += 1

                v1_cell = dataset.cells_by_id.get(cid)
                atlas_pair = atlas_cells.get(cid)

                u_lo = e_lo
                u_hi = e_hi

                base_lo: int | None = None
                base_hi: int | None = None
                if v1_cell is not None:
                    c_lo = v1_cell.certified_d_lower
                    c_hi = v1_cell.certified_d_upper
                    base_lo = c_lo if c_lo is not None else 1
                    base_hi = c_hi if c_hi is not None else _quantum_singleton(n, k)
                    if base_lo > base_hi:
                        raise ValueError(f"v1.2 cell conflict at {cid}: {base_lo} > {base_hi}")
                    u_lo = max(u_lo, base_lo)
                    u_hi = min(u_hi, base_hi)

                if atlas_pair is not None:
                    a_lo, a_hi = atlas_pair
                    u_lo = max(u_lo, a_lo)
                    u_hi = min(u_hi, a_hi)
                    atlas_total += 1
                    q_stats["atlas_cells"] += 1
                    if a_lo == a_hi:
                        atlas_exact_total += 1
                        q_stats["atlas_exact"] += 1
                    if e_lo > a_lo:
                        lower_improved_over_atlas += 1
                        q_stats["lower_improved_over_atlas"] += 1
                    if e_hi < a_hi:
                        upper_improved_over_atlas += 1
                        q_stats["upper_improved_over_atlas"] += 1

                if u_lo > u_hi:
                    raise ValueError(
                        f"3-way monotone union conflict at {cid}: "
                        f"v1=({base_lo},{base_hi}) atlas={atlas_pair} exp=({e_lo},{e_hi}) union=({u_lo},{u_hi})"
                    )

                if v1_cell is not None and base_lo is not None and base_hi is not None:
                    q_stats["v1_cells"] += 1
                    if base_lo == base_hi:
                        q_stats["v1_exact"] += 1
                    improved_lo_v1 = u_lo > base_lo
                    improved_hi_v1 = u_hi < base_hi
                    if improved_lo_v1:
                        q_stats["lower_improved_over_v1"] += 1
                    if improved_hi_v1:
                        q_stats["upper_improved_over_v1"] += 1
                    if n <= 30:
                        if base_lo == base_hi:
                            n_le_30_v1_exact += 1
                        if improved_lo_v1:
                            n_le_30_lower_improved += 1
                        if improved_hi_v1:
                            n_le_30_upper_improved += 1

                    if not improved_lo_v1 and not improved_hi_v1:
                        tag = "v1_core"
                    elif atlas_pair is not None:
                        pre_lo = max(base_lo, atlas_pair[0])
                        pre_hi = min(base_hi, atlas_pair[1])
                        tag = "union" if (e_lo > pre_lo or e_hi < pre_hi) else "atlas"
                    else:
                        tag = "union"
                elif atlas_pair is not None:
                    a_lo, a_hi = atlas_pair
                    tag = "union" if (e_lo > a_lo or e_hi < a_hi) else "atlas"
                else:
                    tag = "expanded_tier1"

                union_cells[cid] = [u_lo, u_hi, tag]
                q_stats["total_cells"] += 1
                q_stats[f"source_{tag}"] += 1
                is_ex = u_lo == u_hi
                if is_ex:
                    union_exact += 1
                    q_stats["union_exact"] += 1
                else:
                    q_stats["union_open"] += 1

                if n <= 30 and q <= 9:
                    n_le_30_cells += 1
                    if is_ex:
                        n_le_30_union_exact += 1
                elif 31 <= n <= 60 and q <= 9:
                    n_31_60_cells += 1
                    if is_ex:
                        n_31_60_exact += 1
                elif n > 60:
                    n_gt_60_cells += 1
                    if is_ex:
                        n_gt_60_exact += 1
                if q >= 11:
                    q_ge_11_cells += 1
                    if is_ex:
                        q_ge_11_exact += 1

    expected_total = sum(m * (m + 3) // 2 for m in max_n_by_q.values())
    if len(union_cells) != expected_total:
        raise ValueError(
            f"Expanded union cell count mismatch: got {len(union_cells)}, expected {expected_total}"
        )

    for key, count in (("total_cells", expected_total), ("exact_cells", exp_exact),
                       ("open_cells", expected_total - exp_exact), ("conflicts", 0)):
        if key in exp_summary and (type(exp_summary[key]) is not int or exp_summary[key] != count):
            raise ValueError(f"Expanded summary mismatch for {key}")

    max_n_by_q_str = {str(q): max_n_by_q[q] for q in qs}
    summary_feed: dict[str, Any] = {
        "schema": EXPANDED_UNION_SCHEMA,
        "qs": qs,
        "max_n": max_n,
        "max_n_by_q": max_n_by_q_str,
        "total_cells": len(union_cells),
        "expanded_standalone_exact": exp_exact,
        "expanded_standalone_open": len(union_cells) - exp_exact,
        "atlas_cells": atlas_total,
        "atlas_exact": atlas_exact_total,
        "lower_improved_over_atlas": lower_improved_over_atlas,
        "upper_improved_over_atlas": upper_improved_over_atlas,
        "all_union_exact": union_exact,
        "all_union_open": len(union_cells) - union_exact,
        "n_le_30_cells": n_le_30_cells,
        "n_le_30_v1_exact": n_le_30_v1_exact,
        "n_le_30_union_exact": n_le_30_union_exact,
        "n_le_30_lower_improved": n_le_30_lower_improved,
        "n_le_30_upper_improved": n_le_30_upper_improved,
        "n_31_60_cells": n_31_60_cells,
        "n_31_60_exact": n_31_60_exact,
        "n_gt_60_cells": n_gt_60_cells,
        "n_gt_60_exact": n_gt_60_exact,
        "q_ge_11_cells": q_ge_11_cells,
        "q_ge_11_exact": q_ge_11_exact,
        "lower_witnesses": int(exp_summary["lower_witnesses"]),
        "algebraic_witnesses": int(exp_summary.get("algebraic_witnesses", 0)),
        "upper_certificates": int(exp_summary["upper_certificates"]),
        "propagation_edges": int(exp_summary["propagation_edges"]),
        "conflicts": 0,
        "manifest_sha256": manifest_sha256,
        "by_q": by_q,
    }
    bounds_feed: dict[str, Any] = {
        "schema": EXPANDED_UNION_SCHEMA,
        "qs": qs,
        "max_n": max_n,
        "max_n_by_q": max_n_by_q_str,
        "source_tags": list(EXPANDED_SOURCE_TAGS),
        "cells": union_cells,
    }
    paper_bounds = _paper_bounds(repo_root, union_cells)
    if paper_bounds:
        bounds_feed["paper_bounds"] = paper_bounds
        summary_feed["paper"] = {
            **PAPER,
            "bounds": len(paper_bounds),
            "attained": sum(row["matched"] for row in paper_bounds.values()),
        }
    # The same grid dimensions can describe different endpoints or paper evidence.
    content = json.dumps([summary_feed, bounds_feed], sort_keys=True, separators=(",", ":"))
    generation = hashlib.sha256(content.encode("utf-8")).hexdigest()
    summary_feed["generation"] = bounds_feed["generation"] = generation
    return summary_feed, bounds_feed


def split_expanded_bounds_by_q(bounds_feed: dict[str, Any]) -> dict[int, dict[str, Any]]:
    """Split expanded union bounds into per-alphabet JSON feeds for fast browser loading."""
    qs = [int(q) for q in bounds_feed["qs"]]
    max_n_by_q = {int(k): int(v) for k, v in bounds_feed["max_n_by_q"].items()}
    all_cells = bounds_feed["cells"]
    out: dict[int, dict[str, Any]] = {}
    for q in qs:
        q_max_n = max_n_by_q[q]
        q_cells = {
            f"q{q}-n{n}-k{k}": all_cells[f"q{q}-n{n}-k{k}"]
            for n in range(1, q_max_n + 1)
            for k in range(0, n + 1)
        }
        out[q] = {
            "schema": bounds_feed["schema"],
            "generation": bounds_feed["generation"],
            "q": q,
            "max_n": q_max_n,
            "source_tags": bounds_feed["source_tags"],
            "cells": q_cells,
        }
        paper = {cid: row for cid, row in bounds_feed.get("paper_bounds", {}).items() if cid in q_cells}
        if paper:
            out[q]["paper_bounds"] = paper
    return out


def split_expanded_grid_by_q(
    repo_root: Path,
    bounds_feed: dict[str, Any],
) -> dict[int, dict[str, Any]]:
    """Build compact flat-array per-alphabet feeds for fast homepage 2D explorer loading."""
    qs = [int(q) for q in bounds_feed["qs"]]
    max_n_by_q = {int(k): int(v) for k, v in bounds_feed["max_n_by_q"].items()}
    all_cells = bounds_feed["cells"]
    paper_bounds = bounds_feed.get("paper_bounds") or {}
    atlas_cells = _load_atlas_bounds(repo_root)
    tag_index = {tag: str(i) for i, tag in enumerate(EXPANDED_SOURCE_TAGS)}
    if len(tag_index) > 10:
        raise ValueError("Compact grid feed supports at most 10 source tags")

    out: dict[int, dict[str, Any]] = {}
    for q in qs:
        q_max_n = max_n_by_q[q]
        lo_arr: list[int] = []
        hi_arr: list[int] = []
        tag_chars: list[str] = []
        atlas_max_n = 0
        atlas_count = 0
        atlas_deltas: dict[str, list[int]] = {}
        paper_compact: dict[str, list[int]] = {}
        idx = 0
        for n in range(1, q_max_n + 1):
            for k in range(0, n + 1):
                cid = f"q{q}-n{n}-k{k}"
                lo, hi, tag = all_cells[cid]
                lo_arr.append(lo)
                hi_arr.append(hi)
                tag_chars.append(tag_index[tag])
                if cid in atlas_cells:
                    a_lo, a_hi = atlas_cells[cid]
                    atlas_count += 1
                    if n > atlas_max_n:
                        atlas_max_n = n
                    if a_lo != lo or a_hi != hi:
                        atlas_deltas[str(idx)] = [a_lo, a_hi]
                if cid in paper_bounds:
                    pb = paper_bounds[cid]
                    paper_compact[str(idx)] = [
                        int(pb["upper"]),
                        1 if pb["matched"] else 0,
                        int(pb["batch"]),
                        int(pb["line"]),
                    ]
                idx += 1
        expected_atlas = atlas_max_n * (atlas_max_n + 3) // 2
        if atlas_count != expected_atlas:
            raise ValueError(f"Non-triangular atlas coverage for q={q}: {atlas_count} != {expected_atlas}")
        feed: dict[str, Any] = {
            "generation": bounds_feed["generation"],
            "q": q,
            "max_n": q_max_n,
            "tags": list(EXPANDED_SOURCE_TAGS),
            "lo": lo_arr,
            "hi": hi_arr,
            "tag": "".join(tag_chars),
            "atlas_max_n": atlas_max_n,
        }
        if atlas_deltas:
            feed["atlas_deltas"] = atlas_deltas
        if paper_compact:
            feed["paper"] = paper_compact
        out[q] = feed
    return out


def render_expanded_page(
    summary: dict[str, Any],
    *,
    dataset: SiteDataset,
    script_sha256: str,
    base: str,
    config: SiteConfig,
    has_extended: bool = True,
) -> str:
    """Render the static /expanded/ 3-way monotone union viewer consuming /api/expanded/*.json."""
    qs: list[int] = [int(q) for q in summary["qs"]]
    max_n = int(summary["max_n"])
    generation = summary["generation"]
    q_list_str = ", ".join(str(q) for q in qs)
    canonical_url = config.abs_url("expanded/")
    title = f"CertBounds — Expanded bounds archive (q in {{{qs[0]}..{qs[-1]}}}, n <= {max_n})"
    description = (
        f"Monotone interval union combining v1.2 machine-checked records, the verified n <= 60 "
        f"distance atlas, and the standalone tables/expanded/ archive across {len(qs)} prime-power "
        f"alphabets (q in {{{q_list_str}}}, n <= {max_n}; {summary['total_cells']:,} cells, "
        f"{summary['all_union_exact']:,} exact, {summary['conflicts']} conflicts)."
    )

    max_n_by_q = {
        int(k): int(v)
        for k, v in (summary.get("max_n_by_q") or {str(q): max_n for q in qs}).items()
    }
    q_options = "\n".join(
        f'          <option value="{q}" data-max-n="{max_n_by_q[q]}">q = {q} · n &le; {max_n_by_q[q]}</option>'
        for q in qs
    )
    by_q_rows = []
    for q in qs:
        qs_row = summary["by_q"][str(q)]
        q_max_n = int(qs_row.get("max_n", max_n_by_q[q]))
        by_q_rows.append(
            f"          <tr>"
            f'<td class="mono"><a href="?q={q}">{q}</a></td>'
            f'<td class="mono">{q_max_n}</td>'
            f'<td class="mono">{qs_row["total_cells"]:,}</td>'
            f'<td class="mono">{qs_row["union_exact"]:,}</td>'
            f'<td class="mono">{qs_row["union_open"]:,}</td>'
            f'<td class="mono">{qs_row["atlas_exact"]:,}</td>'
            f'<td class="mono">{qs_row["expanded_standalone_exact"]:,}</td>'
            f'<td><a href="{_e(base)}api/expanded/q{q}.json?v={_e(generation)}" download>q{q}.json</a></td>'
            f"</tr>"
        )
    by_q_table_html = "\n".join(by_q_rows)

    creator = _creator_json_ld(config)
    json_ld = [
        {
            "@context": "https://schema.org",
            "@type": "Dataset",
            "@id": canonical_url,
            "name": f"CertBounds expanded bounds archive ({len(qs)} alphabets, n <= {max_n})",
            "description": description,
            "url": canonical_url,
            "version": SCHEMA_VERSION,
            "license": config.data_license_url,
            "isAccessibleForFree": True,
            "creator": creator,
            "author": creator,
            "isPartOf": _nested_dataset_ref(
                dataset_id=config.abs_url(""),
                name=config.site_name,
                description=_root_dataset_description(dataset, expanded_summary=summary),
                config=config,
            ),
            "distribution": [
                _data_download_ld(
                    "Expanded union summary JSON",
                    "application/json",
                    config.abs_url("api/expanded/summary.json"),
                ),
                _data_download_ld(
                    "Expanded union bounds JSON",
                    "application/json",
                    config.abs_url("api/expanded/bounds.json"),
                ),
            ],
        }
    ]

    paper_intro = ""
    paper_option = ""
    paper_note = ""
    if paper := summary.get("paper"):
        doi_url = f"https://doi.org/{paper['doi']}"
        source = f"{paper['repo_url']}/blob/{paper['commit']}"
        json_ld[0]["citation"] = doi_url
        paper_intro = f"""
      <div class="exp-paper">
        <div><strong>Shadow packing and quotient hyperplanes</strong>
          <span>{paper['bounds']} upper bounds · {paper['attained']} attaining matrices</span></div>
        <a id="exp-example" href="?q=3&amp;n=90&amp;k=82#evidence">See why [[90, 82, 3]]<sub>3</sub> is exact &rarr;</a>
        <a id="exp-doi" href="{_e(doi_url)}">DOI {_e(paper['doi'])}</a>
      </div>"""
        paper_option = '<option value="paper">Paper bounds</option>'
        paper_note = f"""
      <p>Bryan Sanchez, <cite>{_e(paper["title"])}</cite>, {_e(paper["version"])}.
        <a href="{_e(doi_url)}">Preprint</a> ·
        <a id="exp-comparison" href="{_e(source)}/data/comparison.csv">Comparison table</a> ·
        <a id="exp-verifier" href="{_e(source)}/verify.py">Exact verifier</a> ·
        <a href="?q=2&amp;source=paper">Binary bounds</a> ·
        <a href="?q=3&amp;source=paper">Ternary bounds</a>.
        The upper certificates exclude distance one higher than the displayed bound.
        The historical comparison values do not enter the calculation.</p>"""

    nav_html = _render_nav_chrome(
        base=base,
        active_nav="expanded",
        active_q=None,
        has_extended=has_extended,
        has_expanded=True,
    )
    footer_html = _render_footer(
        base=base,
        active_q=None,
        has_extended=has_extended,
        has_expanded=True,
    )
    atlas_ref = f'<a href="{_e(base)}atlas/">distance atlas</a>' if has_extended else "distance atlas"
    body = f"""{nav_html}
  <main class="ext-main exp-main" data-ext-base="{_e(base)}" data-generation="{_e(generation)}" data-has-atlas="{int(has_extended)}">
    <section aria-label="Expanded union summary">
      <div class="exp-head">
        <div>
          <h2>Expanded bounds archive</h2>
          <p>Additive stabilizer codes · <a href="#exp-alphabet-summary">{len(qs)} alphabets</a> · lengths 1&ndash;{max_n}</p>
        </div>
        <dl class="exp-totals">
          <div><dt>Cells</dt><dd>{summary["total_cells"]:,}</dd></div>
          <div><dt>Exact</dt><dd>{summary["all_union_exact"]:,}</dd></div>
          <div><dt>Open</dt><dd>{summary["all_union_open"]:,}</dd></div>
          <div><dt>Conflicts</dt><dd>{summary["conflicts"]}</dd></div>
        </dl>
      </div>{paper_intro}
    </section>

    <section class="exp-controls" aria-label="Expanded table filters">
      <label>Alphabet q
        <select id="exp-q-select">
{q_options}
        </select>
      </label>
      <label>Length range
        <select id="exp-n-range">
          <option value="all">All lengths</option>
          <option value="1-30">1 &ndash; 30</option>
          <option value="31-60">31 &ndash; 60</option>
          <option value="1-60">1 &ndash; 60</option>
          <option value="61-100">61 &ndash; 100</option>
          <option value="101-{max_n}">101 &ndash; {max_n}</option>
        </select>
      </label>
      <label>Length n<input id="exp-n-filter" type="number" inputmode="numeric" min="1" max="{max_n}" placeholder="Any"></label>
      <label>Dimension k<input id="exp-k-filter" type="number" inputmode="numeric" min="0" max="{max_n}" placeholder="Any"></label>
      <label>Status
        <select id="exp-status-filter">
          <option value="all">All cells</option>
          <option value="exact">Exact</option>
          <option value="open">Open</option>
        </select>
      </label>
      <label>Source
        <select id="exp-source-filter">
          <option value="all">All sources</option>{paper_option}
          <option value="union">Tightened</option>
          <option value="expanded_tier1">Expanded</option>
          <option value="atlas">Atlas</option>
          <option value="v1_core">Core</option>
        </select>
      </label>
      <button id="exp-reset" type="button">Reset</button>
    </section>

    <section id="evidence" aria-label="Cell evidence" hidden></section>
    <section aria-label="Filtered cells">
      <div class="exp-results">
        <strong id="exp-status-text" aria-live="polite">Select a cell for details</strong>
        <a href="#exp-method">How to read the table</a>
        <nav id="exp-pages" aria-label="Results pages" hidden>
          <button type="button" id="exp-previous" aria-label="Previous page">&larr;</button>
          <label>Page <input id="exp-page" type="number" inputmode="numeric" min="1" value="1"></label>
          <span id="exp-page-count"></span>
          <button type="button" id="exp-next" aria-label="Next page">&rarr;</button>
        </nav>
      </div>
      <div class="ext-table-wrap exp-scroll" tabindex="0" role="region" aria-label="Bounds by length and dimension">
        <table class="ext-table" id="exp-bounds-table" aria-label="Bounds by cell">
          <thead><tr>
            <th>Cell</th><th>n</th><th>k</th><th>Lower</th><th>Upper</th><th>Gap</th><th>Status</th><th>Source</th>
          </tr></thead>
          <tbody id="exp-table-body">
            <tr><td colspan="8" class="ext-empty">Enable JavaScript to browse, or use the JSON downloads below.</td></tr>
          </tbody>
        </table>
      </div>
    </section>

    <section id="exp-method">
      <h3>How to read the table</h3>
      <p>For each (q, n, k), the table takes the largest lower bound and the smallest upper bound.
        Their difference is the gap. An exact cell has gap zero. At k = 0, distance means the minimum
        nonzero stabilizer weight.</p>
      <p><strong>Core</strong> retains the v1.2 interval through n = 30.
        <strong>Atlas</strong> uses the {atlas_ref} through n = 60 together with any core bound.
        <strong>Tightened</strong> marks a further improvement from the expanded archive.
        <strong>Expanded</strong> covers lengths beyond 60.
        Select a cell to see its bounds and available evidence.</p>{paper_note}
      <p><a id="exp-archive" href="{_e(config.repo_url)}/tree/main/tables/expanded">Standalone archive</a> ·
        {summary['lower_witnesses']:,} native + {summary.get('algebraic_witnesses', 0):,} construction lower records ·
        {summary['upper_certificates']:,} upper records · {summary['propagation_edges']:,} propagation edges ·
        {summary['expanded_standalone_exact']:,} standalone exact.</p>
      <p class="ext-meta">Manifest SHA-256 <code>{_e(summary['manifest_sha256'])}</code> ·
        <a href="{_e(base)}api/expanded/summary.json?v={_e(generation)}">Summary JSON</a> ·
        <a href="{_e(base)}api/expanded/bounds.json?v={_e(generation)}">Full table JSON</a></p>
    </section>

    <section id="exp-alphabet-summary">
      <h3>Coverage by alphabet</h3>
      <div class="ext-table-wrap" tabindex="0" role="region" aria-label="Coverage by alphabet">
        <table class="ext-table" aria-label="Exact and open cells by alphabet">
          <thead><tr>
            <th>q</th><th>Max n</th><th>Cells</th><th>Exact</th><th>Open</th>
            <th>Atlas exact (n &le; 60)</th><th>Standalone exact</th><th>Download</th>
          </tr></thead>
          <tbody>
{by_q_table_html}
          </tbody>
        </table>
      </div>
    </section>
  </main>
{footer_html}"""

    return _wrap_page(
        title=title,
        description=description,
        canonical_url=canonical_url,
        base=base,
        body_html=body,
        config=config,
        json_ld=json_ld,
        extra_scripts=(f"{base}assets/expanded.js?v={script_sha256}",),
    )
