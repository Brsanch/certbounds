"""Standalone expanded bounds archive reader, 3-way monotone union builder, and HTML renderer."""

from __future__ import annotations

import csv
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
    manifest_obj = json.loads(manifest_bytes.decode("utf-8"))
    expected_sha = manifest_obj.get("files", {}).get("data/bounds_table.json")
    if not isinstance(expected_sha, str) or len(expected_sha) != 64:
        raise ValueError(f"Manifest {manifest_path} missing valid SHA-256 for data/bounds_table.json")
    table_bytes = table_path.read_bytes()
    got_sha = hashlib.sha256(table_bytes).hexdigest()
    if got_sha != expected_sha:
        raise ValueError(
            f"SHA-256 mismatch for {table_path}: expected {expected_sha}, got {got_sha}"
        )
    table_obj = json.loads(table_bytes.decode("utf-8"))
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
    qs = [int(q) for q in exp_summary["qs"]]
    max_n = int(exp_summary["max_n"])
    raw_max_n_by_q = exp_summary.get("max_n_by_q")
    if isinstance(raw_max_n_by_q, dict):
        max_n_by_q = {q: int(raw_max_n_by_q[str(q)]) for q in qs}
    else:
        max_n_by_q = {q: max_n for q in qs}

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
                if not isinstance(pair, list) or len(pair) != 2:
                    raise ValueError(f"Expanded table invalid pair at {cid}: {pair!r}")
                e_lo, e_hi = int(pair[0]), int(pair[1])
                if e_lo > e_hi:
                    raise ValueError(f"Expanded table conflict at {cid}: {e_lo} > {e_hi}")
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
                elif n > 60 and q <= 9:
                    n_gt_60_cells += 1
                    if is_ex:
                        n_gt_60_exact += 1
                elif q >= 11:
                    q_ge_11_cells += 1
                    if is_ex:
                        q_ge_11_exact += 1

    expected_total = sum(m * (m + 3) // 2 for m in max_n_by_q.values())
    if len(union_cells) != expected_total:
        raise ValueError(
            f"Expanded union cell count mismatch: got {len(union_cells)}, expected {expected_total}"
        )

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
            "q": q,
            "max_n": q_max_n,
            "source_tags": bounds_feed["source_tags"],
            "cells": q_cells,
        }
    return out


def render_expanded_page(
    summary: dict[str, Any],
    *,
    dataset: SiteDataset,
    base: str,
    config: SiteConfig,
    has_extended: bool = True,
) -> str:
    """Render the static /expanded/ 3-way monotone union viewer consuming /api/expanded/*.json."""
    qs: list[int] = [int(q) for q in summary["qs"]]
    max_n = int(summary["max_n"])
    q_list_str = ", ".join(str(q) for q in qs)
    canonical_url = config.abs_url("expanded/")
    title = f"CertBounds — Expanded bounds archive (q in {{{qs[0]}..{qs[-1]}}}, n <= {max_n})"
    description = (
        f"Monotone interval union combining v1.2 machine-checked records, the verified n <= 60 "
        f"distance atlas, and the standalone tables/expanded/ archive across {len(qs)} prime-power "
        f"alphabets (q in {{{q_list_str}}}, n <= {max_n}; {summary['total_cells']:,} cells, "
        f"{summary['all_union_exact']:,} exact, 0 conflicts)."
    )

    max_n_by_q = {
        int(k): int(v)
        for k, v in (summary.get("max_n_by_q") or {str(q): max_n for q in qs}).items()
    }
    q_options = "\n".join(
        f'          <option value="{q}"{" selected" if q == 2 else ""}>q = {q} (n &le; {max_n_by_q[q]})</option>'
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
            f'<td class="mono">{qs_row["lower_improved_over_atlas"]:,}</td>'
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
                description=_root_dataset_description(dataset),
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
    body = f"""{nav_html}
  <main class="ext-main" data-ext-base="{_e(base)}">
    <section class="ext-hero">
      <h2>Expanded bounds archive (n &le; {max_n})</h2>
      <p class="ext-lead">
        Monotone interval union (<code>max(d_lower)</code>, <code>min(d_upper)</code>) combining
        the v1.2 registry (<code>cells/</code>, <code>n &le; 30</code>), the verified
        <code>n &le; 60</code> <a href="{_e(base)}">distance atlas</a>, and the standalone
        raw-matrix, algebraic-witness, and exact-&#x211A; Farkas sidecar archive
        <code>tables/expanded/</code> covering <code>q = 2</code> through <code>n = 256</code>,
        <code>q &isin; {{3..9}}</code> through <code>n = 100</code>, and
        <code>q &isin; {{11..32}}</code> through <code>n = 60</code>.
        Published v1.2 records and the pinned <code>n &le; 60</code> atlas remain unchanged.
      </p>
      <div class="ext-kpi-grid" role="region" aria-label="Expanded union summary metrics">
        <div class="ext-kpi"><span class="ext-kpi-val mono">{summary['total_cells']:,}</span><span class="ext-kpi-lbl">Total cells ({len(qs)} alphabets, n=1..{max_n})</span></div>
        <div class="ext-kpi"><span class="ext-kpi-val mono">{summary['all_union_exact']:,}</span><span class="ext-kpi-lbl">3-way union exact ({summary['all_union_open']:,} open)</span></div>
        <div class="ext-kpi"><span class="ext-kpi-val mono">{summary['n_gt_60_cells']:,}</span><span class="ext-kpi-lbl">Cells beyond n=60 ({summary['n_gt_60_exact']:,} exact)</span></div>
        <div class="ext-kpi"><span class="ext-kpi-val mono">+{summary['lower_improved_over_atlas']:,}</span><span class="ext-kpi-lbl">n&le;60 d_lower tightened vs atlas</span></div>
        <div class="ext-kpi"><span class="ext-kpi-val mono">{summary['lower_witnesses']:,} + {summary.get('algebraic_witnesses', 0):,}</span><span class="ext-kpi-lbl">Raw F_p + algebraic lower witnesses</span></div>
        <div class="ext-kpi"><span class="ext-kpi-val mono">{summary['upper_certificates']:,}</span><span class="ext-kpi-lbl">Exact-&#x211A; Farkas upper duals</span></div>
        <div class="ext-kpi"><span class="ext-kpi-val mono">{summary['propagation_edges']:,}</span><span class="ext-kpi-lbl">Propagation DAG edges</span></div>
        <div class="ext-kpi"><span class="ext-kpi-val mono">{summary['conflicts']}</span><span class="ext-kpi-lbl">Conflicts</span></div>
      </div>
      <p class="ext-meta">
        Sidecar manifest SHA-256: <code class="mono">{_e(summary['manifest_sha256'])}</code>
        &middot; Feeds: <a href="{_e(base)}api/expanded/summary.json">api/expanded/summary.json</a>
        &middot; <a href="{_e(base)}api/expanded/bounds.json">api/expanded/bounds.json</a>
      </p>
    </section>

    <section class="ext-controls" aria-label="Expanded table filters">
      <label class="ext-field">
        <span>Alphabet <code>q</code></span>
        <select id="exp-q-select">
{q_options}
        </select>
      </label>
      <label class="ext-field">
        <span>Length range <code>n</code></span>
        <select id="exp-n-range">
          <option value="1-30">1 &ndash; 30 (v1.2 range)</option>
          <option value="31-60">31 &ndash; 60</option>
          <option value="1-60">1 &ndash; 60 (atlas range)</option>
          <option value="61-100">61 &ndash; 100</option>
          <option value="101-256">101 &ndash; 256 (q = 2)</option>
          <option value="all" selected>1 &ndash; max n (all)</option>
        </select>
      </label>
      <label class="ext-field">
        <span>Status</span>
        <select id="exp-status-filter">
          <option value="all" selected>All cells</option>
          <option value="exact">Exact only</option>
          <option value="open">Open interval only</option>
        </select>
      </label>
      <label class="ext-field">
        <span>Source</span>
        <select id="exp-source-filter">
          <option value="all" selected>All sources</option>
          <option value="union">Tightened by expanded archive (union)</option>
          <option value="expanded_tier1">Expanded-only (n &gt; 60)</option>
          <option value="atlas">Distance atlas (n &le; 60)</option>
          <option value="v1_core">v1.2 core unchanged</option>
        </select>
      </label>
      <label class="ext-field">
        <span>Optional <code>k</code></span>
        <input id="exp-k-filter" type="number" min="0" max="{max_n}" placeholder="any">
      </label>
      <span id="exp-status-text" class="ext-status-text" aria-live="polite">Loading bounds feed&hellip;</span>
    </section>

    <div class="ext-legend" aria-label="Source tag legend">
      <span class="ext-tag ext-tag-v1_core">v1_core</span>
      <span>Matched or surpassed by v1.2 <code>cells/</code></span>
      <span class="ext-tag ext-tag-atlas">atlas</span>
      <span>Best interval from verified <code>n &le; 60</code> distance atlas</span>
      <span class="ext-tag ext-tag-union">union</span>
      <span><code>n &le; 60</code> cell tightened by <code>tables/expanded/</code></span>
      <span class="ext-tag ext-tag-expanded_tier1">expanded_tier1</span>
      <span>Expanded block length (<code>n &gt; 60</code>)</span>
    </div>

    <div class="ext-table-wrap">
      <table class="ext-table" id="exp-bounds-table">
        <thead>
          <tr>
            <th>Cell</th>
            <th>q</th>
            <th>n</th>
            <th>k</th>
            <th>d<sub>lower</sub></th>
            <th>d<sub>upper</sub></th>
            <th>Gap</th>
            <th>Source</th>
          </tr>
        </thead>
        <tbody id="exp-table-body">
          <tr><td colspan="8" class="ext-empty">Enable JavaScript to browse individual cells, or download the JSON feeds above.</td></tr>
        </tbody>
      </table>
    </div>
    <p id="exp-trunc-note" class="ext-meta" hidden></p>

    <section id="exp-alphabet-summary" class="ext-summary-section">
      <h3>Alphabet-by-alphabet union summary</h3>
      <div class="ext-table-wrap">
        <table class="ext-table">
          <thead>
            <tr>
              <th>q</th>
              <th>Max n</th>
              <th>Cells</th>
              <th>Union exact</th>
              <th>Union open</th>
              <th>Atlas exact (n&le;60)</th>
              <th>Expanded standalone</th>
              <th>d<sub>lower</sub> tightened vs atlas</th>
            </tr>
          </thead>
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
        extra_scripts=(f"{base}assets/expanded.js",),
    )
