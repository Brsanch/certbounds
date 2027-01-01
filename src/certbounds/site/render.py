"""Deterministic HTML rendering for CertBounds static views (Grid, Cell Drawer, Paper Scorecard)."""

from __future__ import annotations

import html
import json
import re
from typing import Any, Mapping, Sequence
from urllib.parse import quote
from xml.sax.saxutils import escape as xml_escape

from certbounds.site.config import DEFAULT_REPO_URL, SiteConfig, make_site_config
from certbounds.site.highlights import (
    HighlightEntry,
    ProfileGroup,
    SiteHighlights,
    collect_highlights,
)
from certbounds.site.left_to_certify import (
    BestBound, SlotProblem, PROBLEM_STATUS_CLASSES, PROBLEM_STATUS_LABELS, status_counts,
)
from certbounds.site.data import (
    CERTIFIED_TRUST_LEVELS,
    CLAIM_STATUSES,
    DEFERRED_Q_VALUES,
    SCHEMA_VERSION,
    V1_N_MAX,
    V1_N_MIN,
    V1_Q_VALUES,
    CellSummary,
    LinkedClaimRef,
    PaperBundle,
    SiteDataset,
    cell_pretty_url_path,
    gap_fill_bucket,
    grid_fill,
    grid_legend_key,
    public_text,
    public_proves_text,
    cell_yaml_relpath,
    has_finite_census,
    upper_exclusion,
    claim_anchor_slug,
    compute_claim_bound_progress,
    parse_cell_id,
    summarize_cell,
    weakest_trust_level,
)

_EXTERNAL_HTTP_RE = re.compile(r"^https?://[^\s\"'<>]+$")

# Chip bar: seed/exact chips are shown inline only when there are at most this many.
QUICK_CHIP_INLINE_MAX = 30

_Q_DIM_LABELS: dict[int, str] = {
    2: "qubit",
    3: "qutrit",
    4: "ququart",
    5: "ququint",
    7: "7-level qudit",
    8: "8-level qudit",
    9: "9-level qudit",
}


def _q_scope_label() -> str:
    return ", ".join(str(q) for q in V1_Q_VALUES)


def _e(value: Any) -> str:
    return html.escape("" if value is None else str(value), quote=True)


def _safe_external_href(url: Any) -> str | None:
    if isinstance(url, str) and _EXTERNAL_HTTP_RE.fullmatch(url):
        return url
    return None


def _short_hash(value: str) -> str:
    if (value.startswith("sha256:") or value.startswith("cells:")) and len(value) > 20:
        prefix, digest = value.split(":", 1)
        return f"{prefix}:{digest[:8]}...{digest[-4:]}"
    return value


def lean_decl_is_redundant(verification_id: str, lean_decl: str) -> bool:
    """True when the verification id already names this Lean declaration."""
    shown = _short_hash(verification_id)
    return lean_decl in {verification_id, shown} or verification_id in {lean_decl, f"lean:{lean_decl}"} or shown in {
        lean_decl,
        f"lean:{lean_decl}",
    }


def _cert_kind_short(cert: dict[str, Any] | None) -> str:
    if not isinstance(cert, dict):
        return "certificate"
    kind = str(cert.get("certificate_kind", ""))
    if kind == "stabilizer_cut_rank":
        return "cut rank"
    if kind == "stabilizer_and_lrat":
        return "stab+LRAT"
    if kind == "stabilizer_and_logical_cap":
        return "logical cap"
    if kind == "class_nonexistence_lrat":
        return "class UNSAT"
    if kind == "lp_farkas_exact":
        return "LP dual"
    if kind == "propagation_step":
        prop = cert.get("propagation") if isinstance(cert.get("propagation"), dict) else {}
        return f"prop:{prop.get('rule', 'step')}"
    if kind == "closed_form_bound":
        formula = str(cert.get("bound_formula", ""))
        return "Singleton" if formula == "quantum_singleton" else formula
    if kind == "lean_theorem":
        return "Lean 4"
    if kind == "cell_registry_discharge":
        n_dc = len(cert.get("discharged_cells") or [])
        return f"{n_dc} cell{'s' if n_dc != 1 else ''} in cells/"
    return kind or "certificate"


def _doi_url(doi: str) -> str:
    return "https://doi.org/" + quote(doi, safe="/")


def _render_contributor(contrib: dict[str, Any]) -> str:
    parts = [_e(contrib.get("name", ""))]
    orcid = contrib.get("orcid")
    if isinstance(orcid, str) and orcid:
        orcid_href = f"https://orcid.org/{quote(orcid, safe='')}"
        parts.append(f'<a href="{_e(orcid_href)}" target="_blank" rel="noopener">ORCID {_e(orcid)}</a>')
    github = contrib.get("github")
    if isinstance(github, str) and github:
        gh_href = f"https://github.com/{quote(github, safe='')}"
        parts.append(f'<a href="{_e(gh_href)}" target="_blank" rel="noopener">@{_e(github)}</a>')
    doi = contrib.get("doi")
    if isinstance(doi, str) and doi:
        doi_href = _doi_url(doi)
        parts.append(f'<a href="{_e(doi_href)}" target="_blank" rel="noopener">doi:{_e(doi)}</a>')
    role = contrib.get("role")
    if isinstance(role, str) and role and role != "human":
        parts.append(f"[{_e(role)}]")
    return " ".join(parts)


def _render_sources_html(sources: list[dict[str, Any]]) -> str:
    rows: list[str] = []
    for src in sources:
        if not (src.get("doi") or src.get("arxiv") or src.get("repo_url")):
            continue
        bits: list[str] = []
        doi = src.get("doi")
        if isinstance(doi, str) and doi:
            doi_href = _doi_url(doi)
            bits.append(f'<a href="{_e(doi_href)}" target="_blank" rel="noopener">doi:{_e(doi)}</a>')
        arxiv = src.get("arxiv")
        if isinstance(arxiv, str) and arxiv:
            ver = str(src.get("version", ""))
            arxiv_href = f"https://arxiv.org/abs/{quote(arxiv + ver, safe='/.')}"
            bits.append(f'<a href="{_e(arxiv_href)}" target="_blank" rel="noopener">arXiv:{_e(arxiv + ver)}</a>')
        repo_url = _safe_external_href(src.get("repo_url"))
        if repo_url is not None:
            commit = src.get("commit")
            if isinstance(commit, str) and commit:
                href = f"{repo_url}/tree/{quote(commit, safe='')}"
                label = f"{repo_url.removeprefix('https://').removeprefix('http://')}@{commit[:8]}"
            else:
                href = repo_url
                label = repo_url.removeprefix("https://").removeprefix("http://")
            if _safe_external_href(href) is not None:
                bits.append(f'<a href="{_e(href)}" target="_blank" rel="noopener">{_e(label)}</a>')
        accessed = src.get("accessed")
        if isinstance(accessed, str) and accessed:
            bits.append(f"accessed {_e(accessed)}")
        note = src.get("credit_note")
        suffix = f" &mdash; {_e(public_text(note))}" if isinstance(note, str) and note else ""
        rows.append(f'<div class="meta-line">{" &middot; ".join(bits)}{suffix}</div>')
    return "\n".join(rows)


def _render_nav_chrome(
    *,
    base: str,
    active_nav: str,  # "grid" | "highlights" | "papers" | "extended" | "expanded"
    active_q: int | None,
    has_extended: bool = False,
    has_expanded: bool = False,
) -> str:
    if active_nav == "expanded":
        # The full alphabet selector belongs alongside the length filters.
        history = f'<a href="{_e(base)}atlas/">Version history</a>' if has_extended else ""
        return f"""  <header class="exp-header">
    <h1><a href="{_e(base)}"><svg width="29" height="29" viewBox="0 0 30 30" fill="currentColor" aria-hidden="true">
      <path d="M1 1h8v8H1zm0 10h8v8H1zm0 10h8v8H1zm10 0h8v8h-8z"/><path fill="#82aaff" d="M11 11h8v8h-8zm10 10h8v8h-8z"/>
    </svg>CertBounds</a></h1>
    <nav aria-label="Primary navigation">
      <a href="{_e(base)}">Atlas</a>
      <a href="{_e(base)}expanded/" aria-current="page">Expanded</a>
      <a href="{_e(base)}highlights/">Highlights</a>
      <a href="{_e(base)}papers/">Papers</a>
      {history}
    </nav>
    <a href="{_e(base)}api/expanded/bounds.json" download>&darr; All bounds (JSON)</a>
  </header>"""
    q_pills: list[str] = []
    for q in V1_Q_VALUES:
        cls = "seg-item seg-active" if (active_nav == "grid" and active_q == q) else "seg-item"
        href = f"{base}?q={q}" if has_extended else f"{base}q{q}/index.html"
        q_pills.append(f'<a class="{cls}" href="{_e(href)}">q={_e(q)}</a>')
    q_scope = _q_scope_label()
    if active_nav == "extended":
        for q in DEFERRED_Q_VALUES:
            q_pills.append(
                f'<a class="seg-item" href="{_e(base)}extended/?q={_e(q)}" '
                f'title="View q={_e(q)} in Extended Bounds Union (n &lt;= 60)">q={_e(q)}</a>'
            )
        q_pills.append(
            '<a class="seg-item" href="#ext-alphabet-summary" '
            'title="Jump to all 18 alphabets (q = 2..32)">q=17..32</a>'
        )
    elif has_extended:
        q_pills.append(f'<a class="seg-item" href="{_e(base)}index.html">All 18 alphabets</a>')
    else:
        for q in DEFERRED_Q_VALUES:
            q_pills.append(
                f'<span class="seg-item seg-disabled" aria-disabled="true" '
                f'title="Deferred beyond current scope (q in {{{q_scope}}}, n <= {V1_N_MAX})">q={_e(q)}</span>'
            )

    grid_cls = "seg-item seg-active" if active_nav == "grid" else "seg-item"
    highlights_cls = "seg-item seg-active" if active_nav == "highlights" else "seg-item"
    papers_cls = "seg-item seg-active" if active_nav == "papers" else "seg-item"
    grid_href = f"{base}q{active_q}/index.html" if active_q in V1_Q_VALUES else f"{base}index.html"
    if has_extended:
        grid_href = f"{base}?q={active_q}" if active_q else f"{base}index.html"
    highlights_href = f"{base}highlights/index.html"
    papers_href = f"{base}papers/index.html"
    expanded_link = ""
    if has_expanded:
        expanded_link = f'\n      <a class="seg-item" href="{_e(base)}expanded/">Expanded</a>'
    extended_link = ""
    if has_extended:
        ext_cls = "seg-item seg-active" if active_nav == "extended" else "seg-item"
        extended_link = f'\n      <a class="{ext_cls}" href="{_e(base)}atlas/">Version history</a>'

    return f"""  <header class="site-header">
    <div class="brand-block">
      <h1 class="brand-title"><a href="{_e(base)}index.html">CertBounds</a></h1>
      <span class="brand-sub">Machine-checked [[n, k, d]]<sub>q</sub> bounds &amp; identifier-indexed paper claims</span>
    </div>
  </header>
  <nav class="toolbar" aria-label="Primary navigation">
    <div class="seg-bar" role="group" aria-label="Qudit dimension selector">
      {"".join(q_pills)}
    </div>
    <div class="scope-pill">Scope: <code>additive_stabilizer</code></div>
    <div class="seg-bar nav-bar" role="group" aria-label="View switcher">
      <a class="{grid_cls}" href="{_e(grid_href)}">Grid</a>
      <a class="{highlights_cls}" href="{_e(highlights_href)}">Highlights</a>
      <a class="{papers_cls}" href="{_e(papers_href)}">Papers</a>{expanded_link}{extended_link}
    </div>
  </nav>"""


def _public_source_type(source_type: Any) -> str:
    """Public label for a claimed-bound source type; CodeTables imports are shown as an imported baseline."""
    return "imported_baseline" if source_type == "codetables_import" else str(source_type)



def _render_footer(
    *,
    base: str,
    active_q: int | None,
    has_extended: bool = False,
    has_expanded: bool = False,
) -> str:
    grid_feed_link = (
        f'<a href="{_e(base)}api/grid-q{_e(active_q)}.json">api/grid-q{_e(active_q)}.json</a>'
        if active_q in V1_Q_VALUES
        else f'<a href="{_e(base)}api/grid-q4.json">api/grid-q4.json</a>'
    )
    extended_links = ""
    if has_expanded:
        extended_links += (
            f'\n      <a href="{_e(base)}expanded/">expanded archive</a>'
            f'\n      <a href="{_e(base)}api/expanded/summary.json">expanded summary (JSON)</a>'
        )
    if has_extended:
        extended_links += (
            f'\n      <a href="{_e(base)}atlas/">version history</a>'
            f'\n      <a href="{_e(base)}api/extended/summary.json">previous version (JSON)</a>'
        )
    return f"""  <footer class="site-footer">
    <div>
      Official records count CERTIFIED (L2/L3) only
      &middot; Code <a href="{_e(base)}LICENSE">MIT</a>
      &middot; Data <a href="{_e(base)}LICENSE-DATA">CC BY 4.0</a>
      (cite CertBounds and the original papers)
    </div>
    <div class="footer-links">
      <a href="{_e(base)}highlights/index.html">highlights</a>{extended_links}
      <a href="{_e(base)}llms.txt">llms.txt</a>
      <a href="{_e(base)}api/index.json">api/index.json</a>
      <a href="{_e(base)}api/highlights.json">api/highlights.json</a>
      <a href="{_e(base)}api/gaps.json">api/gaps.json</a>
      <a href="{_e(base)}api/literature-cited-claims.json">api/literature-cited-claims.json</a>
      <a href="{_e(base)}api/cells.csv">api/cells.csv</a>
      <a href="{_e(base)}api/claims.csv">api/claims.csv</a>
      <a href="{_e(base)}api/gaps.csv">api/gaps.csv</a>
      <a href="{_e(base)}api/left-to-certify.csv">api/left-to-certify.csv</a>
      {grid_feed_link}
      <a href="{_e(base)}schemas/cell.schema.json">schemas/</a>
      <a href="{_e(base)}sitemap.xml">sitemap.xml</a>
    </div>
  </footer>"""


def _serialize_json_ld(obj: dict[str, Any]) -> str:
    raw = json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False)
    safe = raw.replace("</", "<\\/").replace("<!--", "\\u003c!--")
    return f'  <script type="application/ld+json">\n{safe}\n  </script>'


def _creator_json_ld(config: SiteConfig) -> dict[str, Any]:
    return {
        "@type": "Person",
        "name": config.creator_name,
        "identifier": config.creator_orcid,
        "sameAs": config.creator_orcid,
    }


def _data_download_ld(name: str, encoding_format: str, content_url: str) -> dict[str, Any]:
    return {
        "@type": "DataDownload",
        "name": name,
        "encodingFormat": encoding_format,
        "contentUrl": content_url,
    }


def _cell_honest_status_summary(summary: CellSummary) -> str:
    """Return a concise, strictly honest summary of a cell's claimed/certified bounds."""
    if summary.is_exact_certified and not summary.has_gap and summary.certified_d_lower is not None:
        trust = summary.exact_trust_level or "L2"
        return f"exact {trust} d = {summary.certified_d_lower}"
    if summary.certified_d_lower is not None and summary.certified_d_upper is not None:
        return f"certified {summary.certified_d_lower} <= d <= {summary.certified_d_upper}"
    if summary.certified_d_lower is not None:
        return f"certified d >= {summary.certified_d_lower} ({summary.certified_d_lower_trust}), upper uncertified"
    if summary.certified_d_upper is not None:
        return f"certified d <= {summary.certified_d_upper} ({summary.certified_d_upper_trust}), lower uncertified"
    if summary.display_claimed:
        trusts = sorted(
            {
                t
                for t in (summary.claimed_d_lower_trust, summary.claimed_d_upper_trust)
                if isinstance(t, str) and t
            }
        )
        trust_label = "/".join(trusts) if trusts else "L0"
        return f"claimed {trust_label} {summary.display_claimed}, uncertified"
    return "no recorded bounds"


def _collect_source_identifiers(sources: Sequence[dict[str, Any]]) -> list[str]:
    """Extract canonical external identifier URLs from YAML source records (venue-free)."""
    ids: list[str] = []
    seen: set[str] = set()

    def _add(val: str) -> None:
        if val and val not in seen:
            seen.add(val)
            ids.append(val)

    for src in sources:
        if not isinstance(src, dict):
            continue
        doi = src.get("doi")
        if isinstance(doi, str) and doi:
            _add(_doi_url(doi))
        arxiv = src.get("arxiv")
        if isinstance(arxiv, str) and arxiv:
            ver = str(src.get("version", ""))
            _add(f"https://arxiv.org/abs/{arxiv}{ver}")
        repo_url = _safe_external_href(src.get("repo_url"))
        if repo_url is not None:
            commit = src.get("commit")
            if isinstance(commit, str) and commit:
                _add(f"{repo_url}/tree/{commit}")
            else:
                _add(repo_url)
    return ids


def _collect_cell_identifiers(summary: CellSummary) -> list[str]:
    ids: list[str] = [summary.cell_id]
    seen = set(ids)
    rec = summary.record
    if isinstance(rec, dict):
        sources: list[dict[str, Any]] = []
        claimed = rec.get("claimed")
        if isinstance(claimed, dict):
            for side in ("d_lower", "d_upper"):
                entry = claimed.get(side)
                if isinstance(entry, dict) and isinstance(entry.get("sources"), list):
                    sources.extend(s for s in entry["sources"] if isinstance(s, dict))
        for ext_id in _collect_source_identifiers(sources):
            if ext_id not in seen:
                seen.add(ext_id)
                ids.append(ext_id)
    return ids


def _nested_dataset_ref(
    *, dataset_id: str, name: str, description: str, config: SiteConfig
) -> dict[str, Any]:
    """Typed nested Dataset reference (``isPartOf`` / ``hasPart``) that is complete on its own.

    Search-engine Dataset validation checks every node typed ``Dataset``, including
    nested references, so each one carries ``name``, ``description`` and the same
    data ``license`` as the root node.
    """
    return {
        "@type": "Dataset",
        "@id": dataset_id,
        "name": name,
        "description": description,
        "url": dataset_id,
        "license": config.data_license_url,
    }


def _root_dataset_description(
    dataset: SiteDataset,
    expanded_summary: Mapping[str, Any] | None = None,
) -> str:
    # Home and nested Dataset references share an ID and description.
    if expanded_summary is not None:
        return (
            f"Explore the latest machine-checked bounds for {expanded_summary['total_cells']:,} "
            f"stabilizer code parameters across {len(expanded_summary['qs'])} alphabets "
            f"through length {expanded_summary['max_n']}, including "
            f"{expanded_summary['all_union_exact']:,} exact distances."
        )
    if (dataset.repo_root / "tables" / "extended" / "manifest.json").is_file():
        return (
            "Explore the latest machine-checked bounds for 34,020 stabilizer code parameters "
            "across 18 alphabets through length 60, including 20,656 exact distances."
        )
    v1_cells = [
        cs
        for cs in dataset.cells_by_id.values()
        if cs.q in V1_Q_VALUES and V1_N_MIN <= cs.n <= V1_N_MAX and 0 <= cs.k <= cs.n
    ]
    n_cells = len(v1_cells)
    n_exact = sum(1 for cs in v1_cells if cs.is_exact_certified and not cs.has_gap)
    n_papers = len(dataset.papers)
    return (
        f"CertBounds is a CI-verified registry of machine-checked [[n, k, d]]_q quantum "
        f"error-correcting code bounds (q in {{{_q_scope_label()}}}, n <= {V1_N_MAX}; "
        f"{n_exact}/{n_cells} exact L2/L3 cells, {n_papers} indexed papers) and "
        f"identifier-indexed per-paper claims."
    )


def _highlights_dataset_description(highlights: SiteHighlights) -> str:
    return (
        f"Verified highlights and exact [[n, k, d]]_q parameter index on CertBounds: "
        f"{highlights.exact_certified_total}/{highlights.cells_total} exact L2/L3 cells "
        f"across q in {{{_q_scope_label()}}} (n <= {V1_N_MAX}), "
        f"{highlights.specialized_obstruction_count} specialized obstruction ceilings, and "
        f"{highlights.direct_exact_total} direct nontrivial code witnesses."
    )


def _q_grid_dataset_description(dataset: SiteDataset, q: int) -> str:
    """Description of the /q<q>/ grid Dataset; shared by the grid page and nested references."""
    populated: list[CellSummary] = []
    for n in range(V1_N_MIN, V1_N_MAX + 1):
        for k in range(0, n + 1):
            cid = f"q{q}-n{n}-k{k}"
            if cid in dataset.cells_by_id:
                populated.append(dataset.cells_by_id[cid])
    slots_total = sum(n + 1 for n in range(V1_N_MIN, V1_N_MAX + 1))
    n_cert_lower = sum(1 for c in populated if c.certified_d_lower is not None)
    n_exact = sum(1 for c in populated if c.is_exact_certified and not c.has_gap)
    dim_label = _Q_DIM_LABELS.get(q, f"q={q}")
    return (
        f"CertBounds v1 grid of [[n, k, d]]_{q} {dim_label} stabilizer code minimum distance bounds "
        f"for n = {V1_N_MIN}..{V1_N_MAX}: {slots_total} slots with left-to-certify status, "
        f"{n_cert_lower} L2/L3 certified lower bounds, {n_exact} exact L2/L3 cells. "
    )


def _papers_index_dataset_description(dataset: SiteDataset) -> str:
    """Description of the /papers/ Dataset; shared by the index page and nested references."""
    totals: dict[str, int] = {st: 0 for st in CLAIM_STATUSES}
    bounds_certified = 0
    bounds_total = 0
    for pb in dataset.papers:
        for st in CLAIM_STATUSES:
            totals[st] += pb.counts[st]
        bounds_certified += pb.bound_counts.get("certified", 0)
        bounds_total += pb.bound_counts.get("total", 0)
    total_claims = sum(totals.values())
    n_scored = sum(1 for pb in dataset.papers if pb.entry_kind == "scored")
    n_cited = sum(1 for pb in dataset.papers if pb.entry_kind == "cited")
    bounds_bit = (
        f"; {bounds_certified}/{bounds_total} paper-bound occurrences certified"
        f" (including {sum(p.witness_caps for p in dataset.papers)} witness-specific upper caps)"
        if bounds_total > 0
        else ""
    )
    return (
        f"Identifier-indexed, venue-neutral per-paper claims view on CertBounds: "
        f"{len(dataset.papers)} indexed papers ({n_scored} scored, {n_cited} cited and not yet scored) "
        f"and {total_claims} quantum code claims "
        f"({totals['certified']} certified, {totals['reproduced']} reproduced, "
        f"{totals['literature-cited']} literature-cited, "
        f"{totals['could-not-reproduce']} could-not-reproduce{bounds_bit})."
    )


def _paper_heading(paper: PaperBundle) -> tuple[str, str, str]:
    src = paper.paper_record.get("source") or {}
    authors_str = ", ".join(src.get("authors") or [])
    year = src.get("year")
    year_str = str(year) if year not in (None, "") else ""
    title = src.get("title") or ""
    return authors_str, year_str, title


def _paper_scorecard_dataset_description(paper: PaperBundle) -> str:
    """Description of a /papers/<id>/ scorecard Dataset; shared by the page and nested hasPart."""
    authors_str, year, title = _paper_heading(paper)
    who = ", ".join(part for part in (authors_str, year) if part)
    title_bit = f"{title}: " if title else ""
    b_tot = int(paper.bound_counts.get("total", 0))
    b_cert = int(paper.bound_counts.get("certified", 0))
    if paper.entry_kind == "cited":
        n_cells = len(paper.supported_cells)
        bounds_bit = f" ({b_cert}/{b_tot} cited bounds certified)" if b_tot > 0 else ""
        return (
            f"CertBounds cited-paper entry for {paper.display_id}"
            f"{f' ({who})' if who else ''} — {title_bit}"
            f"not yet scored, supporting {n_cells} cell{'s' if n_cells != 1 else ''}{bounds_bit}."
        )
    bounds_bit = f"; {b_cert}/{b_tot} paper-bound occurrences certified" if b_tot > 0 else ""
    if paper.witness_caps:
        bounds_bit += f" (including {paper.witness_caps} witness-specific upper caps)"
    return (
        f"CertBounds venue-neutral claims scorecard for {paper.display_id}"
        f"{f' ({who})' if who else ''} — {title_bit}{paper.counts['total']} claims "
        f"({paper.counts['certified']} certified, {paper.counts['reproduced']} reproduced, "
        f"{paper.counts['literature-cited']} literature-cited, "
        f"{paper.counts['could-not-reproduce']} could-not-reproduce{bounds_bit})."
    )


def _cell_chip_fill(dataset: SiteDataset, cell_id: str) -> tuple[str, str, str]:
    """Return (swatch_css_class, legend_label, tooltip_text) for a cell chip using grid_fill."""
    slot = dataset.left_to_certify.get(cell_id)
    if slot is not None:
        fill = grid_fill(slot)
        if slot.d_lower is not None and slot.d_upper is not None:
            if slot.d_lower.value == slot.d_upper.value:
                bounds_str = f"d = {slot.d_lower.value}"
            else:
                bounds_str = f"{slot.d_lower.value} \u2264 d \u2264 {slot.d_upper.value}"
        elif slot.d_lower is not None:
            bounds_str = f"d \u2265 {slot.d_lower.value} (upper unknown)"
        elif slot.d_upper is not None:
            bounds_str = f"d \u2264 {slot.d_upper.value} (lower unknown)"
        else:
            bounds_str = "bounds unknown"
        return fill.swatch, fill.label, f"{cell_id}: {bounds_str} \u00b7 {fill.label}"

    cs = dataset.cells_by_id.get(cell_id)
    if cs is not None:
        if cs.is_exact_certified and not cs.has_gap:
            lbl = "Exact, machine-checked (L2/L3)"
            return "cell-closed", lbl, f"{cell_id}: d = {cs.certified_d_lower} \u00b7 {lbl}"
        lowers = [v for v in (cs.certified_d_lower, cs.claimed_d_lower) if v is not None]
        uppers = [v for v in (cs.certified_d_upper, cs.claimed_d_upper) if v is not None]
        best_dl = max(lowers) if lowers else None
        best_du = min(uppers) if uppers else None
        if best_dl is not None and best_du is not None:
            gap = best_du - best_dl
            if gap == 0:
                lbl = "Closed in literature only, needs result"
                return "cell-closed-literature", lbl, f"{cell_id}: d = {best_dl} \u00b7 {lbl}"
            if gap >= 1:
                bucket = gap_fill_bucket(gap)
                lbl, sw = bucket if bucket is not None else ("Gap 5+", "cell-gap-5plus")
                return sw, lbl, f"{cell_id}: {best_dl} \u2264 d \u2264 {best_du} \u00b7 {lbl}"
            lbl = PROBLEM_STATUS_LABELS["open_unknown"]
            return "cell-unknown", lbl, f"{cell_id}: bounds inverted \u00b7 {lbl}"
        if best_dl is not None:
            lbl = PROBLEM_STATUS_LABELS["open_upper_unknown"]
            return "cell-upper-unknown", lbl, f"{cell_id}: d \u2265 {best_dl} \u00b7 {lbl}"
        lbl = PROBLEM_STATUS_LABELS["open_unknown"]
        return "cell-unknown", lbl, f"{cell_id}: bounds unknown \u00b7 {lbl}"

    return "", "", cell_id


def _paper_cell_tally(dataset: SiteDataset, paper: PaperBundle) -> list[tuple[str, str, int]]:
    """Return (swatch_css_class, legend_label, count) for a paper's supported-cell chips.

    Uses the same ``_cell_chip_fill`` source as the chips themselves, so the tally and the
    chips can never disagree. Cells with an empty swatch are skipped; entries follow the grid
    legend order, then any other swatch in first-seen order. Zero-count entries are omitted.
    """
    counts: dict[str, int] = {}
    labels: dict[str, str] = {}
    for cell_id in paper.supported_cells:
        swatch, label, _ = _cell_chip_fill(dataset, cell_id)
        if not swatch:
            continue
        counts[swatch] = counts.get(swatch, 0) + 1
        labels.setdefault(swatch, label)
    tally: list[tuple[str, str, int]] = []
    emitted: set[str] = set()
    for swatch, _ in grid_legend_key():
        count = counts.get(swatch, 0)
        if count > 0:
            tally.append((swatch, labels[swatch], count))
            emitted.add(swatch)
    for swatch, count in counts.items():
        if swatch not in emitted:
            tally.append((swatch, labels[swatch], count))
    return tally


def _render_paper_cells_tally_html(tally: Sequence[tuple[str, str, int]]) -> str:
    return "".join(
        f'<span class="status-key"><span class="status-swatch {_e(css)}" aria-hidden="true"></span>'
        f"{_e(count)} {_e(label)}</span>"
        for css, label, count in tally
    )


def _render_papers_legend_html(
    dataset: SiteDataset,
    *,
    papers: Sequence[PaperBundle] | None = None,
) -> str:
    caps = sum(pb.witness_caps for pb in (papers if papers is not None else dataset.papers))
    fill_legend: list[tuple[str, str]] = list(grid_legend_key())
    seen_fill: set[tuple[str, str]] = set(fill_legend)
    for pb in (papers if papers is not None else dataset.papers):
        cell_ids = list(pb.supported_cells)
        for claim in pb.claims:
            stmt = claim.get("statement") or {}
            for lid in stmt.get("linked_cells") or ():
                cell_ids.append(str(lid))
        for cid in cell_ids:
            swatch, lbl, _ = _cell_chip_fill(dataset, cid)
            if not swatch:
                continue
            pair = (swatch, lbl)
            if pair not in seen_fill:
                seen_fill.add(pair)
                fill_legend.append(pair)
    swatches_html = "".join(
        f'<span class="status-key"><span class="status-swatch {_e(css)}" aria-hidden="true"></span>{_e(label)}</span>'
        for css, label in fill_legend
    )
    return (
        '  <div class="legend-row" aria-label="Cell chip color legend">\n'
        '    <span class="legend-format">Cell chip colors (grid key):</span>\n'
        f"    {swatches_html}\n"
        "  </div>\n"
        '  <p class="legend-note">'
        "<strong>Claims and paper-bound occurrences</strong> "
        "A <strong>claim</strong> is a theorem, construction, or multi-cell table extracted from a paper &mdash; "
        "a multi-cell table is marked <code>certified</code> only once <strong>every</strong> entry in that table is certified. "
        "<strong>Paper-bound occurrences</strong> count each direction in each claim and cited entry. "
        "An exact distance contributes a lower and an upper. Repeated bounds count each time. "
        f"The total includes <strong>{caps} witness-specific upper {'cap' if caps == 1 else 'caps'}</strong>. "
        "Each such cap applies only to the named code. It gives no upper bound on the best code in that cell."
        "</p>"
    )


def _render_supported_cells_html(
    paper: PaperBundle,
    *,
    dataset: SiteDataset,
    base: str,
) -> str:
    if not paper.supported_cells:
        return ""
    chips: list[str] = []
    for cell_id in paper.supported_cells:
        swatch, _, tip = _cell_chip_fill(dataset, cell_id)
        cls = f"paper-cell-chip {swatch}".rstrip()
        swatch_attr = f' data-cell-swatch="{_e(swatch)}"' if swatch else ""
        title_attr = f' title="{_e(tip)}"'
        parsed = parse_cell_id(cell_id)
        if parsed is None:
            chips.append(f'<span class="{_e(cls)}"{swatch_attr}{title_attr}>{_e(cell_id)}</span>')
            continue
        href = f"{base}{cell_pretty_url_path(*parsed).lstrip('/')}"
        chips.append(f'<a class="{_e(cls)}"{swatch_attr}{title_attr} href="{_e(href)}">{_e(cell_id)}</a>')
    noun = "cell" if len(paper.supported_cells) == 1 else "cells"
    return (
        f'<div class="paper-cell-list" aria-label="Cells this paper supports">'
        f'<span class="meta-line">Supports {len(paper.supported_cells)} {noun}:</span> '
        + "".join(chips)
        + "</div>"
    )


def _build_grid_json_ld(
    *,
    dataset: SiteDataset,
    q: int,
    canonical_url: str,
    description: str,
    config: SiteConfig,
    is_home: bool,
    highlights: SiteHighlights | None = None,
    expanded_summary: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    creator = _creator_json_ld(config)
    if is_home:
        hl = highlights if highlights is not None else collect_highlights(dataset)
        distributions = [
            _data_download_ld("Site Index JSON", "application/json", config.abs_url("api/index.json")),
            _data_download_ld(
                "Verified Highlights JSON", "application/json", config.abs_url("api/highlights.json")
            ),
            _data_download_ld("Open Certification Gaps JSON", "application/json", config.abs_url("api/gaps.json")),
            _data_download_ld(
                "Literature-Cited Claims JSON",
                "application/json",
                config.abs_url("api/literature-cited-claims.json"),
            ),
        ] + [
            _data_download_ld(
                f"q={qv} Grid JSON", "application/json", config.abs_url(f"api/grid-q{qv}.json")
            )
            for qv in V1_Q_VALUES
        ] + [
            _data_download_ld("Cells Table CSV", "text/csv", config.abs_url("api/cells.csv")),
            _data_download_ld("Paper Claims CSV", "text/csv", config.abs_url("api/claims.csv")),
            _data_download_ld("Open Certification Gaps CSV", "text/csv", config.abs_url("api/gaps.csv")),
            _data_download_ld("Left-to-certify CSV", "text/csv", config.abs_url("api/left-to-certify.csv")),
        ]
        return {
            "@context": "https://schema.org",
            "@type": "Dataset",
            "@id": canonical_url,
            "name": "CertBounds: Machine-Checked [[n, k, d]]_q Quantum Error-Correcting Code Bounds",
            "description": description,
            "url": canonical_url,
            "version": SCHEMA_VERSION,
            "license": config.data_license_url,
            "isAccessibleForFree": True,
            "creator": creator,
            "author": creator,
            "sameAs": config.repo_url,
            "keywords": list(config.keywords),
            "hasPart": [
                _nested_dataset_ref(
                    dataset_id=config.abs_url("highlights/"),
                    name="CertBounds Verified Highlights & Exact Parameters",
                    description=_highlights_dataset_description(hl),
                    config=config,
                ),
            ],
            "distribution": distributions,
        }

    dim_label = _Q_DIM_LABELS.get(q, f"q={q}")
    distributions = [
        _data_download_ld(f"q={q} Grid JSON", "application/json", config.abs_url(f"api/grid-q{q}.json")),
        _data_download_ld("Cells Table CSV", "text/csv", config.abs_url("api/cells.csv")),
        _data_download_ld("Open Certification Gaps CSV", "text/csv", config.abs_url("api/gaps.csv")),
        _data_download_ld("Site Index JSON", "application/json", config.abs_url("api/index.json")),
    ]
    return {
        "@context": "https://schema.org",
        "@type": "Dataset",
        "@id": canonical_url,
        "name": f"CertBounds q={q} ({dim_label}) [[n, k, d]]_{q} Quantum Code Bounds Grid",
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
            description=_root_dataset_description(dataset, expanded_summary=expanded_summary),
            config=config,
        ),
        "keywords": list(config.keywords) + [f"q={q}", dim_label],
        "distribution": distributions,
    }


def _build_cell_json_ld(
    *,
    dataset: SiteDataset,
    summary: CellSummary,
    canonical_url: str,
    description: str,
    config: SiteConfig,
    expanded_summary: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    creator = _creator_json_ld(config)
    measured: list[dict[str, Any]] = [
        {"@type": "PropertyValue", "name": "q", "value": summary.q},
        {"@type": "PropertyValue", "name": "n", "value": summary.n},
        {"@type": "PropertyValue", "name": "k", "value": summary.k},
        {"@type": "PropertyValue", "name": "state", "value": summary.state},
        {"@type": "PropertyValue", "name": "is_exact_certified", "value": summary.is_exact_certified},
    ]
    if summary.claimed_d_lower is not None:
        measured.append({"@type": "PropertyValue", "name": "claimed_d_lower", "value": summary.claimed_d_lower})
    if summary.claimed_d_upper is not None:
        measured.append({"@type": "PropertyValue", "name": "claimed_d_upper", "value": summary.claimed_d_upper})
    if summary.certified_d_lower is not None:
        measured.append({"@type": "PropertyValue", "name": "certified_d_lower", "value": summary.certified_d_lower})
        if summary.certified_d_lower_trust is not None:
            measured.append(
                {
                    "@type": "PropertyValue",
                    "name": "certified_d_lower_trust",
                    "value": summary.certified_d_lower_trust,
                }
            )
    if summary.certified_d_upper is not None:
        measured.append({"@type": "PropertyValue", "name": "certified_d_upper", "value": summary.certified_d_upper})
        if summary.certified_d_upper_trust is not None:
            measured.append(
                {
                    "@type": "PropertyValue",
                    "name": "certified_d_upper_trust",
                    "value": summary.certified_d_upper_trust,
                }
            )

    distributions = [
        _data_download_ld("Cells Table CSV", "text/csv", config.abs_url("api/cells.csv")),
    ]
    if summary.q in V1_Q_VALUES:
        distributions.insert(
            0,
            _data_download_ld(
                f"q={summary.q} Grid JSON",
                "application/json",
                config.abs_url(f"api/grid-q{summary.q}.json"),
            ),
        )
    parent_url = config.abs_url(f"q{summary.q}/") if summary.q in V1_Q_VALUES else config.abs_url("")
    parent_name = f"CertBounds q={summary.q} Grid" if summary.q in V1_Q_VALUES else config.site_name

    return {
        "@context": "https://schema.org",
        "@type": "Dataset",
        "@id": canonical_url,
        "name": f"CertBounds Cell [[{summary.n}, {summary.k}, d]]_{summary.q} ({summary.cell_id})",
        "description": description,
        "url": canonical_url,
        "version": SCHEMA_VERSION,
        "identifier": _collect_cell_identifiers(summary),
        "license": config.data_license_url,
        "isAccessibleForFree": True,
        "creator": creator,
        "isPartOf": _nested_dataset_ref(
            dataset_id=parent_url,
            name=parent_name,
            description=(
                _q_grid_dataset_description(dataset, summary.q)
                if summary.q in V1_Q_VALUES
                else _root_dataset_description(dataset, expanded_summary=expanded_summary)
            ),
            config=config,
        ),
        "keywords": list(config.keywords)
        + [summary.cell_id, f"[[{summary.n}, {summary.k}, d]]_{summary.q}", f"q={summary.q}"],
        "variableMeasured": measured,
        "distribution": distributions,
    }


def _build_paper_json_ld(
    *,
    dataset: SiteDataset,
    paper: PaperBundle,
    canonical_url: str,
    description: str,
    config: SiteConfig,
) -> tuple[dict[str, Any], dict[str, Any]]:
    src = paper.paper_record.get("source") or {}
    authors_str, year, title = _paper_heading(paper)
    ext_identifiers = _collect_source_identifiers([src])
    pub_same_as = [
        u
        for u in ext_identifiers
        if u.startswith("https://doi.org/") or u.startswith("https://arxiv.org/abs/")
    ]
    article_id = pub_same_as[0] if pub_same_as else (ext_identifiers[0] if ext_identifiers else canonical_url)
    article_name = title or paper.display_id
    page_name = (
        f"{paper.display_id} Cited Paper — CertBounds"
        if paper.entry_kind == "cited"
        else f"{paper.display_id} Claims Scorecard — CertBounds"
    )

    article_ld: dict[str, Any] = {
        "@context": "https://schema.org",
        "@type": "ScholarlyArticle",
        "@id": article_id,
        "name": article_name,
        "author": [{"@type": "Person", "name": str(a)} for a in (src.get("authors") or [])],
        "url": canonical_url,
        "mainEntityOfPage": canonical_url,
        "identifier": ext_identifiers if ext_identifiers else [paper.display_id],
    }
    if year:
        article_ld["datePublished"] = str(year)
    if pub_same_as:
        article_ld["sameAs"] = pub_same_as

    creator = _creator_json_ld(config)
    dataset_ld: dict[str, Any] = {
        "@context": "https://schema.org",
        "@type": "Dataset",
        "@id": canonical_url,
        "name": page_name,
        "description": description,
        "url": canonical_url,
        "version": SCHEMA_VERSION,
        "license": config.data_license_url,
        "isAccessibleForFree": True,
        "creator": creator,
        "about": {
            "@type": "ScholarlyArticle",
            "@id": article_id,
            "name": article_name,
        },
        "isPartOf": _nested_dataset_ref(
            dataset_id=config.abs_url("papers/"),
            name="CertBounds Per-Paper Claims",
            description=_papers_index_dataset_description(dataset),
            config=config,
        ),
        "keywords": list(config.keywords) + [paper.display_id],
        "distribution": [
            _data_download_ld(
                f"{paper.display_id} Scorecard JSON",
                "application/json",
                config.abs_url(paper.api_url.lstrip("/")),
            ),
            _data_download_ld("Paper Claims CSV", "text/csv", config.abs_url("api/claims.csv")),
        ],
    }
    return article_ld, dataset_ld


def _build_papers_index_json_ld(
    *,
    dataset: SiteDataset,
    canonical_url: str,
    description: str,
    config: SiteConfig,
    expanded_summary: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    creator = _creator_json_ld(config)
    parts: list[dict[str, Any]] = []
    for pb in dataset.papers:
        src = pb.paper_record.get("source") or {}
        _authors, year, title = _paper_heading(pb)
        ext_ids = _collect_source_identifiers([src])
        scorecard_url = config.abs_url(f"papers/{pb.paper_key}/")
        part_name = (
            f"{pb.display_id} Cited Paper — CertBounds"
            if pb.entry_kind == "cited"
            else f"{pb.display_id} Claims Scorecard — CertBounds"
        )
        about: dict[str, Any] = {
            "@type": "ScholarlyArticle",
            "name": title or pb.display_id,
            "identifier": ext_ids if ext_ids else [pb.display_id],
        }
        if year:
            about["datePublished"] = str(year)
        part: dict[str, Any] = {
            "@type": "Dataset",
            "@id": scorecard_url,
            "name": part_name,
            "description": _paper_scorecard_dataset_description(pb),
            "url": scorecard_url,
            "license": config.data_license_url,
            "about": about,
        }
        parts.append(part)

    return {
        "@context": "https://schema.org",
        "@type": "Dataset",
        "@id": canonical_url,
        "name": "CertBounds Per-Paper Claims Index",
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
            description=_root_dataset_description(dataset, expanded_summary=expanded_summary),
            config=config,
        ),
        "keywords": list(config.keywords),
        "hasPart": parts,
        "distribution": [
            _data_download_ld("Paper Claims CSV", "text/csv", config.abs_url("api/claims.csv")),
            _data_download_ld(
                "Literature-Cited Claims JSON",
                "application/json",
                config.abs_url("api/literature-cited-claims.json"),
            ),
            _data_download_ld("Site Index JSON", "application/json", config.abs_url("api/index.json")),
        ],
    }


def render_sitemap_xml(urls: Sequence[str]) -> str:
    """Render a deterministic, valid UTF-8 sitemap.xml from absolute public URLs."""
    lines = [
        '<?xml version="1.0" encoding="UTF-8"?>',
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">',
    ]
    for url in sorted(set(urls)):
        lines.append(f"  <url><loc>{xml_escape(url)}</loc></url>")
    lines.append("</urlset>")
    return "\n".join(lines) + "\n"


def render_robots_txt(config: SiteConfig) -> str:
    """Render robots.txt allowing crawling and advertising the configured sitemap URL."""
    return f"User-agent: *\nAllow: /\n\nSitemap: {config.abs_url('sitemap.xml')}\n"


def _page_metadata(
    title: str, description: str, canonical_url: str, config: SiteConfig, og_type: str = "website"
) -> str:
    og_image_url = config.og_image_url
    return f"""  <title>{_e(title)}</title>
  <meta name="description" content="{_e(description)}">
  <link rel="canonical" href="{_e(canonical_url)}">
  <meta property="og:site_name" content="{_e(config.site_name)}">
  <meta property="og:type" content="{_e(og_type)}">
  <meta property="og:title" content="{_e(title)}">
  <meta property="og:description" content="{_e(description)}">
  <meta property="og:url" content="{_e(canonical_url)}">
  <meta property="og:image" content="{_e(og_image_url)}">
  <meta property="og:image:alt" content="{_e(config.og_image_alt)}">
  <meta property="og:image:width" content="{_e(config.og_image_width)}">
  <meta property="og:image:height" content="{_e(config.og_image_height)}">
  <meta name="twitter:card" content="summary_large_image">
  <meta name="twitter:title" content="{_e(title)}">
  <meta name="twitter:description" content="{_e(description)}">
  <meta name="twitter:image" content="{_e(og_image_url)}">
  <meta name="twitter:image:alt" content="{_e(config.og_image_alt)}">"""


def atlas_metadata(config: SiteConfig) -> str:
    title = "Version history · CertBounds"
    description = (
        "Compare the original, previous and current machine-checked bounds for 34,020 "
        "stabilizer code parameters and trace changes to individual distances."
    )
    url = config.abs_url("atlas/")
    data = {
        "@context": "https://schema.org",
        "@type": "Dataset",
        "name": title,
        "description": description,
        "url": url,
        "license": config.data_license_url,
        "creator": _creator_json_ld(config),
        "distribution": {
            "@type": "DataDownload",
            "contentUrl": config.abs_url("atlas/intervals.csv"),
            "encodingFormat": "text/csv",
        },
    }
    return _page_metadata(title, description, url, config) + "\n" + _serialize_json_ld(data)


def _wrap_page(
    *,
    title: str,
    description: str,
    canonical_url: str,
    base: str,
    body_html: str,
    config: SiteConfig,
    og_type: str = "website",
    json_ld: Sequence[dict[str, Any]] = (),
    data_q: int | None = None,
    extra_scripts: Sequence[str] = (),
    explorer: str = "",
    explorer_style_href: str = "assets/explorer.css",
    explorer_head_extra: str = "",
) -> str:
    q_attr = f' data-q="{_e(data_q)}"' if data_q is not None else ""
    ld_html = ("\n" + "\n".join(_serialize_json_ld(obj) for obj in json_ld)) if json_ld else ""
    if explorer:
        style_html = (
            f'  <link rel="stylesheet" href="{_e(explorer_style_href)}">\n'
            f'  <noscript><link rel="stylesheet" href="{_e(base)}assets/style.css"></noscript>'
        )
        base_script_html = ""
    else:
        style_html = f'  <link rel="stylesheet" href="{_e(base)}assets/style.css">'
        base_script_html = f'\n  <script src="{_e(base)}assets/app.js" defer></script>'
    extra_script_html = "".join(
        f'\n  <script src="{_e(src)}" defer></script>' for src in extra_scripts
    )
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
{_page_metadata(title, description, canonical_url, config, og_type)}
{style_html}{explorer_head_extra}{ld_html}
</head>
<body data-base="{_e(base)}"{q_attr}>
{explorer}  <div class="page-shell">
{body_html}
  </div>{base_script_html}{extra_script_html}
</body>
</html>
"""


def _citation_text(c: dict[str, Any]) -> str:
    if c.get("arxiv"):
        return f"arXiv:{c['arxiv']}"
    if c.get("doi"):
        return f"doi:{c['doi']}"
    return ""


def _record_badge_html(problem: "SlotProblem", base: str) -> str:
    """New-record badge: certified bound strictly beats the best published bound with an
    original citation. Shown only within NEW_RECORD_WINDOW_DAYS of the certification date."""
    from certbounds.site.left_to_certify import record_badge_active

    if problem is None or not getattr(problem, "record_improvement", False):
        return ""
    if not record_badge_active(problem.discovered_at):
        return ""
    sym = "d &ge;" if problem.record_side == "d_lower" else "d &le;"
    cites = ", ".join(t for t in (_citation_text(c) for c in problem.record_citations) if t)
    cite_html = f" [{_e(cites)}]" if cites else ""
    day = str(problem.discovered_at)[:10]
    return (
        '<div class="new-record"><span class="badge-new-record">New record</span> '
        f'<span class="meta-line">first public {_e(day)} &middot; previous best published '
        f'{sym} {_e(problem.record_previous_published)}{cite_html} &rarr; certified '
        f'{_e(problem.record_certified_value)}</span></div>'
    )



def _render_upper_exclusion(summary: CellSummary, repo_url: str, proof_doc: str | None) -> str:
    exclusion = upper_exclusion(summary, repo_url=repo_url, proof_doc=proof_doc)
    if not exclusion:
        return ""
    links = []
    for url, label in (
        (exclusion["proof_url"], "View proof"),
        (exclusion["certificate_url"], "Certificate (JSON)"),
    ):
        if _safe_external_href(url):
            links.append(f'<a href="{_e(url)}">{label}</a>')
    if not links:
        return ""
    distance = "Pure distance d" if summary.k == 0 else "d"
    family = "stabilizer states" if summary.k == 0 else "additive stabilizer codes"
    return (
        f'<div class="meta-line"><strong>{distance} &ge; {exclusion["min_distance"]} is impossible</strong> '
        f'for {family}. {" &middot; ".join(links)}</div>'
    )


def render_cell_drawer_section(
    summary: CellSummary,
    *,
    linked_claims: tuple[LinkedClaimRef, ...],
    base: str,
    problem: SlotProblem,
    include_standalone_link: bool = False,
    repo_url: str = DEFAULT_REPO_URL,
    proof_doc: str | None = None,
    dataset: "SiteDataset | None" = None,
) -> str:
    """Render the Cell Drawer card layout (docs/mockups/cell-drawer.svg) strictly honestly."""
    q, n, k = summary.q, summary.n, summary.k
    rec = summary.record
    yaml_rel = cell_yaml_relpath(q, n, k)

    if summary.is_exact_certified and not summary.has_gap and summary.certified_d_lower is not None:
        status_pill = f'<span class="pill pill-pos">EXACT d = {_e(summary.certified_d_lower)}</span>'
    elif summary.certified_d_lower is not None and summary.certified_d_upper is None:
        status_pill = (
            f'<span class="pill pill-pri">CERTIFIED d &ge; {_e(summary.certified_d_lower)} '
            f"({_e(summary.certified_d_lower_trust)}) &middot; UPPER UNCERTIFIED</span>"
        )
    elif summary.certified_d_upper is not None and summary.certified_d_lower is None:
        status_pill = (
            f'<span class="pill pill-pri">CERTIFIED d &le; {_e(summary.certified_d_upper)} '
            f"({_e(summary.certified_d_upper_trust)}) &middot; LOWER UNCERTIFIED</span>"
        )
    elif summary.certified_d_lower is not None and summary.certified_d_upper is not None:
        status_pill = (
            f'<span class="pill pill-pri">CERTIFIED {_e(summary.certified_d_lower)} &le; d &le; '
            f"{_e(summary.certified_d_upper)}</span>"
        )
    elif summary.has_record:
        status_pill = '<span class="pill pill-warn">UNCERTIFIED (CLAIMED L0 ONLY)</span>'
    else:
        status_pill = '<span class="pill pill-muted">EMPTY CELL</span>'

    verify_cmd = (
        f"./certify verify {yaml_rel}"
        if summary.has_record
        else f"./certify code --q {q} --generators <path> --d-target <d> --solve-lrat --propagate"
    )
    standalone_btn = (
        f'<a class="pill pill-outline" href="{_e(base)}q{_e(q)}/n{_e(n)}/k{_e(k)}/">Standalone page &rarr;</a>'
        if (include_standalone_link and summary.has_record)
        else ""
    )

    # Claimed baseline card
    if rec and isinstance(rec.get("claimed"), dict):
        claimed = rec["claimed"]
        dl_entry = claimed.get("d_lower") if isinstance(claimed.get("d_lower"), dict) else None
        du_entry = claimed.get("d_upper") if isinstance(claimed.get("d_upper"), dict) else None
        if dl_entry is not None and du_entry is not None:
            claimed_heading = f"{_e(dl_entry['value'])} &le; d &le; {_e(du_entry['value'])}"
        elif dl_entry is not None:
            claimed_heading = f"d &ge; {_e(dl_entry['value'])}"
        elif du_entry is not None:
            claimed_heading = f"d &le; {_e(du_entry['value'])}"
        else:
            claimed_heading = "None recorded"
        claimed_parts: list[str] = []
        if dl_entry is not None:
            claimed_parts.append(
                f'<div class="meta-line"><strong>d &ge; {_e(dl_entry["value"])}</strong> '
                f'({_e(dl_entry["trust_level"])} &middot; <code>{_e(_public_source_type(dl_entry["source_type"]))}</code>)</div>'
                + _render_sources_html(dl_entry.get("sources", []))
            )
        if du_entry is not None:
            claimed_parts.append(
                f'<div class="meta-line"><strong>d &le; {_e(du_entry["value"])}</strong> '
                f'({_e(du_entry["trust_level"])} &middot; <code>{_e(_public_source_type(du_entry["source_type"]))}</code>)</div>'
                + _render_sources_html(du_entry.get("sources", []))
            )
        claimed_body = "\n".join(claimed_parts) or '<div class="meta-line">No claimed baseline entries recorded.</div>'
    else:
        claimed_heading = "None recorded"
        claimed_body = '<div class="meta-line">No claimed baseline entries recorded in YAML.</div>'

    # Certified record card (strictly L2 / L3 only)
    certified = rec.get("certified") if (rec and isinstance(rec.get("certified"), dict)) else {}

    def _cert_row(symbol: str, side_key: str) -> str:
        entry = certified.get(side_key) if isinstance(certified.get(side_key), dict) else None
        if entry is None or entry.get("trust_level") not in CERTIFIED_TRUST_LEVELS:
            return (
                f'<div class="bound-row">'
                f'<span class="bound-expr mono">{symbol} &mdash;</span>'
                f'<span class="pill pill-muted">Uncertified</span>'
                f'<span class="meta-line">No CI-checked certificate recorded yet.</span>'
                f"</div>"
            )
        cert_ptr = entry.get("certificate", {})
        pill_label = f"{entry['trust_level']} {_cert_kind_short(cert_ptr)}"
        if (side_key == "d_upper" and cert_ptr.get("certificate_kind") == "lp_farkas_exact"
                and has_finite_census(proof_doc)):
            pill_label += " + finite checks"
        vid = str(entry["verification_id"])
        details = [f'<code title="{_e(vid)}">{_e(_short_hash(vid))}</code>']
        if isinstance(cert_ptr.get("artifact_id"), str) and cert_ptr["artifact_id"] != vid:
            art_sha = cert_ptr["artifact_id"]
            details.append(f'artifact <code title="{_e(art_sha)}">{_e(_short_hash(art_sha))}</code>')
        if isinstance(cert_ptr.get("lrat_sha256"), str):
            lrat_sha = cert_ptr["lrat_sha256"]
            details.append(f'LRAT <code title="{_e(lrat_sha)}">{_e(_short_hash(lrat_sha))}</code>')
        recorded_prop = _recorded_propagation(rec, entry, side_key)
        if isinstance(recorded_prop, dict):
            prop = recorded_prop
            parent_id = str(prop["parent_cell_id"])
            parent_parsed = parse_cell_id(parent_id)
            if parent_parsed is not None:
                pq, pn, pk = parent_parsed
                parent_href = f"{base}q{pq}/n{pn}/k{pk}/"
            else:
                parent_href = f"{base}cells/{quote(parent_id, safe='')}/index.html"
            second_id = prop.get("second_parent_cell_id")
            second_html = f' and {_cell_link(str(second_id), base)}' if second_id else ""
            details.append(
                f'{_e(prop["rule"])} ({_e(prop["direction"])}) from '
                f'<a href="{_e(parent_href)}">{_e(parent_id)}</a>{second_html}'
            )
            chain = _propagation_chain(dataset, parent_id, str(prop["direction"])) if dataset is not None else []
            if chain or second_id:
                chain = [(str(prop["rule"]), parent_id, str(second_id) if second_id else None)] + chain
                steps = []
                for rule_i, cid_i, second_i in chain:
                    extra = f' + {_cell_link(second_i, base)}' if second_i else ""
                    steps.append(f'{_e(rule_i)} &larr; {_cell_link(cid_i, base)}{extra}')
                seed_id = chain[-1][1]
                seed_kind = _seed_kind(dataset, seed_id, str(prop["direction"]))
                details.append(
                    '<span class="prov-chain">provenance: this cell &larr; ' + " &larr; ".join(steps)
                    + f' (seed {_cell_link(seed_id, base)}{", " + _e(seed_kind) if seed_kind else ""})</span>'
                )
        decl = cert_ptr.get("lean_decl")
        if isinstance(decl, str) and decl and not lean_decl_is_redundant(vid, decl):
            details.append(f'<code>{_e(decl)}</code>')
        return (
            f'<div class="bound-row">'
            f'<span class="bound-expr mono">{symbol} {_e(entry["value"])}</span>'
            f'<span class="pill pill-pos">{_e(pill_label)}</span>'
            f'<span class="meta-line">{" &middot; ".join(details)}</span>'
            f"</div>"
        )

    linked_html = ""
    if linked_claims:
        lc_rows = []
        for lc in linked_claims:
            href = f"{base}{lc.paper_html_url.lstrip('/')}#{quote(lc.slug, safe='.-_')}"
            lc_rows.append(
                f'<div class="meta-line">Linked claim: '
                f'<a class="mono" href="{_e(href)}">{_e(lc.claim_id)} &rarr;</a> '
                f"({_e(lc.status)} &middot; {_e(lc.highest_trust_level)})</div>"
            )
        linked_html = '<div class="linked-claims-list">\n' + "\n".join(lc_rows) + "\n</div>"

    # Scope & subfamily bounds
    scope_lines: list[str] = []
    if rec:
        scope_lines.append(
            f'<div class="meta-line"><strong>Default family:</strong> <code>{_e(rec["default_family"])}</code></div>'
        )
        for side_key in ("d_lower", "d_upper"):
            c_entry = certified.get(side_key)
            if isinstance(c_entry, dict) and c_entry.get("trust_level") in CERTIFIED_TRUST_LEVELS:
                sc = c_entry["scope"]
                sub_part = f" (<code>{_e(sc['subfamily'])}</code>)" if sc.get("subfamily") else ""
                assump = json.dumps(sc.get("assumptions", []))
                scope_lines.append(
                    f'<div class="meta-line"><strong>Certified {_e(side_key)} scope:</strong> '
                    f'<code>{_e(sc["code_family"])}</code>{sub_part} &middot; '
                    f'distance_mode: <code>{_e(sc["distance_mode"])}</code> &middot; '
                    f"assumptions: <code>{_e(assump)}</code></div>"
                )
                scope_lines.append(f'<div class="meta-line"><strong>Proves:</strong> {_e(public_proves_text(sc["proves"], q))}</div>')

        if isinstance(rec.get("claimed"), dict):
            side_cert_map = {
                "d_lower": summary.certified_d_lower,
                "d_upper": summary.certified_d_upper,
            }
            for side_key in ("d_lower", "d_upper"):
                if side_cert_map[side_key] is not None:
                    continue
                cl_entry = rec["claimed"].get(side_key)
                if isinstance(cl_entry, dict) and isinstance(cl_entry.get("scope"), dict):
                    sc = cl_entry["scope"]
                    sub_part = f" (<code>{_e(sc['subfamily'])}</code>)" if sc.get("subfamily") else ""
                    scope_lines.append(
                        f'<div class="meta-line"><strong>Claimed {_e(side_key)} scope (uncertified):</strong> '
                        f'<code>{_e(sc["code_family"])}</code>{sub_part} &middot; '
                        f'distance_mode: <code>{_e(sc["distance_mode"])}</code> &mdash; {_e(public_proves_text(sc["proves"], q))}</div>'
                    )

        sub_bounds = rec.get("subfamily_bounds") or []
        if sub_bounds:
            pills = []
            for sb in sub_bounds:
                b = sb["bound"]
                op = "&le;" if sb["direction"] == "upper" else "&ge;"
                sc = b["scope"]
                fam = f"{sc['code_family']} {sc['subfamily']}" if sc.get("subfamily") else sc["code_family"]
                pills.append(
                    f'<span class="pill pill-muted">{_e(fam)}: d {op} {_e(b["value"])} ({_e(b["trust_level"])})</span>'
                )
            scope_lines.append('<div class="subfamily-list">' + "".join(pills) + "</div>")
        disputes = rec.get("disputes") or []
        if disputes:
            for disp in disputes:
                scope_lines.append(
                    f'<div class="dispute-box"><strong>Diagnostic ({_e(disp["category"])} &middot; '
                    f'status: {_e(disp["status"])}):</strong> {_e(disp["diagnostic_note"])}</div>'
                )
    else:
        scope_lines.append(
            f'<div class="meta-line">No YAML record exists in <code>cells/</code> for <code>{_e(summary.cell_id)}</code>.</div>'
        )

    # Credits bar
    credit_spans: list[str] = []
    for side_key in ("d_lower", "d_upper"):
        c_entry = certified.get(side_key)
        if not isinstance(c_entry, dict) or c_entry.get("trust_level") not in CERTIFIED_TRUST_LEVELS:
            continue
        credits = c_entry.get("credits", {})
        for role_key in ("construction", "verification", "curation"):
            people = credits.get(role_key)
            if isinstance(people, list) and people:
                rendered = ", ".join(_render_contributor(p) for p in people)
                credit_spans.append(
                    f"<span><strong>{_e(role_key.capitalize())} ({_e(side_key)}):</strong> {rendered}</span>"
                )
        if c_entry.get("verified_at"):
            credit_spans.append(
                f'<span><strong>Verified at:</strong> <code>{_e(c_entry["verified_at"])}</code></span>'
            )
    if not credit_spans:
        credit_spans.append("<span>No certified verification credits recorded yet.</span>")

    return f"""    <div class="drawer-card-wrap" data-drawer-cell="{_e(summary.cell_id)}">
      <div class="drawer-header">
        <div class="drawer-title-group">
          <h2 class="drawer-title">Cell [[{_e(n)}, {_e(k)}, d]]<sub>{_e(q)}</sub> &middot; <code>{_e(summary.cell_id)}</code></h2>
          {status_pill}
        </div>
        <div class="drawer-actions">
          <span class="pill pill-outline mono">{_e(verify_cmd)}</span>
          {standalone_btn}
        </div>
      </div>

      <div class="drawer-two-col">
        <section class="card-dim">
          <div class="card-label">Claimed baseline (L0 / L1)</div>
          <div class="bound-big">{claimed_heading}</div>
          {claimed_body}
        </section>
        <section class="card-cert">
          <div class="card-label">Certified record (official L2 / L3 only)</div>
          {_record_badge_html(problem, base)}
          {_cert_row("d &ge;", "d_lower")}
          {_cert_row("d &le;", "d_upper")}
          {_render_upper_exclusion(summary, repo_url, proof_doc)}
          {linked_html}
        </section>
      </div>

      {_render_problem_status(problem)}

      <section class="card-dim">
        <div class="card-label">Scope &amp; Subfamily Bounds</div>
        {"".join(scope_lines)}
      </section>

      <div class="credits-bar">
        {"".join(credit_spans)}
      </div>
    </div>"""


def _render_problem_status(problem: SlotProblem) -> str:
    rows = []
    for label, bound in (("Best lower", problem.d_lower), ("Best upper", problem.d_upper)):
        value = f"{bound.value} ({bound.kind}) · {bound.basis}" if bound else "unknown"
        rows.append(f'<div class="meta-line"><strong>{label}:</strong> {_e(value)}</div>')
    citations = []
    for citation in problem.literature_citations:
        bibliography = " · ".join(str(citation[key]) if key != "authors" else ", ".join(citation[key])
                                  for key in ("authors", "title", "year") if citation.get(key))
        citations.append(_render_sources_html([citation]) + f'<div class="meta-line">{_e(bibliography)}</div>')
    return (f'<section class="card-dim left-to-certify-status">'
            f'<div class="card-label">Left-to-certify status</div><div class="bound-big">{_e(problem.label)}</div>'
            + "".join(rows) + f'<div class="meta-line"><strong>Gap size:</strong> {_e(problem.gap_size if problem.gap_size is not None else "unknown")}</div>'
            + f'<div class="meta-line">{_e(problem.source_status)}</div>' + "".join(citations) + '</section>')


def _grid_bound_html(bound: BestBound | None) -> str:
    if bound is None:
        return "&ndash;"
    marker = {"computed": "c", "literature": "lit"}.get(bound.kind, "")
    return _e(bound.value) + (f'<sup>{marker}</sup>' if marker else "")


def _render_registry_banner(*, base: str, q: int | None, max_n: int = 60) -> str:
    """Fallback for archived certificate index links without scripting."""
    target = f"?q={q}" if q is not None else "#grid"
    return (
        f'    <aside class="ext-q-banner" aria-label="Registry coverage">'
        f'<span>Individual certificates through length 30. For the latest bounds open the full table.</span> '
        f'<a href="{_e(base)}{target}">Current bounds through length {_e(max_n)} &rarr;</a>'
        f'</aside>'
    )


def render_grid_page(
    dataset: SiteDataset,
    q: int,
    *,
    base: str,
    config: SiteConfig | None = None,
    is_home: bool = False,
    explorer: str = "",
    has_extended: bool = False,
    has_expanded: bool = False,
    extended_summary: dict[str, Any] | None = None,
    expanded_summary: Mapping[str, Any] | None = None,
    explorer_asset_versions: Mapping[str, str] | None = None,
) -> str:
    """Render the v1 Grid View page for q in {2, 3, 4, 5, 7, 8, 9}, n = 1..30, 0 <= k <= n."""
    if q not in V1_Q_VALUES:
        raise ValueError(f"q={q} is outside v1 scope {V1_Q_VALUES}")
    site_cfg = config if config is not None else make_site_config()

    populated: list[CellSummary] = []
    for n in range(V1_N_MIN, V1_N_MAX + 1):
        for k in range(0, n + 1):
            cid = f"q{q}-n{n}-k{k}"
            if cid in dataset.cells_by_id:
                populated.append(dataset.cells_by_id[cid])

    slots_total = sum(n + 1 for n in range(V1_N_MIN, V1_N_MAX + 1))
    n_cert_lower = sum(1 for c in populated if c.certified_d_lower is not None)
    n_exact = sum(1 for c in populated if c.is_exact_certified and not c.has_gap)
    q_slots = [s for s in dataset.left_to_certify.values() if s.q == q]
    counts = status_counts(q_slots)
    # Fixed numerical key: canonical categories in order, then observed pairs, then the accent bar.
    fill_legend: list[tuple[str, str]] = list(grid_legend_key())
    seen_fill: set[tuple[str, str]] = set(fill_legend)
    for slot in q_slots:
        fill = grid_fill(slot)
        pair = (fill.swatch, fill.label)
        if pair not in seen_fill:
            seen_fill.add(pair)
            fill_legend.append(pair)
    fill_legend.append(("side-accent-swatch", "Dark green bar and bold: side is machine-checked (L2/L3)"))
    legend_html = "".join(
        f'<span class="status-key"><span class="status-swatch {css}" aria-hidden="true"></span>{_e(label)}</span>'
        for css, label in fill_legend)
    counts_html = "".join(
        f'<span>{_e(PROBLEM_STATUS_LABELS[status])}: <strong>{count}</strong></span>'
        for status, count in counts.items() if count)
    legend_note = (
        '  <p class="legend-note">'
        "The L0–L3 badge is the weakest recorded or certified trust across the lower and upper. "
        "A computed side is marked c and does not set the badge. "
        '<span class="tier-key-compact" aria-label="Trust tier key">'
        "L0 literature, L1 reproduced, L2 independent checker, L3 Lean kernel"
        "</span>"
        " Gap fill is darker for larger remaining gaps (1, 2, 3–4, 5+)."
        "</p>\n"
    )

    # Header columns k = 0..30
    k_headers = "".join(
        f'<th scope="col" data-k="{_e(k)}"><div class="hdr-pill">k = {_e(k)}</div></th>'
        for k in range(0, V1_N_MAX + 1)
    )

    body_rows: list[str] = []
    for n in range(V1_N_MIN, V1_N_MAX + 1):
        tds: list[str] = []
        for k in range(0, V1_N_MAX + 1):
            if k > n:
                tds.append(f'<td data-k="{_e(k)}"><span class="cell-na" aria-hidden="true"></span></td>')
                continue
            cid = f"q{q}-n{n}-k{k}"
            summary = dataset.cells_by_id.get(cid) or summarize_cell(q, n, k, None)
            problem = dataset.left_to_certify[cid]
            href = f"{base}q{q}/n{n}/k{k}/" if summary.has_record else f"#cell={cid}"
            title_parts = [f"Cell [[{n}, {k}, d]]_{q} ({cid})"]
            title_parts.append(problem.label)
            for label, bound in (("lower", problem.d_lower), ("upper", problem.d_upper)):
                title_parts.append(f"{label}: {bound.value} ({bound.kind}; {bound.basis})" if bound else f"{label}: unknown")
            fill = grid_fill(problem)
            cell_cls = f"grid-cell {fill.classes}"
            lower_kind = problem.d_lower.kind if problem.d_lower is not None else ""
            upper_kind = problem.d_upper.kind if problem.d_upper is not None else ""
            lower_cls = f"cell-lower {fill.lower_class}".rstrip()
            upper_cls = f"cell-upper {fill.upper_class}".rstrip()
            badge = weakest_trust_level(summary, problem)
            badge_html = (
                f'<span class="tier-badge tier-{_e(badge)}" '
                f'title="Weakest trust across lower and upper: {_e(badge)}">{_e(badge)}</span>'
                if badge else ""
            )
            badge_attr = f' data-trust-level="{_e(badge)}"' if badge else ""
            tds.append(
                f'<td data-k="{_e(k)}">'
                f'<a class="{cell_cls}" href="{_e(href)}" '
                f'data-cell-id="{_e(cid)}" data-q="{_e(q)}" data-n="{_e(n)}" data-k="{_e(k)}" '
                f'data-state="{_e(summary.state)}" '
                f'data-has-certified="{"true" if summary.has_any_certified else "false"}" '
                f'data-problem-status="{_e(problem.problem_status)}" data-gap-size="{_e(problem.gap_size)}"'
                f' data-lower-kind="{_e(lower_kind)}" data-upper-kind="{_e(upper_kind)}"'
                f'{badge_attr} '
                f'title="{_e(" | ".join(title_parts))}">'
                f'{badge_html}'
                f'<span class="{_e(lower_cls)}">{_grid_bound_html(problem.d_lower)}</span>'
                f'<span class="cell-div" aria-hidden="true">-</span>'
                f'<span class="{_e(upper_cls)}">{_grid_bound_html(problem.d_upper)}</span>'
                f"</a></td>"
            )
        body_rows.append(
            f'<tr data-n="{_e(n)}">'
            f'<th scope="row"><div class="hdr-pill">{_e(n)}</div></th>'
            + "".join(tds)
            + "</tr>"
        )

    quick_jump_html = ""
    if populated:
        def chip(c: CellSummary, hidden: bool) -> str:
            return (
                f'<a class="quick-chip {_e(grid_fill(dataset.left_to_certify[c.cell_id]).swatch)}" '
                f'href="{_e(base)}q{_e(c.q)}/n{_e(c.n)}/k{_e(c.k)}/" '
                f'data-cell-id="{_e(c.cell_id)}"{" data-chip-extra=\"true\"" if hidden else ""}>{_e(c.cell_id)} '
                f'({_e(dataset.left_to_certify[c.cell_id].label)})</a>'
            )

        def is_default_chip(c: CellSummary) -> bool:
            # Candidate inline chips: direct stabilizer witnesses and cells that are exact-certified.
            problem = dataset.left_to_certify.get(c.cell_id)
            if problem is not None and problem.problem_status == "exact_certified":
                return True
            certified = (c.record or {}).get("certified") or {}
            return any(
                ((certified.get(side) or {}).get("certificate") or {}).get("certificate_kind")
                in {"stabilizer_and_lrat", "stabilizer_cut_rank"}
                for side in ("d_lower", "d_upper")
            )

        inline_cells = [c for c in populated if is_default_chip(c)]
        # Keep the grid above the fold: inline chips only when there are 30 or fewer.
        if len(inline_cells) > QUICK_CHIP_INLINE_MAX:
            inline_cells = []
        collapsed_cells = [c for c in populated if c not in inline_cells]
        chips = "".join(chip(c, False) for c in inline_cells)
        if collapsed_cells:
            label = (f"Show all {len(populated)} cells with records ({len(collapsed_cells)} more)"
                     if inline_cells else f"Show {len(populated)} cells with records")
            chips += (
                f'<details class="quick-jump-more"><summary>{label}</summary>'
                '<div class="quick-jump-more-chips">'
                + "".join(chip(c, True) for c in collapsed_cells)
                + "</div></details>"
            )
        quick_jump_html = f'<div class="quick-jump">{chips}</div>'
    else:
        quick_jump_html = (
            f'<div class="empty-q-banner">'
            f"No YAML cell records are seeded yet for <strong>q={_e(q)}</strong> (n = {_e(V1_N_MIN)}..{_e(V1_N_MAX)}). "
            f"Every slot below shows stand-behind computed bounds and what is left to certify."
            f"</div>"
        )

    home_highlights = collect_highlights(dataset) if is_home else None
    home_highlights_html = (
        "\n" + _render_home_highlights_section(home_highlights, dataset=dataset, base=base, config=site_cfg)
        if home_highlights is not None
        else ""
    )
    extended_callout_html = ""
    if extended_summary is not None:
        if expanded_summary is not None:
            by_q_max = expanded_summary.get("max_n_by_q") or {}
            banner_max_n = int(expanded_summary["max_n"]) if is_home else int(by_q_max.get(str(q), expanded_summary["max_n"]))
        else:
            banner_max_n = 60
        extended_callout_html = _render_registry_banner(base=base, q=None if is_home else q, max_n=banner_max_n) + "\n"

    body = f"""{_render_nav_chrome(base=base, active_nav="grid", active_q=q, has_extended=has_extended, has_expanded=has_expanded)}

  <div class="legend-row" aria-label="Grid legend">
    <span class="legend-format">Cell format: best lower–upper · basis</span>
    <span>c = computed · lit = literature · unmarked = certified</span>
    {legend_html}
  </div>
{legend_note}
  <div class="stats-strip">
    <div class="stats-counts">
      <span>Slots: <strong>{_e(slots_total)}</strong></span>
      {counts_html}
    </div>
    <div class="filter-controls" role="group" aria-label="Grid row and column filter">
      <button type="button" class="filter-btn is-active" data-grid-filter="all">All v1 (n &le; {_e(V1_N_MAX)})</button>
      <button type="button" class="filter-btn" data-grid-filter="left-to-certify">Left to certify</button>
      <button type="button" class="filter-btn" data-grid-filter="open">Open</button>
      <button type="button" class="filter-btn" data-grid-filter="closed">Closed, needs result</button>
      <button type="button" class="filter-btn" data-grid-filter="certified">Certified/Exact</button>
      <label>Gap size <select id="gap-size-filter" class="filter-btn">
        <option value="any">Any</option><option value="0">gap = 0</option>
        <option value="1">gap &ge; 1</option><option value="2">gap &ge; 2</option>
        <option value="3">gap &ge; 3</option><option value="5">gap &ge; 5</option>
      </select></label>
    </div>
  </div>

  <main>
{extended_callout_html}    <div class="grid-scroll">
      <table id="qec-grid" class="qec-grid" aria-label="Quantum error-correcting code bounds for q={_e(q)}, n={_e(V1_N_MIN)} to {_e(V1_N_MAX)}">
        <thead>
          <tr>
            <th scope="col" class="corner-cell"><div class="hdr-pill hdr-pill-muted">n \\ k</div></th>
            {k_headers}
          </tr>
        </thead>
        <tbody>
          {"".join(body_rows)}
        </tbody>
      </table>
    </div>

    {quick_jump_html}

    <section id="cell-drawer-region" class="drawer-region" aria-live="polite">
      <div class="drawer-placeholder">
        Click any slot to see its left-to-certify status, best bounds, original-paper citations,
        official L2/L3 records, scope, and linked claims.
      </div>
    </section>{home_highlights_html}
  </main>

{_render_footer(base=base, active_q=q, has_extended=has_extended, has_expanded=has_expanded)}"""

    dim_label = _Q_DIM_LABELS.get(q, f"q={q}")
    if is_home:
        page_title = "CertBounds — Machine-Checked [[n, k, d]]_q Quantum Error-Correcting Code Bounds"
        page_desc = _root_dataset_description(dataset, expanded_summary=expanded_summary)
        canonical_url = site_cfg.abs_url("")
    else:
        page_title = f"q={q} ({dim_label}) [[n, k, d]]_{q} Quantum Code Bounds Grid (n <= {V1_N_MAX}) — CertBounds"
        page_desc = _q_grid_dataset_description(dataset, q)
        canonical_url = site_cfg.abs_url(f"q{q}/")

    grid_ld = _build_grid_json_ld(
        dataset=dataset,
        q=q,
        canonical_url=canonical_url,
        description=page_desc,
        config=site_cfg,
        is_home=is_home,
        highlights=home_highlights,
        expanded_summary=expanded_summary,
    )
    def _versioned(path: str) -> str:
        digest = (explorer_asset_versions or {}).get(path)
        return f"{path}?v={digest}" if digest else path

    # Keep certificate downloads available alongside the current bounds.
    explorer_head_extra = ""
    if explorer:
        max_n = int(expanded_summary["max_n"]) if expanded_summary is not None else 60
        csv_href = "expanded/current.csv" if expanded_summary is not None else "atlas/current.csv"
        atlas_csv_note = (
            ' or the <a href="atlas/current.csv">n &le; 60 distance atlas CSV</a>'
            if expanded_summary is not None
            else ""
        )
        body = f"""    <noscript><p>Enable JavaScript for cell evidence or
    <a href="{csv_href}">download the current bounds</a>{atlas_csv_note}.</p>
    {home_highlights_html}
    {_render_footer(base=base, active_q=None, has_extended=True, has_expanded=has_expanded)}</noscript>"""
        page_title = f"CertBounds — Stabilizer code distances through length {max_n}"
        if expanded_summary is not None:
            grid_ld["distribution"].insert(0, _data_download_ld(
                "Distance atlas bounds (n <= 60)", "text/csv", site_cfg.abs_url("atlas/current.csv")
            ))
            qs_list = [int(qv) for qv in expanded_summary["qs"]]
            def_q = 5 if 5 in qs_list else qs_list[0]
            qs_map = json.dumps({str(qv): 1 for qv in qs_list}, separators=(",", ":"), sort_keys=True)
            gen_js = json.dumps(str(expanded_summary["generation"]))
            explorer_head_extra = (
                "\n  <script>(function(){"
                "document.documentElement.style.background='#0c111b';"
                "var s=location.search,h=location.hash;"
                "if(/[?&]source=archive(?:&|$)/.test(s)&&(!h||h==='#grid'))return;"
                f"var qs={qs_map},m=h.match(/^#cell=q(\\d+)-/)||s.match(/[?&]q=(\\d+)/),q=m&&qs[m[1]]?m[1]:'{def_q}';"
                f"var u='api/expanded/grid-q'+q+'.json?v='+encodeURIComponent({gen_js});"
                "window.__dxPreload={q:Number(q),p:fetch(u).then(function(r){"
                "if(!r.ok)throw Error('HTTP '+r.status);return r.json();"
                "}).then(function(d){return{ok:true,d:d};},function(e){return{ok:false,e:e};})};"
                "})();</script>"
            )
        grid_ld["distribution"].insert(0, _data_download_ld(
            "Current bounds", "text/csv", site_cfg.abs_url(csv_href)
        ))
    return _wrap_page(
        title=page_title,
        description=page_desc,
        canonical_url=canonical_url,
        base=base,
        body_html=body,
        config=site_cfg,
        og_type="website",
        json_ld=(grid_ld,),
        data_q=q,
        explorer=explorer,
        explorer_style_href=_versioned("assets/explorer.css"),
        explorer_head_extra=explorer_head_extra,
        extra_scripts=((_versioned("assets/evidence.js"), _versioned("assets/explorer.js")) if explorer else
                       (("../assets/legacy-grid.js",) if has_extended else ())),
    )


def _cell_link(cid: str, base: str) -> str:
    parsed = parse_cell_id(cid)
    if parsed is not None:
        pq, pn, pk = parsed
        return f'<a href="{_e(base)}q{pq}/n{pn}/k{pk}/">{_e(cid)}</a>'
    return _e(cid)


def _bound_of(dataset: "SiteDataset", cid: str, direction: str) -> dict[str, Any] | None:
    summ = dataset.cells_by_id.get(cid)
    rec = getattr(summ, "record", None) if summ is not None else None
    if not isinstance(rec, dict):
        return None
    entry = (rec.get("certified") or {}).get(f"d_{direction}")
    return entry if isinstance(entry, dict) else None


def _recorded_propagation(rec: Any, entry: Any, side_key: str) -> dict[str, Any] | None:
    """Propagation step behind a bound: the active certificate's step, or, when the active
    bound is a Lean theorem that replayed that step, the most recent superseded
    ``propagation_step`` in ``history`` for the same direction."""
    cert = (entry or {}).get("certificate") if isinstance(entry, dict) else None
    if isinstance(cert, dict) and isinstance(cert.get("propagation"), dict):
        return cert["propagation"]
    if not (isinstance(cert, dict) and cert.get("certificate_kind") == "lean_theorem"):
        return None
    direction = "lower" if side_key == "d_lower" else "upper"
    hist = [h for h in (rec.get("history") or []) if isinstance(h, dict) and h.get("direction") == direction]
    for h in reversed(hist):
        hcert = (h.get("bound") or {}).get("certificate") or {}
        if isinstance(hcert, dict) and hcert.get("certificate_kind") == "propagation_step" and isinstance(
            hcert.get("propagation"), dict
        ):
            return hcert["propagation"]
    return None


def _propagation_chain(
    dataset: "SiteDataset", parent_id: str, direction: str
) -> list[tuple[str, str, str | None]]:
    """Walk certified propagation parents from parent_id to the seed.

    Returns [(rule, parent_cell_id, second_parent_cell_id or None)]; a direct sum is
    followed through its first summand.
    """
    chain: list[tuple[str, str, str | None]] = []
    seen = {parent_id}
    cur = parent_id
    while True:
        entry = _bound_of(dataset, cur, direction)
        summ = dataset.cells_by_id.get(cur)
        rec = getattr(summ, "record", None) if summ is not None else None
        prop = _recorded_propagation(rec if isinstance(rec, dict) else {}, entry, f"d_{direction}")
        if not isinstance(prop, dict) or not prop.get("parent_cell_id"):
            break
        nxt = str(prop["parent_cell_id"])
        if nxt in seen:
            break
        seen.add(nxt)
        second = prop.get("second_parent_cell_id")
        chain.append((str(prop.get("rule", "propagation")), nxt, str(second) if second else None))
        cur = nxt
    return chain


def _seed_kind(dataset: "SiteDataset", cid: str, direction: str) -> str:
    entry = _bound_of(dataset, cid, direction)
    cert = (entry or {}).get("certificate") or {}
    kind = cert.get("certificate_kind") if isinstance(cert, dict) else None
    return str(kind) if kind else ""


def render_cell_page(
    dataset: SiteDataset,
    summary: CellSummary,
    *,
    base: str,
    config: SiteConfig | None = None,
    proof_doc: str | None = None,
    has_extended: bool = False,
    has_expanded: bool = False,
    expanded_summary: Mapping[str, Any] | None = None,
) -> str:
    """Render standalone static Cell Drawer page (pretty /q<q>/n<n>/k<k>/ and legacy /cells/<cell_id>/)."""
    site_cfg = config if config is not None else make_site_config()
    linked = dataset.linked_claims_by_cell.get(summary.cell_id, ())
    active_q = summary.q if summary.q in V1_Q_VALUES else None
    back_href = f"{base}q{summary.q}/index.html#cell={quote(summary.cell_id, safe='')}" if active_q else f"{base}index.html"
    if has_extended:
        back_href = f"{base}?q={summary.q}&n={summary.n}&k={summary.k}"
    evidence_link = (
        f' · Individual certificate record. <a href="{_e(back_href)}#evidence">See current bounds and evidence</a>'
        if has_extended else ""
    )
    back_label = f"&larr; Back to q={_e(summary.q)} grid" if active_q else "&larr; Back to grid"

    drawer = render_cell_drawer_section(
        summary, linked_claims=linked, base=base, problem=dataset.left_to_certify[summary.cell_id],
        dataset=dataset, repo_url=site_cfg.repo_url, proof_doc=proof_doc,
    )
    body = f"""{_render_nav_chrome(base=base, active_nav="grid", active_q=active_q, has_extended=has_extended, has_expanded=has_expanded)}

  <div class="meta-line" style="margin-bottom: 12px;">
    <a href="{_e(back_href)}">{back_label}</a>{evidence_link}
  </div>

  <main>
{drawer}
  </main>

{_render_footer(base=base, active_q=active_q, has_extended=has_extended, has_expanded=has_expanded)}"""

    honest_summary = _cell_honest_status_summary(summary)
    if summary.is_exact_certified and not summary.has_gap and summary.certified_d_lower is not None:
        param_str = f"[[{summary.n}, {summary.k}, {summary.certified_d_lower}]]_{summary.q}"
    else:
        param_str = f"[[{summary.n}, {summary.k}, d]]_{summary.q}"
    family = (
        str(summary.record["default_family"])
        if isinstance(summary.record, dict) and summary.record.get("default_family")
        else "additive_stabilizer"
    )
    claimed_summary = summary.display_claimed or "none"
    canonical_url = site_cfg.abs_url(cell_pretty_url_path(summary.q, summary.n, summary.k))
    page_title = f"{param_str} ({summary.cell_id}) — {honest_summary} — CertBounds"
    official_clause = (
        f"official record {honest_summary}"
        if summary.has_any_certified
        else "official record uncertified (no L2/L3 certificate)"
    )
    page_desc = (
        f"CertBounds record for {param_str} ({summary.cell_id}, {family}): "
        f"claimed baseline {claimed_summary}; {official_clause}. "
    )
    cell_ld = _build_cell_json_ld(
        dataset=dataset,
        summary=summary,
        canonical_url=canonical_url,
        description=page_desc,
        config=site_cfg,
        expanded_summary=expanded_summary,
    )
    return _wrap_page(
        title=page_title,
        description=page_desc,
        canonical_url=canonical_url,
        base=base,
        body_html=body,
        config=site_cfg,
        og_type="article",
        json_ld=(cell_ld,),
        data_q=active_q,
    )


_CLAIM_PILL_CLASSES = {
    "certified": "pill-pos",
    "reproduced": "pill-pri",
    "literature-cited": "pill-muted",
    "could-not-reproduce": "pill-warn",
}


def _status_pill_html(status: str, trust_level: str | None = None) -> str:
    css_class = _CLAIM_PILL_CLASSES.get(status, "pill-muted")
    text = _e(status)
    if trust_level is not None:
        detail_status = status if status in _CLAIM_PILL_CLASSES else "literature-cited"
        text = f"{_e(detail_status.upper())} &middot; {_e(trust_level)}"
    return f'<span class="pill {_e(css_class)}">{text}</span>'


def _render_claim_card(claim: dict[str, Any], *, dataset: SiteDataset, base: str) -> str:
    cid = str(claim["claim_id"])
    slug = claim_anchor_slug(cid)
    status = str(claim["status"])
    trust = str(claim["highest_trust_level"])
    source = claim["source"]
    stmt = claim["statement"]

    params = stmt.get("parameters")
    claim_q = params.get("q") if isinstance(params, dict) else None
    if claim_q is None and isinstance(stmt.get("cell_bounds"), list):
        qs = {cb.get("q") for cb in stmt["cell_bounds"] if isinstance(cb, dict) and isinstance(cb.get("q"), int)}
        if len(qs) == 1:
            claim_q = next(iter(qs))
    param_badge = ""
    if isinstance(params, dict):
        dl = params.get("d_lower")
        du = params.get("d_upper")
        if dl is not None and du is not None and dl == du:
            d_str = _e(dl)
        elif dl is not None and du is not None:
            d_str = f"{_e(dl)}-{_e(du)}"
        elif dl is not None:
            d_str = f"&ge;{_e(dl)}"
        elif du is not None:
            d_str = f"&le;{_e(du)}"
        else:
            d_str = "d"
        param_badge = f"[[{_e(params['n'])}, {_e(params['k'])}, {d_str}]]<sub>{_e(params['q'])}</sub> &middot; "

    # Linked cell badges jumping straight to the grid/drawer
    cell_badges: list[str] = []
    for linked_id in stmt.get("linked_cells", []):
        lid_str = str(linked_id)
        parsed = parse_cell_id(lid_str)
        if parsed and parsed[0] in V1_Q_VALUES and V1_N_MIN <= parsed[1] <= V1_N_MAX:
            href = f"{base}q{parsed[0]}/index.html#cell={quote(lid_str, safe='')}"
        elif parsed and lid_str in dataset.cells_by_id:
            href = f"{base}q{parsed[0]}/n{parsed[1]}/k{parsed[2]}/"
        elif lid_str in dataset.cells_by_id:
            href = f"{base}cells/{quote(lid_str, safe='')}/index.html"
        else:
            href = f"{base}index.html"
        swatch, _, tip = _cell_chip_fill(dataset, lid_str)
        cls = f"cell-badge {swatch}".rstrip()
        swatch_attr = f' data-cell-swatch="{_e(swatch)}"' if swatch else ""
        cell_badges.append(
            f'<a class="{_e(cls)}"{swatch_attr} title="{_e(tip)}" href="{_e(href)}">{_e(linked_id)} &rarr;</a>'
        )

    # Verifications
    ver_html = ""
    verifications = claim.get("verifications") or []
    if verifications:
        v_items: list[str] = []
        for ver in verifications:
            cert_ptr = ver.get("certificate", {})
            vid = str(ver["verification_id"])
            bits = [
                f"<strong>{_e(ver['outcome'])}</strong> ({_e(ver['trust_level'])} &middot; {_e(_cert_kind_short(cert_ptr))})",
                f'<code title="{_e(vid)}">{_e(_short_hash(vid))}</code>',
            ]
            if isinstance(cert_ptr.get("lrat_sha256"), str):
                lsha = cert_ptr["lrat_sha256"]
                bits.append(f'LRAT <code title="{_e(lsha)}">{_e(_short_hash(lsha))}</code>')
            if isinstance(cert_ptr.get("propagation"), dict):
                prop = cert_ptr["propagation"]
                second = f' and {_e(prop["second_parent_cell_id"])}' if prop.get("second_parent_cell_id") else ""
                bits.append(f'{_e(prop["rule"])} ({_e(prop["direction"])}) from {_e(prop["parent_cell_id"])}{second}')
            if isinstance(ver.get("rerun_spec"), dict):
                rs = ver["rerun_spec"]
                bits.append(f"rerun {_e(rs['compute_seconds'])} s &middot; <code>{_e(_short_hash(rs['output_sha256']))}</code>")
            credits = ver.get("credits", {})
            credit_bits = []
            if credits.get("construction"):
                credit_bits.append("Constructed: " + ", ".join(_render_contributor(p) for p in credits["construction"]))
            if credits.get("verification"):
                credit_bits.append("Verified by: " + ", ".join(_render_contributor(p) for p in credits["verification"]))
            if credits.get("curation"):
                credit_bits.append("Curated by: " + ", ".join(_render_contributor(p) for p in credits["curation"]))
            v_items.append(
                '<div class="verification-item">'
                + f"<div>{' &middot; '.join(bits)}</div>"
                + f'<div class="meta-line">{_e(public_proves_text(ver["scope"]["proves"], claim_q))}</div>'
                + (f'<div class="meta-line">{" &middot; ".join(credit_bits)}</div>' if credit_bits else "")
                + "</div>"
            )
        ver_html = '<div class="verification-list">' + "".join(v_items) + "</div>"

    # Disputes & Author responses (neutral factual diagnostics)
    disputes_html = ""
    disputes = claim.get("disputes") or []
    if disputes:
        d_blocks: list[str] = []
        for disp in disputes:
            reply_html = ""
            if isinstance(disp.get("author_response"), dict):
                ar = disp["author_response"]
                v_label = (
                    f"verified via {ar.get('verification_method', 'maintainer_verified')}"
                    if ar.get("verified_author")
                    else "unverified author response"
                )
                extra = []
                if ar.get("updated_claim_id"):
                    extra.append(f'updated claim: <code>{_e(ar["updated_claim_id"])}</code>')
                extra_s = f" &middot; {' &middot; '.join(extra)}" if extra else ""
                reply_html = (
                    f'<div class="author-reply-box">'
                    f'<div class="author-reply-head">Author response ({_e(v_label)} &middot; status: {_e(disp["status"])})</div>'
                    f'<div>{_e(ar["note"])}{extra_s}</div>'
                    f"</div>"
                )
            d_blocks.append(
                f'<div class="dispute-box">'
                f'<div><strong>Diagnostic ({_e(disp["category"])} &middot; status: {_e(disp["status"])}):</strong> '
                f'{_e(disp["diagnostic_note"])}</div>'
                f"{reply_html}"
                f"</div>"
            )
        disputes_html = "".join(d_blocks)

    declared = stmt["declared_scope"]
    sub_str = f" / <code>{_e(declared['subfamily'])}</code>" if declared.get("subfamily") else ""
    claim_progress = compute_claim_bound_progress(claim, dataset.cells_by_id)
    progress_pill = (
        _render_bound_progress_pill(claim_progress, noun="bounds")
        if claim_progress["total"] > 1
        else ""
    )
    return f"""    <article id="{_e(slug)}" class="claim-card status-{_e(status)}" data-claim-status="{_e(status)}">
      <div class="claim-top">
        <div class="claim-headline">
          <strong>{_e(source["locator"])}</strong> &middot; {param_badge}{_e(stmt["summary"])}
        </div>
        <div class="claim-badges">
          {_status_pill_html(status, trust)}
          {progress_pill}
          {"".join(cell_badges)}
        </div>
      </div>
      <div class="meta-line">
        <code>{_e(cid)}</code> &middot; kind: <code>{_e(stmt["kind"])}</code> &middot;
        scope: <code>{_e(declared["code_family"])}</code>{sub_str} (<code>{_e(declared["distance_mode"])}</code>)
      </div>
      <div class="meta-line">{_e(public_proves_text(declared["proves"], claim_q))}</div>
      {ver_html}
      {disputes_html}
    </article>"""


def _render_bound_progress_pill(bound_counts: dict[str, int], *, noun: str = "paper-bound occurrences") -> str:
    tot = int(bound_counts.get("total", 0))
    if tot <= 0:
        return ""
    cert = int(bound_counts.get("certified", 0))
    rep = int(bound_counts.get("reproduced", 0))
    cls = "pill-pos" if cert == tot else ("pill-pri" if (cert + rep) > 0 else "pill-muted")
    rep_bit = f" &middot; {_e(rep)} reproduced" if rep > 0 else ""
    return (
        f'<span class="pill {cls}" data-bounds-certified="{_e(cert)}" data-bounds-total="{_e(tot)}">'
        f"{_e(cert)}/{_e(tot)} {_e(noun)} certified{rep_bit}</span>"
    )


def _render_paper_count_pills(counts: dict[str, int]) -> str:
    return (
        f'<span class="pill pill-pos">{_e(counts["certified"])} certified</span>'
        f'<span class="pill pill-pri">{_e(counts["reproduced"])} reproduced</span>'
        f'<span class="pill pill-muted">{_e(counts["literature-cited"])} literature-cited</span>'
        f'<span class="pill pill-warn">{_e(counts["could-not-reproduce"])} could-not-reproduce</span>'
    )


_PAPER_CLAIM_STATUS_COPY = {
    "certified": "checked by a machine-checked certificate in CertBounds",
    "reproduced": "recomputed independently, not yet machine-checked",
    "literature-cited": "stated in the paper; not yet checked in CertBounds",
    "could-not-reproduce": "could not be reproduced in CertBounds",
}
_BOUND_SUMMARY_LABEL = re.compile(r"^([^:]+):\s+((?:lower|upper) bounds)\b")


def _paper_claim_label(claim: dict[str, Any]) -> str:
    summary = (claim.get("statement") or {}).get("summary") or ""
    match = _BOUND_SUMMARY_LABEL.match(summary.strip())
    if match and match[1].strip():
        return public_text(f"{match[1].strip()} {match[2]}")

    locator = ((claim.get("source") or {}).get("locator") or "").strip()
    # Remove a file suffix while retaining the paper location preceding it.
    for separator in re.finditer(r" and (\S+)", locator):
        if any(marker in separator[1] for marker in ("/", ".json", ".py")):
            locator = locator[:separator.start()].rstrip(" ,")
            break

    slug = str(claim.get("claim_id") or "").partition("#")[2]
    return public_text(locator).strip() or slug.replace("-", " ")


def _paper_claim_coverage(claim: dict[str, Any], progress: dict[str, int]) -> str:
    statement = claim.get("statement") or {}
    total = progress["total"]
    if statement.get("kind") == "family_classification" and statement.get("cell_bounds"):
        return (f"{progress['certified']} of {total} finite bounds certified. "
                f"Classification {_PAPER_CLAIM_STATUS_COPY[str(claim['status'])]}")
    if statement.get("kind") != "bound_table" or not isinstance(statement.get("cell_bounds"), list) or total == 0:
        return _PAPER_CLAIM_STATUS_COPY[str(claim["status"])]

    certified = progress["certified"]
    cited = progress["literature-cited"]
    reproduced = progress["reproduced"]
    failed = progress["could-not-reproduce"]
    noun = "entry" if total == 1 else "entries"
    parts = [f"{certified} of {total} {noun} certified"]
    if cited == total:
        parts.append("cited from the paper")
    elif cited and cited == total - certified:
        parts.append("the rest cited from the paper")
    elif cited:
        parts.append(f"{cited} cited from the paper")
    if reproduced:
        parts.append(f"{reproduced} reproduced")
    if failed:
        parts.append(f"{failed} could not be reproduced")
    return "; ".join(parts)


def _render_paper_claims_block(
    claims: Sequence[dict[str, Any]], *, cells_by_id: Mapping[str, CellSummary], link_prefix: str,
) -> str:
    lines = ['<div class="paper-claims"><span class="counts-row-label">Claims:</span>']
    for claim in claims:
        label = _e(_paper_claim_label(claim))
        claim_id = str(claim.get("claim_id") or "")
        if claim_id.partition("#")[2]:
            href = f"{link_prefix}#{claim_anchor_slug(claim_id)}"
            label = f'<a href="{_e(href)}">{label}</a>'
        progress = compute_claim_bound_progress(claim, cells_by_id)
        lines.append(
            '<div class="paper-claim-line">'
            f'<span class="paper-claim-label">{label}</span> '
            f'{_status_pill_html(str(claim["status"]))} '
            f'<span class="paper-claim-coverage">{_e(_paper_claim_coverage(claim, progress))}</span>'
            '</div>'
        )
    lines.append("</div>")
    return "\n".join(lines)


def _published_bounds_note(n_cells: int, *, scored: bool) -> str:
    cell_noun = "cell" if n_cells == 1 else "cells"
    note = f"published bounds across {n_cells} {cell_noun}"
    if scored:
        note += " (lower and upper counted separately; a table claim is certified only when every entry is)"
    return note


def _render_paper_counts_rows(
    *,
    bounds_pill_html: str,
    claims_pills_html: str = "",
    claims_block_html: str = "",
    cells_tally_html: str = "",
    bounds_note: str = "",
) -> str:
    rows = [
        claims_block_html or (
            '<div class="paper-counts-row">'
            '<span class="counts-row-label">Claims (theorems/tables):</span>'
            f"{claims_pills_html}"
            "</div>"
        )
    ]
    if cells_tally_html:
        rows.append(
            '<div class="paper-counts-row paper-cells-tally">'
            '<span class="counts-row-label">Cells (chip colors):</span>'
            f"{cells_tally_html}"
            "</div>"
        )
    if bounds_pill_html:
        note_html = f'<span class="counts-row-note">{_e(bounds_note)}</span>' if bounds_note else ""
        rows.append(
            '<div class="paper-counts-row">'
            '<span class="counts-row-label">Individual [[n, k]] bounds:</span>'
            f"{bounds_pill_html}"
            f"{note_html}"
            "</div>"
        )
    return "".join(rows)


def render_paper_scorecard_page(
    dataset: SiteDataset,
    paper: PaperBundle,
    *,
    base: str,
    config: SiteConfig | None = None,
    has_extended: bool = False,
    has_expanded: bool = False,
) -> str:
    """Render /papers/<kind>/<id>/index.html matching docs/mockups/paper-claims-scorecard.svg."""
    site_cfg = config if config is not None else make_site_config()
    src = paper.paper_record.get("source") or {}
    authors_str, year, title = _paper_heading(paper)

    id_links: list[str] = []
    if isinstance(src.get("doi"), str):
        doi = src["doi"]
        doi_href = _doi_url(doi)
        id_links.append(f'<a href="{_e(doi_href)}" target="_blank" rel="noopener">doi:{_e(doi)}</a>')
    if isinstance(src.get("arxiv"), str):
        ver = str(src.get("version", ""))
        arxiv_href = f"https://arxiv.org/abs/{quote(src['arxiv'] + ver, safe='/.')}"
        id_links.append(f'<a href="{_e(arxiv_href)}" target="_blank" rel="noopener">arXiv:{_e(src["arxiv"] + ver)}</a>')
    repo_url = _safe_external_href(src.get("repo_url"))
    if repo_url is not None:
        commit = src.get("commit")
        href = f"{repo_url}/tree/{quote(commit, safe='')}" if isinstance(commit, str) else repo_url
        label = (
            f"{repo_url.removeprefix('https://').removeprefix('http://')}@{commit[:8]}"
            if isinstance(commit, str)
            else repo_url.removeprefix("https://").removeprefix("http://")
        )
        if _safe_external_href(href) is not None:
            id_links.append(f'<a href="{_e(href)}" target="_blank" rel="noopener">{_e(label)}</a>')
    json_label = "JSON scorecard" if paper.entry_kind == "scored" else "JSON entry"
    id_links.append(f'<a class="mono" href="{_e(base)}{_e(paper.api_url.lstrip("/"))}">{json_label}</a>')

    credit_note = src.get("credit_note")
    note_html = f'<div class="meta-line">{_e(public_text(credit_note))}</div>' if isinstance(credit_note, str) and credit_note else ""

    cells_html = _render_supported_cells_html(paper, dataset=dataset, base=base)
    cited = paper.entry_kind == "cited"
    cells_tally_html = _render_paper_cells_tally_html(_paper_cell_tally(dataset, paper))
    n_cells = len(paper.supported_cells)
    if cited:
        counts_html = _render_paper_counts_rows(
            claims_pills_html='<span class="pill pill-muted">Not yet scored</span>',
            bounds_pill_html=_render_bound_progress_pill(paper.bound_counts, noun="cited bounds"),
            cells_tally_html=cells_tally_html,
            bounds_note=_published_bounds_note(n_cells, scored=False),
        )
        sub = "Cited in CertBounds records (venue-neutral) &middot; No extracted claims scorecard yet"
        main_section = f"""    <section aria-label="Cells this paper supports">
      <p class="empty-q-banner">This paper is cited in committed records but is <strong>not yet scored</strong>. The cells below are the ones it currently supports.</p>
{cells_html}
    </section>"""
    else:
        counts_html = _render_paper_counts_rows(
            claims_block_html=_render_paper_claims_block(paper.claims, cells_by_id=dataset.cells_by_id, link_prefix=""),
            bounds_pill_html=_render_bound_progress_pill(paper.bound_counts, noun="paper-bound occurrences"),
            cells_tally_html=cells_tally_html,
            bounds_note=_published_bounds_note(n_cells, scored=True),
        )
        sub = "Identifier-indexed claims view (venue-neutral) &middot; Click any cell badge to jump to grid"
        claims_html = "\n".join(_render_claim_card(c, dataset=dataset, base=base) for c in paper.claims)
        main_section = f"""    {cells_html}

    <div class="filter-controls" style="margin-bottom: 14px;" role="group" aria-label="Filter claims by status">
      <button type="button" class="filter-btn is-active" data-status-filter="all">All ({_e(paper.counts["total"])})</button>
      <button type="button" class="filter-btn" data-status-filter="certified">certified ({_e(paper.counts["certified"])})</button>
      <button type="button" class="filter-btn" data-status-filter="reproduced">reproduced ({_e(paper.counts["reproduced"])})</button>
      <button type="button" class="filter-btn" data-status-filter="literature-cited">literature-cited ({_e(paper.counts["literature-cited"])})</button>
      <button type="button" class="filter-btn" data-status-filter="could-not-reproduce">could-not-reproduce ({_e(paper.counts["could-not-reproduce"])})</button>
    </div>

    <section aria-label="Paper claim rows">
{claims_html}
    </section>"""

    heading = _e(paper.display_id)
    if authors_str:
        heading += f" &middot; {_e(authors_str)}"
    if year:
        heading += f" ({_e(year)})"
    title_html = f'<div class="paper-title">{_e(title)}</div>' if title else ""

    body = f"""{_render_nav_chrome(base=base, active_nav="papers", active_q=None, has_extended=has_extended, has_expanded=has_expanded)}

  <div class="meta-line" style="margin-bottom: 12px;">
    <a href="{_e(base)}papers/index.html">&larr; All indexed papers</a>
  </div>

{_render_papers_legend_html(dataset, papers=(paper,))}

  <main>
    <section class="paper-header-card">
      <div>
        <h2 class="paper-id-line">{heading}</h2>
        {title_html}
        <p class="paper-sub">{sub}</p>
        <div class="meta-line">{" &middot; ".join(id_links)}</div>
        {note_html}
      </div>
      <div class="paper-counts">
        {counts_html}
      </div>
    </section>

{main_section}
  </main>

{_render_footer(base=base, active_q=None, has_extended=has_extended, has_expanded=has_expanded)}"""

    canonical_url = site_cfg.abs_url(f"papers/{paper.paper_key}/")
    page_kind = "Cited paper" if cited else "Claims Scorecard"
    title_for_head = f"{title}: " if title else ""
    page_title = f"{paper.display_id}: {title_for_head}{page_kind} — CertBounds"
    page_desc = _paper_scorecard_dataset_description(paper)
    paper_ld = _build_paper_json_ld(
        dataset=dataset,
        paper=paper,
        canonical_url=canonical_url,
        description=page_desc,
        config=site_cfg,
    )
    return _wrap_page(
        title=page_title,
        description=page_desc,
        canonical_url=canonical_url,
        base=base,
        body_html=body,
        config=site_cfg,
        og_type="article",
        json_ld=paper_ld,
    )


def render_papers_index_page(
    dataset: SiteDataset,
    *,
    base: str,
    config: SiteConfig | None = None,
    has_extended: bool = False,
    has_expanded: bool = False,
    expanded_summary: Mapping[str, Any] | None = None,
) -> str:
    """Render /papers/index.html listing all identifier-indexed papers and status totals."""
    site_cfg = config if config is not None else make_site_config()
    totals: dict[str, int] = {st: 0 for st in CLAIM_STATUSES}
    bounds_totals: dict[str, int] = {"total": 0, **{st: 0 for st in CLAIM_STATUSES}}
    for pb in dataset.papers:
        for st in CLAIM_STATUSES:
            totals[st] += pb.counts[st]
            bounds_totals[st] += pb.bound_counts.get(st, 0)
        bounds_totals["total"] += pb.bound_counts.get("total", 0)
    total_claims = sum(totals.values())

    n_scored = sum(1 for pb in dataset.papers if pb.entry_kind == "scored")
    n_cited = sum(1 for pb in dataset.papers if pb.entry_kind == "cited")
    paper_cards: list[str] = []
    for pb in dataset.papers:
        authors_str, year, title = _paper_heading(pb)
        href = f"{base}{pb.html_url.lstrip('/')}"
        api_href = f"{base}{pb.api_url.lstrip('/')}"
        heading = f'<a href="{_e(href)}">{_e(pb.display_id)}</a>'
        if authors_str:
            heading += f" &middot; {_e(authors_str)}"
        if year:
            heading += f" ({_e(year)})"
        title_html = f'<div class="paper-title">{_e(title)}</div>' if title else ""
        cells_tally_html = _render_paper_cells_tally_html(_paper_cell_tally(dataset, pb))
        n_cells = len(pb.supported_cells)
        if pb.entry_kind == "cited":
            counts_html = _render_paper_counts_rows(
                claims_pills_html='<span class="pill pill-muted">Not yet scored</span>',
                bounds_pill_html=_render_bound_progress_pill(pb.bound_counts, noun="cited bounds"),
                cells_tally_html=cells_tally_html,
                bounds_note=_published_bounds_note(n_cells, scored=False),
            )
            link_label = "Open cited entry (not yet scored)"
            article_cls = "paper-summary-card paper-cited"
        else:
            counts_html = _render_paper_counts_rows(
                claims_block_html=_render_paper_claims_block(pb.claims, cells_by_id=dataset.cells_by_id, link_prefix=href),
                bounds_pill_html=_render_bound_progress_pill(pb.bound_counts, noun="paper-bound occurrences"),
                cells_tally_html=cells_tally_html,
                bounds_note=_published_bounds_note(n_cells, scored=True),
            )
            link_label = f"Open scorecard ({pb.counts['total']} claims)"
            article_cls = "paper-summary-card paper-scored"
        paper_cards.append(
            f"""    <article class="{article_cls}" data-entry-kind="{_e(pb.entry_kind)}" data-paper-id="{_e(pb.display_id)}">
      <div>
        <h2 class="paper-id-line">{heading}</h2>
        {title_html}
        <div class="meta-line">
          <a href="{_e(href)}">{_e(link_label)} &rarr;</a>
          &middot; <a class="mono" href="{_e(api_href)}">{_e(pb.api_url)}</a>
        </div>
        {_render_supported_cells_html(pb, dataset=dataset, base=base)}
      </div>
      <div class="paper-counts">
        {counts_html}
      </div>
    </article>"""
        )

    cards_html = (
        "\n".join(paper_cards)
        if paper_cards
        else '<div class="empty-q-banner">No paper claim bundles are currently committed under <code>claims/</code>.</div>'
    )

    top_counts_html = _render_paper_counts_rows(
        claims_pills_html=_render_paper_count_pills(totals),
        bounds_pill_html=_render_bound_progress_pill(bounds_totals, noun="paper-bound occurrences"),
    )

    body = f"""{_render_nav_chrome(base=base, active_nav="papers", active_q=None, has_extended=has_extended, has_expanded=has_expanded)}

{_render_papers_legend_html(dataset)}

  <div class="stats-strip">
    <div class="stats-counts">
      <span>Indexed papers: <strong>{_e(len(dataset.papers))}</strong></span>
      <span>Scored: <strong>{_e(n_scored)}</strong></span>
      <span>Cited, not yet scored: <strong>{_e(n_cited)}</strong></span>
      <span>Total claims: <strong>{_e(total_claims)}</strong></span>
      <span>Paper-bound occurrences certified: <strong>{_e(bounds_totals['certified'])} / {_e(bounds_totals['total'])}</strong></span>
      <span>Witness-specific upper caps included: <strong>{sum(p.witness_caps for p in dataset.papers)}</strong></span>
      <span>Identifier-indexed, venue-neutral</span>
    </div>
    <div class="paper-counts">
      {top_counts_html}
    </div>
  </div>

  <main class="paper-list">
{cards_html}
  </main>

{_render_footer(base=base, active_q=None, has_extended=has_extended, has_expanded=has_expanded)}"""

    canonical_url = site_cfg.abs_url("papers/")
    page_title = "Per-Paper Claims — Identifier-Indexed Quantum Code Verifications — CertBounds"
    page_desc = _papers_index_dataset_description(dataset)
    index_ld = _build_papers_index_json_ld(
        dataset=dataset,
        canonical_url=canonical_url,
        description=page_desc,
        config=site_cfg,
        expanded_summary=expanded_summary,
    )
    return _wrap_page(
        title=page_title,
        description=page_desc,
        canonical_url=canonical_url,
        base=base,
        body_html=body,
        config=site_cfg,
        og_type="website",
        json_ld=(index_ld,),
    )


def _render_param_chip(entry: HighlightEntry, *, dataset: SiteDataset, base: str) -> str:
    swatch, _, tip = _cell_chip_fill(dataset, entry.cell_id)
    cls = f"param-chip {swatch}".rstrip() if not entry.subfamily_direction else "param-chip cell-open"
    href = f"{base}{entry.url_path.lstrip('/')}"
    title_text = (
        f"{entry.param_text} ({entry.cell_id}) · {entry.code_family} {entry.distance_mode} · {entry.trust_level}"
        if entry.subfamily_direction
        else f"{entry.param_text} · {tip}"
    )
    return (
        f'<a class="{_e(cls)}" href="{_e(href)}" '
        f'data-cell-id="{_e(entry.cell_id)}" title="{_e(title_text)}">'
        f"{_e(entry.param_text)}</a>"
    )


def _render_profile_card(
    group: ProfileGroup,
    *,
    dataset: SiteDataset,
    base: str,
    config: SiteConfig,
) -> str:
    spec = group.spec
    chips = "".join(_render_param_chip(item, dataset=dataset, base=base) for item in group.entries)
    doc_html = ""
    if spec.doc_relpath:
        doc_href = _safe_external_href(f"{config.repo_url.rstrip('/')}/blob/main/{spec.doc_relpath}")
        if doc_href is not None:
            doc_html = (
                f' &middot; <a href="{_e(doc_href)}" target="_blank" rel="noopener">'
                f"Proof notes (<code>{_e(spec.doc_relpath)}</code>)</a>"
            )
    exact_note = (
        f" &middot; <strong>{group.exact_count}</strong> exact"
        if (not group.is_subfamily and group.exact_count > 0)
        else ""
    )
    if group.is_subfamily:
        scope_badge = '<span class="pill pill-muted">subfamily scope</span>'
    else:
        trust_tiers = sorted({item.trust_level for item in group.entries if item.trust_level})
        tier_label = f"{'/'.join(trust_tiers)} verified" if trust_tiers else "verified"
        scope_badge = f'<span class="pill pill-pos">{_e(tier_label)}</span>'
    return f"""      <article class="highlight-card" data-profile="{_e(spec.profile_id)}">
        <div class="highlight-card-head">
          <h3>{_e(spec.title)}</h3>
          {scope_badge}
        </div>
        <p class="meta-line">{_e(spec.summary)}</p>
        <div class="meta-line">
          <code>{_e(spec.profile_id)}</code> &middot; <strong>{len(group.entries)}</strong> cell{"s" if len(group.entries) != 1 else ""}{exact_note}{doc_html}
        </div>
        <div class="param-chip-list">{chips}</div>
      </article>"""


def _render_home_highlights_section(
    highlights: SiteHighlights,
    *,
    dataset: SiteDataset,
    base: str,
    config: SiteConfig,
) -> str:
    """Render a compact, crawlable summary of verified counts and specialized bounds on index.html."""
    per_q_bits = " &middot; ".join(
        f'<a href="{_e(base)}?q={_e(item.q)}">'
        f"q={_e(item.q)} ({_e(item.dim_label)}): <strong>{_e(item.exact_certified)}/{_e(item.cells_total)}</strong> exact</a>"
        for item in highlights.by_q
    )
    cards_html = "\n".join(
        _render_profile_card(group, dataset=dataset, base=base, config=config)
        for group in highlights.obstruction_groups
    )
    obstructions_block = (
        f'    <div class="highlights-grid">\n{cards_html}\n    </div>'
        if cards_html
        else '    <p class="meta-line">Specialized obstruction certificates appear here once present in <code>certificates/</code>.</p>'
    )
    return f"""
    <section id="registry-highlights" class="highlights-section" aria-labelledby="registry-highlights-heading">
      <div class="highlights-head">
        <div>
          <h2 id="registry-highlights-heading">Machine-Checked Certificate Highlights</h2>
          <p class="meta-line">
            <strong>{_e(highlights.exact_certified_total)} / {_e(highlights.cells_total)}</strong> exact L2/L3 cells across
            q &isin; {{{_e(_q_scope_label())}}}, n &le; {_e(V1_N_MAX)}
            ({per_q_bits}) &middot;
            <strong>{_e(highlights.l3_lower_total)}</strong> Lean 4 L3 lower bounds &middot;
            <strong>{_e(highlights.l3_upper_total)}</strong> Lean 4 L3 upper bounds &middot;
            <a href="{_e(base)}papers/index.html"><strong>{_e(highlights.papers_total)}</strong> indexed papers</a>
          </p>
        </div>
        <div class="highlights-actions">
          <a class="pill pill-pri" href="{_e(base)}highlights/index.html">Full highlights &amp; parameter index &rarr;</a>
          <a class="pill pill-outline" href="https://brsanch.github.io/publications/">Related preprints by Bryan Sanchez</a>
          <a class="pill pill-outline mono" href="{_e(base)}api/highlights.json">api/highlights.json</a>
        </div>
      </div>
{obstructions_block}
    </section>"""


def _build_highlights_json_ld(
    *,
    dataset: SiteDataset,
    highlights: SiteHighlights,
    canonical_url: str,
    description: str,
    config: SiteConfig,
    expanded_summary: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    creator = _creator_json_ld(config)
    extra_keywords = [
        "binary subspace arcs",
        "exact quantum code distances",
        "ququint stabilizer codes",
        "ququart stabilizer codes",
        "qutrit stabilizer codes",
        "qubit stabilizer codes",
    ]
    keywords: list[str] = []
    for kw in list(config.keywords) + extra_keywords:
        if kw not in keywords:
            keywords.append(kw)
    return {
        "@context": "https://schema.org",
        "@type": "Dataset",
        "@id": canonical_url,
        "name": "CertBounds Verified Highlights & Exact Parameters",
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
            description=_root_dataset_description(dataset, expanded_summary=expanded_summary),
            config=config,
        ),
        "keywords": keywords,
        "distribution": [
            _data_download_ld(
                "Verified Highlights JSON",
                "application/json",
                config.abs_url("api/highlights.json"),
            ),
            _data_download_ld("Cells Table CSV", "text/csv", config.abs_url("api/cells.csv")),
            _data_download_ld("Site Index JSON", "application/json", config.abs_url("api/index.json")),
        ],
    }


def render_highlights_page(
    dataset: SiteDataset,
    *,
    base: str,
    config: SiteConfig | None = None,
    has_extended: bool = False,
    has_expanded: bool = False,
    expanded_summary: Mapping[str, Any] | None = None,
) -> str:
    """Render /highlights/index.html summarizing verified counts, obstructions, and exact parameters."""
    site_cfg = config if config is not None else make_site_config()
    highlights = collect_highlights(dataset)

    coverage_cards: list[str] = []
    for item in highlights.by_q:
        coverage_cards.append(
            f"""      <article class="coverage-card">
        <div class="card-label">q = {_e(item.q)} ({_e(item.dim_label)})</div>
        <div class="bound-big">{_e(item.exact_certified)} / {_e(item.cells_total)} exact</div>
        <div class="meta-line">Lean 4 L3 lower: <strong>{_e(item.l3_lower)}</strong> &middot; Lean 4 L3 upper: <strong>{_e(item.l3_upper)}</strong></div>
        <div class="meta-line">Direct exact witnesses (d &ge; 3): <strong>{_e(len(item.direct_exact_entries))}</strong></div>
        <div class="meta-line"><a href="{_e(base)}?q={_e(item.q)}">Open q={_e(item.q)} grid &rarr;</a></div>
      </article>"""
        )

    obstruction_cards = "\n".join(
        _render_profile_card(group, dataset=dataset, base=base, config=site_cfg)
        for group in highlights.obstruction_groups
    )
    obstructions_html = (
        f'    <div class="highlights-grid">\n{obstruction_cards}\n    </div>'
        if obstruction_cards
        else '    <p class="meta-line">No specialized obstruction profiles are present in this build.</p>'
    )

    subfamily_section = ""
    if highlights.subfamily_groups:
        sub_cards = "\n".join(
            _render_profile_card(group, dataset=dataset, base=base, config=site_cfg)
            for group in highlights.subfamily_groups
        )
        subfamily_section = f"""
    <section class="highlights-section" aria-labelledby="subfamily-ceilings-heading">
      <h2 id="subfamily-ceilings-heading">Scoped Subfamily Ceilings</h2>
      <p class="meta-line">
        These upper bounds apply only to the stated stabilizer subfamily (for example
        <code>fq_linear_stabilizer</code>) and never cap the unrestricted additive grid.
      </p>
      <div class="highlights-grid">
{sub_cards}
      </div>
    </section>"""

    direct_blocks: list[str] = []
    for item in reversed(highlights.by_q):
        if not item.direct_exact_entries:
            continue
        chips = "".join(_render_param_chip(entry, dataset=dataset, base=base) for entry in item.direct_exact_entries)
        direct_blocks.append(
            f"""      <article class="highlight-card">
        <div class="highlight-card-head">
          <h3>q = {_e(item.q)} ({_e(item.dim_label)}) exact direct witnesses (d &ge; 3)</h3>
          <span class="pill pill-pos">{len(item.direct_exact_entries)} exact</span>
        </div>
        <p class="meta-line">
          Exact certified distances backed by explicit stabilizer witnesses
          (<code>stabilizer_and_lrat</code>, <code>stabilizer_cut_rank</code>, or Lean 4 witness theorems).
        </p>
        <div class="param-chip-list">{chips}</div>
      </article>"""
        )
    direct_html = (
        f'    <div class="highlights-stack">\n' + "\n".join(direct_blocks) + "\n    </div>"
        if direct_blocks
        else '    <p class="meta-line">No nontrivial direct exact witnesses are present in this build.</p>'
    )

    body = f"""{_render_nav_chrome(base=base, active_nav="highlights", active_q=None, has_extended=has_extended, has_expanded=has_expanded)}

  <div class="stats-strip">
    <div class="stats-counts">
      <span>Cells: <strong>{_e(highlights.cells_total)}</strong></span>
      <span>Exact L2/L3: <strong>{_e(highlights.exact_certified_total)}</strong></span>
      <span>Certified lower: <strong>{_e(highlights.certified_lower_total)}</strong></span>
      <span>Certified upper: <strong>{_e(highlights.certified_upper_total)}</strong></span>
      <span>Specialized obstruction cells: <strong>{_e(highlights.specialized_obstruction_count)}</strong></span>
      <span>Indexed papers: <strong>{_e(highlights.papers_total)}</strong></span>
    </div>
    <div class="highlights-actions">
      <a class="pill pill-outline mono" href="{_e(base)}api/highlights.json">api/highlights.json</a>
      <a class="pill pill-outline mono" href="{_e(base)}api/cells.csv">api/cells.csv</a>
    </div>
  </div>

  <main>
    <section class="highlights-section" aria-labelledby="coverage-summary-heading">
      <h2 id="coverage-summary-heading">Machine-Checked Coverage Across q &isin; {{{_e(_q_scope_label())}}}, n &le; {_e(V1_N_MAX)}</h2>
      <p class="meta-line">
        Every bound listed below is derived deterministically from committed YAML cells and verified
        certificates (SAT/LRAT via <code>cake_lpr</code>, exact rational Farkas duals, pure cut ranks,
        finite-geometry exclusions, propagation, and Lean 4 kernel theorems). No priority claims are made.
      </p>
      <div class="coverage-grid">
{"".join(coverage_cards)}
      </div>
    </section>

    <section class="highlights-section" aria-labelledby="specialized-obstructions-heading">
      <h2 id="specialized-obstructions-heading">Specialized Machine-Checked Obstructions &amp; Tightened Ceilings</h2>
      <p class="meta-line">
        Upper bounds beyond the general MacWilliams/Rains shadow LP baseline, grouped by certificate profile.
        Click any <code>[[n, k, d]]_q</code> parameter to inspect its full cell drawer, certificate digest, and scope.
      </p>
{obstructions_html}
    </section>{subfamily_section}

    <section class="highlights-section" aria-labelledby="direct-exact-heading">
      <h2 id="direct-exact-heading">Direct Machine-Checked Exact Distances (d &ge; 3)</h2>
{direct_html}
    </section>
  </main>

{_render_footer(base=base, active_q=None, has_extended=has_extended, has_expanded=has_expanded)}"""

    canonical_url = site_cfg.abs_url("highlights/")
    page_title = "Verified Highlights & Exact Parameters — CertBounds"
    page_desc = _highlights_dataset_description(highlights)
    highlights_ld = _build_highlights_json_ld(
        dataset=dataset,
        highlights=highlights,
        canonical_url=canonical_url,
        description=page_desc,
        config=site_cfg,
        expanded_summary=expanded_summary,
    )
    return _wrap_page(
        title=page_title,
        description=page_desc,
        canonical_url=canonical_url,
        base=base,
        body_html=body,
        config=site_cfg,
        og_type="website",
        json_ld=(highlights_ld,),
    )
