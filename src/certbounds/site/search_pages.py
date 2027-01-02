"""Publish registry and length landing pages and a record checker from the built bounds."""

from __future__ import annotations

import csv
import io
import json
import re
import subprocess
from collections.abc import Iterator
from dataclasses import dataclass
from html import escape, unescape
from itertools import islice
from pathlib import Path
from urllib.parse import quote, urlsplit
from xml.sax.saxutils import escape as xml_escape

from certbounds.site.config import SiteConfig
from certbounds.site.data import (
    CellSummary,
    SiteDataset,
    V1_Q_VALUES,
    cell_legacy_relpath,
    cell_pretty_relpath,
    cell_pretty_url_path,
    parse_cell_id,
)
from certbounds.site.expanded import _load_atlas_bounds, _quantum_singleton, load_expanded_table
from certbounds.site.render import _creator_json_ld, _page_metadata, _serialize_json_ld

_REPO = "https://github.com/Brsanch/certbounds"
_SOURCE_LABEL = "Source code and README on GitHub"
_CSV = "expanded/current.csv"
_FALLBACK_CSV = "check/current.csv"
_CSV_FIELDS = ("q", "n", "k", "lower", "upper")
_STANDARD_LOWER_SOURCE = "standard stabilizer construction"
_STANDARD_UPPER_SOURCE = "quantum Singleton bound"
_CONCEPT_DOI = "10.5281/zenodo.24740076"
_VERSION_DOI = "10.5281/zenodo.25200278"
_NAMESPACE = "http://www.sitemaps.org/schemas/sitemap/0.9"
_SITEMAP_LIMIT = 44_999
_COVERAGE_HEADING = "## Generated coverage"
_K_ZERO_NOTE = "At k = 0, distance is minimum nonidentity stabilizer weight."

_ALPHABETS = {2: "qubit", 3: "qutrit", 4: "ququart", 5: "ququint"}
_CLOSED_FORM_SOURCE = {"quantum_singleton": "quantum Singleton bound", "quantum_hamming": "quantum Hamming bound"}
_RULE_SOURCE = {
    "matrix": "explicit stabilizer construction",
    "dual": "exact linear-programming dual certificate",
    "stabilizer_cut_rank": "stabilizer cut-rank certificate",
    "stabilizer_and_lrat": "stabilizer SAT/LRAT certificate",
    "seed": "explicit construction",
    "base": "earlier verified construction",
    "basepure": "earlier construction with verified purity",
    "lp_farkas_exact": "exact linear-programming dual certificate",
    "class_nonexistence_lrat": "exhaustive exclusion certificate",
    "lean_theorem": "Lean-checked theorem",
    "closed_form_bound": "closed-form bound",
    "singleton": "quantum Singleton bound",
    "trivial": "standard stabilizer construction",
    "binary": "binary distance-eight exclusion",
    "ternary": "ternary distance-eight exclusion",
    "holes": "ten-hole obstruction",
    "pairing": "odd-field pairing obstruction",
    "arc": "projected-line obstruction",
}
_PROPAGATION = frozenset(
    "subcode lengthening puncturing_upper extend sub shortening puncturing concat "
    "direct_sum lengthening_upper subcode_upper puncture sum short singleton_shortening".split()
)
_JSON_LD = re.compile(
    r"(<script\b[^>]*\btype\s*=\s*[\"']application/ld\+json[\"'][^>]*>)(.*?)(</script\s*>)",
    re.IGNORECASE | re.DOTALL,
)
_CELL_URL = re.compile(r"q\d+/n\d+/k\d+(?:/index\.html|/)?")
_LENGTH_URL = re.compile(r"q\d+/n\d+(?:/index\.html|/)?")
_ANCHOR = re.compile(r"<a\b[^>]*\bhref\s*=\s*([\"'])(.*?)\1[^>]*>(.*?)</a\s*>", re.IGNORECASE | re.DOTALL)

_Cell = tuple[int, int, int]
_Bounds = tuple[int, int]
_Length = tuple[int, int]


@dataclass(frozen=True)
class _BoundSources:
    atlas: dict[str, _Bounds]
    expanded: dict[str, list[int]]
    published: dict[str, dict]
    standard: dict[_Cell, tuple[str, str]]


@dataclass(frozen=True)
class _TableViews:
    expanded: bool
    explorer: bool
    snapshot: str | None
    alphabet_grids: frozenset[int]

    def alphabet_href(self, q: int) -> str | None:
        if self.expanded and (q not in self.alphabet_grids or not self.explorer):
            return f"expanded/?q={q}"
        if self.explorer:
            return f"?q={q}"
        if q in self.alphabet_grids:
            return f"q{q}/"
        return None

    def cell_hrefs(self, cell: _Cell, *, in_registry: bool) -> tuple[str | None, str]:
        q, n, k = cell
        query = f"?q={q}&n={n}&k={k}"
        if self.explorer:
            return query + "#evidence", ("expanded/" if self.expanded else "") + query
        if self.expanded:
            table = "expanded/" + query
            return table + "#evidence", table
        table = f"{_length_route(q, n)}#k{k}"
        evidence = cell_pretty_url_path(*cell).lstrip("/") + "#verification-evidence" if in_registry else None
        return evidence, table


def _cell_id(cell: _Cell) -> str:
    q, n, k = cell
    return f"q{q}-n{n}-k{k}"


def _link(href: str, label_html: str) -> str:
    return f'<a href="{escape(href)}">{label_html}</a>'


_SOURCE_LINK = _link(_REPO, _SOURCE_LABEL)


def _read_bounds(path: Path) -> dict[_Cell, _Bounds]:
    with path.open(encoding="utf-8", newline="") as stream:
        return {
            (int(row["q"]), int(row["n"]), int(row["k"])): (int(row["lower"]), int(row["upper"]))
            for row in csv.DictReader(stream)
        }


def _citation_metadata(root: Path) -> dict[str, str]:
    fields = {"title", "version", "date-released", "doi", "repository-code", "url"}
    metadata = {}
    citation_path = root / "CITATION.cff"
    if not citation_path.is_file():
        return {
            "title": "CertBounds: Machine-Checked Bounds for Quantum Error-Correcting Codes and Per-Paper Claims",
            "version": "1.1.0",
            "date-released": "2026-12-14",
            "doi": _CONCEPT_DOI,
        }
    for line in citation_path.read_text(encoding="utf-8").splitlines():
        key, _, value = line.partition(":")
        if key in fields:
            metadata[key] = value.strip().strip("\"'")
    return metadata


def _citation_box(metadata: dict[str, str], config: SiteConfig, cite_id: str = "cite") -> str:
    title, version, year = metadata["title"], metadata["version"], metadata["date-released"][:4]
    concept_doi = metadata.get("doi", _CONCEPT_DOI)
    bib = (
        f"@software{{certbounds, author={{Sanchez, Bryan}}, title={{{title}}}, "
        f"year={{{year}}}, version={{{version}}}, doi={{{concept_doi}}}}}"
    )
    return (
        f'<section class="cite-certbounds" id="{cite_id}"><h2>Cite CertBounds</h2>'
        f"<p>{escape(f'Sanchez, Bryan ({year}). {title}. Version {version}.')}</p>"
        f"<pre><code>{escape(bib)}</code></pre>"
        f'<p>{_link(f"https://doi.org/{concept_doi}", "Concept DOI (all versions)")} · '
        f'{_link(f"https://doi.org/{_VERSION_DOI}", "Version DOI (v1.1.0)")} · '
        f'{_link(config.repo_url.rstrip("/") + "/blob/main/CITATION.cff", "CITATION.cff")}</p>'
        f'<p>{_SOURCE_LABEL}: {_link(_REPO, _REPO)}</p></section>'
    )


def _length_route(q: int, n: int) -> str:
    return f"q{q}/n{n}/"


def _cell_label(cell: _Cell, *, html: bool = True, with_d: bool = False) -> str:
    q, n, k = cell
    parameters = f"[[{n},{k}{',d' if with_d else ''}]]"
    return f"{parameters}<sub>{q}</sub>" if html else f"{parameters}_{q}"


def _cell_metadata(cell: _Cell, bounds: _Bounds, *, snapshot: str | None) -> tuple[str, str, str]:
    q, _, _ = cell
    lower, upper = bounds
    alpha = _ALPHABETS.get(q, f"{q}-level qudit")
    label = _cell_label(cell, html=False)
    code = _cell_label(cell, html=False, with_d=True)
    suffix = "exact" if lower == upper else f"upper bound {upper}"
    if snapshot:
        metric = "distance" if lower == upper else "lower bound"
        heading = f"{snapshot} {metric}: {lower} ({suffix})"
        title = f"{label} {heading} | CertBounds {alpha} stabilizer code table"
        description = f"{snapshot.capitalize()} for {label}. " + (
            f"The verified minimum distance is d = {lower} (exact)." if lower == upper else
            f"The snapshot verifies d >= {lower} and d <= {upper}. A higher distance may already be known."
        )
        return title, description, heading
    heading = f"best known distance: {lower} ({suffix})"
    title = f"{label} {heading} | CertBounds {alpha} stabilizer code table"
    if lower == upper:
        description = (
            f"The best known minimum distance of the {label} {alpha} stabilizer code is "
            f"d = {lower}, and it is exact (matching upper bound). Check your {code} code "
            "against it and see the verification evidence."
        )
    else:
        description = (
            f"Best known minimum distance of the {label} {alpha} stabilizer code: "
            f"d >= {lower}, with upper bound d <= {upper}. See whether your {code} code "
            "matches or beats the best known value, with verification evidence."
        )
    return title, description, heading


def _matching_evidence(evidence: dict, cell: _Cell, side: str, value: int) -> tuple[dict, ...]:
    _, n, k = cell
    refs = evidence.get("cells", {}).get(f"{n}-{k}", {}).get(side, ())
    nodes = evidence.get("nodes", {})
    return tuple(nodes[ref] for ref in refs if ref in nodes and nodes[ref].get("d") == value)


def _endpoint(
    cell: _Cell, side: str, value: int, evidence: dict, registry: CellSummary | None,
    sources: _BoundSources,
) -> tuple[str, str, str, tuple[str, ...]]:
    certified, trust = None, None
    if registry is not None:
        certified = getattr(registry, f"certified_d_{side}")
        trust = getattr(registry, f"certified_d_{side}_trust")
    if certified == value and trust in {"L2", "L3"}:
        tier = "L2/L3 certificate"
        detail = f"L2/L3 registry certificate ({trust})"
        fallback = "certified construction" if side == "lower" else "certified upper bound"
    else:
        cid = _cell_id(cell)
        index = 0 if side == "lower" else 1
        standard_source = sources.standard.get(cell, ("", ""))[index]
        if standard_source:
            return standard_source, "standard bound", f"standard bound ({standard_source})", ()
        atlas, expanded = sources.atlas.get(cid), sources.expanded.get(cid)
        if atlas is not None and atlas[index] == value:
            tier = "verified distance atlas"
            detail = f"{tier} (tables/atlas.csv)"
            fallback = "distance atlas"
        elif expanded is not None and expanded[index] == value:
            tier = fallback = "expanded-table checker"
            detail = f"{tier} (tables/expanded archive, manifest-verified)"
        else:
            tier = detail = fallback = "bound source unavailable"
        _, n, k = cell
        if side == "lower" and value == 1:
            fallback = _STANDARD_LOWER_SOURCE
        elif side == "upper" and value == _quantum_singleton(n, k):
            fallback = _STANDARD_UPPER_SOURCE

    nodes = _matching_evidence(evidence, cell, side, value)
    source = fallback
    for node in nodes:
        rule = node.get("rule")
        if rule in _RULE_SOURCE:
            source = _RULE_SOURCE[rule]
            if rule == "closed_form_bound":
                formula = node.get("certificate", {}).get("bound_formula")
                source = _CLOSED_FORM_SOURCE.get(formula, source)
            break
        if rule in _PROPAGATION:
            source = f"propagation from verified bounds ({rule})"
            break
    artifacts = tuple(dict.fromkeys(node["artifact"] for node in nodes if node.get("artifact")))
    return source, tier, detail, artifacts


def _record_answer(cell: _Cell, bounds: _Bounds, *, snapshot: str | None) -> str:
    lower, upper = bounds
    if snapshot:
        if lower == upper:
            return f"The {snapshot} verifies an exact distance of d = {lower}."
        return (
            f"d = {lower} matches the {snapshot}’s lower bound. "
            f"A code with {lower} &lt; d &lt;= {upper} would improve that lower bound. "
            "A higher distance may already be known."
        )
    if lower == upper:
        return (
            f"d = {lower} matches the best known distance, and this cell is closed: "
            f"no {_cell_label(cell)} stabilizer code has d &gt;= {lower + 1}. "
            f"A code with d = {lower} attains the best known distance."
        )
    closes = "close this cell" if upper == lower + 1 else "match the upper bound and close this cell"
    return (
        f"A {_cell_label(cell, with_d=True)} code with d &gt;= {lower + 1} would beat the "
        f"best known lower bound and be a new record, if it does not exceed the upper bound {upper}. "
        f"A code with d = {upper} would {closes}. "
        f"d = {lower} matches the best known lower bound."
    )


def _evidence_links(
    cell: _Cell, bounds: _Bounds, base: str, lower_artifacts: tuple[str, ...],
    upper_artifacts: tuple[str, ...], sources: _BoundSources,
    *, views: _TableViews, in_registry: bool, include_csv: bool = False,
) -> list[str]:
    evidence, table = views.cell_hrefs(cell, in_registry=in_registry)
    links = []
    if evidence is not None:
        links.append(_link(base + evidence, "Verification evidence for this cell"))
    links.append(_link(base + table, "Table view"))
    if include_csv:
        links.append(_link(base + (_CSV if views.expanded else _FALLBACK_CSV), "Current bounds (CSV)"))
    cid = _cell_id(cell)
    paper = sources.published.get(cid)
    if paper is not None and bounds[1] == paper["upper"]:
        label = "Published upper bound certificate"
        if paper["matched"] and bounds[0] == paper["upper"]:
            label += " and attaining matrix"
        links.append(_link(f"{base}api/expanded/paper/{cid}.json", f"{label} (JSON)"))
    for label, artifacts in (("Lower", lower_artifacts), ("Upper", upper_artifacts)):
        links.extend(
            _link(f"{_REPO}/blob/main/{quote(artifact)}", f"{label} bound certificate (JSON)")
            for artifact in artifacts
        )
    return links


def _summary(
    cell: _Cell, bounds: _Bounds, heading: str, base: str, evidence: dict,
    registry: CellSummary, sources: _BoundSources, *, views: _TableViews,
) -> str:
    q, n, k = cell
    lower, upper = bounds
    lower_source, lower_tier, lower_detail, lower_artifacts = _endpoint(
        cell, "lower", lower, evidence, registry, sources,
    )
    upper_source, upper_tier, upper_detail, upper_artifacts = _endpoint(
        cell, "upper", upper, evidence, registry, sources,
    )
    code = _cell_label(cell, with_d=True)
    snapshot = views.snapshot
    if lower == upper:
        distance = f"{snapshot.capitalize()} minimum distance" if snapshot else "Best known minimum distance"
        lead = (
            f"{distance}: d = {lower} (exact). "
            f"Lower bound source: {lower_source}. Upper bound source: {upper_source}."
        )
    elif snapshot:
        lead = (
            f"{snapshot.capitalize()} lower bound: d >= {lower} ({lower_source}). "
            f"{snapshot.capitalize()} upper bound: d <= {upper} ({upper_source})."
        )
    else:
        lead = (
            f"Best known lower bound: d >= {lower} ({lower_source}). "
            f"Best upper bound: d <= {upper} ({upper_source})."
        )

    tier = lower_tier if lower_tier == upper_tier else f"mixed: {lower_tier} and {upper_tier}"
    tier_text = f"Lower bound: {lower_detail}. Upper bound: {upper_detail}. Proof tier: {tier}."
    query = f"q={q}&n={n}&k={k}"
    links = _evidence_links(
        cell, bounds, base, lower_artifacts, upper_artifacts, sources,
        views=views, in_registry=True, include_csv=True,
    )
    evidence_list = "".join(f"<li>{link}</li>" for link in links)
    title_html = f"{_cell_label(cell)} {escape(heading)}"
    h = '<h1 class="search-h1">' + title_html + '</h1>'
    check = _link(f"{base}check/?{query}", f"Check your own {code} code")
    return (
        f'<section class="search-summary" id="best-known">{h}<p>{escape(lead)}</p>'
        f'<div class="record-answer"><p>{_record_answer(cell, bounds, snapshot=snapshot)}</p></div>'
        f'<p class="proof-tier">{escape(tier_text)}</p>'
        f'<section id="verification-evidence" aria-label="Evidence"><ul>{evidence_list}</ul></section>'
        f'<p>{check}</p></section>'
    )


def _neighbors(
    cell: _Cell, previous: _Cell | None, following: _Cell | None,
    rows: dict[_Cell, _Bounds], registry: dict[_Cell, CellSummary], base: str, views: _TableViews,
) -> str:
    q, n, k = cell

    def cell_link(target: _Cell, prefix: str = "") -> str:
        target_q, target_n, target_k = target
        if target not in registry:
            href = f"{base}{_length_route(target_q, target_n)}index.html#k{target_k}"
        elif base == "../../../" and target_q == q:
            href = f"../k{target_k}/" if target_n == n else f"../../n{target_n}/k{target_k}/"
        else:
            href = base + cell_pretty_url_path(*target).lstrip("/")
        return _link(href, prefix + _cell_label(target))

    links = [
        cell_link(target) for target in ((q, n - 1, k), (q, n + 1, k), (q, n, k - 1), (q, n, k + 1))
        if target in rows
    ]
    if previous is not None:
        links.append(cell_link(previous, "Previous: "))
    if following is not None:
        links.append(cell_link(following, "Next: "))
    alphabet = views.alphabet_href(q)
    if alphabet is not None:
        links.append(_link(base + alphabet, f"q={q} table"))
    links.append(_link(base + "check/", "Check your code"))
    return '<nav class="cell-neighbors" aria-label="Nearby parameters">' + " · ".join(links) + "</nav>"


def _standalone(
    *, title: str, description: str, canonical: str, config: SiteConfig,
    base: str, structured: dict, body: str, nav: str = "", script: str = "",
) -> str:
    metadata = _page_metadata(title, description, canonical, config).replace("\n  ", "\n").lstrip()
    script_tag = f'<script src="{base}{script}" defer></script>' if script else ""
    return f"""<!DOCTYPE html>
<html lang="en"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
{metadata}
<link rel="stylesheet" href="{base}assets/style.css">
{_serialize_json_ld(structured)}
</head><body><div class="page-shell">
<header class="site-header">{_link(base + "index.html", "CertBounds")}
<nav>{_link(base, "Home")} · {nav}{_SOURCE_LINK}</nav></header>
<main>{body}</main>
<footer class="site-footer">{_link(base + "LICENSE", "Code MIT")} ·
{_link(base + "LICENSE-DATA", "Data CC BY 4.0")} · {_SOURCE_LINK}</footer>
</div>{script_tag}</body></html>
"""


def _cell_dataset(
    cell: _Cell, bounds: _Bounds, description: str, canonical: str, config: SiteConfig, csv_path: str,
) -> dict:
    return {
        "@context": "https://schema.org",
        "@type": "Dataset",
        "@id": canonical,
        "url": canonical,
        "name": f"CertBounds cell {_cell_label(cell, html=False)}",
        "description": description,
        "license": config.data_license_url,
        "creator": _creator_json_ld(config),
        "isAccessibleForFree": True,
        "distribution": {
            "@type": "DataDownload",
            "contentUrl": config.abs_url(csv_path),
            "encodingFormat": "text/csv",
        },
        "variableMeasured": [
            {"@type": "PropertyValue", "name": name, "value": value}
            for name, value in zip(("q", "n", "k", "lower bound", "upper bound"), (*cell, *bounds))
        ],
    }


def _length_row(
    cell: _Cell, bounds: _Bounds, base: str, evidence: dict, registry: CellSummary | None,
    views: _TableViews, sources: _BoundSources,
) -> str:
    _, _, k = cell
    lower, upper = bounds
    lower_source, _, lower_detail, lower_artifacts = _endpoint(cell, "lower", lower, evidence, registry, sources)
    upper_source, _, upper_detail, upper_artifacts = _endpoint(cell, "upper", upper, evidence, registry, sources)
    label = _cell_label(cell)
    if registry is not None:
        label = _link(f"k{k}/", label)
    upper_display = "exact" if lower == upper else str(upper)
    links = _evidence_links(
        cell, bounds, base, lower_artifacts, upper_artifacts, sources,
        views=views, in_registry=registry is not None,
    )
    return (
        f'<tr id="k{k}"><th scope="row">{label}</th><td>{lower}</td><td>{upper_display}</td>'
        f"<td>{_record_answer(cell, bounds, snapshot=views.snapshot)}</td>"
        f"<td>Lower: {escape(lower_detail)}.<br>Upper: {escape(upper_detail)}.</td>"
        f"<td>Lower: {escape(lower_source)}.<br>Upper: {escape(upper_source)}.</td>"
        f'<td>{"<br>".join(links)}</td></tr>\n'
    )


def _length_page(
    length: _Length, cells: list[_Cell], lengths: dict[_Length, list[_Cell]],
    rows: dict[_Cell, _Bounds], registry: dict[_Cell, CellSummary], evidence: dict,
    config: SiteConfig, citation: str, views: _TableViews, sources: _BoundSources,
) -> str:
    q, n = length
    base = "../../"
    alpha = _ALPHABETS.get(q, f"{q}-level qudit")
    title = f"[[{n},k]]_{q} best known distance for every k | CertBounds {alpha} stabilizer code table"
    description = (
        f"Best known minimum distance of [[{n},k]]_{q} {alpha} stabilizer codes for every k from 0 to {n}: "
        "best known lower and upper bounds, record checks and verification evidence."
    )
    heading = f"best known distances for n = {n}"
    if views.snapshot:
        title = f"[[{n},k]]_{q} {views.snapshot} | CertBounds {alpha} stabilizer code table"
        description = f"{views.snapshot.capitalize()} bounds for [[{n},k]]_{q} {alpha} stabilizer codes at n = {n}."
        heading = f"{views.snapshot} bounds for n = {n}"
    canonical = config.abs_url(_length_route(q, n))
    structured = {
        "@context": "https://schema.org",
        "@type": "Dataset",
        "@id": canonical,
        "url": canonical,
        "name": f"CertBounds [[{n},k]]_{q} stabilizer code table",
        "description": description,
        "license": config.data_license_url,
        "creator": _creator_json_ld(config),
    }
    nearby = [
        _link(f"../n{neighbor}/", f"n = {neighbor}")
        for neighbor in (n - 1, n + 1) if (q, neighbor) in lengths
    ]
    neighbors = (
        f'<nav class="cell-neighbors" aria-label="Nearby lengths">{" · ".join(nearby)}</nav>'
        if nearby else ""
    )
    table_rows = "".join(
        _length_row(cell, rows[cell], base, evidence, registry.get(cell), views, sources)
        for cell in sorted(cells)
    )
    bound_headings = (
        ("Snapshot lower bound", "Snapshot upper bound", "Snapshot check") if views.snapshot else
        ("Best known lower bound", "Best upper bound", "Record check")
    )
    headings = ("Parameters", *bound_headings, "Proof tier", "Bound sources", "Evidence")
    header_row = "".join(f'<th scope="col">{heading}</th>' for heading in headings)
    body = (
        f"<h1>[[{n},k]]<sub>{q}</sub> {heading}</h1>{neighbors}"
        f"<p>{_K_ZERO_NOTE}</p>"
        f'<div class="length-table"><table><thead><tr>{header_row}</tr></thead>\n'
        f"<tbody>\n{table_rows}</tbody></table></div>\n{citation}"
    )
    nav = _link(base + "check/", "Check your code") + " · "
    alphabet = views.alphabet_href(q)
    if alphabet is not None:
        nav += _link(base + alphabet, f"q={q} table") + " · "
    return _standalone(
        title=title, description=description, canonical=canonical, config=config, base=base,
        structured=structured, body=body, nav=nav,
    )


def _replace_metadata(page: str, description: str, title: str | None = None) -> str:
    values = dict.fromkeys(("description", "og:description", "twitter:description"), description)
    if title is not None:
        page = re.sub(r"<title>.*?</title>", lambda _: f"<title>{escape(title)}</title>", page, count=1)
        values.update({"og:title": title, "twitter:title": title})
    return re.sub(
        r'(<meta (?:name|property)="([^"]+)" content=")[^"]*(">)',
        lambda match: (
            match[1] + escape(values[match[2]]) + match[3] if match[2] in values else match[0]
        ),
        page,
    )


def _insert_before(page: str, marker: str, fragment: str) -> str:
    return re.sub(marker, lambda match: fragment + "\n" + match[0], page, count=1)


def _rewrite_registry(
    page: str, title: str, description: str, summary: str, neighbors: str, citation: str,
    *, cell: _Cell, base: str, views: _TableViews,
) -> str:
    if not views.explorer:
        q, n, k = cell
        explorer = escape(f"{base}?q={q}&n={n}&k={k}")
        evidence, table = views.cell_hrefs(cell, in_registry=True)
        if evidence is not None:
            page = page.replace(f'href="{explorer}#evidence"', f'href="{escape(base + evidence)}"')
        page = page.replace(f'href="{explorer}"', f'href="{escape(base + table)}"')
    if 'id="best-known"' not in page:
        drawer = '<div class="drawer-card-wrap"'
        if drawer in page:
            page = page.replace(drawer, drawer + ' id="verification-evidence"', 1)
            summary = summary.replace(' id="verification-evidence"', "", 1)
        # Preserve the original verification wording for search and social previews.
        original = re.search(r'<meta name="description" content="([^"]*)">', page)
        if original and unescape(original[1]).strip():
            description = description + " " + unescape(original[1]).strip()
        page = re.sub(
            r'<h1 class="brand-title">(.*?)</h1>',
            lambda match: '<div class="brand-title">' + match[1] + '</div>',
            page, count=1, flags=re.DOTALL,
        )
        page = _replace_metadata(page, description, title)
        page, count = re.subn(
            r"<main\b[^>]*>", lambda match: match[0] + "\n" + summary + neighbors, page, count=1,
        )
        if not count:
            page = _insert_before(page, r"<footer\b|</body>", summary + neighbors)
    if 'id="cite"' not in page:
        page = _insert_before(page, r'<footer class="site-footer">|</body>', citation)
    return page


def _source_links(page: str) -> str:
    body_source_start = -1
    for element, fallback in (("header", r"<body\b[^>]*>"), ("footer", r"</body>")):
        match = re.search(rf"<{element}\b[^>]*>(.*?)</{element}\s*>", page, re.IGNORECASE | re.DOTALL)
        if match:
            region, insertion = match[1], match.end(1)
        else:
            body = re.search(fallback, page, re.IGNORECASE)
            if not body:
                continue
            if element == "header":
                insertion = body.end()
                rest = page[insertion:].lstrip()
                first = _ANCHOR.match(rest)
                region = first[0] if first else ""
                body_source_start = len(page) - len(rest) if first else insertion + 1
            else:
                insertion = body.start()
                first_end = page[:insertion].rstrip()
                last_start = first_end.rfind("<a")
                region = (
                    first_end[last_start:]
                    if last_start >= 0 and last_start != body_source_start and first_end.endswith("</a>")
                    else ""
                )
        if not any(
            unescape(href) == _REPO and unescape(label).strip() == _SOURCE_LABEL
            for _, href, label in _ANCHOR.findall(region)
        ):
            page = page[:insertion] + "\n" + _SOURCE_LINK + "\n" + page[insertion:]
    return page


_FAQ = (
    (
        "How do I read the lower and upper bounds?",
        "The lower bound certifies that a code attains at least that distance. The upper bound rules "
        "out higher distances. When the bounds agree, the best possible distance is known exactly.",
    ),
    (
        "What is the difference between L2/L3 certificates and the expanded-table checker?",
        "L2 registry endpoints have a replayable certificate and L3 endpoints are checked by the Lean "
        "kernel. The expanded-table checker verifies bounds from the archived data and its manifest.",
    ),
)

_CHECK_JS = """(() => {
  const form = document.querySelector(".check-form");
  const result = document.getElementById("check-result");
  const snapshot = form.dataset.snapshot;
  const fields = ["q", "n", "k", "d"].map(name => form.elements.namedItem(name));
  const query = new URLSearchParams(location.search);
  for (const field of fields) {
    if (query.has(field.name)) field.value = query.get(field.name);
  }

  let tablePromise;
  let latest = 0;
  function loadTable() {
    if (!tablePromise) {
      tablePromise = fetch(form.dataset.csv)
        .then(response => {
          if (!response.ok) throw new Error("CSV unavailable");
          return response.text();
        })
        .then(csv => {
          const bounds = new Map();
          const alphabets = new Set();
          for (const line of csv.trim().split(/\\r?\\n/).slice(1)) {
            const [q, n, k, lower, upper, lowerSource, upperSource] = line.split(",");
            if (upper === undefined) continue;
            bounds.set(`${q},${n},${k}`, [Number(lower), Number(upper), lowerSource, upperSource]);
            alphabets.add(Number(q));
          }
          return {bounds, alphabets: [...alphabets].sort((a, b) => a - b)};
        })
        .catch(error => {
          tablePromise = undefined;
          throw error;
        });
    }
    return tablePromise;
  }

  function answer(table, q, n, k, d) {
    const row = table.bounds.get(`${q},${n},${k}`);
    if (!row) {
      return `These parameters are outside the table. Covered alphabets: ${table.alphabets.join(", ") || "none"}.`;
    }
    const [lower, upper] = row;
    const code = `[[${n},${k}]]_${q}`;
    const lowerLabel = snapshot ? "snapshot’s lower bound" : "best known lower bound";
    if (d > upper) {
      return `d = ${d} is above the upper bound ${upper}: no such stabilizer code exists (or the parameters are outside the stabilizer setting).`;
    }
    if (d > lower) {
      if (snapshot) {
        const closes = d === upper ? " It would also match the snapshot’s upper bound." : "";
        return `d = ${d} beats the ${lowerLabel} ${lower} for ${code}.${closes}`;
      }
      const closes = d === upper ? " It would also close this cell." : "";
      return `d = ${d} beats the best known lower bound ${lower} for ${code}. If correct, it is a new record.${closes}`;
    }
    if (d === lower) {
      const exact = lower === upper ? " The distance is known exactly." : "";
      return `d = ${d} matches the ${lowerLabel} for ${code}.${exact}`;
    }
    return `d = ${d} is below the ${lowerLabel} ${lower}. A code with distance ${lower} is already known.`;
  }

  function cellHref(q, n, k) {
    return `../q${q}/n${n}/#k${k}`;
  }

  form.addEventListener("submit", async event => {
    event.preventDefault();
    const submission = ++latest;
    const [q, n, k, d] = fields.map(field => field.valueAsNumber);
    if (![q, n, k, d].every(Number.isSafeInteger)) {
      result.textContent = "Enter whole numbers for q, n, k and d.";
      return;
    }
    result.textContent = "Loading the current bounds…";
    let table;
    try {
      table = await loadTable();
    } catch {
      if (submission === latest) {
        result.textContent = "The current bounds could not be loaded. Try again or download the CSV.";
      }
      return;
    }
    if (submission !== latest) return;
    const scope = snapshot ? `Comparison with the ${snapshot}. ` : "";
    result.textContent = scope + answer(table, q, n, k, d);
    const row = table.bounds.get(`${q},${n},${k}`);
    if (!row) return;
    const [lower, upper, lowerSource, upperSource] = row;
    if (lowerSource) result.append(` Lower bound ${lower}: ${lowerSource}.`);
    if (upperSource) result.append(` Upper bound ${upper}: ${upperSource}.`);
    const link = document.createElement("a");
    link.href = cellHref(q, n, k);
    link.textContent = "View bounds and evidence";
    result.append(" ", link);
  });
  if (fields.every(field => query.has(field.name)) && form.checkValidity()) form.requestSubmit();
})();
"""

_CSS = """
/* Search pages */
.search-summary, .cite-certbounds, .check-form {margin: 1rem 0; padding: 1rem; border: 1px solid var(--lumi-hairline); border-radius: .5rem;}
.record-answer {padding: .15rem .75rem; background: var(--lumi-container); color: var(--lumi-ink); border-inline-start: .2rem solid var(--lumi-primary);}
.cite-certbounds pre {white-space: pre-wrap; overflow-wrap: anywhere;}
.cell-neighbors {margin: 1rem 0; line-height: 1.9;}
.length-table {overflow-x: auto;}
.length-table tr:target {outline: .15rem solid var(--lumi-primary); outline-offset: -.15rem;}
.check-form {display: flex; flex-wrap: wrap; align-items: end; gap: .75rem;}
.check-form label {display: grid; gap: .25rem;}
.check-form input {width: 6em;}
"""


def _check_page(
    config: SiteConfig, alphabets: list[int], csv_path: str, *, views: _TableViews,
) -> str:
    inputs = "".join(
        f'<label for="check-{name}">{name}<input type="number" id="check-{name}" name="{name}" '
        f'min="{minimum}" step="1" required></label>'
        for name, minimum in (("q", 2), ("n", 1), ("k", 0), ("d", 1))
    )
    tables = ", ".join(
        _link("../" + href, f"q={q}") for q in alphabets if (href := views.alphabet_href(q)) is not None
    )
    table_options = []
    if views.explorer:
        table_options.append(_link("../", "home explorer"))
    if tables:
        table_options.append(f"the alphabet tables for {tables}")
    alternatives = f" You can also use {' or '.join(table_options)}." if table_options else ""
    repo = config.repo_url.rstrip("/")
    snapshot = views.snapshot
    if snapshot:
        comparison_faq = (
            "How do I compare my code with the snapshot?",
            f"Look up q, n and k in the {snapshot}. A distance above its lower bound and at or below "
            "its upper bound would improve the snapshot’s lower bound. A higher distance may already be known.",
        )
    else:
        comparison_faq = (
            "How do I know if my quantum code is a record?",
            "Look up q, n and k and compare your distance with both bounds. A distance above the lower "
            "bound and at or below the upper bound would set a record after independent verification.",
        )
    questions = (comparison_faq, *_FAQ)
    faq_html = "\n".join(
        f"<h3>{escape(question)}</h3><p>{escape(answer)}</p>" for question, answer in questions
    )
    faq = {
        "@context": "https://schema.org",
        "@type": "FAQPage",
        "mainEntity": [
            {"@type": "Question", "name": question, "acceptedAnswer": {"@type": "Answer", "text": answer}}
            for question, answer in questions
        ],
    }
    title = "Check your code: is your [[n,k,d]]_q a record?"
    description = "Compare your stabilizer code's minimum distance with the current CertBounds table."
    snapshot_flag = snapshot_note = ""
    if snapshot:
        title = f"Check your code against the {snapshot}"
        description = f"Compare your stabilizer code's minimum distance with the {snapshot}."
        snapshot_flag = f' data-snapshot="{snapshot}"'
        snapshot_note = (
            f"<p>This checker compares with the {snapshot}. A higher distance may already be known.</p>"
        )
    body = f"""
<h1>Check your code</h1>
{snapshot_note}
<p>{_K_ZERO_NOTE}</p>
<form class="check-form" data-csv="../{csv_path}"{snapshot_flag}>{inputs}<button type="submit">Check</button></form>
<div id="check-result" aria-live="polite"></div>
<noscript><p>This check needs JavaScript. Look up q, n and k in the
{_link("../" + csv_path, "current bounds CSV")} and compare your distance with its lower and upper bounds.{alternatives}</p></noscript>
<section><h2>How to submit a new record</h2>
<p>Open an issue using {_link(repo + "/issues/new?template=new-record.md", "New record or bound")}.
Include q, n, k and d, an explicit stabilizer generator list or check matrix, and a verification
script or certificate. You can also open a pull request following
{_link(repo + "/blob/main/CONTRIBUTING.md", "CONTRIBUTING.md")}.
Records are accepted only after independent verification.</p></section>
<section><h2>Frequently asked questions</h2>{faq_html}</section>
"""
    return _standalone(
        title=f"{title} | CertBounds",
        description=description,
        canonical=config.abs_url("check/"), config=config, base="../", structured=faq, body=body,
        script="assets/check.js",
    )


def _coverage(
    rows: dict[_Cell, _Bounds], atlas: dict[str, _Bounds], atlas_source: str,
    dataset: SiteDataset, alphabets: list[int], csv_path: str,
) -> tuple[str, str]:
    exact = sum(lower == upper for lower, upper in rows.values())
    max_n = max((n for _, n, _ in rows), default=0)
    through_60 = {cell: bounds for cell, bounds in rows.items() if cell[1] <= 60}
    atlas_exact = sum(lower == upper for lower, upper in (atlas or through_60).values())
    registry_exact = sum(
        cell.is_exact_certified and not cell.has_gap for cell in dataset.cells_by_id.values()
    )
    description = (
        f"CertBounds covers {len(rows):,} stabilizer code parameters across {len(alphabets)} alphabets "
        f"through n = {max_n}, with {exact:,} exact distances. At n ≤ 60, {atlas_source} has "
        f"{atlas_exact:,} exact distances. The L2/L3 registry has {registry_exact:,} exact of "
        f"{len(dataset.cells_by_id):,} cells."
    )
    # The source already uses most of the 1,500-token budget. Keep its prose intact.
    coverage = f"""{_COVERAGE_HEADING}

{csv_path}={len(rows):,}cells,{exact:,}exact,{len(rows) - exact:,}open,{len(alphabets)}alphabets,n≤{max_n}
n≤60={len(through_60):,}cells,{atlas_exact:,}exact({atlas_source})
L2/L3(n≤{max((cell.n for cell in dataset.cells_by_id.values()), default=0)})={len(dataset.cells_by_id):,}cells,{registry_exact:,}certified-exact
{_REPO}
Offline: ./certify verify-diff
tables/expanded/verify.sh --with-tests
MIT/CC BY 4.0
Registry:`/q<q>/n<n>/k<k>/`|All:`/q<q>/n<n>/#k<k>` `/check/`
"""
    return description, coverage


def _llms_current_counts(
    source: str, *, rows: dict[_Cell, _Bounds], atlas: dict[str, _Bounds],
    dataset: SiteDataset, has_expanded: bool, out_dir: Path, emitted: set[str],
) -> str:
    """Refresh the numeric summaries copied from the repository's llms.txt."""
    replacements: list[tuple[str, str]] = []
    replacements.append((
        r"(/api/cells\.csv \()[\d,]+( slots\) and /api/claims\.csv)",
        f"{len(dataset.cells_by_id):,}",
    ))
    for pattern, value in replacements:
        source = re.sub(pattern, lambda m: m[1] + value + m[2], source)
    if atlas:
        source = source.replace(
            "- Current machine-checked bounds /atlas/current.csv",
            "- Distance atlas /atlas/current.csv",
        )
        atlas_exact = sum(lo == hi for lo, hi in atlas.values())
        source = re.sub(
            r"(/atlas/current\.csv \(q,n,k,lower,upper\)\. )[\d,]+/[\d,]+( exact\.)",
            lambda m: m[1] + f"{atlas_exact:,}/{len(atlas):,}" + m[2], source,
        )
    if has_expanded:
        exact = sum(lo == hi for lo, hi in rows.values())
        alphabets = len({q for q, _, _ in rows})
        max_n = max((n for _, n, _ in rows), default=0)
        source = re.sub(
            r"Expanded union \(\d+ alphabets, [\d,]+/[\d,]+ exact, n<=\d+\)",
            lambda _: f"Expanded union ({alphabets} alphabets, {exact:,}/{len(rows):,} exact, n<={max_n})",
            source,
        )
        min_n = min((n for _, n, _ in rows), default=0)
        current = (
            f"- Current table / ({alphabets} alphabets): n={min_n}–{max_n}, "
            f"{len(rows):,} cells, {exact:,} exact. Cell: "
        )
        source = re.sub(
            r"^- Current table / \(.*(?=/\?q=5&n=28&k=19#evidence)",
            lambda _: current, source, flags=re.MULTILINE,
        )
    if "api/extended/summary.json" in emitted:
        extended = json.loads((out_dir / "api/extended/summary.json").read_text(encoding="utf-8"))
        if "all_union_exact" in extended:
            count = int(extended["all_union_exact"])
            source = re.sub(
                r"(- (?:Previous table|Extended union) \()[\d,]+( exact\))",
                lambda m: m[1] + f"{count:,}" + m[2], source,
            )
    return source


def _llms_with_coverage(source: str, section: str) -> str:
    if _COVERAGE_HEADING in source:
        return re.sub(
            rf"^{re.escape(_COVERAGE_HEADING)}\n.*?(?=^## |\Z)",
            lambda _: section + "\n", source, count=1, flags=re.MULTILINE | re.DOTALL,
        )
    first_section = re.search(r"^## ", source, re.MULTILINE)
    if first_section:
        pos = first_section.start()
        return source[:pos] + section + "\n" + source[pos:]
    return source.rstrip() + "\n\n" + section


def _rewrite_home(page: str, description: str, citation: str) -> str:
    page = _replace_metadata(page, description)
    if 'class="coverage-summary"' in page:
        return page
    check = _link("check/", "Check your code: is your [[n,k,d]]<sub>q</sub> a record?")
    summary = f'<p class="coverage-summary">{escape(description)} {_SOURCE_LINK}</p><p>{check}</p>'
    explorer = re.search(r'<main\b[^>]*\bid="dx"[^>]*>(.*?)</main>', page, re.DOTALL)
    if explorer:
        # The explorer and the static fallback have separate footers.
        body = _insert_before(explorer[1], r"<footer\b", summary + citation)
        page = page[:explorer.start(1)] + body + page[explorer.end(1):]
        citation = citation.replace('id="cite"', 'id="cite-fallback"', 1)
    page = _insert_before(page, r'<footer class="site-footer">|</body>', citation + summary)

    def add_footer_source(match: re.Match[str]) -> str:
        footer = match[0]
        if _SOURCE_LINK in footer:
            return footer
        closing = footer.rfind("</footer>")
        return footer[:closing] + _SOURCE_LINK + "\n" + footer[closing:]

    page = re.sub(r"<footer\b[^>]*>.*?</footer>", add_footer_source, page, flags=re.DOTALL | re.IGNORECASE)
    footer_links = '<div class="footer-links">'
    if footer_links in page:
        page = page.replace(footer_links, footer_links + "\n" + _link("check/", "Check your code"), 1)
    return page


def _fix_structured_data(page: str, config: SiteConfig, *, home: bool) -> str:
    creator = _creator_json_ld(config)
    main_dataset = home
    software_present = False

    def visit(node: object) -> bool:
        nonlocal main_dataset, software_present
        changed = False
        if isinstance(node, dict):
            if node.get("@type") == "SoftwareSourceCode":
                software_present = True
            if node.get("@type") == "Dataset":
                defaults = {"creator": creator, "license": config.data_license_url}
                if main_dataset:
                    defaults["sameAs"] = _REPO
                    main_dataset = False
                for key, value in defaults.items():
                    if key not in node:
                        node[key] = value
                        changed = True
            # Walk all descendants even when this node already changed.
            for child in node.values():
                changed = visit(child) or changed
        elif isinstance(node, list):
            for child in node:
                changed = visit(child) or changed
        return changed

    def fix(match: re.Match[str]) -> str:
        try:
            node = json.loads(match[2])
        except json.JSONDecodeError:
            return match[0]
        if not visit(node):
            return match[0]
        raw = json.dumps(node, indent=2, sort_keys=True, ensure_ascii=False)
        safe = raw.replace("</", "<\\/").replace("<!--", "\\u003c!--")
        return match[1] + "\n" + safe + "\n  " + match[3]

    page = _JSON_LD.sub(fix, page)
    if home and not software_present:
        software = {
            "@context": "https://schema.org",
            "@type": "SoftwareSourceCode",
            "name": "CertBounds",
            "codeRepository": _REPO,
            "url": _REPO,
            "sameAs": _REPO,
            "license": "https://opensource.org/licenses/MIT",
            "programmingLanguage": "Python",
            "author": creator,
            "creator": creator,
            "description": "Source code and verification tools for the CertBounds registry.",
        }
        page = _insert_before(page, r"</head>", _serialize_json_ld(software))
    return page


def _git_date(root: Path, path: str | None = None) -> str:
    args = ["git", "log", "-1", "--format=%cs"]
    args.extend(("HEAD",) if path is None else ("--", path))
    try:
        result = subprocess.run(
            args, cwd=root, check=True, capture_output=True, text=True, timeout=15,
        ).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return ""
    return result if re.fullmatch(r"\d{4}-\d{2}-\d{2}", result) else ""


def _sitemap_files(
    root: Path, config: SiteConfig, rows: dict[_Cell, _Bounds], registry: dict[_Cell, CellSummary],
    lengths: dict[_Length, list[_Cell]], atlas: dict[str, _Bounds],
    sitemap_urls: list[str], release_date: str,
) -> Iterator[tuple[str, str]]:
    head_date = _git_date(root) or release_date
    table_date = max(_git_date(root, "tables/expanded"), _git_date(root, "tables/atlas.csv")) or head_date
    registry_dates = {
        q: _git_date(root, f"cells/q={q:02d}") or head_date
        for q in sorted({q for q, _, _ in registry})
    }
    changed, remaining = [], []
    for length, cells in lengths.items():
        group = changed if any(atlas.get(_cell_id(cell)) != rows[cell] for cell in cells) else remaining
        group.append(length)

    def entries() -> Iterator[tuple[str, str]]:
        existing_urls = set(sitemap_urls)
        for cell in sorted(registry):
            url = config.abs_url(cell_pretty_url_path(*cell))
            if cell in rows or url in existing_urls:
                yield url, registry_dates[cell[0]]
        for group in (changed, remaining):
            for length in group:
                yield config.abs_url(_length_route(*length)), table_date
        base_path = urlsplit(config.abs_url()).path
        for url in dict.fromkeys([*sitemap_urls, config.abs_url("check/")]):
            route = urlsplit(url).path.removeprefix(base_path).lstrip("/")
            if route == "cells" or route.startswith("cells/"):
                continue
            if not (_CELL_URL.fullmatch(route) or _LENGTH_URL.fullmatch(route)):
                yield url, head_date

    header = '<?xml version="1.0" encoding="UTF-8"?>\n'
    children = []
    urls = entries()
    while chunk := list(islice(urls, _SITEMAP_LIMIT)):
        relative = f"sitemap-{len(children) + 1}.xml"
        children.append(relative)
        lines = [f'<urlset xmlns="{_NAMESPACE}">']
        lines.extend(
            f"<url><loc>{xml_escape(url)}</loc><lastmod>{date}</lastmod></url>" for url, date in chunk
        )
        lines.append("</urlset>\n")
        yield relative, header + "\n".join(lines)

    index = [f'<sitemapindex xmlns="{_NAMESPACE}">']
    index.extend(
        f"<sitemap><loc>{xml_escape(config.abs_url(child))}</loc></sitemap>" for child in children
    )
    index.append("</sitemapindex>\n")
    yield "sitemap.xml", header + "\n".join(index)


def add_search_pages(
    *, root: Path, out_dir: Path, config: SiteConfig, dataset: SiteDataset,
    expanded_union: tuple[dict, dict] | None, sitemap_urls: list[str], built_files: list[str],
) -> list[str]:
    """Extend the current build and return the POSIX paths written in this pass."""
    written: list[str] = []

    checked_dirs: set[Path] = set()

    def write(relative: str, text: str) -> None:
        path = out_dir / relative
        if path.parent not in checked_dirs:
            for candidate in path.parent, *path.parent.parents:
                if candidate == out_dir:
                    break
                if candidate.is_symlink():
                    raise ValueError(f"Refusing to write search output through a symlink: {candidate}")
            checked_dirs.add(path.parent)
        if path.is_symlink():
            raise ValueError(f"Refusing to write search output through a symlink: {path}")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
        written.append(relative)

    emitted = set(built_files)
    registry = {(item.q, item.n, item.k): item for item in dataset.cells_by_id.values()}
    atlas = _load_atlas_bounds(root)
    has_expanded = expanded_union is not None
    snapshot = None
    if not has_expanded:
        snapshot = "atlas plus registry snapshot" if atlas else "registry-only snapshot"
    home_path = out_dir / "index.html"
    views = _TableViews(
        expanded=has_expanded,
        explorer="index.html" in emitted and '<main id="dx"' in home_path.read_text(encoding="utf-8"),
        snapshot=snapshot,
        alphabet_grids=frozenset(q for q in V1_Q_VALUES if f"q{q}/index.html" in emitted),
    )
    csv_path = _CSV if has_expanded else _FALLBACK_CSV
    standalone = load_expanded_table(root) if has_expanded else None
    published = {}
    standard_sources: dict[_Cell, tuple[str, str]] = {}
    if expanded_union is not None:
        rows = _read_bounds(out_dir / csv_path)
        published = {
            cid: proof for cid, proof in expanded_union[1].get("paper_bounds", {}).items()
            if f"api/expanded/paper/{cid}.json" in emitted
        }
    else:
        rows = {cell: pair for cid, pair in atlas.items() if (cell := parse_cell_id(cid)) is not None}
        for cell, item in registry.items():
            lower, upper = item.certified_d_lower, item.certified_d_upper
            if cell in rows:
                atlas_lower, atlas_upper = rows[cell]
                lower = max(atlas_lower, lower or atlas_lower)
                upper = min(atlas_upper, upper or atlas_upper)
            standard_sources[cell] = (
                _STANDARD_LOWER_SOURCE if lower is None else "",
                _STANDARD_UPPER_SOURCE if upper is None else "",
            )
            if lower is None:
                lower = 1
            if upper is None:
                upper = _quantum_singleton(item.n, item.k)
            if lower > upper:
                raise ValueError(f"Registry and atlas bounds conflict at {item.cell_id}: {lower} > {upper}")
            rows[cell] = lower, upper
        rows = dict(sorted(rows.items()))
        # Keep the checker usable without creating expanded-table output.
        buffer = io.StringIO(newline="")
        writer = csv.writer(buffer, lineterminator=chr(10))
        writer.writerow((*_CSV_FIELDS, "lower_source", "upper_source"))
        writer.writerows(
            (*cell, *bounds, *standard_sources.get(cell, ("", ""))) for cell, bounds in rows.items()
        )
        write(csv_path, buffer.getvalue())
    sources = _BoundSources(
        atlas, standalone[0]["cells"] if standalone is not None else {}, published, standard_sources,
    )

    metadata = _citation_metadata(root)
    citation = _citation_box(metadata, config)
    alphabets = sorted({q for q, _, _ in rows})
    atlas_source = csv_path
    if atlas:
        atlas_source = "atlas/current.csv" if "atlas/current.csv" in emitted else "tables/atlas.csv"
    home_description, coverage = _coverage(rows, atlas, atlas_source, dataset, alphabets, csv_path)
    evidence_by_q = {}
    for q in alphabets:
        relative = f"api/evidence/q{q}.json"
        evidence_by_q[q] = (
            json.loads((out_dir / relative).read_text(encoding="utf-8")) if relative in emitted else {}
        )

    lengths: dict[_Length, list[_Cell]] = {}
    cell_order = list(rows)
    for index, cell in enumerate(cell_order):
        q, n, k = cell
        lengths.setdefault((q, n), []).append(cell)
        item = registry.get(cell)
        if item is None:
            continue
        evidence = evidence_by_q[q]
        bounds = rows[cell]
        title, description, heading = _cell_metadata(cell, bounds, snapshot=snapshot)
        pretty = cell_pretty_relpath(*cell)
        previous = cell_order[index - 1] if index else None
        following = cell_order[index + 1] if index + 1 < len(cell_order) else None
        base = "../../../"
        summary = _summary(cell, bounds, heading, base, evidence, item, sources, views=views)
        neighbors = _neighbors(cell, previous, following, rows, registry, base, views)
        if pretty in emitted:
            page = (out_dir / pretty).read_text(encoding="utf-8")
            page = _rewrite_registry(
                page, title, description, summary, neighbors, citation, cell=cell, base=base, views=views,
            )
            write(pretty, _fix_structured_data(_source_links(page), config, home=False))
        else:
            canonical = config.abs_url(cell_pretty_url_path(*cell))
            nav = _link(base + "check/", "Check your code") + " · "
            write(pretty, _standalone(
                title=title, description=description, canonical=canonical, config=config, base=base,
                structured=_cell_dataset(cell, bounds, description, canonical, config, csv_path),
                body=summary + neighbors + citation, nav=nav,
            ))

        legacy = cell_legacy_relpath(f"q{q}-n{n}-k{k}")
        if legacy in emitted:
            base = "../../"
            summary = _summary(cell, bounds, heading, base, evidence, item, sources, views=views)
            neighbors = _neighbors(cell, previous, following, rows, registry, base, views)
            page = _rewrite_registry(
                (out_dir / legacy).read_text(encoding="utf-8"), title, description, summary,
                neighbors, citation, cell=cell, base=base, views=views,
            )
            write(legacy, _fix_structured_data(_source_links(page), config, home=False))

    for length, cells in lengths.items():
        write(_length_route(*length) + "index.html", _length_page(
            length, cells, lengths, rows, registry, evidence_by_q[length[0]], config, citation, views, sources,
        ))

    already_written = set(written)
    for relative in sorted(emitted - already_written):
        if not relative.endswith(".html"):
            continue
        original = (out_dir / relative).read_text(encoding="utf-8")
        home = relative == "index.html"
        page = _rewrite_home(original, home_description, citation) if home else original
        page = _fix_structured_data(_source_links(page), config, home=home)
        if page != original:
            write(relative, page)

    write("check/index.html", _check_page(config, alphabets, csv_path, views=views))
    write("assets/check.js", _CHECK_JS)
    for relative, xml in _sitemap_files(
        root, config, rows, registry, lengths, atlas, sitemap_urls, metadata["date-released"],
    ):
        write(relative, xml)

    robots = out_dir / "robots.txt"
    sitemap_directive = f'Sitemap: {config.abs_url("sitemap.xml")}'
    robots_text = robots.read_text(encoding="utf-8") if "robots.txt" in emitted else "User-agent: *\nAllow: /\n"
    if sitemap_directive not in robots_text.splitlines():
        write("robots.txt", robots_text.rstrip() + "\n\n" + sitemap_directive + "\n")

    css_path = out_dir / "assets/style.css"
    css = css_path.read_text(encoding="utf-8") if "assets/style.css" in emitted else ""
    if _CSS.strip() not in css:
        write("assets/style.css", css.rstrip() + "\n" + _CSS)

    llms_path = (out_dir if "llms.txt" in emitted else root) / "llms.txt"
    write("llms.txt", _llms_with_coverage(
        _llms_current_counts(
            llms_path.read_text(encoding="utf-8"), rows=rows, atlas=atlas, dataset=dataset,
            has_expanded=has_expanded, out_dir=out_dir, emitted=emitted,
        ),
        coverage,
    ))
    return written
