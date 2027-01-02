"""Search landing pages, sitemaps, citation boxes and structured data."""

from __future__ import annotations

import csv
from dataclasses import replace
import hashlib
import json
import re
from pathlib import Path
import xml.etree.ElementTree as ET

import pytest

from certbounds.site import expanded, search_pages
from certbounds.site.config import make_site_config
from certbounds.site.data import SiteDataset, summarize_cell

REPO_ROOT = Path(__file__).resolve().parents[1]
BASE = "https://brsanch.github.io/certbounds/"
REPO = "https://github.com/Brsanch/certbounds"
SOURCE_LABEL = "Source code and README on GitHub"


def _rows(site: Path, relative: str = "expanded/current.csv") -> dict[tuple[int, int, int], tuple[int, int]]:
    with (site / relative).open(encoding="utf-8", newline="") as stream:
        return {
            (int(r["q"]), int(r["n"]), int(r["k"])): (int(r["lower"]), int(r["upper"]))
            for r in csv.DictReader(stream)
        }


def _sitemap_locs(site: Path) -> list[str]:
    root = ET.parse(site / "sitemap.xml").getroot()
    assert root.tag.endswith("sitemapindex")
    locs: list[str] = []
    for sm in root.findall("{*}sitemap"):
        loc = sm.find("{*}loc").text or ""
        assert re.fullmatch(re.escape(BASE) + r"sitemap-[1-9][0-9]*\.xml", loc)
        child = ET.parse(site / loc[len(BASE):]).getroot()
        urls = child.findall("{*}url")
        assert 0 < len(urls) <= 45_000
        for url in urls:
            assert (url.find("{*}lastmod").text or "").strip()
            locs.append(url.find("{*}loc").text or "")
    return locs


def test_every_cell_has_a_crawlable_address(built_repo_site: Path, site_dataset: SiteDataset) -> None:
    rows = _rows(built_repo_site)
    assert rows
    # The published union covers every k for each alphabet and length it contains.
    lengths: dict[int, int] = {}
    for q, n, _ in rows:
        lengths[q] = max(n, lengths.get(q, 0))
    assert len(rows) == sum(max_n * (max_n + 3) // 2 for max_n in lengths.values())
    expected_by_length: dict[tuple[int, int], set[int]] = {}
    for q, n, k in rows:
        expected_by_length.setdefault((q, n), set()).add(k)
    for (q, n), ks in expected_by_length.items():
        length = built_repo_site / f"q{q}/n{n}"
        page = (length / "index.html").read_text(encoding="utf-8")
        anchors = [int(k) for k in re.findall(r'<tr id="k(\d+)">', page)]
        assert anchors == sorted(ks), (q, n)
        standalone = {path.parent.name for path in length.glob("k*/index.html")}
        assert standalone == {f"k{k}" for k in ks if f"q{q}-n{n}-k{k}" in site_dataset.cells_by_id}


def test_registry_cell_titles_state_best_known_distance(built_repo_site: Path) -> None:
    rows = _rows(built_repo_site)
    lower, upper = rows[(3, 23, 11)]
    page = (built_repo_site / "q3/n23/k11/index.html").read_text(encoding="utf-8")
    title = re.search(r"<title>(.*?)</title>", page, re.S).group(1)
    assert title.startswith("[[23,11]]_3 best known distance: ")
    assert "qutrit stabilizer code table" in title
    assert f"best known distance: {lower}" in title
    assert 'id="best-known"' in page
    assert '<h1 class="search-h1">[[23,11]]<sub>3</sub> best known distance:' in page
    assert '<div class="brand-title">' in page
    assert len(re.findall(r"<h1\b", page)) == 1
    assert "Best known lower bound" in page or "Best known minimum distance" in page
    assert "record-answer" in page
    assert "Proof tier:" in page
    assert 'id="cite"' in page
    assert 'class="cell-neighbors"' in page
    assert '<link rel="canonical" href="https://brsanch.github.io/certbounds/q3/n23/k11/">' in page
    legacy = (built_repo_site / "cells/q3-n23-k11/index.html").read_text(encoding="utf-8")
    assert '<link rel="canonical" href="https://brsanch.github.io/certbounds/q3/n23/k11/">' in legacy


def test_length_page_lists_every_k_with_anchor(built_repo_site: Path) -> None:
    rows = _rows(built_repo_site)
    page = (built_repo_site / "q3/n90/index.html").read_text(encoding="utf-8")
    assert "<title>[[90,k]]_3 best known distance for every k | CertBounds qutrit stabilizer code table</title>" in page
    assert "<h1>" in page
    for k in range(0, 91):
        assert f'id="k{k}"' in page
        lower, upper = rows[(3, 90, k)]
        row = page.split(f'id="k{k}"', 1)[1].split("</tr>", 1)[0]
        assert f"<td>{lower}</td>" in row
    assert 'id="cite"' in page
    assert '<link rel="canonical" href="https://brsanch.github.io/certbounds/q3/n90/">' in page
    published_row = page.split('id="k82"', 1)[1].split("</tr>", 1)[0]
    assert 'href="../../api/expanded/paper/q3-n90-k82.json"' in published_row
    atlas_page = (built_repo_site / "q2/n39/index.html").read_text(encoding="utf-8")
    atlas_row = atlas_page.split('id="k32"', 1)[1].split("</tr>", 1)[0]
    assert "Upper: verified distance atlas (tables/atlas.csv)." in atlas_row


def _small_dataset(root: Path, q: int, n: int, k: int, lower: int, upper: int) -> SiteDataset:
    cell = replace(
        summarize_cell(q, n, k, None), certified_d_lower=lower, certified_d_upper=upper,
        certified_d_lower_trust="L3", certified_d_upper_trust="L2",
    )
    (root / "llms.txt").write_text("# CertBounds\n", encoding="utf-8")
    return SiteDataset(root, {cell.cell_id: cell}, (), {}, {}, (), (), {})


@pytest.mark.parametrize(("has_atlas", "has_explorer"), [(False, False), (True, False), (True, True)])
def test_fallback_pages_identify_the_snapshot(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, has_atlas: bool, has_explorer: bool,
) -> None:
    dataset = _small_dataset(tmp_path, 3, 24, 13, 4, 5)
    if has_atlas:
        atlas = tmp_path / "tables/atlas.csv"
        atlas.parent.mkdir()
        data = b"q,n,k,lower,upper\n2,36,26,3,4\n3,24,13,5,5\n"
        atlas.write_bytes(data)
        monkeypatch.setattr(expanded, "ATLAS_CSV_SHA256", hashlib.sha256(data).hexdigest())
    site = tmp_path / "site"
    site.mkdir()
    home = '<main id="dx" hidden></main>' if has_explorer else '<main></main>'
    (site / "index.html").write_text(home, encoding="utf-8")
    routes = {"q3/n24/k13/index.html": "../../../", "cells/q3-n24-k13/index.html": "../../"}
    for relative, base in routes.items():
        page = site / relative
        page.parent.mkdir(parents=True)
        query = f"{base}?q=3&amp;n=24&amp;k=13"
        page.write_text(
            f'<h1 class="brand-title">CertBounds</h1><a href="{query}">Back to grid</a>'
            f'<a href="{query}#evidence">See current bounds and evidence</a>'
            '<main><div class="drawer-card-wrap" data-drawer-cell="q3-n24-k13"></div></main>',
            encoding="utf-8",
        )
    search_pages.add_search_pages(
        root=tmp_path, out_dir=site, config=make_site_config(), dataset=dataset,
        expanded_union=None, sitemap_urls=[], built_files=["index.html", *routes],
    )

    rows = _rows(site, "check/current.csv")
    assert rows == ({(3, 24, 13): (5, 5), (2, 36, 26): (3, 4)} if has_atlas else {(3, 24, 13): (4, 5)})
    assert not (site / "expanded").exists()
    checker = (site / "check/index.html").read_text(encoding="utf-8")
    snapshot = "atlas plus registry snapshot" if has_atlas else "registry-only snapshot"
    assert 'data-csv="../check/current.csv"' in checker
    assert f'data-snapshot="{snapshot}"' in checker
    assert f"compares with the {snapshot}" in checker
    assert "would set a record" not in checker
    convention = "At k = 0, distance is minimum nonidentity stabilizer weight."
    assert convention in checker
    assert ("home explorer" in checker) is has_explorer
    cell = (site / "q3/n24/k13/index.html").read_text(encoding="utf-8")
    assert "Upper bound: L2/L3 registry certificate (L2)" in cell
    lower_tier = "verified distance atlas" if has_atlas else "L2/L3 registry certificate (L3)"
    assert f"Lower bound: {lower_tier}" in cell
    assert '<div class="drawer-card-wrap" id="verification-evidence"' in cell
    assert cell.count('id="verification-evidence"') == 1

    length_route = "q3/n24/index.html"
    for relative, base in {**routes, length_route: "../../"}.items():
        page = (site / relative).read_text(encoding="utf-8")
        expected_h1 = "[[24,k]]" if relative == length_route else "[[24,13]]"
        assert re.findall(r'<h1\b[^>]*>(.*?)<sub>', page) == [expected_h1]
        assert f"<sub>3</sub> {snapshot}" in page
        assert "best known" not in page.lower()
        assert "new record" not in page
        table = page.split('id="k13"', 1)[1].split("</tr>", 1)[0] if relative == length_route else page
        if has_atlas:
            assert f"The {snapshot} verifies an exact distance of d = 5." in table
        else:
            assert f"matches the {snapshot}’s lower bound" in table
            assert "A higher distance may already be known" in table
        if has_explorer:
            evidence = f"{base}?q=3&amp;n=24&amp;k=13#evidence"
            table_href = f"{base}?q=3&amp;n=24&amp;k=13"
        else:
            evidence = f"{base}q3/n24/k13/#verification-evidence"
            table_href = f"{base}q3/n24/#k13"
            assert f'href="{base}?q=' not in page
        assert f'href="{evidence}">Verification evidence for this cell</a>' in table
        assert f'href="{table_href}">Table view</a>' in table
        if relative != length_route:
            assert f'href="{evidence}">See current bounds and evidence</a>' in page

    assert convention in (site / length_route).read_text(encoding="utf-8")
    if has_atlas:
        length = (site / "q2/n36/index.html").read_text(encoding="utf-8")
        atlas_row = length.split('id="k26"', 1)[1].split("</tr>", 1)[0]
        assert f"d = 3 matches the {snapshot}’s lower bound" in atlas_row
        assert "A code with 3 &lt; d &lt;= 4 would improve that lower bound" in atlas_row
        assert "A higher distance may already be known" in atlas_row
        assert "new record" not in atlas_row
        assert "close this cell" not in atlas_row
        assert not (site / "q2/n36/k26/index.html").exists()
        if not has_explorer:
            assert 'href="../../q2/n36/#k26">Table view</a>' in atlas_row
            assert "Verification evidence for this cell" not in atlas_row


def test_fallback_includes_registry_cells_with_missing_endpoints(tmp_path: Path) -> None:
    (tmp_path / "llms.txt").write_text("# CertBounds\n", encoding="utf-8")
    records = {
        12: {"d_lower": {"value": 4, "trust_level": "L2"}},
        13: {"d_upper": {"value": 5, "trust_level": "L3"}},
        14: {},
    }
    cells = [summarize_cell(3, 24, k, {"certified": certified}) for k, certified in records.items()]
    dataset = SiteDataset(tmp_path, {cell.cell_id: cell for cell in cells}, (), {}, {}, (), (), {})
    site = tmp_path / "site"
    routes = [f"q3/n24/k{k}/" for k in records]
    for route in routes:
        page = site / route / "index.html"
        page.parent.mkdir(parents=True)
        page.write_text('<h1 class="brand-title">CertBounds</h1><main></main>', encoding="utf-8")
    urls = [BASE + route for route in routes]
    search_pages.add_search_pages(
        root=tmp_path, out_dir=site, config=make_site_config(), dataset=dataset,
        expanded_union=None, sitemap_urls=urls, built_files=[route + "index.html" for route in routes],
    )

    assert _rows(site, "check/current.csv") == {
        (3, 24, 12): (4, 7), (3, 24, 13): (1, 5), (3, 24, 14): (1, 6),
    }
    locs = _sitemap_locs(site)
    assert all(locs.count(url) == 1 for url in urls)
    lower_source = "standard stabilizer construction"
    upper_source = "quantum Singleton bound"
    with (site / "check/current.csv").open(encoding="utf-8", newline="") as stream:
        assert {
            int(row["k"]): (row["lower_source"], row["upper_source"]) for row in csv.DictReader(stream)
        } == {12: ("", upper_source), 13: (lower_source, ""), 14: (lower_source, upper_source)}
    length_page = (site / "q3/n24/index.html").read_text(encoding="utf-8")
    for k, lower_detail, upper_detail in (
        (12, "L2/L3 registry certificate (L2)", f"standard bound ({upper_source})"),
        (13, f"standard bound ({lower_source})", "L2/L3 registry certificate (L3)"),
        (14, f"standard bound ({lower_source})", f"standard bound ({upper_source})"),
    ):
        row = length_page.split(f'id="k{k}"', 1)[1].split("</tr>", 1)[0]
        assert f"Lower: {lower_detail}.<br>Upper: {upper_detail}." in row


@pytest.mark.parametrize(("rule", "certificate", "label"), [
    ("dual", {}, "exact linear-programming dual certificate"),
    ("base", {}, "earlier verified construction"),
    ("basepure", {}, "earlier construction with verified purity"),
    ("binary", {}, "binary distance-eight exclusion"),
    ("ternary", {}, "ternary distance-eight exclusion"),
    ("holes", {}, "ten-hole obstruction"),
    ("pairing", {}, "odd-field pairing obstruction"),
    ("arc", {}, "projected-line obstruction"),
    ("closed_form_bound", {"bound_formula": "quantum_hamming"}, "quantum Hamming bound"),
    ("closed_form_bound", {"bound_formula": "quantum_singleton"}, "quantum Singleton bound"),
    ("singleton_shortening", {}, "propagation from verified bounds (singleton_shortening)"),
])
def test_endpoint_labels_identify_the_proof_rule(rule: str, certificate: dict, label: str) -> None:
    evidence = {
        "cells": {"31-12": {"upper": ["proof"]}},
        "nodes": {"proof": {"d": 7, "rule": rule, "certificate": certificate}},
    }
    sources = search_pages._BoundSources({"q2-n31-k12": (6, 7)}, {}, {}, {})
    source, *_ = search_pages._endpoint((2, 31, 12), "upper", 7, evidence, None, sources)
    assert source == label


def test_record_answer_uses_theme_colors() -> None:
    style = re.search(r"\.record-answer\s*\{([^}]+)\}", search_pages._CSS).group(1)
    assert "background: var(--lumi-container)" in style
    assert "color: var(--lumi-ink)" in style


def test_published_proof_links_require_matching_endpoint_and_output_file(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    dataset = _small_dataset(tmp_path, 3, 90, 82, 4, 4)
    outside = summarize_cell(3, 91, 82, {"certified": {"d_lower": {"value": 4, "trust_level": "L2"}}})
    dataset.cells_by_id[outside.cell_id] = outside
    site = tmp_path / "site"
    csv_path = site / "expanded/current.csv"
    csv_path.parent.mkdir(parents=True)
    csv_path.write_text("q,n,k,lower,upper\n3,90,80,3,4\n3,90,81,3,4\n3,90,82,4,4\n", encoding="utf-8")
    (site / "expanded/index.html").write_text('<section id="evidence"></section>', encoding="utf-8")
    paper_index = {
        "q3-n90-k80": {"upper": 4, "matched": False},
        "q3-n90-k81": {"upper": 5, "matched": False},
        "q3-n90-k82": {"upper": 4, "matched": True},
    }
    proof_dir = site / "api/expanded/paper"
    proof_dir.mkdir(parents=True)
    for k in (80, 81, 82):
        (proof_dir / f"q3-n90-k{k}.json").write_text("{}", encoding="utf-8")
    legacy = site / "cells/q3-n90-k82/index.html"
    legacy.parent.mkdir(parents=True)
    legacy.write_text('<h1 class="brand-title">CertBounds</h1><main></main>', encoding="utf-8")
    outside_route = "q3/n91/k82/"
    outside_page = site / outside_route / "index.html"
    outside_page.parent.mkdir(parents=True)
    outside_page.write_text("<main></main>", encoding="utf-8")
    archive = {"cells": {"q3-n90-k80": [3, 4], "q3-n90-k81": [3, 4], "q3-n90-k82": [4, 4]}}
    monkeypatch.setattr(search_pages, "load_expanded_table", lambda root: (archive, ""))

    search_pages.add_search_pages(
        root=tmp_path, out_dir=site, config=make_site_config(), dataset=dataset,
        expanded_union=({}, {"paper_bounds": paper_index}), sitemap_urls=[BASE + outside_route],
        built_files=[
            "expanded/current.csv", "expanded/index.html", "cells/q3-n90-k82/index.html",
            "api/expanded/paper/q3-n90-k81.json", "api/expanded/paper/q3-n90-k82.json",
            outside_route + "index.html",
        ],
    )

    assert _sitemap_locs(site).count(BASE + outside_route) == 1
    href = "api/expanded/paper/q3-n90-k82.json"
    length = (site / "q3/n90/index.html").read_text(encoding="utf-8")
    assert re.findall(r'href="[^"]*api/expanded/paper/[^/]+\.json"', length) == [f'href="../../{href}"']
    assert 'href="../../expanded/?q=3&amp;n=90&amp;k=82#evidence"' in length
    assert f'href="../../../{href}"' in (site / "q3/n90/k82/index.html").read_text(encoding="utf-8")
    assert f'href="../../{href}"' in legacy.read_text(encoding="utf-8")


def test_sitemap_index_covers_cells_and_length_pages(built_repo_site: Path) -> None:
    locs = _sitemap_locs(built_repo_site)
    assert len(locs) == len(set(locs))
    locset = set(locs)
    rows = _rows(built_repo_site)
    for q, n, k in rows:
        cell = f"{BASE}q{q}/n{n}/k{k}/"
        if (built_repo_site / f"q{q}/n{n}/k{k}/index.html").is_file():
            assert cell in locset
        else:
            assert f"{BASE}q{q}/n{n}/" in locset
    assert BASE + "check/" in locset
    assert BASE in locset
    assert not any("/cells/" in loc for loc in locs)
    # L2/L3 registry cell pages are listed before the length pages.
    kinds = [
        "cell" if re.fullmatch(r"q\d+/n\d+/k\d+/", loc[len(BASE):])
        else "length" if re.fullmatch(r"q\d+/n\d+/", loc[len(BASE):])
        else "other"
        for loc in locs
    ]
    assert kinds.index("length") > max(i for i, k in enumerate(kinds) if k == "cell")
    assert "Sitemap: " + BASE + "sitemap.xml" in (built_repo_site / "robots.txt").read_text(encoding="utf-8")


def _datasets(page: str) -> list[dict]:
    found: list[dict] = []

    def walk(obj: object) -> None:
        if isinstance(obj, dict):
            if obj.get("@type") == "Dataset":
                found.append(obj)
            for value in obj.values():
                walk(value)
        elif isinstance(obj, list):
            for value in obj:
                walk(value)

    for match in re.finditer(r'<script type="application/ld\+json">(.*?)</script>', page, re.S):
        walk(json.loads(match.group(1)))
    return found


def test_every_dataset_node_has_creator_license_and_description(built_repo_site: Path) -> None:
    checked = 0
    for path in sorted(built_repo_site.rglob("*.html")):
        for node in _datasets(path.read_text(encoding="utf-8")):
            checked += 1
            assert node["creator"]["name"] == "Bryan Sanchez", path
            assert node["creator"]["identifier"] == "https://orcid.org/0009-0000-6080-5407", path
            assert node.get("license"), path
            assert node.get("description"), path
            assert node.get("name"), path
    assert checked > 1000
    highlights = (built_repo_site / "index.html").read_text(encoding="utf-8")
    nested = [d for d in _datasets(highlights) if d.get("name") == "CertBounds Verified Highlights & Exact Parameters"]
    assert nested and all("creator" in d for d in nested)


def test_github_source_link_citation_and_check_page(built_repo_site: Path) -> None:
    for path in sorted(built_repo_site.rglob("*.html")):
        text = path.read_text(encoding="utf-8")
        assert text.count(SOURCE_LABEL) >= 2, path
        assert REPO in text, path
    home = (built_repo_site / "index.html").read_text(encoding="utf-8")
    assert '"@type": "SoftwareSourceCode"' in home
    assert 'id="cite"' in home
    assert "@software{certbounds" in home
    assert "10.5281/zenodo.24740076" in home
    check = (built_repo_site / "check/index.html").read_text(encoding="utf-8")
    assert "<h1>Check your code</h1>" in check
    assert "<noscript>" in check
    assert "How to submit a new record" in check
    assert '"@type": "FAQPage"' in check
    assert (built_repo_site / "assets/check.js").is_file()
    assert (REPO_ROOT / ".github/ISSUE_TEMPLATE/new-record.md").is_file()


def test_generated_llms_txt_reports_current_counts(built_repo_site: Path, site_dataset: SiteDataset) -> None:
    text = (built_repo_site / "llms.txt").read_text(encoding="utf-8")
    assert len(re.findall(r"\S+", text)) < 1500
    rows = _rows(built_repo_site)
    atlas = _rows(built_repo_site, "atlas/current.csv")
    counts = [
        len(rows),
        sum(lo == hi for lo, hi in rows.values()),
        sum(lo == hi for lo, hi in atlas.values()),
        sum(cell.is_exact_certified and not cell.has_gap for cell in site_dataset.cells_by_id.values()),
        len(site_dataset.cells_by_id),
    ]
    generated = text.split("## Generated coverage", 1)[1].split("\n## ", 1)[0]
    pattern = r"expanded/current\.csv=([\d,]+)cells,([\d,]+)exact"
    match = re.search(pattern, generated)
    assert match
    assert [int(v.replace(",", "")) for v in match.groups()] == counts[:2]
    assert f"{counts[2]:,}exact(atlas/current.csv)" in generated
    assert f"={counts[4]:,}cells,{counts[3]:,}certified-exact" in generated
    assert f"{counts[1]:,}/{counts[0]:,} exact" in text
    for needle in (*[f"{count:,}" for count in counts], REPO, "./certify verify-diff",
                   "tables/expanded/verify.sh --with-tests", "MIT", "CC BY 4.0"):
        assert needle in text, needle
    home = (built_repo_site / "index.html").read_text(encoding="utf-8")
    desc = re.search(r'<meta name="description" content="([^"]*)"', home).group(1)
    assert (
        f"CertBounds covers {counts[0]:,} stabilizer code parameters" in desc
        and f"with {counts[1]:,} exact distances." in desc
        and f"atlas/current.csv has {counts[2]:,} exact distances." in desc
        and f"The L2/L3 registry has {counts[3]:,} exact of {counts[4]:,} cells." in desc
    )


def test_llms_txt_current_table_reports_full_generated_coverage(built_repo_site: Path) -> None:
    rows = _rows(built_repo_site)
    ns = [n for _, n, _ in rows]
    alphabets = len({q for q, _, _ in rows})
    exact = sum(lower == upper for lower, upper in rows.values())
    text = (built_repo_site / "llms.txt").read_text(encoding="utf-8")
    line = next(line for line in text.splitlines() if line.startswith("- Current table /"))
    assert line.startswith(
        f"- Current table / ({alphabets} alphabets): n={min(ns)}–{max(ns)}, "
        f"{len(rows):,} cells, {exact:,} exact. Cell: /?q=5&n=28&k=19#evidence."
    )
    assert "n<=60" not in line and "n ≤ 60" not in line
