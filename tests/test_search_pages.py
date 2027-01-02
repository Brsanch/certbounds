"""Search landing pages, sitemaps, citation boxes and structured data."""

from __future__ import annotations

import csv
import json
import re
from pathlib import Path
import xml.etree.ElementTree as ET

REPO_ROOT = Path(__file__).resolve().parents[1]
BASE = "https://brsanch.github.io/certbounds/"
REPO = "https://github.com/Brsanch/certbounds"
SOURCE_LABEL = "Source code and README on GitHub"


def _rows(site: Path) -> dict[tuple[int, int, int], tuple[int, int]]:
    with (site / "expanded" / "current.csv").open(encoding="utf-8", newline="") as stream:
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
        assert loc.startswith(BASE + "sitemaps/")
        child = ET.parse(site / loc[len(BASE):]).getroot()
        urls = child.findall("{*}url")
        assert 0 < len(urls) <= 50000
        for url in urls:
            assert (url.find("{*}lastmod").text or "").strip()
            locs.append(url.find("{*}loc").text or "")
    return locs


def test_every_cell_has_a_crawlable_address(built_repo_site: Path) -> None:
    rows = _rows(built_repo_site)
    assert len(rows) == 169672
    for q, n, k in rows:
        cell = built_repo_site / f"q{q}" / f"n{n}" / f"k{k}" / "index.html"
        if cell.is_file():
            continue
        length = built_repo_site / f"q{q}" / f"n{n}" / "index.html"
        assert length.is_file(), (q, n, k)
        assert f'id="k{k}"' in length.read_text(encoding="utf-8"), (q, n, k)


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


def test_generated_llms_txt_reports_current_counts(built_repo_site: Path) -> None:
    text = (built_repo_site / "llms.txt").read_text(encoding="utf-8")
    assert len(re.findall(r"\S+", text)) < 1500
    for needle in ("169,672", "48,264", "20,656", "2,174", "3,465", REPO, "./certify verify-diff",
                   "tables/expanded/verify.sh --with-tests", "MIT", "CC BY 4.0"):
        assert needle in text, needle
    home = (built_repo_site / "index.html").read_text(encoding="utf-8")
    desc = re.search(r'<meta name="description" content="([^"]*)"', home).group(1)
    for needle in ("169,672", "48,264", "20,656", "2,174"):
        assert needle in desc, needle
