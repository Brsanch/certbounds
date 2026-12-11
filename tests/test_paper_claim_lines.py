"""Claim-level labels, stored statuses, and live coverage on paper views."""

from __future__ import annotations

from html import escape, unescape
from pathlib import Path
import re

import pytest

from certbounds.site import render
from certbounds.site.data import PaperBundle, SiteDataset, compute_claim_bound_progress, load_site_dataset

REPO_ROOT = Path(__file__).resolve().parents[1]
AGGREGATE_LABEL = "Claims (theorems/tables):"
LINE = re.compile(
    r'<div class="paper-claim-line">\s*'
    r'<span class="paper-claim-label">(.*?)</span>\s*'
    r'<span class="pill (pill-[a-z]+)">([^<]+)</span>\s*'
    r'<span class="paper-claim-coverage">([^<]+)</span>\s*</div>',
    re.S,
)
PILL_CLASSES = {
    "certified": "pill-pos",
    "reproduced": "pill-pri",
    "literature-cited": "pill-muted",
    "could-not-reproduce": "pill-warn",
}


@pytest.mark.parametrize(
    ("summary", "locator", "label"),
    [
        ("Table III: lower bounds on the minimum distance", "Table III (per-cell locators)", "Table III lower bounds"),
        ("Section 4: lower bounds on distance", "Section 4", "Section 4 lower bounds"),
        ("Fig. 3: lower bounds on distance", "Fig. 3", "Fig. 3 lower bounds"),
        ("Section VI-B: upper bounds on distance", "Section VI-B", "Section VI-B upper bounds"),
        (
            "A rigidity statement",
            "Theorem 2 (symplectic rigidity m=5 witness) and results/f4_rigidity_theorem.json",
            "Theorem 2 (symplectic rigidity m=5 witness)",
        ),
        ("A construction", "Corollary 1 and verifiers/verify_q4_constructions.py (S_9)", "Corollary 1"),
        ("A construction", "Theorem 3 and Proposition 2 and witness.json", "Theorem 3 and Proposition 2"),
        ("A construction", "Theorem 3 and check.py", "Theorem 3"),
        ("A construction", "Theorem 3 and outputs/witness", "Theorem 3"),
        ("A construction", "Theorem 3 (construction of AME(10, 4))", "Theorem 3 (construction of AME(10, 4))"),
        ("A construction", "", "code construction"),
    ],
)
def test_paper_claim_label(summary: str, locator: str, label: str) -> None:
    claim = {
        "claim_id": "doi:10.0000/example#code-construction",
        "source": {"locator": locator},
        "statement": {"summary": summary},
    }
    assert render._paper_claim_label(claim) == label


@pytest.mark.parametrize(
    ("certified", "reproduced", "cited", "failed", "expected"),
    [
        (13, 0, 0, 0, "13 of 13 entries certified"),
        (1, 0, 0, 0, "1 of 1 entry certified"),
        (3, 0, 2, 0, "3 of 5 entries certified; the rest cited from the paper"),
        (0, 0, 5, 0, "0 of 5 entries certified; cited from the paper"),
        (3, 1, 0, 0, "3 of 4 entries certified; 1 reproduced"),
        (0, 0, 0, 5, "0 of 5 entries certified; 5 could not be reproduced"),
        (2, 1, 3, 0, "2 of 6 entries certified; 3 cited from the paper; 1 reproduced"),
        (2, 1, 0, 3, "2 of 6 entries certified; 1 reproduced; 3 could not be reproduced"),
    ],
)
def test_bound_table_coverage(certified: int, reproduced: int, cited: int, failed: int, expected: str) -> None:
    total = certified + reproduced + cited + failed
    claim = {"status": "literature-cited", "statement": {"kind": "bound_table", "cell_bounds": [{}] * total}}
    progress = {
        "total": total,
        "certified": certified,
        "reproduced": reproduced,
        "literature-cited": cited,
        "could-not-reproduce": failed,
    }
    assert render._paper_claim_coverage(claim, progress) == expected


@pytest.mark.parametrize(
    ("status", "expected"),
    [
        ("certified", "checked by a machine-checked certificate in CertBounds"),
        ("reproduced", "recomputed independently, not yet machine-checked"),
        ("literature-cited", "stated in the paper; not yet checked in CertBounds"),
        ("could-not-reproduce", "could not be reproduced in CertBounds"),
    ],
)
@pytest.mark.parametrize("total", [0, 1])
def test_single_statement_coverage_uses_stored_status(status: str, expected: str, total: int) -> None:
    claim = {"status": status, "statement": {"kind": "theorem"}}
    computed_status = "literature-cited" if status == "certified" else "certified"
    progress = {"total": total, **{key: total * (key == computed_status) for key in PILL_CLASSES}}
    assert render._paper_claim_coverage(claim, progress) == expected


@pytest.fixture(scope="module")
def dataset(site_dataset: SiteDataset) -> SiteDataset:
    return site_dataset


@pytest.fixture(scope="module")
def index(dataset: SiteDataset) -> str:
    return render.render_papers_index_page(dataset, base="../")


def _index_card(index: str, paper: PaperBundle) -> str:
    return index.split(f'data-paper-id="{escape(paper.display_id)}">', 1)[1].split("</article>", 1)[0]


def _scorecard(dataset: SiteDataset, paper: PaperBundle) -> str:
    base = "../" * (1 + paper.paper_key.count("/") + 1)
    return render.render_paper_scorecard_page(dataset, paper, base=base)


def test_real_paper_claim_lines(dataset: SiteDataset, index: str) -> None:
    paper = next(paper for paper in dataset.papers if paper.paper_key == "arxiv/quant-ph/9608006")
    labels = ["Section 4 lower bounds", "Table III lower bounds", "Table III upper bounds"]
    statuses = ["certified", "literature-cited", "literature-cited"]
    suffixes = ["", "; the rest cited from the paper", "; the rest cited from the paper"]
    top, _ = index.split('<main class="paper-list">', 1)
    assert AGGREGATE_LABEL in top

    for view, link_prefix in (
        (_index_card(index, paper), "../" + paper.html_url.lstrip("/")),
        (_scorecard(dataset, paper), ""),
    ):
        lines = LINE.findall(view)
        assert len(lines) == 3
        for claim, line, label, status, suffix in zip(paper.claims, lines, labels, statuses, suffixes, strict=True):
            progress = compute_claim_bound_progress(claim, dataset.cells_by_id)
            expected = f'{progress["certified"]} of {progress["total"]} entries certified{suffix}'
            slug = claim["claim_id"].split("#", 1)[1]
            assert line == (f'<a href="{link_prefix}#{slug}">{label}</a>', PILL_CLASSES[status], status, expected)
            if not link_prefix:
                assert f'id="{slug}" class="claim-card ' in view
        assert AGGREGATE_LABEL not in view
        assert view.index("Claims:") < view.index("Cells (chip colors):") < view.index("Individual [[n, k]] bounds:")
        assert (
            f"published bounds across {len(paper.supported_cells)} cells "
            "(lower and upper counted separately; a table claim is certified only when every entry is)"
        ) in view


def test_every_scored_paper_renders_the_stored_claim_statuses(dataset: SiteDataset, index: str) -> None:
    for paper in dataset.papers:
        if paper.entry_kind != "scored":
            continue
        expected = [(PILL_CLASSES[claim["status"]], claim["status"]) for claim in paper.claims]
        for view in (_index_card(index, paper), _scorecard(dataset, paper)):
            assert [line[1:3] for line in LINE.findall(view)] == expected, paper.paper_key


def test_zenodo_theorem_2_claims_keep_distinct_labels(dataset: SiteDataset) -> None:
    paper = next(paper for paper in dataset.papers if paper.paper_key == "doi/10.5281/zenodo.24603361")
    labels = {claim["claim_id"].split("#", 1)[1]: render._paper_claim_label(claim) for claim in paper.claims}
    assert labels["thm-2-ame-classification-q3"] == "Theorem 2 (complete stabilizer AME(n, 3) classification for n >= 2)"
    assert labels["thm-2-nonexistence-ame-15-3"] == "Theorem 2"


def test_cited_paper_keeps_unscored_chip(dataset: SiteDataset) -> None:
    from dataclasses import replace as dc_replace

    cited_papers = [p for p in dataset.papers if p.entry_kind == "cited"]
    if cited_papers:
        paper = cited_papers[0]
        ds = dataset
    else:
        paper = dc_replace(
            dataset.papers[0],
            entry_kind="cited",
            claims=(),
            counts={"total": 0, "certified": 0, "reproduced": 0, "literature-cited": 0, "could-not-reproduce": 0},
        )
        ds = dc_replace(dataset, papers=(paper,))
    idx_html = render.render_papers_index_page(ds, base="../")
    for view in (_index_card(idx_html, paper), _scorecard(ds, paper)):
        assert (
            f'<span class="counts-row-label">{AGGREGATE_LABEL}</span>'
            '<span class="pill pill-muted">Not yet scored</span>'
        ) in view
        assert "paper-claim-line" not in view


def test_claim_line_escapes_locator_and_omits_link_without_slug() -> None:
    locator = 'Theorem <2> & "corollary"'
    claim = {"claim_id": "", "source": {"locator": locator}, "status": "certified"}
    line, = LINE.findall(render._render_paper_claims_block((claim,), cells_by_id={}, link_prefix=""))
    assert line[0] == escape(locator)
    assert unescape(line[0]) == locator
