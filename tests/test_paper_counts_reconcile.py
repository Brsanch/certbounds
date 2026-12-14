"""Tests for reconciling paper count rows with the supported cell chips."""

from __future__ import annotations

from collections import Counter
from dataclasses import replace
from html import escape
from pathlib import Path
import re
from types import SimpleNamespace

import pytest

from certbounds.site import render
from certbounds.site.data import PaperBundle, SiteDataset, compute_claim_bound_progress, load_site_dataset

REPO_ROOT = Path(__file__).resolve().parents[1]
PAPER_KEY = "arxiv/quant-ph/9608006"
TALLY_ROW = r'<div class="paper-counts-row paper-cells-tally">(.*?)</div>'
TALLY_ENTRY = (
    r'<span class="status-key"><span class="status-swatch ([^"]+)" '
    r'aria-hidden="true"></span>(\d+) [^<]+</span>'
)
CHIP_SWATCH = r'<(?:a|span) class="paper-cell-chip [^"]+" data-cell-swatch="([^"]+)"'


@pytest.fixture(scope="module")
def dataset(site_dataset: SiteDataset) -> SiteDataset:
    return site_dataset


@pytest.fixture(scope="module")
def paper(dataset: SiteDataset) -> PaperBundle:
    return next(paper for paper in dataset.papers if paper.paper_key == PAPER_KEY)


def test_paper_cell_tally_counts_nonempty_swatches_in_legend_order(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    fills = {
        "q2-n6-k0": ("cell-unknown", "Bounds unknown"),
        "q2-n6-k1": ("cell-gap-5plus", "Gap 5+"),
        "q2-n6-k2": ("cell-upper-unknown", "Upper unknown"),
        "q2-n6-k3": ("cell-closed-computed", "Closed (computed), needs result"),
        "q2-n6-k4": ("cell-closed-literature", "Closed in literature only, needs result"),
        "q2-n6-k5": ("", ""),
        "q2-n7-k0": ("cell-gap-3-4", "Gap 3–4"),
        "q2-n7-k1": ("cell-closed", "Exact, machine-checked (L2/L3)"),
        "q2-n7-k2": ("cell-gap-1", "Gap 1"),
        "q2-n7-k3": ("cell-gap-1", "Gap 1"),
    }

    def chip_fill(data: SimpleNamespace, cell_id: str) -> tuple[str, str, str]:
        swatch, label = data.fills[cell_id]
        return swatch, label, f"{cell_id}: {label}"

    monkeypatch.setattr(render, "_cell_chip_fill", chip_fill)
    data = SimpleNamespace(fills=fills)
    entry = SimpleNamespace(supported_cells=tuple(fills))

    assert render._paper_cell_tally(data, entry) == [
        ("cell-closed", "Exact, machine-checked (L2/L3)", 1),
        ("cell-closed-literature", "Closed in literature only, needs result", 1),
        ("cell-closed-computed", "Closed (computed), needs result", 1),
        ("cell-gap-1", "Gap 1", 2),
        ("cell-gap-3-4", "Gap 3–4", 1),
        ("cell-gap-5plus", "Gap 5+", 1),
        ("cell-unknown", "Bounds unknown", 1),
        ("cell-upper-unknown", "Upper unknown", 1),
    ]
    assert render._paper_cell_tally(data, SimpleNamespace(supported_cells=("q2-n6-k5",))) == []


def test_paper_counts_reconcile_index_card_and_scorecard(
    dataset: SiteDataset, paper: PaperBundle,
) -> None:
    index = render.render_papers_index_page(dataset, base="../")
    top, cards = index.split('<main class="paper-list">', 1)
    assert "paper-cells-tally" not in top
    assert "counts-row-note" not in top
    assert "Claims (theorems/tables):" in top

    _, card = cards.split(f'data-paper-id="{escape(paper.display_id)}">', 1)
    card, _ = card.split("</article>", 1)
    scorecard = render.render_paper_scorecard_page(dataset, paper, base="../../../../")
    note = (
        f"published bounds across {len(paper.supported_cells)} cells "
        "(lower and upper counted separately; a table claim is certified only when every entry is)"
    )
    pill = f'{paper.bound_counts["certified"]}/{paper.bound_counts["total"]} paper-bound occurrences certified'
    claims_block_start = '<div class="paper-claims"><span class="counts-row-label">Claims:</span>'
    bounds_label = "Individual [[n, k]] bounds:"

    for name, page in (("index card", card), ("scorecard", scorecard)):
        tally = re.search(TALLY_ROW, page, re.S)
        assert tally is not None, f"{name} is missing the cell tally row"
        assert '<span class="counts-row-label">Cells (chip colors):</span>' in tally[1]
        assert page.index(claims_block_start) < tally.start() < page.index(bounds_label)
        bounds_row = page.split(bounds_label, 1)[1].split("</div>", 1)[0]
        note_html = f'<span class="counts-row-note">{note}</span>'
        assert pill in bounds_row
        assert note_html in bounds_row
        assert bounds_row.index(pill) < bounds_row.index(note_html)

        chip_counts = Counter(re.findall(CHIP_SWATCH, page))
        tally_counts = Counter()
        for swatch, count in re.findall(TALLY_ENTRY, tally[1]):
            tally_counts[swatch] += int(count)
        assert chip_counts
        assert tally_counts == chip_counts


def test_paper_cell_tally_matches_registry_chips_and_preserves_bound_counts(
    dataset: SiteDataset, paper: PaperBundle,
) -> None:
    per_claim = [compute_claim_bound_progress(claim, dataset.cells_by_id) for claim in paper.claims]
    assert paper.bound_counts["total"] == sum(counts["total"] for counts in per_claim)
    assert paper.bound_counts["certified"] == sum(counts["certified"] for counts in per_claim)

    swatches = [render._cell_chip_fill(dataset, cid)[0] for cid in paper.supported_cells]
    tally = render._paper_cell_tally(dataset, paper)
    assert sum(count for _, _, count in tally) == 475
    assert Counter({swatch: count for swatch, _, count in tally}) == Counter(filter(None, swatches))


def test_paper_cell_tally_escapes_legend_labels(
    dataset: SiteDataset, paper: PaperBundle, monkeypatch: pytest.MonkeyPatch,
) -> None:
    label = 'Gap <2 & "uncertain">'
    monkeypatch.setattr(render, "_cell_chip_fill", lambda *_: ("cell-gap-1", label, label))
    paper = replace(paper, supported_cells=paper.supported_cells[:1], claims=())
    index = render.render_papers_index_page(replace(dataset, papers=(paper,)), base="../")

    tally = re.search(TALLY_ROW, index, re.S)
    assert tally is not None, "index card is missing the cell tally row"
    assert f'</span>1 {escape(label)}</span>' in tally[1]
    assert label not in tally[1]


@pytest.mark.parametrize(
    ("n_cells", "cell_count"),
    [(1, "1 cell"), (2, "2 cells")],
    ids=["singular", "plural"],
)
@pytest.mark.parametrize(
    ("scored", "suffix"),
    [
        (True, " (lower and upper counted separately; a table claim is certified only when every entry is)"),
        (False, ""),
    ],
    ids=["scored", "cited"],
)
def test_published_bounds_note_pluralization(n_cells: int, cell_count: str, scored: bool, suffix: str) -> None:
    assert render._published_bounds_note(n_cells, scored=scored) == f"published bounds across {cell_count}{suffix}"


def test_paper_counts_rows_omit_bounds_row_and_note_without_pill() -> None:
    note = "published bounds across 1 cell"
    rows = render._render_paper_counts_rows(
        claims_pills_html='<span class="pill">1 certified</span>',
        bounds_pill_html="",
        cells_tally_html='<span class="status-key">1 Gap 1</span>',
        bounds_note=note,
    )

    assert "Claims (theorems/tables):" in rows
    assert "Cells (chip colors):" in rows
    assert rows.count('<div class="paper-counts-row') == 2
    assert "Individual [[n, k]] bounds:" not in rows
    assert "counts-row-note" not in rows
    assert note not in rows


@pytest.mark.parametrize("view", ["index-card", "scorecard"])
def test_one_cell_scored_paper_uses_singular_bounds_note(
    dataset: SiteDataset, paper: PaperBundle, view: str,
) -> None:
    paper = replace(
        paper,
        supported_cells=paper.supported_cells[:1],
        claims=(),
        bound_counts={"total": 1, "certified": 1},
    )
    if view == "index-card":
        index = render.render_papers_index_page(replace(dataset, papers=(paper,)), base="../")
        _, card = index.split(f'data-paper-id="{escape(paper.display_id)}">', 1)
        page, _ = card.split("</article>", 1)
    else:
        page = render.render_paper_scorecard_page(dataset, paper, base="../../../../")

    assert "Supports 1 cell:" in page
    assert "1 cells" not in page
    assert (
        '<span class="counts-row-note">published bounds across 1 cell '
        '(lower and upper counted separately; a table claim is certified only when every entry is)</span>'
    ) in page
