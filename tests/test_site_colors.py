"""Regression tests for CertBounds grid, legend, and quick-jump colors."""

from __future__ import annotations

from collections import Counter
from dataclasses import FrozenInstanceError, replace
from html import unescape
from html.parser import HTMLParser
from itertools import product
import re

import pytest

from certbounds.site.data import grid_fill, load_site_dataset
from certbounds.site.left_to_certify import BestBound, SlotProblem
from certbounds.site.render import render_grid_page
from test_site import EXPECTED_GRID_SLOTS_PER_Q, REPO_ROOT, _load_json, build_site


EXACT = ("cell-closed cell-exact", "cell-closed", "Exact, machine-checked (L2/L3)")
LITERATURE = ("cell-closed-literature",) * 2 + ("Closed in literature only, needs result",)
COMPUTED = ("cell-closed-computed",) * 2 + ("Closed (computed), needs result",)
ACCENT = ("side-accent-swatch", "Dark green bar and bold: side is machine-checked (L2/L3)")
GAPS = {
    1: ("cell-gap cell-gap-1", "cell-gap-1", "Gap 1"),
    2: ("cell-gap cell-gap-2", "cell-gap-2", "Gap 2"),
    3: ("cell-gap cell-gap-3-4", "cell-gap-3-4", "Gap 3-4"),
    4: ("cell-gap cell-gap-3-4", "cell-gap-3-4", "Gap 3-4"),
    5: ("cell-gap cell-gap-5plus", "cell-gap-5plus", "Gap 5+"),
}
STATUS_FALLBACKS = {
    "exact_certified": ("cell-exact", "Exact L2/L3"),
    "certified": ("cell-open", "Certified L2/L3"),
    "runnable_unchecked": ("cell-runnable", "Runnable, not yet checked"),
    "closed_literature_needs_result": ("cell-closed-literature", "Closed in literature, needs result"),
    "closed_computed_needs_result": ("cell-closed-computed", "Closed (computed), needs result"),
    "open_gap": ("cell-gap", "Open, gap >= 1"),
    "open_nothing_known": ("cell-unknown", "Open, nothing known"),
    "open_upper_unknown": ("cell-upper-unknown", "Open, upper unknown"),
}
SIDE_CLASSES = {"certified": "side-chk", "literature": "side-lit", "computed": "side-cmp", "": ""}
FIELDS = ("classes", "swatch", "label", "lower_class", "upper_class")

# The test oracle reads displayed inputs only. It does not call the classifier or renderer.
FILL_RULES = {}
for status, (fallback_class, fallback_label) in STATUS_FALLBACKS.items():
    for lower, upper in product(("certified", "literature", "computed"), repeat=2):
        if status == "exact_certified" and (lower, upper) == ("certified", "certified"):
            closed = EXACT
        elif status == "closed_literature_needs_result":
            closed = LITERATURE
        else:
            # Every other closed slot is pale and dotted (never dark green) with its status label.
            closed = ("cell-closed-computed", "cell-closed-computed", fallback_label)
        FILL_RULES[0, lower, upper, status] = closed
        FILL_RULES[-1, lower, upper, status] = ("cell-unknown", "cell-unknown", fallback_label)
        for gap, expected in GAPS.items():
            FILL_RULES[gap, lower, upper, status] = expected
    for lower in SIDE_CLASSES:
        FILL_RULES[None, lower, "", status] = (fallback_class, fallback_class, fallback_label)


def _expected_fill(gap, lower, upper, status):
    bucket = min(gap, 5) if gap is not None and gap >= 0 else gap
    return (*FILL_RULES[bucket, lower, upper, status], SIDE_CLASSES[lower], SIDE_CLASSES[upper])


def _slot(gap, lower, upper, status):
    return SlotProblem(
        "q4-n20-k2", 4, 20, 2, status,
        BestBound(2, lower, "test lower") if lower else None,
        BestBound(2 + gap, upper, "test upper") if upper else None,
        (), "test slot",
    )


def _assert_fill(gap, lower, upper, status):
    expected = _expected_fill(gap, lower, upper, status)
    fill = grid_fill(_slot(gap, lower, upper, status))
    case = (gap, lower, upper, status)
    assert (fill.classes, fill.swatch, fill.label) == expected[:3], case
    assert (fill.lower_class, fill.upper_class) == expected[3:], case
    if status != "exact_certified":
        assert "cell-exact" not in fill.classes.split(), case
    if gap is not None and gap >= 1:
        assert not any(css.startswith("cell-closed") for css in (fill.classes + " " + fill.swatch).split()), case


@pytest.mark.parametrize(("status", "lower", "upper"), [
    ("exact_certified", "certified", "certified"),
    ("exact_certified", "certified", "literature"),
    ("closed_literature_needs_result", "certified", "literature"),
    ("closed_literature_needs_result", "literature", "certified"),
    ("closed_literature_needs_result", "literature", "literature"),
    ("closed_literature_needs_result", "literature", "computed"),
    ("closed_literature_needs_result", "computed", "literature"),
    ("closed_computed_needs_result", "computed", "certified"),
    ("closed_computed_needs_result", "certified", "computed"),
    ("closed_computed_needs_result", "computed", "computed"),
    ("certified", "certified", "certified"),
    ("runnable_unchecked", "computed", "computed"),
    ("open_gap", "computed", "computed"),
    ("open_nothing_known", "computed", "computed"),
    ("open_upper_unknown", "computed", "computed"),
])
def test_grid_fill_closed(status, lower, upper):
    _assert_fill(0, lower, upper, status)


@pytest.mark.parametrize("gap", [1, 2, 3, 4, 5, 8])
@pytest.mark.parametrize(("status", "lower", "upper"), [
    ("certified", "certified", "literature"),
    ("certified", "literature", "certified"),
    ("certified", "computed", "certified"),
    ("certified", "certified", "computed"),
    ("open_gap", "literature", "literature"),
    ("certified", "certified", "certified"),
    ("open_gap", "literature", "computed"),
    ("open_gap", "computed", "literature"),
    ("open_gap", "computed", "computed"),
    ("runnable_unchecked", "computed", "computed"),
])
def test_grid_fill_open(gap, status, lower, upper):
    _assert_fill(gap, lower, upper, status)


@pytest.mark.parametrize(("status", "lower"), [
    ("open_nothing_known", "computed"),
    ("open_nothing_known", ""),
    ("open_upper_unknown", "literature"),
    ("runnable_unchecked", "computed"),
    ("certified", "certified"),
])
def test_grid_fill_unknown_upper(status, lower):
    _assert_fill(None, lower, "", status)


def test_grid_fill_is_frozen():
    fill = grid_fill(_slot(0, "certified", "certified", "exact_certified"))
    with pytest.raises(FrozenInstanceError):
        fill.classes = "cell-gap"


STYLESHEET = REPO_ROOT / "site/assets/style.css"
GAP_TOKENS = {"cell-gap-1": 1, "cell-gap-2": 2, "cell-gap-3-4": 3, "cell-gap-5plus": 5}
PALETTE_PAIRS = (("green-chk-bg", "green-chk-fg"), ("green-pale-bg", "green-pale-fg"),
                 ("mint-chip-bg", "mint-chip-fg"))


def _declarations(body):
    return dict(tuple(part.strip() for part in declaration.split(":", 1))
                for declaration in body.split(";") if ":" in declaration)


@pytest.fixture(scope="module")
def css():
    source = re.sub(r"/\*.*?\*/", "", STYLESHEET.read_text(encoding="utf-8"), flags=re.S)
    dark = re.search(r"@media\s*\(prefers-color-scheme:\s*dark\)\s*\{\s*:root\s*\{([^{}]*)\}\s*\}", source)
    assert dark is not None, "missing dark :root properties"
    rules = {}
    for selectors, body in re.findall(r"([^{}]+)\{([^{}]*)\}", source[:dark.start()] + source[dark.end():]):
        for selector in selectors.split(","):
            rules.setdefault(" ".join(selector.split()), {}).update(_declarations(body))
    return rules, {"light": rules[":root"], "dark": _declarations(dark[1])}


def _luminance(color):
    assert re.fullmatch(r"#[0-9a-f]{6}", color, re.I), color
    channels = [int(color[i:i + 2], 16) / 255 for i in (1, 3, 5)]
    linear = [c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4 for c in channels]
    return sum(w * c for w, c in zip((0.2126, 0.7152, 0.0722), linear))


def _contrast(color_a, color_b):
    low, high = sorted((_luminance(color_a), _luminance(color_b)))
    return (high + 0.05) / (low + 0.05)


def _var(token):
    return f"var(--{token})"


def _paint(rule, background, foreground):
    assert rule.get("background-color", rule.get("background")) == _var(background), rule
    assert rule.get("color") == _var(foreground), rule


def test_css_palette_contrast(css):
    _, themes = css
    for scheme, root in themes.items():
        required = {f"--{token}" for pair in PALETTE_PAIRS for token in pair}
        required.update({"--green-pale-outline", "--green-accent"})
        assert not (required - root.keys()), (scheme, sorted(required - root.keys()))
        for bg, fg in PALETTE_PAIRS:
            assert _contrast(root[f"--{bg}"], root[f"--{fg}"]) >= 4.5, (scheme, bg, fg)
        assert _luminance(root["--green-chk-bg"]) < _luminance(root["--green-pale-bg"]), scheme
        assert _contrast(root["--green-chk-bg"], root["--green-pale-bg"]) >= 3, scheme
        assert _luminance(root["--green-chk-fg"]) > 0.9, scheme
        assert _contrast(root["--green-accent"], root["--green-pale-bg"]) >= 3, scheme


def test_css_closed_cells_and_exact_badge(css):
    rules, _ = css
    for swatch, palette, style, edge in (
        ("cell-closed", "green-chk", "solid", "green-chk-bg"),
        ("cell-closed-literature", "green-pale", "solid", "green-pale-outline"),
        ("cell-closed-computed", "green-pale", "dotted", "green-pale-outline"),
    ):
        rule = rules[f".{swatch}"]
        _paint(rule, f"{palette}-bg", f"{palette}-fg")
        assert rule.get("border-style", " ".join(rule.get("border", "").split()[1:2])) == style
        assert _var(edge) in rule.get("border-color", rule.get("border", ""))
    badge = rules.get(".cell-exact .tier-badge", {})
    _paint(badge, "mint-chip-bg", "mint-chip-fg")
    selected = rules.get(".grid-cell.cell-selected", {})
    assert not {"background", "background-color", "color"} & selected.keys()


def test_css_chip_rules_and_legacy_state_removal(css):
    rules, _ = css
    assert not re.search(r"\.quick-chip\s*\.state-", STYLESHEET.read_text(encoding="utf-8"))
    pairs = {
        "cell-closed": ("green-chk-bg", "green-chk-fg"),
        "cell-closed-literature": ("green-pale-bg", "green-pale-fg"),
        "cell-closed-computed": ("green-pale-bg", "green-pale-fg"),
        "cell-unknown": ("lumi-bright", "lumi-ink"),
        "cell-upper-unknown": ("lumi-warn-bg", "lumi-ink"),
        "cell-runnable": ("lumi-accent-bg", "lumi-ink"),
        "cell-open": ("lumi-dim", "lumi-ink"),
        **{swatch: (f"gap-{size}-bg", f"gap-{size}-fg") for swatch, size in GAP_TOKENS.items()},
    }
    for swatch, (bg, fg) in pairs.items():
        _paint(rules.get(f".quick-chip.{swatch}", {}), bg, fg)
        _paint(rules.get(f".paper-cell-chip.{swatch}", {}), bg, fg)
        _paint(rules.get(f".cell-badge.{swatch}", {}), bg, fg)


def test_css_side_treatments_and_gap_contrast(css):
    rules, themes = css
    surfaces = ("cell-gap", "cell-closed-literature", "cell-closed-computed")
    for surface in surfaces:
        assert rules[f".{surface}"].get("--side-accent") == _var("green-accent"), surface
        checked = rules.get(f".{surface} .side-chk", {})
        assert checked.get("border-left") == "3px solid var(--side-accent)", surface
        assert checked.get("font-weight") in {"700", "bold"}, surface
        assert checked.get("color", "inherit") == "inherit", surface
    for side in ("side-lit", "side-cmp"):
        rule = rules.get(f".{side}", {})
        assert rule.get("font-weight") in {"400", "normal"}, side
        assert rule.get("color") == "inherit", side
        assert not {"border", "border-left", "border-left-width"} & rule.keys(), side
    assert "border-left" not in rules.get(".side-chk", {})
    for swatch in (*surfaces, *GAP_TOKENS, "cell-closed", "cell-exact", "grid-cell.cell-selected"):
        legacy_upper = rules.get(f".{swatch} .cell-upper", {})
        assert not {"color", "font-weight"} & legacy_upper.keys(), swatch
    for scheme, root in themes.items():
        for swatch, size in GAP_TOKENS.items():
            rule = rules[f".{swatch}"]
            _paint(rule, f"gap-{size}-bg", f"gap-{size}-fg")
            accent = rule.get("--side-accent", rules[".cell-gap"]["--side-accent"])
            token = re.fullmatch(r"var\((--[\w-]+)\)", accent)
            assert token and token[1] in root, (scheme, swatch, accent)
            bg, fg = root[f"--gap-{size}-bg"], root[f"--gap-{size}-fg"]
            assert _contrast(bg, root[token[1]]) >= 3, (scheme, swatch, "accent")
            assert _contrast(bg, fg) >= 4.5, (scheme, swatch, "text")
    accent_rule = rules.get(".status-swatch.side-accent-swatch", {})
    assert accent_rule.get("border-left") == "3px solid var(--green-accent)"
    assert accent_rule.get("background-color", accent_rule.get("background")) == _var("green-pale-bg")


class _GridMarkup(HTMLParser):
    def __init__(self, source):
        super().__init__()
        self.cells = {}
        self.chips = {}
        self.spans = {}
        self._cell = None
        self.feed(source)

    def handle_starttag(self, tag, attributes):
        attrs = dict(attributes)
        classes = attrs.get("class", "").split()
        if tag == "a" and "grid-cell" in classes:
            self._cell = attrs["data-cell-id"]
            assert self._cell not in self.cells
            self.cells[self._cell] = attrs
            self.spans[self._cell] = {}
        elif tag == "a" and "quick-chip" in classes:
            cell_id = attrs["data-cell-id"]
            assert cell_id not in self.chips
            self.chips[cell_id] = classes
        elif tag == "span" and self._cell and classes:
            for name in ("cell-lower", "cell-upper", "tier-badge"):
                if name in classes:
                    assert name not in self.spans[self._cell], (self._cell, name)
                    self.spans[self._cell][name] = set(classes)

    def handle_endtag(self, tag):
        if tag == "a":
            self._cell = None


@pytest.fixture(scope="module")
def built_site(built_repo_site):
    return built_repo_site


@pytest.fixture(scope="module")
def grids(built_site):
    pages = {q: (built_site / f"q{q}/index.html").read_text(encoding="utf-8") for q in (2, 3, 4)}
    return {q: (source, _GridMarkup(source)) for q, source in pages.items()}


def test_built_closed_examples_have_matching_chips(grids, site_dataset):
    for q, cases in (
        (3, {"q3-n10-k2": EXACT, "q3-n11-k2": LITERATURE, "q3-n15-k0": LITERATURE}),
        (4, {"q4-n9-k4": EXACT, "q4-n9-k5": EXACT, "q4-n10-k5": EXACT}),
    ):
        _, page = grids[q]
        for cell_id, (classes, swatch, _) in cases.items():
            assert page.cells[cell_id]["class"] == f"grid-cell {classes}", cell_id
            assert page.chips.get(cell_id) == ["quick-chip", swatch], cell_id
            if classes == EXACT[0]:
                tier = page.cells[cell_id]["data-trust-level"]
                assert tier in {"L2", "L3"}, cell_id
                assert page.spans[cell_id]["tier-badge"] == {"tier-badge", f"tier-{tier}"}, cell_id
    assert grids[4][1].cells["q4-n10-k5"]["data-trust-level"] == "L2"
    # Also exercise closed_computed_needs_result chip + cell class on a synthetic slot override.
    dataset = site_dataset
    orig = dataset.left_to_certify["q4-n10-k5"]
    syn_slot = replace(
        orig,
        problem_status="closed_computed_needs_result",
        d_lower=BestBound(3, "computed", "propagation lengthening from q4-n9-k5"),
    )
    syn_page = _GridMarkup(
        render_grid_page(replace(dataset, left_to_certify={**dataset.left_to_certify, "q4-n10-k5": syn_slot}), 4, base="../")
    )
    assert syn_page.cells["q4-n10-k5"]["class"] == f"grid-cell {COMPUTED[0]}"
    assert syn_page.chips.get("q4-n10-k5") == ["quick-chip", COMPUTED[1]]


def _assert_open_markup(source, page, cell_id, classes, lower_class, upper_class, upper_marker):
    assert page.cells[cell_id]["class"] == f"grid-cell {classes}", cell_id
    assert page.spans[cell_id]["cell-lower"] == {"cell-lower", lower_class}, cell_id
    assert page.spans[cell_id]["cell-upper"] == {"cell-upper", upper_class}, cell_id
    cell = re.search(rf'<a\b[^>]*data-cell-id="{re.escape(cell_id)}"[^>]*>.*?</a>', source, re.S)
    assert cell is not None, cell_id
    upper = re.search(r'<span class="[^\"]*\bcell-upper\b[^\"]*">(.*?)</span>', cell[0])
    assert upper is not None, cell_id
    assert re.findall(r"<sup>(.*?)</sup>", upper[1]) == upper_marker, cell_id


def test_built_open_sides_keep_their_displayed_kind(grids, site_dataset):
    source, page = grids[4]
    # The checked circulant now matches the literature lower bound. Keep both
    # the live case and the old literature-only display under test.
    _assert_open_markup(source, page, "q4-n17-k0", "cell-gap cell-gap-1", "side-chk", "side-chk", [])
    assert page.cells["q4-n17-k0"]["data-trust-level"] == "L2"
    original = site_dataset.left_to_certify["q4-n17-k0"]
    cited = replace(original, d_lower=BestBound(8, "literature", "original paper"))
    slots = {**site_dataset.left_to_certify, "q4-n17-k0": cited}
    html = render_grid_page(replace(site_dataset, left_to_certify=slots), 4, base="../")
    parsed = _GridMarkup(html)
    _assert_open_markup(html, parsed, "q4-n17-k0", "cell-gap cell-gap-1", "side-lit", "side-chk", [])
    assert parsed.cells["q4-n17-k0"]["data-trust-level"] == "L0"
    _assert_open_markup(source, page, "q4-n30-k3", "cell-gap cell-gap-5plus", "side-chk", "side-chk", [])
    source, page = grids[3]
    # q3-n13-k3 now carries an L2 general LP Farkas upper 5 alongside its L2 lower 4; exercise
    # checked lower / literature upper gap-1 markup on a synthetic slot override as well.
    _assert_open_markup(source, page, "q3-n13-k3", "cell-gap cell-gap-1", "side-chk", "side-chk", [])
    dataset = site_dataset
    orig = dataset.left_to_certify["q3-n13-k3"]
    syn_slot = replace(orig, d_upper=BestBound(orig.d_upper.value, "literature", "original paper"))
    syn_src = render_grid_page(replace(dataset, left_to_certify={**dataset.left_to_certify, "q3-n13-k3": syn_slot}), 3, base="../")
    _assert_open_markup(syn_src, _GridMarkup(syn_src), "q3-n13-k3", "cell-gap cell-gap-1", "side-chk", "side-lit", ["lit"])


def test_rendered_computed_upper_is_neutral_next_to_checked_lower(site_dataset):
    # The committed q4-n30-k3 upper is L3. Exercise a computed upper on a temporary dataset instead.
    # Literature import (/tmp/cblit/CONTRACT.md): q4-n17-k0 now has a literature lower 8, so the
    # checked-lower case moved to q4-n30-k3 (certified lower and upper, gap 9).
    cell_id = "q4-n30-k3"
    dataset = site_dataset
    original = dataset.left_to_certify[cell_id]
    assert original.d_lower.kind == "certified" and original.d_upper.value - original.d_lower.value >= 5
    slot = replace(original, d_upper=BestBound(original.d_upper.value, "computed", "test upper"))
    source = render_grid_page(replace(dataset, left_to_certify={**dataset.left_to_certify, cell_id: slot}), 4, base="../")
    _assert_open_markup(source, _GridMarkup(source), cell_id, "cell-gap cell-gap-5plus", "side-chk", "side-cmp", ["c"])


def test_q3_legend_lists_the_full_numerical_key_and_accent(grids):
    legend = grids[3][0].split('aria-label="Grid legend"', 1)[1].split("</div>", 1)[0]
    entries = re.findall(
        r'<span class="status-key">\s*<span class="status-swatch ([^"]+)"[^>]*></span>\s*([^<]+)</span>', legend,
    )
    expected = [(swatch, label) for _, swatch, label in (EXACT, LITERATURE, COMPUTED)]
    expected.extend((GAPS[gap][1], GAPS[gap][2]) for gap in (1, 2, 3, 5))
    expected.append(ACCENT)
    found = [(swatch, unescape(label).strip()) for swatch, label in entries]
    assert found[:len(expected) - 1] == expected[:-1]  # canonical numerical key, in order
    assert found[-1] == ACCENT  # the accent entry is always last; observed extras may sit between


@pytest.mark.parametrize("q", [2, 3, 4])
def test_every_grid_slot_and_feed_entry_follows_the_color_table(built_site, grids, q):
    _, page = grids[q]
    entries = _load_json(built_site / "api" / f"grid-q{q}.json")["cells"]
    by_id = {entry["cell_id"]: entry for entry in entries}
    assert len(entries) == len(by_id) == len(page.cells) == EXPECTED_GRID_SLOTS_PER_Q
    assert by_id.keys() == page.cells.keys()
    expected_swatches = {}
    for cell_id, attrs in page.cells.items():
        entry = by_id[cell_id]
        gap = int(attrs["data-gap-size"]) if attrs["data-gap-size"] else None
        status = attrs["data-problem-status"]
        assert {"data-lower-kind", "data-upper-kind"} <= attrs.keys(), cell_id
        lower, upper = attrs["data-lower-kind"], attrs["data-upper-kind"]
        assert (gap, status) == (entry["gap_size"], entry["problem_status"]), cell_id
        bounds = entry["best_bounds"]
        assert (lower, upper) == tuple((bounds[key] or {}).get("kind", "") for key in ("d_lower", "d_upper")), cell_id
        expected = _expected_fill(gap, lower, upper, status)
        expected_swatches[cell_id] = expected[1]
        assert attrs["class"] == f"grid-cell {expected[0]}", cell_id
        assert entry["grid_fill"] == dict(zip(FIELDS, expected)), cell_id
        for side, side_class in zip(("cell-lower", "cell-upper"), expected[3:]):
            assert page.spans[cell_id][side] == ({side, side_class} if side_class else {side}), (cell_id, side)
    for cell_id, classes in page.chips.items():
        assert classes == ["quick-chip", expected_swatches[cell_id]], cell_id


def test_no_legacy_chip_classes_or_client_color_assignment(built_site, grids):
    home = _GridMarkup((built_site / "index.html").read_text(encoding="utf-8"))
    for page in (home, *(parsed for _, parsed in grids.values())):
        for cell_id, classes in page.chips.items():
            assert not any(cls.startswith("state-") for cls in classes), cell_id
    script = (REPO_ROOT / "site/assets/app.js").read_text(encoding="utf-8")
    assert not re.search(r"\.style\s*\.\s*(?:background\w*|color)\b", script)
    assert not re.search(r"\.style\s*\[\s*['\"](?:background[\w-]*|color)['\"]", script)
    assert not re.search(r"\.style\.setProperty\(\s*['\"](?:background[\w-]*|color)['\"]", script)


def test_inverted_interval_never_gets_the_exact_fill():
    fill = grid_fill(_slot(-1, "certified", "certified", "exact_certified"))
    assert "cell-exact" not in fill.classes.split()
    assert fill.swatch != "cell-closed"


def test_legend_key_is_generated_by_grid_fill_in_the_hardcoded_order():
    from certbounds.site.data import grid_legend_key
    assert grid_legend_key() == [
        ("cell-closed", "Exact, machine-checked (L2/L3)"),
        ("cell-closed-literature", "Closed in literature only, needs result"),
        ("cell-closed-computed", "Closed (computed), needs result"),
        ("cell-gap-1", "Gap 1"), ("cell-gap-2", "Gap 2"), ("cell-gap-3-4", "Gap 3-4"), ("cell-gap-5plus", "Gap 5+"),
    ]


def test_css_selected_cell_ring_is_outside_and_two_tone(css):
    rules, themes = css
    ring = rules[".grid-cell.cell-selected"]
    assert ring["outline"] == "2px solid var(--lumi-ink)", ring
    assert ring["outline-offset"] == "2px", ring
    assert ring["box-shadow"] == "0 0 0 2px var(--lumi-bright)", ring
    assert not {"background", "background-color", "color", "border", "border-style"} & ring.keys(), ring
    for scheme, root in themes.items():
        ink = root.get("--lumi-ink", themes["light"]["--lumi-ink"])
        bright = root.get("--lumi-bright", themes["light"]["--lumi-bright"])
        assert _contrast(ink, bright) >= 3, scheme


def test_legend_key_comes_through_grid_fill(monkeypatch):
    import certbounds.site.data as data
    from certbounds.site.data import GridFill, grid_legend_key
    monkeypatch.setattr(data, "grid_fill", lambda problem: GridFill("c", "sentinel-swatch", "sentinel-label", "", ""))
    assert grid_legend_key() == [("sentinel-swatch", "sentinel-label")] * 7


def test_rendered_legend_uses_the_generated_key(monkeypatch, site_dataset):
    import certbounds.site.render as render
    dataset = site_dataset
    monkeypatch.setattr(render, "grid_legend_key", lambda: [("cell-gap-1", "SENTINEL LEGEND LABEL")])
    source = render_grid_page(dataset, 4, base="../")
    legend = source.split('aria-label="Grid legend"', 1)[1].split('class="stats-strip"', 1)[0]
    assert "SENTINEL LEGEND LABEL" in legend
    assert "Exact, machine-checked (L2/L3)" not in legend.split("SENTINEL LEGEND LABEL", 1)[0]


def test_css_focus_visible_cue_survives_on_selected_cells(css):
    rules, _ = css
    assert rules[".grid-cell:focus-visible"]["outline"] == "3px solid var(--lumi-primary)"
    selected = rules[".grid-cell.cell-selected:focus-visible"]
    assert selected["outline"] == "4px double var(--lumi-ink)"
    assert selected["outline"] != rules[".grid-cell.cell-selected"]["outline"]
    assert rules['.qec-grid td[data-k="0"]']["padding-left"] == "8px"


@pytest.mark.parametrize("status", sorted(STATUS_FALLBACKS))
def test_inverted_interval_is_neutral_for_every_status(status):
    fill = grid_fill(_slot(-1, "certified", "certified", status))
    assert (fill.classes, fill.swatch) == ("cell-unknown", "cell-unknown")


@pytest.mark.parametrize("status", ["certified", "runnable_unchecked", "open_gap"])
def test_other_gap_zero_statuses_are_pale_never_dark_green(status):
    fill = grid_fill(_slot(0, "certified", "certified", status))
    assert (fill.classes, fill.swatch, fill.label) == (
        "cell-closed-computed", "cell-closed-computed", STATUS_FALLBACKS[status][1])
