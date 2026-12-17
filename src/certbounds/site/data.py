"""Data loading, honesty-preserving cell classification, and JSON feed builders for CertBounds."""

from __future__ import annotations

import copy
import csv
from dataclasses import asdict, dataclass, field, replace
import io
from pathlib import Path
import re
import subprocess
from typing import Any, Mapping, NotRequired, Sequence, TypedDict

from certbounds.schemas import load_structured_file
from certbounds.semantics import find_discharging_cell_bound, is_subfamily_of
from certbounds.paper_paths import paper_storage_key
from certbounds.site.citations import bibliography_source, collect_citations, normalize_identifier
from certbounds.site.config import DEFAULT_REPO_URL
from certbounds.site.left_to_certify import BestBound, PROBLEM_STATUS_CLASSES, PROBLEM_STATUS_LABELS, SlotProblem, compute_left_to_certify, status_counts

SCHEMA_VERSION = "1.2"
V1_Q_VALUES: tuple[int, ...] = (2, 3, 4, 5, 7, 8, 9)
DEFERRED_Q_VALUES: tuple[int, ...] = (11, 13, 16)
V1_N_MIN = 1
V1_N_MAX = 30

CERTIFIED_TRUST_LEVELS = frozenset({"L2", "L3"})
CLAIM_STATUSES: tuple[str, ...] = (
    "certified",
    "reproduced",
    "literature-cited",
    "could-not-reproduce",
)
CLAIM_DISPLAY_RANK: dict[str, int] = {
    "certified": 0,
    "reproduced": 1,
    "could-not-reproduce": 2,
    "literature-cited": 3,
}

def public_record(record: Any) -> Any:
    """Return a copy of a cell record for public feeds with CodeTables provenance removed.

    CodeTables is an internal import source only; the public site cites original papers.
    Claimed bounds keep their values; only codetables_url sources and codetables_import
    source_type labels are dropped (the label becomes ``imported_baseline``).
    """
    if record is None:
        return None
    rec = copy.deepcopy(record)

    def walk(o: Any) -> None:
        if isinstance(o, dict):
            if isinstance(o.get("sources"), list):
                o["sources"] = [x for x in o["sources"]
                                if not (isinstance(x, dict) and "codetables_url" in x)]
            for v in o.values():
                walk(v)
        elif isinstance(o, list):
            for v in o:
                walk(v)

    def scrub(o: Any) -> Any:
        if isinstance(o, dict):
            return {k: scrub(v) for k, v in o.items()}
        if isinstance(o, list):
            return [scrub(v) for v in o]
        if isinstance(o, str) and ("codetables" in o.lower() or "grassl" in o.lower()):
            return public_text(o)
        return o

    rec = scrub(rec)
    walk(rec)
    return rec


def public_grid_record(record: Any) -> Any:
    """Public cell record for the per-q records feed, without history.

    History is still on the cell page and in other feeds. Records were moved out of
    /api/grid-q{q}.json (protocol §1.1 40 KB gzipped cap) into /api/records-q{q}.json.
    """
    rec = public_record(record)
    if isinstance(rec, dict):
        rec.pop("history", None)
    return rec


_PUBLIC_TEXT_RULES = (
    # Catalog-credit phrases first: they may embed a CodeTables.de reference that the
    # rules below would otherwise consume. Author names on their own are kept.
    (re.compile(r"(?:Markus\s+)?Grassl(?:['\u2019]s)?,?\s+(?=CodeTables\.de)", re.I), ""),
    (re.compile(r"(?:Markus\s+)?Grassl(?:['\u2019]s)?\s+(?:code\s*)?tables?\b", re.I), "imported baseline"),
    (re.compile(r"Quantum Singleton / CodeTables\.de \?q=\d+ ", re.I), "Quantum Singleton "),
    (re.compile(r"CodeTables\.de \?q=\d+ baseline ", re.I), "imported baseline "),
    (re.compile(r"CodeTables\.de baseline ", re.I), "imported baseline "),
    (re.compile(r"CodeTables\.de \?q=\d+ entry", re.I), "imported baseline entry"),
    (re.compile(r"CodeTables\.de entry", re.I), "imported baseline entry"),
    (re.compile(r"CodeTables\.de", re.I), "imported baseline"),
)


def public_text(text: str) -> str:
    """Public wording for free-text fields: name no CodeTables/Grassl source."""
    for pat, rep in _PUBLIC_TEXT_RULES:
        text = pat.sub(rep, text)
    return re.sub(r"[ \t]{2,}", " ", text)


def local_system_word(q: int | None, *, plural: bool = False) -> str:
    """Common name for a q-dimensional local system: qubit at q = 2, qudit otherwise."""
    if q == 2:
        return "qubits" if plural else "qubit"
    return "qudits" if plural else "qudit"


def public_proves_text(text: str, q: int | None = None) -> str:
    """Public 'Proves:' wording, using qubit/qubits when the record is for q = 2."""
    text = public_text(text)
    if q == 2:
        text = re.sub(r"\bQudits\b", "Qubits", text)
        text = re.sub(r"\bqudits\b", "qubits", text)
        text = re.sub(r"\bQudit\b", "Qubit", text)
        text = re.sub(r"\bqudit\b", "qubit", text)
    return text


_CELL_ID_RE = re.compile(r"^q([2-9]|[1-9][0-9]+)-n([1-9][0-9]*)-k(0|[1-9][0-9]*)$")


def codetables_cell_url(q: int, n: int, k: int) -> str:
    """Return the per-cell CodeTables.de deep link for [[n, k]]_q (parameterized by q^2)."""
    return f"https://www.codetables.de/QECC.php?q={q * q}&n={n}&k={k}"


def parse_cell_id(cell_id: str) -> tuple[int, int, int] | None:
    """Parse canonical cell_id 'q<q>-n<n>-k<k>' into (q, n, k)."""
    m = _CELL_ID_RE.fullmatch(cell_id)
    if not m:
        return None
    return int(m.group(1)), int(m.group(2)), int(m.group(3))


def cell_yaml_relpath(q: int, n: int, k: int) -> str:
    """Return canonical zero-padded cell YAML path relative to repo root."""
    return f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"


def cell_pretty_relpath(q: int, n: int, k: int) -> str:
    """Return human-readable cell HTML path relative to site root (unpadded integers)."""
    return f"q{q}/n{n}/k{k}/index.html"


def cell_pretty_url_path(q: int, n: int, k: int) -> str:
    """Return canonical root-relative pretty URL path for a cell, e.g. '/q4/n11/k3/'."""
    return f"/q{q}/n{n}/k{k}/"


def cell_legacy_relpath(cell_id: str) -> str:
    """Return legacy cell HTML path relative to site root."""
    return f"cells/{cell_id}/index.html"


def cell_legacy_url_path(cell_id: str) -> str:
    """Return legacy root-relative cell HTML path, e.g. '/cells/q4-n11-k3/index.html'."""
    return f"/cells/{cell_id}/index.html"


def format_bound_range(d_lower: int | None, d_upper: int | None) -> str:
    """Format a [d_lower, d_upper] interval matching the CertBounds grid mockup."""
    if d_lower is None and d_upper is None:
        return ""
    if d_lower is not None and d_upper is not None:
        return str(d_lower) if d_lower == d_upper else f"{d_lower}-{d_upper}"
    if d_lower is not None:
        return f"{d_lower}--"
    assert d_upper is not None
    return f"--{d_upper}"


def format_certified_display(
    d_lower: int | None,
    d_upper: int | None,
    d_lower_trust: str | None,
    d_upper_trust: str | None,
) -> tuple[str, bool, str | None]:
    """Return (display_text, is_exact_certified, exact_trust_level).

    Strictly honors the CertBounds honesty invariant: only bounds explicitly
    carrying L2 or L3 certificates count as certified, and exact status requires
    both d_lower and d_upper to be certified (L2/L3) with equal values.
    """
    dl_ok = d_lower is not None and d_lower_trust in CERTIFIED_TRUST_LEVELS
    du_ok = d_upper is not None and d_upper_trust in CERTIFIED_TRUST_LEVELS
    dl_val = d_lower if dl_ok else None
    du_val = d_upper if du_ok else None

    if dl_val is not None and du_val is not None:
        if dl_val == du_val:
            exact_trust = "L3" if (d_lower_trust == "L3" and d_upper_trust == "L3") else "L2"
            return f"{dl_val} {exact_trust}", True, exact_trust
        return f"{dl_val}-{du_val}", False, None
    if dl_val is not None:
        return f"{dl_val}-- {d_lower_trust}", False, None
    if du_val is not None:
        return f"--{du_val} {d_upper_trust}", False, None
    return "", False, None


@dataclass(frozen=True)
class CellSummary:
    """Honesty-checked summary of a single (q, n, k) cell slot."""

    cell_id: str
    q: int
    n: int
    k: int
    has_record: bool
    state: str  # "empty" | "open" | "gap" | "exact"
    claimed_d_lower: int | None
    claimed_d_upper: int | None
    claimed_d_lower_trust: str | None
    claimed_d_upper_trust: str | None
    certified_d_lower: int | None
    certified_d_upper: int | None
    certified_d_lower_trust: str | None
    certified_d_upper_trust: str | None
    display_claimed: str
    display_certified: str
    is_exact_certified: bool
    exact_trust_level: str | None
    has_any_certified: bool
    has_gap: bool
    gap_sides: tuple[str, ...]
    has_codetables_import: bool
    codetables_url: str
    record: dict[str, Any] | None


def summarize_cell(q: int, n: int, k: int, record: dict[str, Any] | None) -> CellSummary:
    """Classify a (q, n, k) cell strictly from its committed YAML record (if any)."""
    cell_id = f"q{q}-n{n}-k{k}"
    ct_url = codetables_cell_url(q, n, k)
    if record is None:
        return CellSummary(
            cell_id=cell_id,
            q=q,
            n=n,
            k=k,
            has_record=False,
            state="empty",
            claimed_d_lower=None,
            claimed_d_upper=None,
            claimed_d_lower_trust=None,
            claimed_d_upper_trust=None,
            certified_d_lower=None,
            certified_d_upper=None,
            certified_d_lower_trust=None,
            certified_d_upper_trust=None,
            display_claimed="",
            display_certified="",
            is_exact_certified=False,
            exact_trust_level=None,
            has_any_certified=False,
            has_gap=False,
            gap_sides=(),
            has_codetables_import=False,
            codetables_url=ct_url,
            record=None,
        )

    claimed = record.get("claimed") if isinstance(record.get("claimed"), dict) else {}
    certified = record.get("certified") if isinstance(record.get("certified"), dict) else {}

    cl_dl_entry = claimed.get("d_lower") if isinstance(claimed.get("d_lower"), dict) else None
    cl_du_entry = claimed.get("d_upper") if isinstance(claimed.get("d_upper"), dict) else None
    ce_dl_entry = certified.get("d_lower") if isinstance(certified.get("d_lower"), dict) else None
    ce_du_entry = certified.get("d_upper") if isinstance(certified.get("d_upper"), dict) else None

    claimed_dl = cl_dl_entry["value"] if cl_dl_entry is not None else None
    claimed_du = cl_du_entry["value"] if cl_du_entry is not None else None
    claimed_dl_trust = cl_dl_entry["trust_level"] if cl_dl_entry is not None else None
    claimed_du_trust = cl_du_entry["trust_level"] if cl_du_entry is not None else None

    # Only L2 / L3 records count as certified (fail-closed)
    cert_dl: int | None = None
    cert_dl_trust: str | None = None
    if ce_dl_entry is not None and ce_dl_entry.get("trust_level") in CERTIFIED_TRUST_LEVELS:
        cert_dl = ce_dl_entry["value"]
        cert_dl_trust = ce_dl_entry["trust_level"]

    cert_du: int | None = None
    cert_du_trust: str | None = None
    if ce_du_entry is not None and ce_du_entry.get("trust_level") in CERTIFIED_TRUST_LEVELS:
        cert_du = ce_du_entry["value"]
        cert_du_trust = ce_du_entry["trust_level"]

    display_claimed = format_bound_range(claimed_dl, claimed_du)
    display_certified, is_exact_certified, exact_trust_level = format_certified_display(
        cert_dl, cert_du, cert_dl_trust, cert_du_trust
    )

    gap_sides_list: list[str] = []
    if claimed_dl is not None and (cert_dl is None or claimed_dl > cert_dl):
        gap_sides_list.append("d_lower")
    if claimed_du is not None and (cert_du is None or claimed_du < cert_du):
        gap_sides_list.append("d_upper")
    gap_sides = tuple(gap_sides_list)
    has_gap = bool(gap_sides)

    if is_exact_certified and not has_gap:
        state = "exact"
    elif has_gap:
        state = "gap"
    else:
        state = "open"

    has_ct_import = any(
        entry is not None and entry.get("source_type") == "codetables_import"
        for entry in (cl_dl_entry, cl_du_entry)
    )

    return CellSummary(
        cell_id=cell_id,
        q=q,
        n=n,
        k=k,
        has_record=True,
        state=state,
        claimed_d_lower=claimed_dl,
        claimed_d_upper=claimed_du,
        claimed_d_lower_trust=claimed_dl_trust,
        claimed_d_upper_trust=claimed_du_trust,
        certified_d_lower=cert_dl,
        certified_d_upper=cert_du,
        certified_d_lower_trust=cert_dl_trust,
        certified_d_upper_trust=cert_du_trust,
        display_claimed=display_claimed,
        display_certified=display_certified,
        is_exact_certified=is_exact_certified,
        exact_trust_level=exact_trust_level,
        has_any_certified=(cert_dl is not None or cert_du is not None),
        has_gap=has_gap,
        gap_sides=gap_sides,
        has_codetables_import=has_ct_import,
        codetables_url=ct_url,
        record=record,
    )


TRUST_LEVELS: tuple[str, ...] = ("L0", "L1", "L2", "L3")
TRUST_RANK: dict[str, int] = {level: index for index, level in enumerate(TRUST_LEVELS)}

# Gap-size fill buckets for the grid: 1, 2, 3-4, then 5+.
GAP_FILL_CLASSES: tuple[tuple[int | None, str, str], ...] = (
    (1, "1", "cell-gap-1"),
    (2, "2", "cell-gap-2"),
    (4, "3-4", "cell-gap-3-4"),
    (None, "5+", "cell-gap-5plus"),
)


def gap_fill_bucket(gap_size: int | None) -> tuple[str, str] | None:
    """Return (legend_label, css_class) for a numerical gap, or None if the upper is unknown."""
    if gap_size is None:
        return None
    if gap_size <= 0:
        return ("Closed", "cell-closed")
    for max_gap, label, css in GAP_FILL_CLASSES:
        if max_gap is None or gap_size <= max_gap:
            return (f"Gap {label}", css)
    return ("Gap 5+", "cell-gap-5plus")


@dataclass(frozen=True)
class GridFill:
    """The one source of a slot's grid color: CSS classes, legend swatch class, label,
    and the side-mark classes of the displayed lower/upper bound kinds."""

    classes: str
    swatch: str
    label: str
    lower_class: str
    upper_class: str


_SIDE_CLASS_BY_KIND = {"certified": "side-chk", "literature": "side-lit", "computed": "side-cmp"}


def _side_class(bound) -> str:
    if bound is None:
        return ""
    return _SIDE_CLASS_BY_KIND.get(bound.kind, "")


def grid_fill(problem: SlotProblem) -> GridFill:
    """Grid color from the status classifier plus the displayed gap, and the side-mark
    classes of the displayed bound kinds (single source of truth).

    * Open numerical gaps (gap >= 1) keep the gap shade (1, 2, 3-4, 5+), whatever the
      status ("Certified L2/L3" and "Open, gap" share the shade).
    * An inverted interval (gap < 0) takes the status class with the unknown swatch.
    * Gap 0 is green "Closed" only for exact_certified that displays certified bounds on
      both sides; the closed-in-literature and closed-computed statuses take their own
      class; any other gap-0 status takes the pale dotted computed class with that status's
      label, so a slot that still needs a result never looks exact.
    * An unknown upper takes the status class (nothing known / upper unknown / runnable).

    The grid HTML, the legend, the grid feed (``grid_fill``) and therefore the app.js
    filters (``data-problem-status``, written from the same classifier) all derive from
    ``compute_left_to_certify`` at build time; nothing stores a color.
    """
    lower_class = _side_class(problem.d_lower)
    upper_class = _side_class(problem.d_upper)
    status = problem.problem_status
    gap = problem.gap_size
    if gap is None:
        css = PROBLEM_STATUS_CLASSES[status]
        return GridFill(css, css, PROBLEM_STATUS_LABELS[status], lower_class, upper_class)
    if gap < 0:
        return GridFill("cell-unknown", "cell-unknown", PROBLEM_STATUS_LABELS[status], lower_class, upper_class)
    if gap >= 1:
        label, css = gap_fill_bucket(gap)
        return GridFill(f"cell-gap {css}", css, label, lower_class, upper_class)
    if (
        status == "exact_certified"
        and problem.d_lower is not None
        and problem.d_upper is not None
        and problem.d_lower.kind == "certified"
        and problem.d_upper.kind == "certified"
    ):
        return GridFill("cell-closed cell-exact", "cell-closed", "Exact, machine-checked (L2/L3)", lower_class, upper_class)
    if status == "closed_literature_needs_result":
        return GridFill("cell-closed-literature", "cell-closed-literature", "Closed in literature only, needs result", lower_class, upper_class)
    if status == "closed_computed_needs_result":
        return GridFill("cell-closed-computed", "cell-closed-computed", "Closed (computed), needs result", lower_class, upper_class)
    # Any other closed (gap 0) slot that is not exact gets the pale dotted treatment with its
    # own status label; it is never dark green.
    return GridFill("cell-closed-computed", "cell-closed-computed", PROBLEM_STATUS_LABELS[status], lower_class, upper_class)


def grid_cell_fill_classes(problem: SlotProblem) -> str:
    """CSS fill classes of a grid slot (see ``grid_fill``)."""
    return grid_fill(problem).classes


def grid_legend_key() -> list[tuple[str, str]]:
    """Canonical grid legend key ``(swatch, label)`` pairs, generated by ``grid_fill``.

    Representative synthetic slots drive the classifier itself, so the legend can never
    drift from the colors the grid actually paints. Nothing is de-duplicated: one entry
    per canonical category, in display order.
    """
    def slot(problem_status: str, lower: BestBound, upper: BestBound) -> SlotProblem:
        return SlotProblem(
            cell_id="legend-key",
            q=2,
            n=5,
            k=2,
            problem_status=problem_status,
            d_lower=lower,
            d_upper=upper,
            literature_citations=(),
            source_status="legend key",
        )

    certified = BestBound(2, "certified", "legend key")
    slots = [
        slot("exact_certified", certified, BestBound(2, "certified", "legend key")),
        slot("closed_literature_needs_result", certified, BestBound(2, "literature", "legend key")),
        slot("closed_computed_needs_result", BestBound(2, "computed", "legend key"), certified),
        slot("open_gap", certified, BestBound(3, "certified", "legend key")),
        slot("open_gap", certified, BestBound(4, "certified", "legend key")),
        slot("open_gap", certified, BestBound(5, "certified", "legend key")),
        slot("open_gap", certified, BestBound(7, "certified", "legend key")),
    ]
    return [(grid_fill(s).swatch, grid_fill(s).label) for s in slots]


def bound_side_trust_level(side: str, cell: CellSummary, problem: SlotProblem) -> str | None:
    """Trust of one displayed bound: certified/claimed level from the cell record, else L0."""
    if side not in {"d_lower", "d_upper"}:
        raise ValueError(f"side must be d_lower or d_upper, got {side!r}")
    bound = problem.d_lower if side == "d_lower" else problem.d_upper
    if bound is None:
        return None
    if side == "d_lower":
        certified_trust = cell.certified_d_lower_trust
        claimed_trust = cell.claimed_d_lower_trust
    else:
        certified_trust = cell.certified_d_upper_trust
        claimed_trust = cell.claimed_d_upper_trust
    if bound.kind == "certified":
        if bound.trust_level in TRUST_RANK:
            return bound.trust_level
        return certified_trust if certified_trust in TRUST_RANK else "L2"
    if bound.kind == "literature":
        if bound.trust_level in TRUST_RANK:
            return bound.trust_level
        if bound.basis == "original paper" and claimed_trust in TRUST_RANK:
            return claimed_trust
        return "L0"
    # Computed presentation bounds (^c) are not recorded certificates and must
    # not drag the badge down to L0. The cell text already marks them with c.
    return None


def weakest_trust_level(cell: CellSummary, problem: SlotProblem) -> str | None:
    """Weakest recorded or certified L0-L3 trust across displayed bounds; None if purely computed.

    Computed (^c) sides are ignored. Cells whose displayed bounds are purely
    trivial/computed stay unbadged, whereas any displayed literature (^lit, direct
    or propagated) or certified bound sets the badge to the weakest displayed tier.
    """
    sides = [
        bound_side_trust_level("d_lower", cell, problem),
        bound_side_trust_level("d_upper", cell, problem),
    ]
    present = [level for level in sides if level is not None]
    if not present:
        return None
    return min(present, key=lambda level: TRUST_RANK[level])


def _empty_status_counts() -> dict[str, int]:
    out = {"total": 0}
    for st in CLAIM_STATUSES:
        out[st] = 0
    return out


@dataclass(frozen=True)
class PaperBundle:
    """A paper.yaml header paired with all its sorted claim records."""

    paper_key: str  # e.g. "doi/10.5281/zenodo.24603361"
    kind: str  # e.g. "doi" | "arxiv" | "repo"
    identifier: str  # e.g. "10.5281/zenodo.24603361"
    display_id: str  # e.g. "doi:10.5281/zenodo.24603361" or "arXiv:2610.36700v1"
    paper_record: dict[str, Any]
    claims: tuple[dict[str, Any], ...]
    counts: dict[str, int]
    api_url: str
    html_url: str
    entry_kind: str = "scored"  # "scored" | "cited"
    supported_cells: tuple[str, ...] = ()
    bound_counts: dict[str, int] = field(default_factory=_empty_status_counts)

    @property
    def witness_caps(self) -> int:
        """Count certified upper occurrences specific to an individual tableau."""
        return sum(
            claim["status"] == "certified" and any(
                v["outcome"] == "upper_bound_verified"
                and v["certificate"]["certificate_kind"] == "stabilizer_and_logical_cap"
                for v in claim.get("verifications", [])
            )
            for claim in self.claims
        )


@dataclass(frozen=True)
class LinkedClaimRef:
    """Bidirectional link from a cell back to a paper claim."""

    claim_id: str
    slug: str
    status: str
    highest_trust_level: str
    locator: str
    summary: str
    paper_key: str
    paper_display_id: str
    paper_html_url: str
    paper_api_url: str


@dataclass(frozen=True)
class SiteDataset:
    """All committed records loaded deterministically from a CertBounds repo."""

    repo_root: Path
    cells_by_id: dict[str, CellSummary]
    papers: tuple[PaperBundle, ...]
    claims_by_id: dict[str, tuple[PaperBundle, dict[str, Any]]]
    linked_claims_by_cell: dict[str, tuple[LinkedClaimRef, ...]]
    recent_commits: tuple[dict[str, str], ...]
    latest_merged_prs: tuple[dict[str, str], ...]
    left_to_certify: dict[str, SlotProblem]


def claim_anchor_slug(claim_id: str) -> str:
    """Extract a deterministic HTML fragment ID from a claim_id."""
    frag = claim_id.split("#", 1)[1] if "#" in claim_id else claim_id
    return re.sub(r"[^A-Za-z0-9._-]", "-", frag)


def _format_paper_display_id(kind: str, identifier: str, source: dict[str, Any]) -> str:
    if isinstance(source.get("arxiv"), str):
        ver = source.get("version") if isinstance(source.get("version"), str) else ""
        return f"arXiv:{source['arxiv']}{ver}"
    if isinstance(source.get("doi"), str):
        return f"doi:{source['doi']}"
    return f"{kind}:{identifier}"


def _read_local_git_commits(repo_root: Path, *, merges_only: bool = False, limit: int = 10) -> tuple[dict[str, str], ...]:
    """Read local git commits deterministically (no network, no wall-clock timestamps)."""
    if not (repo_root / ".git").exists():
        return ()
    cmd = ["git", "-C", str(repo_root), "log", f"-n{limit}", "--format=%H%x1f%s"]
    if merges_only:
        cmd.append("--merges")
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        return ()
    entries: list[dict[str, str]] = []
    for line in proc.stdout.splitlines():
        if "\x1f" not in line:
            continue
        sha, subject = line.split("\x1f", 1)
        sha_s = sha.strip()
        subj_s = subject.strip()
        if sha_s and subj_s:
            entries.append({"commit": sha_s, "subject": subj_s})
    return tuple(entries)


def load_site_dataset(repo_root: Path) -> SiteDataset:
    """Deterministically load all committed cells and paper claims from repo_root."""
    cells_dir = repo_root / "cells"
    claims_dir = repo_root / "claims"

    cells_by_id: dict[str, CellSummary] = {}
    if cells_dir.is_dir():
        yaml_paths = sorted(
            p for p in cells_dir.rglob("*") if p.is_file() and p.name.endswith((".yaml", ".yml"))
        )
        for path in yaml_paths:
            data, diags = load_structured_file(path, display_path=str(path))
            if diags or data is None:
                msg = "; ".join(d.format() for d in diags) or "failed to parse cell YAML"
                raise ValueError(f"Invalid cell file {path}: {msg}")
            if data.get("record_type") != "cell":
                raise ValueError(f"Expected record_type='cell' in {path}, got {data.get('record_type')!r}")
            params = data["parameters"]
            summary = summarize_cell(int(params["q"]), int(params["n"]), int(params["k"]), data)
            if summary.cell_id != data["cell_id"]:
                raise ValueError(
                    f"cell_id mismatch in {path}: expected {summary.cell_id!r}, got {data['cell_id']!r}"
                )
            if summary.cell_id in cells_by_id:
                raise ValueError(f"Duplicate cell_id {summary.cell_id!r} in {path}")
            cells_by_id[summary.cell_id] = summary

    # Order cells deterministically by (q, n, k)
    ordered_cells = dict(sorted(cells_by_id.items(), key=lambda kv: (kv[1].q, kv[1].n, kv[1].k)))

    papers_list: list[PaperBundle] = []
    claims_by_id: dict[str, tuple[PaperBundle, dict[str, Any]]] = {}
    seen_claim_files: set[Path] = set()

    if claims_dir.is_dir():
        paper_files = sorted(claims_dir.rglob("paper.yaml"))
        for paper_path in paper_files:
            paper_dir = paper_path.parent
            paper_key = paper_dir.relative_to(claims_dir).as_posix()
            parts = paper_key.split("/", 1)
            kind = parts[0]
            identifier = parts[1] if len(parts) > 1 else parts[0]

            paper_data, diags = load_structured_file(paper_path, display_path=str(paper_path))
            if diags or paper_data is None:
                msg = "; ".join(d.format() for d in diags) or "failed to parse paper.yaml"
                raise ValueError(f"Invalid paper metadata {paper_path}: {msg}")
            if paper_data.get("record_type") != "paper_metadata":
                raise ValueError(f"Expected record_type='paper_metadata' in {paper_path}")

            if kind == "doi":
                identifier = paper_data["source"]["doi"]
                if paper_key != paper_storage_key(kind, identifier):
                    raise ValueError(f"DOI does not match paper directory {paper_dir}")

            claim_records: list[dict[str, Any]] = []
            for claim_path in sorted(paper_dir.iterdir()):
                if not claim_path.is_file() or claim_path.name == "paper.yaml":
                    continue
                if not claim_path.name.endswith((".yaml", ".yml")):
                    continue
                seen_claim_files.add(claim_path.resolve())
                claim_data, c_diags = load_structured_file(claim_path, display_path=str(claim_path))
                if c_diags or claim_data is None:
                    msg = "; ".join(d.format() for d in c_diags) or "failed to parse claim YAML"
                    raise ValueError(f"Invalid claim file {claim_path}: {msg}")
                if claim_data.get("record_type") != "paper_claim":
                    raise ValueError(f"Expected record_type='paper_claim' in {claim_path}")
                claim_records.append(claim_data)

            claim_records.sort(
                key=lambda rec: (
                    CLAIM_DISPLAY_RANK.get(str(rec.get("status", "")), 99),
                    str(rec.get("claim_id", "")),
                )
            )

            counts: dict[str, int] = {"total": len(claim_records)}
            for st in CLAIM_STATUSES:
                counts[st] = sum(1 for rec in claim_records if rec.get("status") == st)

            display_id = _format_paper_display_id(kind, identifier, paper_data.get("source", {}))
            bundle = PaperBundle(
                paper_key=paper_key,
                kind=kind,
                identifier=identifier,
                display_id=display_id,
                paper_record=paper_data,
                claims=tuple(claim_records),
                counts=counts,
                api_url=f"/api/papers/{paper_key}.json",
                html_url=f"/papers/{paper_key}/index.html",
            )
            papers_list.append(bundle)
            for rec in claim_records:
                cid = str(rec["claim_id"])
                if cid in claims_by_id:
                    raise ValueError(f"Duplicate claim_id {cid!r}")
                claims_by_id[cid] = (bundle, rec)

        # Ensure no orphan claim YAML exists outside a paper.yaml directory
        all_claim_yamls = sorted(
            p
            for p in claims_dir.rglob("*")
            if p.is_file() and p.name.endswith((".yaml", ".yml")) and p.name != "paper.yaml"
        )
        for p in all_claim_yamls:
            if p.resolve() not in seen_claim_files:
                raise ValueError(f"Claim file {p} has no sibling paper.yaml")

    papers_list.sort(key=lambda pb: pb.paper_key)

    # Reverse-index linked claims per cell_id
    linked_map: dict[str, dict[str, LinkedClaimRef]] = {}

    def _link_claim(cell_id: str, bundle: PaperBundle, rec: dict[str, Any]) -> None:
        cid = str(rec["claim_id"])
        ref = LinkedClaimRef(
            claim_id=cid,
            slug=claim_anchor_slug(cid),
            status=str(rec["status"]),
            highest_trust_level=str(rec["highest_trust_level"]),
            locator=str(rec["source"]["locator"]),
            summary=str(rec["statement"]["summary"]),
            paper_key=bundle.paper_key,
            paper_display_id=bundle.display_id,
            paper_html_url=bundle.html_url,
            paper_api_url=bundle.api_url,
        )
        linked_map.setdefault(cell_id, {})[cid] = ref

    for bundle in papers_list:
        for rec in bundle.claims:
            for cell_id in rec["statement"].get("linked_cells", []):
                _link_claim(str(cell_id), bundle, rec)

    for cell_id, summary in ordered_cells.items():
        if summary.record is None:
            continue
        for section in ("claimed", "certified"):
            block = summary.record.get(section)
            if not isinstance(block, dict):
                continue
            for side in ("d_lower", "d_upper"):
                entry = block.get(side)
                if isinstance(entry, dict) and isinstance(entry.get("source_claim_id"), str):
                    src_cid = entry["source_claim_id"]
                    if src_cid in claims_by_id:
                        bundle, rec = claims_by_id[src_cid]
                        _link_claim(cell_id, bundle, rec)
        for sub in summary.record.get("subfamily_bounds", []):
            if isinstance(sub, dict) and isinstance(sub.get("bound"), dict):
                src_cid = sub["bound"].get("source_claim_id")
                if isinstance(src_cid, str) and src_cid in claims_by_id:
                    bundle, rec = claims_by_id[src_cid]
                    _link_claim(cell_id, bundle, rec)

    linked_claims_by_cell: dict[str, tuple[LinkedClaimRef, ...]] = {
        cell_id: tuple(
            sorted(
                refs.values(),
                key=lambda r: (CLAIM_DISPLAY_RANK.get(r.status, 99), r.claim_id),
            )
        )
        for cell_id, refs in sorted(linked_map.items())
    }

    recent_commits = _read_local_git_commits(repo_root, merges_only=False, limit=10)
    latest_merged_prs = _read_local_git_commits(repo_root, merges_only=True, limit=10)

    # Fill missing bibliography only from the matching original paper header.
    bound_claims = []
    for bundle in papers_list:
        for claim in bundle.claims:
            source = claim["source"]
            paper_source = bundle.paper_record["source"]
            if any(source.get(key) and source.get(key) == paper_source.get(key) for key in ("doi", "arxiv")):
                source = {**paper_source, **source}
            bound_claims.append({**claim, "source": source})
    problems = compute_left_to_certify(
        {cid: c.record for cid, c in ordered_cells.items() if c.record is not None},
        bound_claims,
        q_values=V1_Q_VALUES,
        n_max=V1_N_MAX,
    )

    papers_list = _attach_cited_papers(ordered_cells, papers_list)

    return SiteDataset(
        repo_root=repo_root,
        cells_by_id=ordered_cells,
        papers=tuple(papers_list),
        claims_by_id=claims_by_id,
        linked_claims_by_cell=linked_claims_by_cell,
        recent_commits=recent_commits,
        latest_merged_prs=latest_merged_prs,
        left_to_certify=problems,
    )



def _paper_matches_citation(paper: PaperBundle, kind: str, identifier: str) -> bool:
    source = paper.paper_record.get("source") or {}
    raw = source.get(kind)
    return bool(raw) and normalize_identifier(kind, str(raw)) == identifier


def _has_reproduced_l1_cell_bound(
    cell_record: Mapping[str, Any] | None,
    *,
    direction: str,
    claimed_value: int,
    code_family: str,
    distance_mode: str,
    subfamily: str | None = None,
) -> bool:
    if not isinstance(cell_record, Mapping):
        return False
    claimed = cell_record.get("claimed")
    if not isinstance(claimed, Mapping):
        return False
    side = "d_lower" if direction == "lower" else "d_upper"
    entry = claimed.get(side)
    if not isinstance(entry, Mapping) or entry.get("trust_level") != "L1":
        return False
    val = entry.get("value")
    if not isinstance(val, int) or isinstance(val, bool):
        return False
    sc = entry.get("scope")
    if not isinstance(sc, Mapping) or sc.get("assumptions"):
        return False
    c_fam = sc.get("code_family")
    c_mode = sc.get("distance_mode")
    c_sub = sc.get("subfamily")
    if not isinstance(c_fam, str) or not isinstance(c_mode, str):
        return False
    if direction == "lower":
        if val < claimed_value or not is_subfamily_of(c_fam, code_family):
            return False
        if subfamily is not None and c_sub != subfamily:
            return False
        if distance_mode == "pure" and c_mode != "pure":
            return False
    else:
        if val > claimed_value or not is_subfamily_of(code_family, c_fam):
            return False
        if c_sub is not None and c_sub != subfamily:
            return False
        if distance_mode == "degenerate" and c_mode != "degenerate":
            return False
    return True


def compute_claim_bound_progress(
    claim: Mapping[str, Any],
    cells_by_id: Mapping[str, CellSummary],
) -> dict[str, int]:
    """Compute live cell-bound certification counts for a paper_claim against cells_by_id."""
    out = _empty_status_counts()
    status = str(claim.get("status", "literature-cited"))
    stmt = claim.get("statement") or {}
    kind = stmt.get("kind")
    declared = stmt.get("declared_scope") or {}
    d_fam = str(declared.get("code_family") or "additive_stabilizer")
    d_mode = str(declared.get("distance_mode") or "degenerate")
    d_sub = str(declared["subfamily"]) if isinstance(declared.get("subfamily"), str) else None

    if kind in {"bound_table", "family_classification"} and isinstance(stmt.get("cell_bounds"), list):
        cell_bounds = stmt["cell_bounds"]
        for cb in cell_bounds:
            if not isinstance(cb, Mapping):
                continue
            cid = str(cb.get("cell_id", ""))
            direction = str(cb.get("direction", "lower"))
            val = int(cb.get("value", 1))
            cb_fam = str(cb.get("code_family") or d_fam)
            cb_mode = str(cb.get("distance_mode") or d_mode)
            cs = cells_by_id.get(cid)
            rec = cs.record if cs is not None else None
            out["total"] += 1
            if (
                find_discharging_cell_bound(
                    rec,
                    direction=direction,
                    claimed_value=val,
                    code_family=cb_fam,
                    distance_mode=cb_mode,
                    subfamily=d_sub,
                )
                is not None
            ):
                out["certified"] += 1
            elif _has_reproduced_l1_cell_bound(
                rec,
                direction=direction,
                claimed_value=val,
                code_family=cb_fam,
                distance_mode=cb_mode,
                subfamily=d_sub,
            ):
                out["reproduced"] += 1
            elif status == "could-not-reproduce":
                out["could-not-reproduce"] += 1
            else:
                out["literature-cited"] += 1
        return out

    params = stmt.get("parameters")
    if isinstance(params, Mapping) and all(k in params for k in ("q", "n", "k")):
        # An exact code distance has two obligations, including the witness-specific cap.
        out["total"] = sum(params.get(side) is not None for side in ("d_lower", "d_upper"))
        if status in CLAIM_STATUSES and status != "literature-cited":
            out[status] = out["total"]
            return out
        cid = f"q{params['q']}-n{params['n']}-k{params['k']}"
        cs = cells_by_id.get(cid)
        rec = cs.record if cs is not None else None
        sides_checked = 0
        sides_cert = 0
        sides_rep = 0
        for side_key, direction in (("d_lower", "lower"), ("d_upper", "upper")):
            if params.get(side_key) is None:
                continue
            sides_checked += 1
            val = int(params[side_key])
            if (
                find_discharging_cell_bound(
                    rec,
                    direction=direction,
                    claimed_value=val,
                    code_family=d_fam,
                    distance_mode=d_mode,
                    subfamily=d_sub,
                )
                is not None
            ):
                sides_cert += 1
            elif _has_reproduced_l1_cell_bound(
                rec,
                direction=direction,
                claimed_value=val,
                code_family=d_fam,
                distance_mode=d_mode,
                subfamily=d_sub,
            ):
                sides_rep += 1
        out["certified"] = sides_cert
        out["reproduced"] = sides_rep
        out["literature-cited"] = sides_checked - sides_cert - sides_rep
        return out

    linked = [str(cid) for cid in stmt.get("linked_cells") or []]
    if not linked:
        out["total"] = 1
        out[status if status in CLAIM_STATUSES else "literature-cited"] = 1
        return out

    out["total"] = len(linked)
    if kind == "family_classification":
        # Bare links say nothing about direction or whether the family matches.
        out[status if status in CLAIM_STATUSES else "literature-cited"] = len(linked)
        return out
    if status in {"certified", "reproduced", "could-not-reproduce"}:
        out[status] = len(linked)
        return out
    for cid in linked:
        cs = cells_by_id.get(cid)
        if cs is not None and cs.is_exact_certified:
            out["certified"] += 1
        else:
            out["literature-cited"] += 1
    return out


def _source_matches_id(src: Mapping[str, Any], kind: str, identifier: str) -> bool:
    raw = src.get(kind)
    return bool(raw) and normalize_identifier(kind, str(raw)) == identifier


def _certified_block_cites_id(cell_record: Mapping[str, Any], kind: str, identifier: str) -> bool:
    """Return True iff an active certified or subfamily bound on `cell_record` directly cites (kind, identifier)."""
    candidates: list[Mapping[str, Any]] = []
    cert_blk = cell_record.get("certified")
    if isinstance(cert_blk, Mapping):
        for side_key in ("d_lower", "d_upper"):
            if isinstance(cert_blk.get(side_key), Mapping):
                candidates.append(cert_blk[side_key])
    for sub in cell_record.get("subfamily_bounds") or []:
        if isinstance(sub, Mapping) and isinstance(sub.get("bound"), Mapping):
            candidates.append(sub["bound"])
    for bound in candidates:
        scid = bound.get("source_claim_id")
        if isinstance(scid, str) and scid.startswith(f"{kind}:"):
            raw_id = scid[len(kind) + 1 :].split("#", 1)[0]
            if normalize_identifier(kind, raw_id) == identifier:
                return True
        credits = bound.get("credits")
        if isinstance(credits, Mapping):
            for bucket in ("construction", "verification", "curation"):
                for person in credits.get(bucket) or []:
                    if isinstance(person, Mapping) and _source_matches_id(person, kind, identifier):
                        return True
    return False


def compute_cited_paper_bound_counts(
    kind: str,
    identifier: str,
    supported_cells: Sequence[str],
    cells_by_id: Mapping[str, CellSummary],
) -> dict[str, int]:
    """Compute live cell-bound certification status for a cited-but-unscored paper."""
    out = _empty_status_counts()
    for cid in supported_cells:
        cs = cells_by_id.get(cid)
        rec = cs.record if cs is not None else None
        if not isinstance(rec, Mapping):
            continue
        matched_claimed_side = False
        claimed = rec.get("claimed")
        if isinstance(claimed, Mapping):
            for side_key, direction in (("d_lower", "lower"), ("d_upper", "upper")):
                entry = claimed.get(side_key)
                if not isinstance(entry, Mapping):
                    continue
                sources = entry.get("sources") or []
                if not any(
                    isinstance(s, Mapping) and _source_matches_id(s, kind, identifier)
                    for s in sources
                ):
                    continue
                matched_claimed_side = True
                out["total"] += 1
                val = int(entry.get("value", 1))
                sc = entry.get("scope") if isinstance(entry.get("scope"), Mapping) else {}
                fam = str(sc.get("code_family") or rec.get("default_family") or "additive_stabilizer")
                mode = str(sc.get("distance_mode") or ("pure" if cs and cs.k == 0 else "degenerate"))
                sub = str(sc["subfamily"]) if isinstance(sc.get("subfamily"), str) else None
                if (
                    find_discharging_cell_bound(
                        rec,
                        direction=direction,
                        claimed_value=val,
                        code_family=fam,
                        distance_mode=mode,
                        subfamily=sub,
                    )
                    is not None
                ):
                    out["certified"] += 1
                elif _has_reproduced_l1_cell_bound(
                    rec,
                    direction=direction,
                    claimed_value=val,
                    code_family=fam,
                    distance_mode=mode,
                    subfamily=sub,
                ):
                    out["reproduced"] += 1
                else:
                    out["literature-cited"] += 1
        if not matched_claimed_side and cs is not None:
            if _certified_block_cites_id(rec, kind, identifier):
                out["total"] += 1
                out["certified"] += 1
    return out


def _attach_cited_papers(
    cells_by_id: dict[str, CellSummary],
    papers_list: list[PaperBundle],
) -> list[PaperBundle]:
    """Add cited-but-unscored papers and attach the cells and live bound progress each paper supports."""
    cell_records = {cid: c.record for cid, c in cells_by_id.items() if c.record is not None}
    extra = [pb.paper_record for pb in papers_list]
    extra.extend(claim for pb in papers_list for claim in pb.claims)
    citations = collect_citations(cell_records, extra)

    enriched: list[PaperBundle] = []
    matched: set[str] = set()
    for paper in papers_list:
        cells: set[str] = set()
        for key, citation in citations.items():
            if _paper_matches_citation(paper, citation.kind, citation.identifier):
                cells.update(citation.cell_ids)
                matched.add(key)
        bound_counts = _empty_status_counts()
        for claim in paper.claims:
            statement = claim.get("statement") or {}
            cells.update(str(cid) for cid in statement.get("linked_cells", []))
            c_prog = compute_claim_bound_progress(claim, cells_by_id)
            bound_counts["total"] += c_prog["total"]
            for st in CLAIM_STATUSES:
                bound_counts[st] += c_prog[st]
        enriched.append(
            replace(
                paper,
                entry_kind="scored",
                supported_cells=tuple(sorted(cells)),
                bound_counts=bound_counts,
            )
        )

    cited: list[PaperBundle] = []
    for key, citation in citations.items():
        if key in matched:
            continue
        counts = _empty_status_counts()
        sorted_cells = tuple(sorted(citation.cell_ids))
        bound_counts = compute_cited_paper_bound_counts(
            citation.kind,
            citation.identifier,
            sorted_cells,
            cells_by_id,
        )
        cited.append(
            PaperBundle(
                paper_key=citation.paper_key,
                kind=citation.kind,
                identifier=citation.identifier,
                display_id=citation.display_id,
                paper_record={
                    "schema_version": SCHEMA_VERSION,
                    "record_type": "paper_metadata",
                    "source": bibliography_source(citation),
                },
                claims=(),
                counts=counts,
                api_url=f"/api/papers/{citation.paper_key}.json",
                html_url=f"/papers/{citation.paper_key}/index.html",
                entry_kind="cited",
                supported_cells=sorted_cells,
                bound_counts=bound_counts,
            )
        )

    def _order(paper: PaperBundle) -> tuple[int, int, str]:
        year = (paper.paper_record.get("source") or {}).get("year")
        year_key = year if isinstance(year, int) else 99999
        return (0 if paper.entry_kind == "scored" else 1, year_key, paper.paper_key)

    return sorted(enriched + cited, key=_order)


def _ratio(num: int, denom: int) -> float:
    if denom <= 0:
        return 0.0
    return round(num / denom, 6)


def _v1_grid_slots_count() -> int:
    return sum(n + 1 for n in range(V1_N_MIN, V1_N_MAX + 1))


def _cell_stats_for_subset(cells: list[CellSummary]) -> dict[str, Any]:
    total = len(cells)
    cert_lower = sum(1 for c in cells if c.certified_d_lower is not None)
    cert_upper = sum(1 for c in cells if c.certified_d_upper is not None)
    cert_any = sum(1 for c in cells if c.has_any_certified)
    exact = sum(1 for c in cells if c.is_exact_certified)
    claimed_only = sum(1 for c in cells if not c.has_any_certified and (c.claimed_d_lower is not None or c.claimed_d_upper is not None))
    gaps = sum(1 for c in cells if c.has_gap)
    return {
        "cells_total": total,
        "cells_with_certified_lower": cert_lower,
        "cells_with_certified_upper": cert_upper,
        "cells_with_any_certified": cert_any,
        "cells_exact_certified": exact,
        "cells_claimed_only": claimed_only,
        "cells_with_gap": gaps,
        "certified_any_ratio": _ratio(cert_any, total),
        "certified_exact_ratio": _ratio(exact, total),
    }


def build_index_feed(dataset: SiteDataset) -> dict[str, Any]:
    """Build /api/index.json matching Agent Protocol §1.1."""
    all_cells = list(dataset.cells_by_id.values())
    v1_cells = [
        c for c in all_cells if c.q in V1_Q_VALUES and V1_N_MIN <= c.n <= V1_N_MAX and 0 <= c.k <= c.n
    ]
    slots_per_q = _v1_grid_slots_count()

    claims_by_status: dict[str, int] = {st: 0 for st in CLAIM_STATUSES}
    paper_bounds_by_status: dict[str, int] = {st: 0 for st in CLAIM_STATUSES}
    for pb in dataset.papers:
        for st in CLAIM_STATUSES:
            claims_by_status[st] += pb.counts[st]
            paper_bounds_by_status[st] += pb.bound_counts[st]
    claims_total = sum(claims_by_status.values())
    paper_bounds_total = sum(paper_bounds_by_status.values())

    totals = _cell_stats_for_subset(all_cells)
    totals["cells_in_v1_grid"] = len(v1_cells)
    totals["v1_grid_slots_total"] = slots_per_q * len(V1_Q_VALUES)
    totals["papers_total"] = len(dataset.papers)
    totals["claims_total"] = claims_total
    totals["claims_by_status"] = claims_by_status
    totals["paper_bound_unit"] = "directional occurrence"
    totals["paper_witness_caps"] = sum(p.witness_caps for p in dataset.papers)
    totals["paper_bounds_total"] = paper_bounds_total
    totals["paper_bounds_by_status"] = paper_bounds_by_status

    by_q: dict[str, Any] = {}
    for q in V1_Q_VALUES:
        q_cells = [c for c in all_cells if c.q == q]
        q_v1_cells = [c for c in v1_cells if c.q == q]
        stats = _cell_stats_for_subset(q_cells)
        stats["q"] = q
        stats["grid_slots"] = slots_per_q
        stats["cells_in_v1_grid"] = len(q_v1_cells)
        stats["grid_endpoint"] = f"/api/grid-q{q}.json"
        by_q[str(q)] = stats

    papers_index = [
        {
            "api_url": pb.api_url,
            "authors": list(pb.paper_record.get("source", {}).get("authors") or []),
            "witness_caps": pb.witness_caps,
            "bound_counts": dict(pb.bound_counts),
            "claim_counts": dict(pb.counts),
            "display_id": pb.display_id,
            "html_url": pb.html_url,
            "identifier": pb.identifier,
            "kind": pb.kind,
            "paper_key": pb.paper_key,
            "title": pb.paper_record.get("source", {}).get("title") or "",
            "year": pb.paper_record.get("source", {}).get("year"),
            "entry_kind": pb.entry_kind,
            "supported_cells": list(pb.supported_cells),
        }
        for pb in dataset.papers
    ]

    return {
        "schema_version": SCHEMA_VERSION,
        "site_scope": {
            "q_values": list(V1_Q_VALUES),
            "deferred_q_values": list(DEFERRED_Q_VALUES),
            "n_min": V1_N_MIN,
            "n_max": V1_N_MAX,
            "k_range": "0 <= k <= n",
        },
        "totals": totals,
        "by_q": by_q,
        "papers": papers_index,
        "endpoints": {
            "llms_txt": "/llms.txt",
            "robots_txt": "/robots.txt",
            "sitemap_xml": "/sitemap.xml",
            "highlights": "/highlights/",
            "highlights_json": "/api/highlights.json",
            "index": "/api/index.json",
            "gaps": "/api/gaps.json",
            "gaps_csv": "/api/gaps.csv",
            "left_to_certify_csv": "/api/left-to-certify.csv",
            "cells_csv": "/api/cells.csv",
            "claims_csv": "/api/claims.csv",
            "literature_cited_claims": "/api/literature-cited-claims.json",
            "grids": {str(q): f"/api/grid-q{q}.json" for q in V1_Q_VALUES},
            "records": {str(q): f"/api/records-q{q}.json" for q in V1_Q_VALUES},
            "schemas": {
                "common": "/schemas/common.schema.json",
                "cell": "/schemas/cell.schema.json",
                "claim": "/schemas/claim.schema.json",
                "certificate": "/schemas/certificate.schema.json",
                "paper": "/schemas/paper.schema.json",
            },
        },
        "latest_merged_prs": list(dataset.latest_merged_prs),
        "recent_commits": list(dataset.recent_commits),
    }


def build_gaps_feed(dataset: SiteDataset) -> dict[str, Any]:
    """Build /api/gaps.json sorted by ascending (q^n, n, k)."""
    gap_cells = [c for c in dataset.cells_by_id.values() if c.has_gap]
    gap_cells.sort(key=lambda c: (c.q**c.n, c.n, c.k, c.q))

    items: list[dict[str, Any]] = []
    for c in gap_cells:
        assert c.record is not None
        items.append(
            {
                "cell_id": c.cell_id,
                "parameters": {"q": c.q, "n": c.n, "k": c.k},
                "hilbert_dim": c.q**c.n,
                "default_family": c.record["default_family"],
                "gap_sides": list(c.gap_sides),
                "claimed_d_lower": c.claimed_d_lower,
                "claimed_d_upper": c.claimed_d_upper,
                "certified_d_lower": c.certified_d_lower,
                "certified_d_upper": c.certified_d_upper,
                "cell_html_url": cell_pretty_url_path(c.q, c.n, c.k),
                "cell_html_url_legacy": cell_legacy_url_path(c.cell_id),
                "record": public_record(c.record),
            }
        )

    return {
        "schema_version": SCHEMA_VERSION,
        "sort_order": "ascending (q^n, n, k)",
        "count": len(items),
        "gaps": items,
        "left_to_certify": build_left_to_certify_rows(dataset),
        "left_to_certify_count": sum(s.problem_status != "exact_certified" for s in dataset.left_to_certify.values()),
        "counts_by_problem_status": status_counts(list(dataset.left_to_certify.values())),
    }


def build_left_to_certify_rows(dataset: SiteDataset) -> list[dict[str, Any]]:
    slots = [s for s in dataset.left_to_certify.values() if s.problem_status != "exact_certified"]
    slots.sort(key=lambda s: (s.gap_size is None, s.gap_size or 0, s.q, s.n, s.k))
    return [{"cell_id": s.cell_id, "parameters": {"q": s.q, "n": s.n, "k": s.k},
             **s.to_dict(), "grid_anchor_url": f"/q{s.q}/index.html#cell={s.cell_id}"} for s in slots]


def _literature_cited_sort_key(
    claim: dict[str, Any],
    cells_by_id: Mapping[str, CellSummary] | None = None,
) -> tuple[tuple[int, int, int, int, str], dict[str, int | None]]:
    inf = 10**9
    year = int(claim["source"]["year"])
    claim_id = str(claim["claim_id"])
    statement = claim["statement"]
    params = statement.get("parameters")
    if isinstance(params, dict):
        q = int(params["q"])
        n = int(params["n"])
        d_raw = params.get("d_lower") if params.get("d_lower") is not None else params.get("d_upper")
        assert d_raw is not None
        d = int(d_raw)
        return (q, n, d, -year, claim_id), {"q": q, "n": n, "d": d, "year": year}

    cell_bounds = statement.get("cell_bounds")
    if isinstance(cell_bounds, list) and cell_bounds:
        undischarged_triples: list[tuple[int, int, int]] = []
        all_triples: list[tuple[int, int, int]] = []
        for cb in cell_bounds:
            if not isinstance(cb, Mapping):
                continue
            triple = (int(cb["q"]), int(cb["n"]), int(cb["value"]))
            all_triples.append(triple)
            if cells_by_id is not None:
                cs = cells_by_id.get(str(cb.get("cell_id", "")))
                rec = cs.record if cs is not None else None
                if (
                    find_discharging_cell_bound(
                        rec,
                        direction=str(cb.get("direction", "lower")),
                        claimed_value=int(cb["value"]),
                        code_family=str(cb.get("code_family") or "additive_stabilizer"),
                        distance_mode=str(cb.get("distance_mode") or "degenerate"),
                    )
                    is None
                ):
                    undischarged_triples.append(triple)
        chosen = undischarged_triples if undischarged_triples else all_triples
        if chosen:
            min_q, min_n, min_d = min(chosen)
            return (min_q, min_n, min_d, -year, claim_id), {"q": min_q, "n": min_n, "d": min_d, "year": year}

    parsed_links = [
        parsed
        for cid in statement.get("linked_cells", [])
        if (parsed := parse_cell_id(str(cid))) is not None
    ]
    if parsed_links:
        min_q, min_n, _ = min(parsed_links)
        return (min_q, min_n, inf, -year, claim_id), {"q": min_q, "n": min_n, "d": None, "year": year}
    return (inf, inf, inf, -year, claim_id), {"q": None, "n": None, "d": None, "year": year}


def build_literature_cited_feed(dataset: SiteDataset) -> dict[str, Any]:
    """Build /api/literature-cited-claims.json sorted by ascending (q, n, d), then newest year."""
    rows: list[tuple[tuple[int, int, int, int, str], dict[str, Any]]] = []
    for pb in dataset.papers:
        for rec in pb.claims:
            if rec.get("status") != "literature-cited":
                continue
            sort_tuple, sort_key_obj = _literature_cited_sort_key(rec, dataset.cells_by_id)
            rows.append(
                (
                    sort_tuple,
                    {
                        "claim_id": rec["claim_id"],
                        "paper_key": pb.paper_key,
                        "paper_display_id": pb.display_id,
                        "paper_api_url": pb.api_url,
                        "paper_html_url": f"{pb.html_url}#{claim_anchor_slug(str(rec['claim_id']))}",
                        "sort_key": sort_key_obj,
                        "record": public_record(rec),
                    },
                )
            )
    rows.sort(key=lambda item: item[0])
    claims_out = [item[1] for item in rows]
    return {
        "schema_version": SCHEMA_VERSION,
        "status_filter": "literature-cited",
        "sort_order": "ascending (q, n, d), then descending year",
        "count": len(claims_out),
        "claims": claims_out,
    }


def has_finite_census(proof_doc: str | None) -> bool:
    """Identify the combined finite replay and larger-distance LP proofs."""
    return proof_doc in {
        "docs/design/binary_cubic.md",
        "docs/design/ternary_rank7.md",
        "docs/design/ternary_rank11.md",
        "docs/design/ternary_rank13.md",
    }


class UpperExclusion(TypedDict):
    finite_census: NotRequired[bool]
    min_distance: int
    proof_url: str | None
    certificate_url: str | None


def upper_exclusion(
    summary: CellSummary, *, repo_url: str = DEFAULT_REPO_URL, proof_doc: str | None = None
) -> UpperExclusion | None:
    """Describe distances excluded for the whole additive family by a checked upper."""
    upper = summary.certified_d_upper
    record = summary.record or {}
    if type(upper) is not int or upper < 1 or record.get("default_family") != "additive_stabilizer":
        return None
    bound = record["certified"]["d_upper"]
    scope = bound.get("scope") or {}
    if (
        bound.get("trust_level") not in CERTIFIED_TRUST_LEVELS
        or not is_subfamily_of("additive_stabilizer", scope.get("code_family", ""))
        or scope.get("distance_mode") != ("pure" if summary.k == 0 else "degenerate")
        or scope.get("subfamily")
        or scope.get("assumptions")
    ):
        return None

    # Only universal certificates qualify. A logical cap on one code cannot rule
    # out larger distances for every other code with the same parameters.
    ptr = bound.get("certificate") or {}
    kind = ptr.get("certificate_kind")
    root = repo_url.rstrip("/")
    certificate_url = None
    if kind == "closed_form_bound" and ptr.get("bound_formula") == "quantum_singleton":
        proof_doc = "lean/CertBounds/Pure.lean" if summary.k == 0 else "lean/CertBounds/Singleton.lean"
    elif kind in {"lp_farkas_exact", "class_nonexistence_lrat"}:
        digest = re.fullmatch(r"sha256:([0-9a-f]{64})", str(ptr.get("artifact_id")))
        if not digest:
            return None
        sha = digest[1]
        certificate_url = f"{root}/raw/main/certificates/sha256/{sha[:2]}/{sha}.cert.json"
    else:
        return None
    result: UpperExclusion = {
        "min_distance": upper + 1,
        "proof_url": f"{root}/blob/main/{proof_doc}" if proof_doc else None,
        "certificate_url": certificate_url,
    }
    if kind == "lp_farkas_exact" and has_finite_census(proof_doc):
        result["finite_census"] = True
    return result


def build_records_feed(
    dataset: SiteDataset, q: int, *, repo_url: str = DEFAULT_REPO_URL,
    proof_docs: Mapping[str, str] | None = None,
) -> dict[str, Any]:
    """Build /api/records-q<q>.json: the full public cell record of every populated slot.

    The grid shard carries the per-slot bounds, trust and status; the records (scope,
    certificates, citations, credits; history stays on the cell pages) live in this
    sibling feed so /api/grid-q{q}.json stays under the protocol 40 KB gzipped cap.
    """
    if q not in V1_Q_VALUES:
        raise ValueError(f"q={q} is outside v1 grid scope {V1_Q_VALUES}")
    records: dict[str, Any] = {}
    exclusions: dict[str, UpperExclusion] = {}
    for n in range(V1_N_MIN, V1_N_MAX + 1):
        for k in range(0, n + 1):
            summary = dataset.cells_by_id.get(f"q{q}-n{n}-k{k}")
            if summary is not None and summary.has_record:
                records[summary.cell_id] = public_grid_record(summary.record)
                exclusion = upper_exclusion(
                    summary, repo_url=repo_url, proof_doc=(proof_docs or {}).get(summary.cell_id)
                )
                if exclusion:
                    exclusions[summary.cell_id] = exclusion
    return {
        "schema_version": "1.2", "q": q, "count": len(records),
        "records": records, "upper_exclusions": exclusions,
    }


def build_grid_feed(dataset: SiteDataset, q: int) -> dict[str, Any]:
    """Build /api/grid-q<q>.json for v1 scope (n = 1..30, 0 <= k <= n)."""
    if q not in V1_Q_VALUES:
        raise ValueError(f"q={q} is outside v1 grid scope {V1_Q_VALUES}")

    entries: list[dict[str, Any]] = []
    populated_summaries: list[CellSummary] = []

    for n in range(V1_N_MIN, V1_N_MAX + 1):
        for k in range(0, n + 1):
            cell_id = f"q{q}-n{n}-k{k}"
            summary = dataset.cells_by_id.get(cell_id) or summarize_cell(q, n, k, None)
            if summary.has_record:
                populated_summaries.append(summary)

            linked_refs = dataset.linked_claims_by_cell.get(cell_id, ())
            entry: dict[str, Any] = {
                "cell_id": summary.cell_id,
                "n": n,
                "k": k,
                "state": summary.state,
                "has_record": summary.has_record,
                "is_exact_certified": summary.is_exact_certified,
                "has_gap": summary.has_gap,
                "gap_sides": list(summary.gap_sides),
                "display_claimed": summary.display_claimed,
                "display_certified": summary.display_certified,
                **dataset.left_to_certify[cell_id].to_dict(),
                "grid_fill": asdict(grid_fill(dataset.left_to_certify[cell_id])),
            }
            if summary.has_record:
                assert summary.record is not None
                entry["claimed"] = (
                    {
                        "d_lower": summary.claimed_d_lower,
                        "d_upper": summary.claimed_d_upper,
                        "d_lower_trust": summary.claimed_d_lower_trust,
                        "d_upper_trust": summary.claimed_d_upper_trust,
                    }
                    if (summary.claimed_d_lower is not None or summary.claimed_d_upper is not None)
                    else None
                )
                entry["certified"] = (
                    {
                        "d_lower": summary.certified_d_lower,
                        "d_upper": summary.certified_d_upper,
                        "d_lower_trust": summary.certified_d_lower_trust,
                        "d_upper_trust": summary.certified_d_upper_trust,
                    }
                    if summary.has_any_certified
                    else None
                )
                entry["cell_html_url"] = cell_pretty_url_path(summary.q, summary.n, summary.k)
                entry["cell_html_url_legacy"] = cell_legacy_url_path(summary.cell_id)
            entry["linked_claims"] = [
                {
                    "claim_id": ref.claim_id,
                    "slug": ref.slug,
                    "status": ref.status,
                    "highest_trust_level": ref.highest_trust_level,
                    "locator": ref.locator,
                    "paper_key": ref.paper_key,
                    "paper_display_id": ref.paper_display_id,
                    "paper_html_url": f"{ref.paper_html_url}#{ref.slug}",
                }
                for ref in linked_refs
            ]
            if not summary.has_record:
                entry["claimed"] = None
                entry["certified"] = None
            entries.append(entry)

    stats = _cell_stats_for_subset(populated_summaries)
    stats["grid_slots"] = len(entries)
    stats["cells_populated"] = len(populated_summaries)
    stats["counts_by_problem_status"] = status_counts([s for s in dataset.left_to_certify.values() if s.q == q])

    return {
        "schema_version": SCHEMA_VERSION,
        "q": q,
        "n_min": V1_N_MIN,
        "n_max": V1_N_MAX,
        "k_range": "0 <= k <= n",
        "summary": stats,
        "cells": entries,
    }


def build_paper_feed(paper: PaperBundle) -> dict[str, Any]:
    """Build /api/papers/<kind>/<id>.json with embedded schema-valid paper & claim records."""
    return {
        "schema_version": SCHEMA_VERSION,
        "paper_key": paper.paper_key,
        "kind": paper.kind,
        "identifier": paper.identifier,
        "display_id": paper.display_id,
        "html_url": paper.html_url,
        "paper": paper.paper_record,
        "counts": dict(paper.counts),
        "witness_caps": paper.witness_caps,
        "bound_counts": dict(paper.bound_counts),
        "claims": list(paper.claims),
        "entry_kind": paper.entry_kind,
        "supported_cells": list(paper.supported_cells),
    }


CELLS_CSV_COLUMNS: tuple[str, ...] = (
    "cell_id",
    "q",
    "n",
    "k",
    "default_family",
    "state",
    "claimed_d_lower",
    "claimed_d_lower_trust",
    "claimed_d_upper",
    "claimed_d_upper_trust",
    "certified_d_lower",
    "certified_d_lower_trust",
    "certified_d_upper",
    "certified_d_upper_trust",
    "is_exact_certified",
    "has_gap",
    "gap_sides",
    "cell_html_url",
    "yaml_path",
    "problem_status",
    "gap_size",
    "best_d_lower",
    "best_d_lower_kind",
    "best_d_upper",
    "best_d_upper_kind",
    "literature_citations",
    "record_improvement",
    "record_date",
    "discovered_at",
)

CLAIMS_CSV_COLUMNS: tuple[str, ...] = (
    "claim_id",
    "paper_key",
    "paper_display_id",
    "paper_title",
    "paper_authors",
    "year",
    "doi",
    "arxiv",
    "arxiv_version",
    "repo_url",
    "commit",
    "locator",
    "kind",
    "q",
    "n",
    "k",
    "d_lower",
    "d_upper",
    "code_family",
    "distance_mode",
    "status",
    "highest_trust_level",
    "linked_cells",
    "summary",
    "paper_html_url",
)

GAPS_CSV_COLUMNS: tuple[str, ...] = (
    "cell_id",
    "q",
    "n",
    "k",
    "hilbert_dim",
    "default_family",
    "gap_sides",
    "claimed_d_lower",
    "claimed_d_upper",
    "certified_d_lower",
    "certified_d_upper",
    "cell_html_url",
)


def _csv_val(value: Any) -> str:
    if value is None:
        return ""
    if isinstance(value, bool):
        return "true" if value else "false"
    return str(value)


def build_cells_csv(dataset: SiteDataset) -> str:
    """Build deterministic UTF-8 /api/cells.csv ordered by ascending (q, n, k)."""
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(CELLS_CSV_COLUMNS)
    for slot in dataset.left_to_certify.values():
        c = dataset.cells_by_id.get(slot.cell_id) or summarize_cell(slot.q, slot.n, slot.k, None)
        writer.writerow(
            [
                c.cell_id,
                c.q,
                c.n,
                c.k,
                c.record["default_family"] if c.record else "additive_stabilizer",
                c.state,
                _csv_val(c.claimed_d_lower),
                _csv_val(c.claimed_d_lower_trust),
                _csv_val(c.claimed_d_upper),
                _csv_val(c.claimed_d_upper_trust),
                _csv_val(c.certified_d_lower),
                _csv_val(c.certified_d_lower_trust),
                _csv_val(c.certified_d_upper),
                _csv_val(c.certified_d_upper_trust),
                _csv_val(c.is_exact_certified),
                _csv_val(c.has_gap),
                ";".join(c.gap_sides),
                cell_pretty_url_path(c.q, c.n, c.k) if c.has_record else "",
                cell_yaml_relpath(c.q, c.n, c.k) if c.has_record else "",
                slot.problem_status,
                _csv_val(slot.gap_size),
                slot.d_lower.value,
                slot.d_lower.kind,
                _csv_val(slot.d_upper.value if slot.d_upper else None),
                slot.d_upper.kind if slot.d_upper else "",
                citation_ids(slot.literature_citations),
                _csv_val(slot.record_improvement),
                _csv_val(slot.record_date),
                _csv_val(slot.discovered_at),
            ]
        )
    return buf.getvalue()


def citation_ids(citations: Sequence[dict[str, Any]]) -> str:
    """Split the CSV field at semicolons before percent-decoding each identifier."""
    def encode(identifier: str) -> str:
        return identifier.replace("%", "%25").replace(";", "%3B")

    return ";".join(f"{key}:{encode(c[key])}" for c in citations for key in ("doi", "arxiv") if c.get(key))


def build_left_to_certify_csv(dataset: SiteDataset) -> str:
    """Export the left-to-certify queue in the same order as gaps.json.left_to_certify."""
    buf = io.StringIO()
    columns = ("cell_id", "q", "n", "k", "problem_status", "gap_size", "best_d_lower",
               "best_d_lower_kind", "best_d_upper", "best_d_upper_kind", "literature_citations", "grid_anchor_url",
               "record_improvement", "record_date", "discovered_at")
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(columns)
    for row in build_left_to_certify_rows(dataset):
        lo, hi = row["best_bounds"]["d_lower"], row["best_bounds"]["d_upper"]
        writer.writerow([row["cell_id"], *(row["parameters"][p] for p in ("q", "n", "k")),
                         row["problem_status"], _csv_val(row["gap_size"]), lo["value"], lo["kind"],
                         hi["value"] if hi else "", hi["kind"] if hi else "",
                         citation_ids(row["literature_citations"]), row["grid_anchor_url"],
                         _csv_val(row.get("record_improvement", False)), _csv_val(row.get("record_date")),
                         _csv_val(row.get("discovered_at"))])
    return buf.getvalue()


def build_claims_csv(dataset: SiteDataset) -> str:
    """Build deterministic UTF-8 /api/claims.csv ordered by ascending (paper_key, claim_id)."""
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(CLAIMS_CSV_COLUMNS)
    rows: list[tuple[str, str, PaperBundle, dict[str, Any]]] = []
    for pb in dataset.papers:
        for rec in pb.claims:
            rows.append((pb.paper_key, str(rec["claim_id"]), pb, rec))
    rows.sort(key=lambda item: (item[0], item[1]))

    for _, cid, pb, rec in rows:
        p_src = pb.paper_record["source"]
        c_src = rec["source"]
        stmt = rec["statement"]
        params = stmt.get("parameters") if isinstance(stmt.get("parameters"), dict) else {}
        declared = stmt["declared_scope"]
        doi = c_src.get("doi") or p_src.get("doi") or ""
        arxiv = c_src.get("arxiv") or p_src.get("arxiv") or ""
        arxiv_ver = c_src.get("version") or p_src.get("version") or ""
        repo_url = c_src.get("repo_url") or p_src.get("repo_url") or ""
        commit = c_src.get("commit") or p_src.get("commit") or ""
        year = c_src.get("year") if c_src.get("year") is not None else p_src.get("year")
        authors = p_src.get("authors") or c_src.get("authors") or []
        linked_cells = ";".join(str(x) for x in stmt.get("linked_cells", []))
        writer.writerow(
            [
                cid,
                pb.paper_key,
                pb.display_id,
                p_src["title"],
                "; ".join(str(a) for a in authors),
                _csv_val(year),
                str(doi),
                str(arxiv),
                str(arxiv_ver),
                str(repo_url),
                str(commit),
                str(c_src.get("locator", "")),
                str(stmt.get("kind", "")),
                _csv_val(params.get("q")),
                _csv_val(params.get("n")),
                _csv_val(params.get("k")),
                _csv_val(params.get("d_lower")),
                _csv_val(params.get("d_upper")),
                str(declared.get("code_family", "")),
                str(declared.get("distance_mode", "")),
                str(rec["status"]),
                str(rec["highest_trust_level"]),
                linked_cells,
                str(stmt.get("summary", "")),
                f"{pb.html_url}#{claim_anchor_slug(cid)}",
            ]
        )
    return buf.getvalue()


def build_gaps_csv(dataset: SiteDataset) -> str:
    """Build deterministic UTF-8 /api/gaps.csv ordered by ascending (q^n, n, k, q)."""
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(GAPS_CSV_COLUMNS)
    gap_cells = [c for c in dataset.cells_by_id.values() if c.has_gap]
    gap_cells.sort(key=lambda c: (c.q**c.n, c.n, c.k, c.q))
    for c in gap_cells:
        assert c.record is not None
        writer.writerow(
            [
                c.cell_id,
                c.q,
                c.n,
                c.k,
                c.q**c.n,
                c.record["default_family"],
                ";".join(c.gap_sides),
                _csv_val(c.claimed_d_lower),
                _csv_val(c.claimed_d_upper),
                _csv_val(c.certified_d_lower),
                _csv_val(c.certified_d_upper),
                cell_pretty_url_path(c.q, c.n, c.k),
            ]
        )
    return buf.getvalue()
