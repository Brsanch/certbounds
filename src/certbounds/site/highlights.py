"""Data-driven registry highlights for CertBounds crawlability and summary views."""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import re
from typing import Any

from certbounds.site.data import (
    CERTIFIED_TRUST_LEVELS,
    V1_N_MAX,
    V1_N_MIN,
    V1_Q_VALUES,
    CellSummary,
    SiteDataset,
    cell_pretty_url_path,
)

_Q_DIM_LABELS: dict[int, str] = {
    2: "qubit",
    3: "qutrit",
    4: "ququart",
    5: "ququint",
    7: "7-level qudit",
    8: "8-level qudit",
    9: "9-level qudit",
}

_BASELINE_LP_PROFILES = frozenset({"macwilliams_rains_shadow_general_v1"})
_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")


@dataclass(frozen=True)
class ProfileSpec:
    """Display metadata for a specialized certificate profile or obstruction kind."""

    profile_id: str
    title: str
    summary: str
    doc_relpath: str | None
    order: int


_KNOWN_PROFILES: dict[str, ProfileSpec] = {
    "ququart_additive_spectrum_v1": ProfileSpec(
        profile_id="ququart_additive_spectrum_v1",
        title="Additive ququart Singleton exclusions",
        summary=(
            "Binary subspace enumeration, alternating forms and scalar evaluation constraints "
            "exclude Singleton equality for additive ququart stabilizers. "
            "Exact LP duals rule out larger distances."
        ),
        doc_relpath="docs/design/ququart_spectrum.md",
        order=5,
    ),
    "ququart_binary_arc_v1": ProfileSpec(
        profile_id="ququart_binary_arc_v1",
        title="Ququart binary subspace arc exclusions",
        summary=(
            "Additive ququart ceilings from excluding 18 four-dimensional binary subspaces "
            "in dimension 16 with every four summing directly (covers degenerate stabilizers)."
        ),
        doc_relpath="docs/design/ququart_arc.md",
        order=10,
    ),
    "ququart_short_projection_v1": ProfileSpec(
        profile_id="ququart_short_projection_v1",
        title="Short additive ququart projection exclusions",
        summary=(
            "Additive ququart ceilings at (7, 1) and (8, 0) via binary matrix projections "
            "and alternating-form lifts (without F4-linearity assumptions)."
        ),
        doc_relpath="docs/design/ququart_short.md",
        order=15,
    ),
    "ternary_rank7_v1": ProfileSpec(
        profile_id="ternary_rank7_v1",
        title="Seven ternary checks",
        summary=(
            "A length bound excludes distance four from length 23 onward for qutrit "
            "stabilizers with seven checks. The argument allows degeneracy."
        ),
        doc_relpath="docs/design/ternary_rank7.md",
        order=17,
    ),
    "ternary_rank11_v1": ProfileSpec(
        profile_id="ternary_rank11_v1",
        title="Eleven ternary checks",
        summary=(
            "Finite projections exclude distance six at lengths 22 and 23 for qutrit "
            "stabilizers with eleven checks, including degenerate codes."
        ),
        doc_relpath="docs/design/ternary_rank11.md",
        order=18,
    ),
    "ternary_rank13_v1": ProfileSpec(
        profile_id="ternary_rank13_v1",
        title="Thirteen ternary checks",
        summary=(
            "Shortening, coset weights and finite geometry exclude distance seven "
            "for these additive qutrit codes, including degenerate codes."
        ),
        doc_relpath="docs/design/ternary_rank13.md",
        order=19,
    ),
    "ternary_three_site_shortening_v1": ProfileSpec(
        profile_id="ternary_three_site_shortening_v1",
        title="Ternary three-site shortening exclusion",
        summary="Additive qutrit stabilizer ceiling via short-line classification and three-site lifting.",
        doc_relpath="docs/design/ternary_shortening.md",
        order=20,
    ),
    "ternary_coupled_planes_v1": ProfileSpec(
        profile_id="ternary_coupled_planes_v1",
        title="Ternary coupled plane exclusions",
        summary="Pure qutrit stabilizer state ceilings from coupled projection planes.",
        doc_relpath="docs/design/ternary_planes.md",
        order=30,
    ),
    "ternary_mds_projection_v1": ProfileSpec(
        profile_id="ternary_mds_projection_v1",
        title="Ternary projection ceilings",
        summary="Additive qutrit stabilizer ceilings from finite-field projection fibers.",
        doc_relpath="docs/design/ternary_projection.md",
        order=40,
    ),
    "ternary_partial_spread_v1": ProfileSpec(
        profile_id="ternary_partial_spread_v1",
        title="Ternary partial spread ceilings",
        summary="Additive qutrit stabilizer ceilings from disjoint syndrome lines (including degeneracy).",
        doc_relpath="docs/design/ternary_spread.md",
        order=50,
    ),
    "macwilliams_rains_shadow_selfdual_v1": ProfileSpec(
        profile_id="macwilliams_rains_shadow_selfdual_v1",
        title="Self-dual shadow LP Farkas duals",
        summary="Pure self-dual stabilizer state ceilings via exact rational shadow duals.",
        doc_relpath="docs/design/lp_farkas_selfdual_v1.md",
        order=60,
    ),
    "binary_singleton_phase_v1": ProfileSpec(
        profile_id="binary_singleton_phase_v1",
        title="A single short stabilizer and phase sums",
        summary=(
            "At (21, 7) a binary stabilizer of distance six would have exactly one "
            "nonidentity check below weight six. Signed weight sums exclude both possible weights."
        ),
        doc_relpath="docs/design/binary_singleton_phase.md",
        order=64,
    ),
    "binary_cubic_v1": ProfileSpec(
        profile_id="binary_cubic_v1",
        title="Binary cubic signs",
        summary=(
            "Signed weight sums exclude the first forbidden distance for seven qubit "
            "stabilizer parameters. Exact LP duals exclude larger distances."
        ),
        doc_relpath="docs/design/binary_cubic.md",
        order=63,
    ),
    "binary_projection_split_v1": ProfileSpec(
        profile_id="binary_projection_split_v1",
        title="Five-site projection parity for qubits",
        summary=(
            "Projection parity forces a short stabilizer at distance six. "
            "Three exact character sums exclude each possible weight, including degenerate codes."
        ),
        doc_relpath="docs/design/binary_projection_split.md",
        order=65,
    ),
    "binary_stabilizer_cases_v1": ProfileSpec(
        profile_id="binary_stabilizer_cases_v1",
        title="Binary stabilizer case-split LP duals",
        summary="Additive qubit stabilizer ceilings via exact integer case-split Farkas duals.",
        doc_relpath="docs/design/binary_stabilizer_cases.md",
        order=70,
    ),
    "binary_refined_shadow_v1": ProfileSpec(
        profile_id="binary_refined_shadow_v1",
        title="Binary refined shadow LP duals",
        summary="Additive qubit stabilizer ceilings from refined shadow weight inequalities.",
        doc_relpath="docs/design/refined_shadow.md",
        order=80,
    ),
    "binary_residue_v1": ProfileSpec(
        profile_id="binary_residue_v1",
        title="Binary uniform-projection residue ceilings",
        summary="Additive qubit stabilizer ceilings from finite-difference residue constraints.",
        doc_relpath="docs/design/residue.md",
        order=90,
    ),
    "binary_sections_v1": ProfileSpec(
        profile_id="binary_sections_v1",
        title="Binary section LP duals",
        summary="Additive qubit stabilizer ceilings from coordinate-section enumerator relations.",
        doc_relpath="docs/design/binary_sections.md",
        order=100,
    ),
    "binary_shadow_pairs_v1": ProfileSpec(
        profile_id="binary_shadow_pairs_v1",
        title="Binary self-dual shadow pair packing",
        summary="Pure binary self-dual stabilizer state ceiling from weight-five shadow pair capacities.",
        doc_relpath="docs/design/residue.md",
        order=110,
    ),
    "class_nonexistence_lrat": ProfileSpec(
        profile_id="class_nonexistence_lrat",
        title="Class-level SAT/LRAT UNSAT exclusions",
        summary="Universal stabilizer nonexistence verified by cake_lpr against pinned CNF encodings.",
        doc_relpath="docs/design/graph_state_selfdual_v1.md",
        order=120,
    ),
    "ququart_linear_arcs_v1": ProfileSpec(
        profile_id="ququart_linear_arcs_v1",
        title="F4-linear ququart Singleton exclusions (subfamily)",
        summary=(
            "Scoped upper bounds for F4-linear ququart stabilizers; "
            "general additive stabilizer ceilings on the main grid remain unrestricted."
        ),
        doc_relpath="docs/design/ququart_linear.md",
        order=200,
    ),
}


def _spec_for_profile(profile_id: str) -> ProfileSpec:
    spec = _KNOWN_PROFILES.get(profile_id)
    if spec is not None:
        return spec
    title = profile_id.replace("_", " ").strip()
    if title:
        title = title[0].upper() + title[1:]
    return ProfileSpec(
        profile_id=profile_id,
        title=title or profile_id,
        summary=f"Certified bounds backed by profile {profile_id}.",
        doc_relpath=None,
        order=500,
    )


@dataclass(frozen=True)
class HighlightEntry:
    """Single highlighted cell or scoped subfamily bound."""

    cell_id: str
    q: int
    n: int
    k: int
    d_lower: int | None
    d_upper: int | None
    is_exact: bool
    trust_level: str
    code_family: str
    distance_mode: str
    certificate_kind: str
    profile_id: str | None = None
    subfamily_direction: str | None = None
    subfamily_value: int | None = None

    @property
    def url_path(self) -> str:
        return cell_pretty_url_path(self.q, self.n, self.k)

    @property
    def param_text(self) -> str:
        if self.subfamily_value is not None and self.subfamily_direction is not None:
            op = "<=" if self.subfamily_direction == "upper" else ">="
            return f"[[{self.n}, {self.k}, {op} {self.subfamily_value}]]_{self.q}"
        if self.is_exact and self.d_lower is not None:
            return f"[[{self.n}, {self.k}, {self.d_lower}]]_{self.q}"
        if self.d_lower is not None and self.d_upper is not None:
            return f"[[{self.n}, {self.k}, {self.d_lower}-{self.d_upper}]]_{self.q}"
        if self.d_lower is not None:
            return f"[[{self.n}, {self.k}, >= {self.d_lower}]]_{self.q}"
        if self.d_upper is not None:
            return f"[[{self.n}, {self.k}, <= {self.d_upper}]]_{self.q}"
        return f"[[{self.n}, {self.k}, d]]_{self.q}"

    def to_dict(self) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "cell_id": self.cell_id,
            "q": self.q,
            "n": self.n,
            "k": self.k,
            "parameter": self.param_text,
            "d_lower": self.d_lower,
            "d_upper": self.d_upper,
            "is_exact_certified": self.is_exact,
            "trust_level": self.trust_level,
            "code_family": self.code_family,
            "distance_mode": self.distance_mode,
            "certificate_kind": self.certificate_kind,
            "cell_html_url": self.url_path,
        }
        if self.profile_id is not None:
            payload["profile"] = self.profile_id
        if self.subfamily_direction is not None and self.subfamily_value is not None:
            payload["subfamily_direction"] = self.subfamily_direction
            payload["subfamily_value"] = self.subfamily_value
        return payload


@dataclass(frozen=True)
class ProfileGroup:
    """Group of highlighted cells sharing a specialized proof profile or kind."""

    spec: ProfileSpec
    is_subfamily: bool
    entries: tuple[HighlightEntry, ...]

    @property
    def exact_count(self) -> int:
        if self.is_subfamily:
            return 0
        return sum(1 for item in self.entries if item.is_exact)

    def to_dict(self) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "profile_id": self.spec.profile_id,
            "title": self.spec.title,
            "summary": self.spec.summary,
            "doc_relpath": self.spec.doc_relpath,
            "is_subfamily": self.is_subfamily,
            "count": len(self.entries),
            "entries": [item.to_dict() for item in self.entries],
        }
        if not self.is_subfamily:
            payload["exact_count"] = self.exact_count
        return payload


@dataclass(frozen=True)
class QHighlights:
    """Per-dimension highlight summary and nontrivial direct exact witnesses."""

    q: int
    dim_label: str
    cells_total: int
    exact_certified: int
    l3_lower: int
    l3_upper: int
    direct_exact_entries: tuple[HighlightEntry, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "q": self.q,
            "dim_label": self.dim_label,
            "cells_total": self.cells_total,
            "exact_certified": self.exact_certified,
            "l3_lower": self.l3_lower,
            "l3_upper": self.l3_upper,
            "direct_exact_d3plus_count": len(self.direct_exact_entries),
            "direct_exact_d3plus": [item.to_dict() for item in self.direct_exact_entries],
        }


@dataclass(frozen=True)
class SiteHighlights:
    """Deterministic registry highlights derived strictly from committed cells and certificates."""

    cells_total: int
    certified_lower_total: int
    certified_upper_total: int
    exact_certified_total: int
    l3_lower_total: int
    l3_upper_total: int
    papers_total: int
    claims_total: int
    paper_bounds_certified: int
    paper_bounds_total: int
    by_q: tuple[QHighlights, ...]
    obstruction_groups: tuple[ProfileGroup, ...]
    subfamily_groups: tuple[ProfileGroup, ...]

    @property
    def specialized_obstruction_count(self) -> int:
        return sum(len(group.entries) for group in self.obstruction_groups)

    @property
    def direct_exact_total(self) -> int:
        return sum(len(item.direct_exact_entries) for item in self.by_q)


def _read_cert_profile(
    repo_root: Path,
    artifact_id: Any,
    cache: dict[str, str | None],
) -> str | None:
    if not isinstance(artifact_id, str) or not artifact_id.startswith("sha256:"):
        return None
    if artifact_id in cache:
        return cache[artifact_id]
    digest = artifact_id.split(":", 1)[1]
    if not _SHA256_HEX_RE.fullmatch(digest):
        cache[artifact_id] = None
        return None
    cert_path = repo_root / "certificates" / "sha256" / digest[:2] / f"{digest}.cert.json"
    if not cert_path.is_file():
        cache[artifact_id] = None
        return None
    try:
        payload = json.loads(cert_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        cache[artifact_id] = None
        return None
    lp = payload.get("lp_farkas")
    profile = lp.get("encoding_profile") if isinstance(lp, dict) else None
    result = profile if isinstance(profile, str) and profile else None
    cache[artifact_id] = result
    return result


def certificate_profile(root: Path, certificate: dict[str, Any]) -> ProfileSpec | None:
    """Resolve a proof by artifact, even when one cell has several upper bounds."""
    kind = certificate["certificate_kind"]
    if kind == "class_nonexistence_lrat":
        return _spec_for_profile(kind)
    if kind == "lp_farkas_exact":
        profile = _read_cert_profile(root, certificate["artifact_id"], {})
        if not profile:
            raise ValueError(f"Missing LP profile for {certificate['artifact_id']}")
        if profile not in _BASELINE_LP_PROFILES:
            return _spec_for_profile(profile)
    return None


def _is_direct_lower_witness(lower_entry: dict[str, Any]) -> bool:
    cert = lower_entry.get("certificate")
    if not isinstance(cert, dict):
        return False
    kind = str(cert.get("certificate_kind") or "")
    if kind in {"stabilizer_and_lrat", "stabilizer_cut_rank"}:
        return True
    if kind == "lean_theorem":
        decl = str(cert.get("lean_decl") or "")
        return ".Witnesses." in decl
    return False


def _entry_sort_key(entry: HighlightEntry) -> tuple[int, int, int, str]:
    return (entry.q, entry.n, entry.k, entry.cell_id)


def _build_entry(
    summary: CellSummary,
    bound: dict[str, Any],
    *,
    profile_id: str | None = None,
    subfamily_direction: str | None = None,
    subfamily_value: int | None = None,
) -> HighlightEntry:
    scope = bound.get("scope") if isinstance(bound.get("scope"), dict) else {}
    cert = bound.get("certificate") if isinstance(bound.get("certificate"), dict) else {}
    trust = str(bound.get("trust_level") or "")
    if subfamily_direction is not None and subfamily_value is not None:
        is_exact = False
        d_lower = subfamily_value if subfamily_direction == "lower" else None
        d_upper = subfamily_value if subfamily_direction == "upper" else None
    else:
        is_exact = bool(summary.is_exact_certified and not summary.has_gap)
        d_lower = summary.certified_d_lower
        d_upper = summary.certified_d_upper
        if is_exact and summary.exact_trust_level:
            trust = summary.exact_trust_level
    return HighlightEntry(
        cell_id=summary.cell_id,
        q=summary.q,
        n=summary.n,
        k=summary.k,
        d_lower=d_lower,
        d_upper=d_upper,
        is_exact=is_exact,
        trust_level=trust,
        code_family=str(scope.get("code_family") or "additive_stabilizer"),
        distance_mode=str(scope.get("distance_mode") or ("pure" if summary.k == 0 else "degenerate")),
        certificate_kind=str(cert.get("certificate_kind") or ""),
        profile_id=profile_id,
        subfamily_direction=subfamily_direction,
        subfamily_value=subfamily_value,
    )


def collect_highlights(dataset: SiteDataset) -> SiteHighlights:
    """Derive deterministic highlights from committed cells and certificate metadata."""
    profile_cache: dict[str, str | None] = {}
    obstruction_buckets: dict[str, list[HighlightEntry]] = defaultdict(list)
    subfamily_buckets: dict[str, list[HighlightEntry]] = defaultdict(list)
    direct_exact_by_q: dict[int, list[HighlightEntry]] = defaultdict(list)

    v1_cells = [
        cs
        for cs in dataset.cells_by_id.values()
        if cs.q in V1_Q_VALUES and V1_N_MIN <= cs.n <= V1_N_MAX and 0 <= cs.k <= cs.n
    ]

    for cs in v1_cells:
        rec = cs.record
        if not isinstance(rec, dict):
            continue
        cert_blk = rec.get("certified") if isinstance(rec.get("certified"), dict) else {}
        lo_entry = cert_blk.get("d_lower") if isinstance(cert_blk.get("d_lower"), dict) else None
        hi_entry = cert_blk.get("d_upper") if isinstance(cert_blk.get("d_upper"), dict) else None

        if hi_entry is not None and hi_entry.get("trust_level") in CERTIFIED_TRUST_LEVELS:
            hi_cert = hi_entry.get("certificate") if isinstance(hi_entry.get("certificate"), dict) else {}
            hi_kind = str(hi_cert.get("certificate_kind") or "")
            if hi_kind == "class_nonexistence_lrat":
                obstruction_buckets["class_nonexistence_lrat"].append(
                    _build_entry(cs, hi_entry, profile_id="class_nonexistence_lrat")
                )
            elif hi_kind == "lp_farkas_exact":
                profile = _read_cert_profile(dataset.repo_root, hi_cert.get("artifact_id"), profile_cache)
                if profile and profile not in _BASELINE_LP_PROFILES:
                    obstruction_buckets[profile].append(
                        _build_entry(cs, hi_entry, profile_id=profile)
                    )

        if (
            lo_entry is not None
            and lo_entry.get("trust_level") in CERTIFIED_TRUST_LEVELS
            and cs.is_exact_certified
            and not cs.has_gap
            and (cs.certified_d_lower or 0) >= 3
            and _is_direct_lower_witness(lo_entry)
        ):
            direct_exact_by_q[cs.q].append(_build_entry(cs, lo_entry))

        for sub in rec.get("subfamily_bounds") or []:
            if not isinstance(sub, dict):
                continue
            sub_dir = str(sub.get("direction") or "")
            sub_bound = sub.get("bound") if isinstance(sub.get("bound"), dict) else None
            if not sub_bound or sub_bound.get("trust_level") not in CERTIFIED_TRUST_LEVELS:
                continue
            sub_cert = sub_bound.get("certificate") if isinstance(sub_bound.get("certificate"), dict) else {}
            sub_kind = str(sub_cert.get("certificate_kind") or "")
            sub_val = sub_bound.get("value")
            if not isinstance(sub_val, int):
                continue
            profile: str | None = None
            if sub_kind == "lp_farkas_exact":
                profile = _read_cert_profile(dataset.repo_root, sub_cert.get("artifact_id"), profile_cache)
                if profile in _BASELINE_LP_PROFILES:
                    profile = None
            elif sub_kind == "class_nonexistence_lrat":
                profile = "class_nonexistence_lrat"
            if profile:
                subfamily_buckets[profile].append(
                    _build_entry(
                        cs,
                        sub_bound,
                        profile_id=profile,
                        subfamily_direction=sub_dir,
                        subfamily_value=sub_val,
                    )
                )

    def _freeze_groups(
        buckets: dict[str, list[HighlightEntry]],
        *,
        is_subfamily: bool,
    ) -> tuple[ProfileGroup, ...]:
        groups: list[ProfileGroup] = []
        for profile_id, items in buckets.items():
            if not items:
                continue
            spec = _spec_for_profile(profile_id)
            groups.append(
                ProfileGroup(
                    spec=spec,
                    is_subfamily=is_subfamily,
                    entries=tuple(sorted(items, key=_entry_sort_key)),
                )
            )
        groups.sort(key=lambda g: (g.spec.order, g.spec.profile_id))
        return tuple(groups)

    by_q_list: list[QHighlights] = []
    for q in V1_Q_VALUES:
        q_cells = [cs for cs in v1_cells if cs.q == q]
        by_q_list.append(
            QHighlights(
                q=q,
                dim_label=_Q_DIM_LABELS.get(q, f"q={q}"),
                cells_total=len(q_cells),
                exact_certified=sum(1 for cs in q_cells if cs.is_exact_certified and not cs.has_gap),
                l3_lower=sum(1 for cs in q_cells if cs.certified_d_lower_trust == "L3"),
                l3_upper=sum(1 for cs in q_cells if cs.certified_d_upper_trust == "L3"),
                direct_exact_entries=tuple(sorted(direct_exact_by_q.get(q, []), key=_entry_sort_key)),
            )
        )

    claims_total = sum(pb.counts.get("total", 0) for pb in dataset.papers)
    paper_bounds_certified = sum(pb.bound_counts.get("certified", 0) for pb in dataset.papers)
    paper_bounds_total = sum(pb.bound_counts.get("total", 0) for pb in dataset.papers)

    return SiteHighlights(
        cells_total=len(v1_cells),
        certified_lower_total=sum(1 for cs in v1_cells if cs.certified_d_lower is not None),
        certified_upper_total=sum(1 for cs in v1_cells if cs.certified_d_upper is not None),
        exact_certified_total=sum(1 for cs in v1_cells if cs.is_exact_certified and not cs.has_gap),
        l3_lower_total=sum(1 for cs in v1_cells if cs.certified_d_lower_trust == "L3"),
        l3_upper_total=sum(1 for cs in v1_cells if cs.certified_d_upper_trust == "L3"),
        papers_total=len(dataset.papers),
        claims_total=claims_total,
        paper_bounds_certified=paper_bounds_certified,
        paper_bounds_total=paper_bounds_total,
        by_q=tuple(by_q_list),
        obstruction_groups=_freeze_groups(obstruction_buckets, is_subfamily=False),
        subfamily_groups=_freeze_groups(subfamily_buckets, is_subfamily=True),
    )


def build_highlights_feed(dataset: SiteDataset) -> dict[str, Any]:
    """Build machine-readable /api/highlights.json from committed cells and certificates."""
    highlights = collect_highlights(dataset)
    return {
        "schema_version": "1.2",
        "totals": {
            "cells_total": highlights.cells_total,
            "cells_with_certified_lower": highlights.certified_lower_total,
            "cells_with_certified_upper": highlights.certified_upper_total,
            "cells_exact_certified": highlights.exact_certified_total,
            "cells_l3_lower": highlights.l3_lower_total,
            "cells_l3_upper": highlights.l3_upper_total,
            "papers_total": highlights.papers_total,
            "claims_total": highlights.claims_total,
            "paper_bounds_certified": highlights.paper_bounds_certified,
            "paper_bounds_total": highlights.paper_bounds_total,
            "specialized_obstructions_total": highlights.specialized_obstruction_count,
            "direct_exact_d3plus_total": highlights.direct_exact_total,
        },
        "by_q": [item.to_dict() for item in highlights.by_q],
        "obstruction_groups": [group.to_dict() for group in highlights.obstruction_groups],
        "subfamily_groups": [group.to_dict() for group in highlights.subfamily_groups],
    }
