"""Stand-behind additive-stabilizer bounds for every v1 slot, without new records.

Computed closure is presentation data, never a new L2/L3 certification. Scope is
retained during closure: a weaker pure or linear premise can enable a rule that
the strongest additive/degenerate premise cannot.
"""

from __future__ import annotations

from collections import Counter, deque
from dataclasses import dataclass, replace
from typing import Any, Mapping, Sequence

from certbounds.propagation import seed_pure_to, validate_single_propagation_step
from certbounds.semantics import is_subfamily_of

FAMILY = "additive_stabilizer"
PROBLEM_STATUS_LABELS = {
    "exact_certified": "Exact L2/L3",
    "certified": "Certified L2/L3",
    "runnable_unchecked": "Runnable, not yet checked",
    "closed_literature_needs_result": "Closed in literature, needs result",
    "closed_computed_needs_result": "Closed (computed), needs result",
    "open_gap": "Open, gap >= 1",
    "open_nothing_known": "Open, nothing known",
    "open_upper_unknown": "Open, upper unknown",
}
PROBLEM_STATUS_CLASSES = {
    "exact_certified": "cell-exact",
    "certified": "cell-open",
    "runnable_unchecked": "cell-runnable",
    "closed_literature_needs_result": "cell-closed-literature",
    "closed_computed_needs_result": "cell-closed-computed",
    "open_gap": "cell-gap",
    "open_nothing_known": "cell-unknown",
    "open_upper_unknown": "cell-upper-unknown",
}


def original_citations(sources: Sequence[Mapping[str, Any]]) -> list[dict[str, Any]]:
    """Copy only recorded original identifiers and their recorded bibliography."""
    citations = []
    for source in sources:
        if source.get("doi") or source.get("arxiv"):
            citations.append({key: source[key] for key in
                              ("doi", "arxiv", "authors", "title", "year") if key in source})
    return _unique_citations(citations)


def _unique_citations(citations: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    by_id = {(c.get("doi", ""), c.get("arxiv", "")): c for c in citations}
    return [by_id[key] for key in sorted(by_id)]


@dataclass(frozen=True)
class BestBound:
    value: int
    kind: str
    basis: str
    family: str = FAMILY
    mode: str = "degenerate"
    subfamily: str | None = None
    citations: tuple[dict[str, Any], ...] = ()
    pure_to: float | int | None = None
    trust_level: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {"value": self.value, "kind": self.kind, "basis": self.basis}

    def validator_bound(self) -> dict[str, Any]:
        scope = {"code_family": self.family, "distance_mode": self.mode, "assumptions": []}
        if self.subfamily:
            scope["subfamily"] = self.subfamily
        # L2 here satisfies the validator's premise guard ONLY. The output kind
        # is assigned below and never becomes certified through this adapter.
        return {"value": self.value, "trust_level": "L2", "scope": scope}


# New-record badge window: 6 months = 183 days, measured from the certification date.
NEW_RECORD_WINDOW_DAYS = 183


def record_badge_active(discovered_at: str | None, as_of: "date | None" = None,
                        novelty_status: str | None = None) -> bool:
    """True only while the ORIGINAL discovery date (first public arXiv/publication date,
    or CertBounds' own first public certification for results it found) is within
    NEW_RECORD_WINDOW_DAYS. A certification or re-certification date never starts the
    window, and re_certification_only never earns a badge."""
    from datetime import date, datetime

    if novelty_status == "re_certification_only":
        return False
    if not discovered_at:
        return False
    try:
        discovered = datetime.fromisoformat(str(discovered_at).replace("Z", "+00:00")).date()
    except ValueError:
        return False
    today = as_of or date.today()
    return 0 <= (today - discovered).days < NEW_RECORD_WINDOW_DAYS


def _compute_record(record: Mapping[str, Any], lit_sides: Mapping[str, list[BestBound]],
                    cert: Mapping[str, int | None]) -> dict[str, Any]:
    """Certified-beats-published: certified L2/L3 bound strictly better than the best
    published bound with a verified original (doi/arxiv) citation. Codetables-only
    claimed values never count as the published baseline."""
    best: dict[str, Any] | None = None
    for side in ("d_lower", "d_upper"):
        cv = cert.get(side)
        lits = [b for b in lit_sides.get(side, []) if b.citations]
        if cv is None or not lits:
            continue
        if side == "d_lower":
            pub = max(lits, key=lambda b: b.value)
            improves = cv > pub.value
        else:
            pub = min(lits, key=lambda b: b.value)
            improves = cv < pub.value
        if not improves:
            continue
        entry = (record.get("certified") or {}).get(side) or {}
        cert_meta = entry.get("certificate") or {}
        # Re-certifying a known closed form (e.g. the quantum Singleton bound)
        # is never a new record, even when it is tighter than a published number.
        if (cert_meta.get("certificate_kind") == "closed_form_bound"
                and cert_meta.get("bound_formula") == "quantum_singleton"):
            continue
        cand = {
            "record_side": side,
            "record_previous_published": pub.value,
            "record_certified_value": cv,
            "record_citations": tuple(pub.citations),
            "record_date": str(entry.get("verified_at")) if entry.get("verified_at") else None,
            "discovered_at": str(record["discovered_at"]) if record.get("discovered_at") else None,
        }
        if best is None:
            best = cand
    if best is None:
        return {"record_improvement": False}
    best["record_improvement"] = True
    return best


@dataclass(frozen=True)
class PinnedAuthorArtifact:
    """Explicitly vetted public author artifact; URLs/commits alone do not opt in.

    A caller must establish authorship, public availability, and runnability
    before recording one. No such registry entries are currently supplied.
    """

    cell_id: str
    side: str
    repo_url: str
    commit: str
    command: str
    original_identifier: str

    def __post_init__(self) -> None:
        import re

        if (self.side not in {"d_lower", "d_upper"}
                or not self.repo_url.startswith("https://")
                or not re.fullmatch(r"[0-9a-f]{40}", self.commit)
                or not self.command.strip()
                or not self.original_identifier.startswith(("doi:", "arxiv:"))):
            raise ValueError("Runnable artifacts require an original citation, public URL, pin, and command")


@dataclass(frozen=True)
class SlotProblem:
    cell_id: str
    q: int
    n: int
    k: int
    problem_status: str
    d_lower: BestBound
    d_upper: BestBound | None
    literature_citations: tuple[dict[str, Any], ...]
    source_status: str
    record_improvement: bool = False
    record_date: str | None = None
    discovered_at: str | None = None
    record_side: str | None = None
    record_previous_published: int | None = None
    record_certified_value: int | None = None
    record_citations: tuple[dict[str, Any], ...] = ()

    @property
    def gap_size(self) -> int | None:
        return self.d_upper.value - self.d_lower.value if self.d_upper else None

    @property
    def label(self) -> str:
        if self.problem_status == "open_gap":
            return f"Open, gap = {self.gap_size}"
        return PROBLEM_STATUS_LABELS[self.problem_status]

    def to_dict(self) -> dict[str, Any]:
        return {
            "problem_status": self.problem_status,
            "problem_status_label": self.label,
            "best_bounds": {"d_lower": self.d_lower.to_dict(),
                            "d_upper": self.d_upper.to_dict() if self.d_upper else None},
            "gap_size": self.gap_size,
            "literature_citations": list(self.literature_citations),
            "source_status": self.source_status,
            "record_improvement": self.record_improvement,
            "record_date": self.record_date,
            "discovered_at": self.discovered_at,
        }


def status_counts(slots: Sequence[SlotProblem]) -> dict[str, int]:
    counts = Counter(slot.problem_status for slot in slots)
    return {status: counts[status] for status in PROBLEM_STATUS_LABELS}


def compute_left_to_certify(
    records: Mapping[str, dict[str, Any]],
    claims: Sequence[dict[str, Any]],
    *,
    runnable_artifacts: Sequence[PinnedAuthorArtifact] = (),
    q_values: tuple[int, ...] = (2, 3, 4, 5, 7, 8, 9),
    n_max: int = 30,
) -> dict[str, SlotProblem]:
    """Build deterministic bounds and status; raise on contradictory bounds.

    Literature is identified by original doi/arxiv records, never a table-only
    reference. Only explicitly parameterized, explicitly linked claims apply.
    """
    # One strongest fact per scope, purity, kind and citation set, preserving premises
    # needed by subsequent propagation even when they lose the displayed tie.
    facts: dict[tuple[Any, ...], BestBound] = {}
    pending: deque[tuple[Any, ...]] = deque()
    direct_cert: dict[tuple[int, int, int, str], int] = {}

    def add(q: int, n: int, k: int, side: str, bound: BestBound) -> None:
        if q not in q_values or not (1 <= n <= n_max and 0 <= k <= n) or bound.value < 1:
            return
        if side == "d_lower" and bound.pure_to is None:
            bound = replace(bound, pure_to=seed_pure_to({"q": q, "n": n, "k": k},
                                                      bound.validator_bound()))
        citation_key = tuple((c.get("doi", ""), c.get("arxiv", "")) for c in bound.citations)
        key = (q, n, k, side, bound.family, bound.mode, bound.subfamily, bound.kind,
               bound.trust_level, citation_key, bound.pure_to)
        current = facts.get(key)
        if current is not None and (bound.value <= current.value if side == "d_lower"
                                    else bound.value >= current.value):
            return
        facts[key] = bound
        pending.append(key)

    def record_bound(q: int, n: int, k: int, side: str, entry: dict[str, Any],
                     kind: str, basis: str, citations: Sequence[dict[str, Any]]) -> None:
        scope = entry.get("scope") or {}
        family, mode = scope.get("code_family"), scope.get("distance_mode")
        if scope.get("assumptions") or (k == 0 and mode != "pure"):
            return
        if side == "d_lower":
            if not is_subfamily_of(family, FAMILY):
                return
        elif (not is_subfamily_of(FAMILY, family) or scope.get("subfamily")
              or (k >= 1 and mode != "degenerate")):
            return
        raw_trust = entry.get("trust_level")
        if kind == "certified":
            trust_level = raw_trust if raw_trust in {"L2", "L3"} else "L2"
        elif kind == "literature":
            trust_level = "L1" if raw_trust == "L1" else "L0"
        else:
            trust_level = None
        bound = BestBound(entry["value"], kind, basis, family, mode,
                          scope.get("subfamily"), tuple(citations), trust_level=trust_level)
        add(q, n, k, side, bound)
        if kind == "certified":
            direct_cert[q, n, k, side] = bound.value

    for cell_id, record in sorted(records.items()):
        q, n, k = (record["parameters"][p] for p in ("q", "n", "k"))
        for side in ("d_lower", "d_upper"):
            entry = (record.get("certified") or {}).get(side)
            if entry and entry.get("trust_level") in {"L2", "L3"}:
                cert_kind = (entry.get("certificate") or {}).get("certificate_kind", "certificate")
                record_bound(q, n, k, side, entry, "certified",
                             f"{entry['trust_level']} {cert_kind}", ())
            entry = (record.get("claimed") or {}).get(side)
            if entry:
                citations = original_citations(entry.get("sources") or [])
                if citations:
                    record_bound(q, n, k, side, entry, "literature", "original paper", citations)

    for claim in sorted(claims, key=lambda c: c["claim_id"]):
        statement = claim["statement"]
        citations = original_citations([claim["source"]])
        if not citations:
            continue
        claim_trust = (
            "L1"
            if claim.get("highest_trust_level") == "L1" or claim.get("status") == "reproduced"
            else "L0"
        )
        linked = set(statement.get("linked_cells", []))
        # The cell projection keeps only improvements. A table row that ties
        # the certificate still establishes the published comparison value.
        for row in statement.get("cell_bounds", []):
            q, n, k = (row[p] for p in ("q", "n", "k"))
            if row["cell_id"] != f"q{q}-n{n}-k{k}" or row["cell_id"] not in linked:
                continue
            scope = dict(statement["declared_scope"], code_family=row["code_family"],
                         distance_mode=row["distance_mode"])
            entry = {"value": row["value"], "trust_level": claim_trust, "scope": scope}
            record_bound(q, n, k, "d_" + row["direction"], entry,
                         "literature", "original paper claim", citations)

        params = statement.get("parameters") or {}
        if not all(p in params for p in ("q", "n", "k")):
            continue
        q, n, k = (params[p] for p in ("q", "n", "k"))
        if f"q{q}-n{n}-k{k}" not in linked:
            continue
        for side in ("d_lower", "d_upper"):
            if params.get(side) is not None:
                entry = {
                    "value": params[side],
                    "trust_level": claim_trust,
                    "scope": statement["declared_scope"],
                }
                record_bound(q, n, k, side, entry, "literature", "original paper claim", citations)

    for q in q_values:
        for n in range(1, n_max + 1):
            for k in range(n + 1):
                mode = "pure" if k == 0 else "degenerate"
                add(q, n, k, "d_lower", BestBound(1, "computed", "trivial d >= 1", mode=mode))
                if k >= 1:
                    add(q, n, k, "d_upper", BestBound((n - k) // 2 + 1, "computed", "quantum Singleton"))
                else:
                    # k = 0 default distance mode is pure; the pure-distance quantum
                    # Singleton bound d <= floor(n/2)+1 is Lean-proved in
                    # CertBounds.Pure.pure_singleton_upperBound (Rains, arXiv:quant-ph/9703048,
                    # Theorem 2, pure case). Computed here, not certified.
                    add(q, n, k, "d_upper", BestBound(n // 2 + 1, "computed",
                                                      "pure-distance quantum Singleton", mode="pure"))

    while pending:
        key = pending.popleft()
        q, n, k, side = key[:4]
        premise = facts[key]
        direction = "lower" if side == "d_lower" else "upper"
        step = 1 if direction == "lower" else -1
        targets = (("lengthening", n + step, k, premise.value),
                   ("puncturing", n - step, k, premise.value - step),
                   ("subcode", n, k - step, premise.value))
        if direction == "lower":
            targets += (("shortening", n - 1, k + 1, premise.value - 1),)
        for rule, dn, dk, value in targets:
            if direction == "lower" and rule == "subcode" and dk == 0:
                assert premise.pure_to is not None
                value = int(min(premise.pure_to, value))
            if not (1 <= dn <= n_max and 0 <= dk <= dn) or value < 1:
                continue
            derived = BestBound(value, "literature" if premise.kind == "literature" else "computed",
                                f"propagation {rule} from q{q}-n{n}-k{k}",
                                mode="pure" if dk == 0 else "degenerate", citations=premise.citations,
                                trust_level=(premise.trust_level or "L0") if premise.kind == "literature" else None)
            check = validate_single_propagation_step(
                rule=rule, direction=direction,
                parent_params={"q": q, "n": n, "k": k}, premise_bound=premise.validator_bound(),
                derived_params={"q": q, "n": dn, "k": dk}, derived_bound=derived.validator_bound(),
                premise_pure_to=premise.pure_to)
            if check.ok:
                add(q, dn, dk, side, replace(derived, pure_to=check.pure_to))

    by_slot: dict[tuple[int, int, int], dict[str, list[BestBound]]] = {}
    for key, bound in facts.items():
        by_slot.setdefault(key[:3], {"d_lower": [], "d_upper": []})[key[3]].append(bound)
    runnable = {(a.cell_id, a.side) for a in runnable_artifacts}
    result = {}

    def bound_rank(b: BestBound) -> tuple[int, int]:
        # Equal-value tie-break on both sides:
        #   certified (L3 > L2) > computed (c) > literature (lit, L1 > L0),
        # so ^lit only renders when strictly tighter than Singleton or computed propagation.
        # Within the same tier, prefer direct/closed-form bounds over propagated ones.
        if b.kind == "certified":
            tier = 5 if (b.trust_level == "L3" or b.basis.startswith("L3 ")) else 4
        elif b.kind == "computed":
            tier = 3
        else:
            tier = 2 if b.trust_level == "L1" else 1
        direct = 0 if b.basis.startswith("propagation ") else 1
        return (tier, direct)

    for (q, n, k), sides in sorted(by_slot.items()):
        cell_id = f"q{q}-n{n}-k{k}"
        lower = max(sides["d_lower"], key=lambda b: (b.value, *bound_rank(b)))
        upper = (
            min(sides["d_upper"], key=lambda b: (b.value, -bound_rank(b)[0], -bound_rank(b)[1]))
            if sides["d_upper"] else None
        )
        if upper and lower.value > upper.value:
            raise ValueError(f"Inconsistent stand-behind bounds for {cell_id}: {lower.value} > {upper.value}")
        cert_lo = direct_cert.get((q, n, k, "d_lower"))
        cert_hi = direct_cert.get((q, n, k, "d_upper"))
        record = records.get(cell_id, {})
        claimed = record.get("claimed") or {}
        claimed_lower = (claimed.get("d_lower") or {}).get("value")
        claimed_upper = (claimed.get("d_upper") or {}).get("value")
        claimed_gap = ((claimed_lower is not None and (cert_lo is None or claimed_lower > cert_lo))
                       or (claimed_upper is not None and (cert_hi is None or claimed_upper < cert_hi)))
        closed = upper is not None and lower.value == upper.value
        # "Closed in literature" only when an original-paper-derived bound is one of the
        # two meeting sides; a literature bound that lost the displayed tie does not count.
        # A certified bound that merely meets an uncertified literature side is not
        # "Certified L2/L3": the literature ceiling still needs a result.
        meeting_literature = (lower.kind == "literature" or
                              (upper is not None and upper.kind == "literature"))
        meeting_computed = (lower.kind == "computed" or
                            (upper is not None and upper.kind == "computed"))
        both_certified = cert_lo is not None and cert_hi is not None
        if both_certified and cert_lo == cert_hi and not claimed_gap:
            status = "exact_certified"
        elif (closed and (meeting_literature or meeting_computed)
              and (cert_lo is not None or cert_hi is not None)):
            # A displayed side that is literature or computed (it beats every certified
            # bound on its side) closes the gap, so the slot is not "Certified L2/L3"
            # even when the other side, or a weaker bound on the same side, is
            # certified: the uncertified side still needs a result.  Literature takes
            # precedence when both kinds meet.  Uncertified closures fall through so
            # runnable artifacts keep priority.
            status = ("closed_literature_needs_result" if meeting_literature
                      else "closed_computed_needs_result")
        elif cert_lo is not None or cert_hi is not None:
            status = "certified"
        elif any((cell_id, side) in runnable for side in ("d_lower", "d_upper")):
            status = "runnable_unchecked"
        elif closed:
            status = "closed_literature_needs_result" if meeting_literature else "closed_computed_needs_result"
        elif upper:
            status = "open_gap"
        else:
            status = "open_upper_unknown" if lower.value > 1 else "open_nothing_known"
        # A stronger trust level wins a tie without erasing the publication
        # that attains the same value. Only cite propagation when it won.
        citations = _unique_citations([
            c for side, best in (("d_lower", lower), ("d_upper", upper)) if best is not None
            for b in sides[side] if b is best or (
                b.kind == "literature" and b.value == best.value and best.kind == "certified"
                and not b.basis.startswith("propagation ")
            )
            for c in b.citations
        ])
        has_direct_lit_citation = any(
            b.citations
            for sd in ("d_lower", "d_upper")
            for b in sides[sd]
            if b.kind == "literature" and not b.basis.startswith("propagation ")
        )
        has_claimed_bound = claimed_lower is not None or claimed_upper is not None
        source_status = ("original source identified" if (citations or has_direct_lit_citation) else
                         "bound known, original source not identified" if has_claimed_bound else
                         "no literature bound recorded")
        rec_info = _compute_record(
            record,
            {sd: [b for b in sides[sd] if b.kind == "literature"] for sd in ("d_lower", "d_upper")},
            {"d_lower": cert_lo, "d_upper": cert_hi},
        )
        result[cell_id] = SlotProblem(cell_id, q, n, k, status, lower, upper, tuple(citations), source_status,
                                      **rec_info)
    return result
