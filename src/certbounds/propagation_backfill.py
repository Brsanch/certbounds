"""Seed-first propagation backfill (lower bounds).

Starts from directly certified (non-propagation) L2/L3 bounds already recorded in
``cells/`` and applies the propagation rules checked by
``certbounds.propagation.validate_single_propagation_step`` (lengthening,
puncturing including the pure k = 0 case, subcode, shortening) and the two-premise
``certbounds.propagation.validate_direct_sum_step`` (direct sum).  Each accepted step
becomes a ``propagation_step`` certified lower bound in the child cell YAML, so the
child is checked by the same validator as hand-written propagation cells.  No
generator matrix is re-checked.

Only lower bounds are written.  Upper-direction propagation from the recorded
premises never beat the computed quantum Singleton bound in the pilot, so writing
it would only add weaker certified upper bounds.
"""

from __future__ import annotations

import copy
from collections import deque
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Collection, Mapping

import yaml

from certbounds.semantics import is_subfamily_of
from certbounds.propagation import (
    DIRECT_SUM_RULE,
    load_cells_from_directories,
    seed_pure_to,
    validate_direct_sum_step,
    validate_propagation_graph,
    validate_single_propagation_step,
)

RULES = ("lengthening", "puncturing", "subcode", "shortening", DIRECT_SUM_RULE)
VERIFIED_AT = "2026-12-04T00:00:00Z"
# Prefer the narrowest derived family that the validator accepts, so later
# puncturing/subcode steps at non-prime q (which need an fq_linear premise) stay available.
_FAMILY_RANK = {"fq_linear_stabilizer": 3, "css": 3, "additive_stabilizer": 2, "general_quantum": 1}


@dataclass
class _Fact:
    value: int
    scope: dict[str, Any]
    trust: str
    cell: str
    is_propagation: bool
    pure_to: float | int
    chain: list[tuple[str, str]] = field(default_factory=list)  # (rule, premise cell)


@dataclass
class DerivedBound:
    cell_id: str
    q: int
    n: int
    k: int
    value: int
    family: str
    mode: str
    trust: str
    rule: str
    parent_cell_id: str
    chain: list[tuple[str, str]]
    cell_exists: bool
    second_parent_cell_id: str | None = None
    pure_to: float | int = 1
    purity_rewrite: bool = False


def _recorded_lower_purity(cells: Mapping[str, tuple[str, dict[str, Any]]]) -> dict[str, float | int | None]:
    """Purity the propagation graph validator grants each recorded active lower bound."""
    out: dict[str, float | int | None] = {}
    validate_propagation_graph(cells, lower_purity_out=out)
    return out


def _cid(q: int, n: int, k: int) -> str:
    return f"q{q}-n{n}-k{k}"


def cell_path(repo_root: Path, q: int, n: int, k: int) -> Path:
    return repo_root / "cells" / f"q={q:02d}" / f"n={n:04d}" / f"k={k:04d}.yaml"


def compute_derived_lower_bounds(
    repo_root: Path,
    n_max: int = 30,
    *,
    rules: "Collection[str] | None" = None,
    q_values: "Collection[int] | None" = None,
) -> list[DerivedBound]:
    """Seed-first fixpoint of the lower propagation rules over the recorded registry.

    ``rules`` restricts the rules applied (default: all of ``RULES``) and ``q_values``
    the dimensions derived (default: all); both exist so a change can be staged.
    """
    active_rules = frozenset(RULES if rules is None else rules)
    unknown = active_rules - set(RULES)
    if unknown:
        raise ValueError(f"unknown propagation rules {sorted(unknown)}")
    cells, diags = load_cells_from_directories([repo_root / "cells"], repo_root=repo_root)
    if diags:
        raise RuntimeError("; ".join(d.format() for d in diags))
    facts: dict[tuple[int, int, int], list[_Fact]] = {}

    def add(key: tuple[int, int, int], fact: _Fact) -> bool:
        lst = facts.setdefault(key, [])
        for g in lst:
            if (g.scope.get("code_family") == fact.scope.get("code_family")
                    and g.scope.get("distance_mode") == fact.scope.get("distance_mode")
                    and g.pure_to == fact.pure_to):
                if fact.value <= g.value:
                    return False
                lst.remove(g)
                break
        lst.append(fact)
        return True

    # Purity the graph validator grants each recorded propagation_step lower bound.  A
    # derived proposal with the same value but strictly higher purity may replace such a
    # recorded step (directly certified bounds are never replaced), so that children that
    # need the purer chain are recorded against a premise that actually carries it.
    recorded_purity = _recorded_lower_purity(cells)
    for cid, (_path, cell) in cells.items():
        q, n, k = (cell["parameters"][p] for p in ("q", "n", "k"))
        entry = (cell.get("certified") or {}).get("d_lower")
        if entry and entry.get("trust_level") in {"L2", "L3"}:
            kind = (entry.get("certificate") or {}).get("certificate_kind")
            add((q, n, k), _Fact(entry["value"], copy.deepcopy(entry["scope"]), entry["trust_level"],
                                 cid, kind == "propagation_step", seed_pure_to(cell["parameters"], entry)))

    derived: dict[str, DerivedBound] = {}
    pending = deque(key for key in facts)

    def consider(premise_cid: str, second_cid: str | None, rule: str, child: tuple[int, int, int],
                 value: int, fam_d: str, mode_d: str, pure_to: float | int,
                 chain: list[tuple[str, str]]) -> None:
        q, dn, dk = child
        child_cid = _cid(q, dn, dk)
        new = _Fact(value, {"code_family": fam_d, "distance_mode": mode_d, "assumptions": []},
                    "L2", child_cid, True, pure_to, chain)
        if not add(child, new):
            return
        pending.append(child)
        existing = cells.get(child_cid)
        existing_lower = None
        if existing is not None:
            existing_lower = ((existing[1].get("certified") or {}).get("d_lower"))
        if value <= 1:
            # trivial d >= 1 is already a computed seed for every slot
            return
        # A candidate that does not beat the recorded certified.d_lower is simply
        # skipped.  It must not discard a stronger candidate already recorded in
        # ``derived`` (reachable once purity-distinct facts are kept separately).
        if existing_lower is not None and existing_lower["value"] > value:
            return
        purer = False
        if existing_lower is not None and existing_lower["value"] == value:
            old_fam = (existing_lower.get("scope") or {}).get("code_family")
            old_purity = recorded_purity.get(child_cid)
            same_or_narrower = fam_d == old_fam or is_subfamily_of(fam_d, old_fam)
            purer = (old_purity is not None and pure_to > old_purity and same_or_narrower
                     and existing_lower.get("trust_level") == "L2"
                     and (existing_lower.get("certificate") or {}).get("certificate_kind") == "propagation_step")
            # At equal value only a strictly narrower family (e.g. additive -> F_q-linear) or a
            # needed purity rewrite replaces the recorded bound; an unrelated family label
            # (e.g. graph_state seeds) is never replaced.
            if not ((same_or_narrower and fam_d != old_fam) or purer):
                return
            if existing_lower.get("trust_level") != "L2":
                return  # never trade an L3 bound for an L2 step of the same value
        previous = derived.get(child_cid)
        if previous is not None and (
            previous.value > value
            or (previous.value == value
                and (_FAMILY_RANK.get(previous.family, 0), previous.pure_to)
                >= (_FAMILY_RANK.get(fam_d, 0), pure_to))
        ):
            return
        derived[child_cid] = DerivedBound(
            child_cid, q, dn, dk, value, fam_d, mode_d, "L2", rule, premise_cid,
            chain, existing is not None, second_cid, pure_to, purer)

    def dominated(child: tuple[int, int, int], value: int, pure_to: float | int) -> bool:
        """Cheap prefilter for direct sums: an existing fact is at least as good in every respect."""
        if value <= 1:
            return True
        for g in facts.get(child, ()):
            if (g.value >= value and g.pure_to >= pure_to
                    and _FAMILY_RANK.get(g.scope.get("code_family"), 0) >= _FAMILY_RANK["fq_linear_stabilizer"]):
                return True
        return False

    while pending:
        key = pending.popleft()
        q, n, k = key
        if q_values is not None and q not in q_values:
            continue
        for premise in list(facts[key]):
            premise_cid = _cid(q, n, k)
            for rule, dn, dk, value in (
                ("lengthening", n + 1, k, premise.value),
                ("puncturing", n - 1, k, premise.value - 1),
                ("subcode", n, k - 1,
                 int(min(premise.pure_to, premise.value)) if k == 1 else premise.value),
                ("shortening", n - 1, k + 1, premise.value - 1),
            ):
                if rule not in active_rules or not (1 <= dn <= n_max and 0 <= dk <= dn) or value < 1:
                    continue
                mode_d = "pure" if dk == 0 else "degenerate"
                fam_p = premise.scope.get("code_family")
                for fam_d in dict.fromkeys([fam_p, "fq_linear_stabilizer", "additive_stabilizer"]):
                    scope_d = {"code_family": fam_d, "distance_mode": mode_d, "assumptions": []}
                    derived_bound = {"value": value, "trust_level": "L2", "scope": scope_d}
                    check = validate_single_propagation_step(
                        rule=rule, direction="lower",
                        parent_params={"q": q, "n": n, "k": k},
                        premise_bound={"value": premise.value, "trust_level": premise.trust,
                                       "scope": premise.scope},
                        derived_params={"q": q, "n": dn, "k": dk},
                        derived_bound=derived_bound,
                        premise_pure_to=premise.pure_to,
                    )
                    if not check.ok:
                        continue
                    assert check.pure_to is not None
                    consider(premise_cid, None, rule, (q, dn, dk), value, fam_d, mode_d, check.pure_to,
                             premise.chain + [(rule, premise_cid)])
            # Direct sums with every other recorded fact of the same q (both summand orders
            # give the same child; the first summand is the smaller (n, k) key).
            for other_key in ([kk for kk in list(facts) if kk[0] == q] if DIRECT_SUM_RULE in active_rules else []):
                _, n2, k2 = other_key
                dn, dk = n + n2, k + k2
                if dn > n_max:
                    continue
                first_key, second_key = sorted([key, other_key], key=lambda t: (t[1], t[2]))
                for other in list(facts.get(other_key, ())):
                    a, b = (premise, other) if first_key == key else (other, premise)
                    if other_key == key and other is not premise and id(a) > id(b):
                        continue
                    value = min(a.value, b.value)
                    pure_to = min(a.pure_to, b.pure_to)
                    if dominated((q, dn, dk), value, pure_to):
                        continue
                    mode_d = "pure" if dk == 0 else "degenerate"
                    for fam_d in ("fq_linear_stabilizer", "additive_stabilizer"):
                        scope_d = {"code_family": fam_d, "distance_mode": mode_d, "assumptions": []}
                        check = validate_direct_sum_step(
                            direction="lower",
                            first_params={"q": q, "n": first_key[1], "k": first_key[2]},
                            first_bound={"value": a.value, "trust_level": a.trust, "scope": a.scope},
                            second_params={"q": q, "n": second_key[1], "k": second_key[2]},
                            second_bound={"value": b.value, "trust_level": b.trust, "scope": b.scope},
                            derived_params={"q": q, "n": dn, "k": dk},
                            derived_bound={"value": value, "trust_level": "L2", "scope": scope_d},
                            first_pure_to=a.pure_to, second_pure_to=b.pure_to,
                        )
                        if not check.ok:
                            continue
                        assert check.pure_to is not None
                        a_cid, b_cid = _cid(*first_key), _cid(*second_key)
                        consider(a_cid, b_cid, DIRECT_SUM_RULE, (q, dn, dk), value, fam_d, mode_d,
                                 check.pure_to, a.chain + [(DIRECT_SUM_RULE, f"{a_cid}+{b_cid}")])
                        break
    # The BFS may reach a child through an alternative chain whose purity is higher than
    # the purity of the bound actually recorded in the premise cell (e.g. the recorded
    # premise is a lengthening, which poisons purity).  The written certificate names only
    # the immediate premise cell, so keep a proposal only if the propagation graph
    # validator accepts it against the recorded (and co-proposed) bounds.
    # Keep a same-value purity rewrite only when a real improvement depends on it.
    needed: set[str] = set()
    stack = [c for c, d in derived.items() if not d.purity_rewrite]
    while stack:
        d = derived[stack.pop()]
        for pid in (d.parent_cell_id, d.second_parent_cell_id):
            if pid in derived and derived[pid].purity_rewrite and pid not in needed:
                needed.add(pid)
                stack.append(pid)
    derived = {c: d for c, d in derived.items() if not d.purity_rewrite or c in needed}
    derived = _drop_proposals_rejected_by_graph(cells, derived)
    return [derived[c] for c in sorted(derived, key=lambda c: tuple(
        int(x[1:]) for x in c.split("-")))]



def _drop_proposals_rejected_by_graph(
    cells: Mapping[str, tuple[str, dict[str, Any]]],
    derived: dict[str, DerivedBound],
) -> dict[str, DerivedBound]:
    """Drop proposals that the propagation graph validator rejects once they are written.

    The BFS can reach a child through an alternative in-memory chain that is purer than
    the bound actually recorded in the immediate premise cell (for example the recorded
    premise is a lengthening, which poisons purity).  The written certificate names only
    that immediate premise cell, so a proposal is kept only when the graph validator
    accepts it against the recorded bounds plus the other kept proposals (fixpoint).
    """
    kept = dict(derived)
    while kept:
        merged: dict[str, tuple[str, dict[str, Any]]] = {
            cid: (path, copy.deepcopy(cell)) for cid, (path, cell) in cells.items()
        }
        label_to_cid: dict[str, str] = {path: cid for cid, (path, _c) in cells.items()}
        for d in kept.values():
            entry = merged.get(d.cell_id)
            if entry is not None:
                label, record = entry[0], entry[1]
            else:
                label = cell_path(Path("."), d.q, d.n, d.k).as_posix()
                record = {
                    "schema_version": "1.2",
                    "record_type": "cell",
                    "cell_id": d.cell_id,
                    "parameters": {"q": d.q, "n": d.n, "k": d.k},
                }
            certified = record.setdefault("certified", {})
            old = certified.get("d_lower")
            if isinstance(old, Mapping):
                history = record.get("history")
                if not isinstance(history, list):
                    history = []
                    record["history"] = history
                history.append({"direction": "lower", "superseded_at": VERIFIED_AT, "bound": old})
            certified["d_lower"] = _bound_entry(d)
            merged[d.cell_id] = (label, record)
            label_to_cid[label] = d.cell_id
        rejected = {
            label_to_cid[diag.path]
            for diag in validate_propagation_graph(merged)
            # A dropped proposal takes its dependants with it (missing_parent_cell).
            if diag.code in {"invalid_propagation_step", "propagation_cycle", "missing_parent_cell"}
            and label_to_cid.get(diag.path) in kept
        }
        if not rejected:
            break
        for cid in rejected:
            kept.pop(cid, None)
    return kept


_SHORT = {"lengthening": "lengthen", "puncturing": "puncture", "subcode": "subcode",
          "shortening": "shorten", DIRECT_SUM_RULE: "dsum"}


def _bound_entry(d: DerivedBound) -> dict[str, Any]:
    if d.second_parent_cell_id is not None:
        proves = (
            f"Verified direct_sum (lower) propagation from CI-certified premise cells {d.parent_cell_id} "
            f"and {d.second_parent_cell_id} (stabilizers on disjoint coordinate blocks) yields {d.mode} "
            f"{d.family} [[{d.n}, {d.k}, >={d.value}]]_{d.q}; checked by the CertBounds propagation "
            f"validator (spec 4.1.2)."
        )
        vid = f"prop:{_SHORT[d.rule]}-{d.parent_cell_id}-and-{d.second_parent_cell_id}-to-{d.cell_id}"
    else:
        proves = (
            f"Verified {d.rule} (lower) propagation from CI-certified premise cell {d.parent_cell_id} "
            f"yields {d.mode} {d.family} [[{d.n}, {d.k}, >={d.value}]]_{d.q}; checked by the "
            f"CertBounds propagation validator (spec 4.1.2)."
        )
        vid = f"prop:{_SHORT[d.rule]}-{d.parent_cell_id}-to-{d.cell_id}"
    propagation: dict[str, Any] = {"rule": d.rule, "direction": "lower", "parent_cell_id": d.parent_cell_id}
    if d.second_parent_cell_id is not None:
        propagation["second_parent_cell_id"] = d.second_parent_cell_id
    return {
        "value": d.value,
        "trust_level": "L2",
        "verification_id": vid,
        "scope": {
            "code_family": d.family,
            "distance_mode": d.mode,
            "assumptions": [],
            "proves": proves,
        },
        "certificate": {
            "certificate_kind": "propagation_step",
            "propagation": propagation,
        },
        "credits": {"verification": [{"name": "CertBounds M3 Checker", "role": "system"}]},
        "verified_at": VERIFIED_AT,
    }


def _dump(data: dict[str, Any]) -> str:
    return yaml.safe_dump(data, sort_keys=False, allow_unicode=True, width=100)


def apply_derived_lower_bounds(repo_root: Path, derived: list[DerivedBound]) -> list[Path]:
    written: list[Path] = []
    for d in derived:
        path = cell_path(repo_root, d.q, d.n, d.k)
        if path.exists():
            # Existing (possibly hand-formatted) cell files are edited textually so that
            # unrelated lines keep their original formatting.
            _insert_lower_into_existing(path, d)
            written.append(path)
            continue
        else:
            data = {
                "schema_version": "1.2",
                "record_type": "cell",
                "cell_id": d.cell_id,
                "parameters": {"q": d.q, "n": d.n, "k": d.k},
                "default_family": "additive_stabilizer",
            }
        certified = data.setdefault("certified", {})
        certified["d_lower"] = _bound_entry(d)
        data.setdefault("history", [])
        data.setdefault("disputes", [])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(_dump(data), encoding="utf-8")
        written.append(path)
    return written



def _insert_lower_into_existing(path: Path, d: "DerivedBound") -> None:
    """Insert certified.d_lower into an existing cell file without rewriting other lines."""
    text = path.read_text(encoding="utf-8")
    data = yaml.safe_load(text)
    old_lower = (data.get("certified") or {}).get("d_lower")
    if old_lower is not None:
        old_fam = (old_lower.get("scope") or {}).get("code_family")
        narrower = d.family != old_fam and is_subfamily_of(d.family, old_fam)
        weaker = old_lower["value"] < d.value or (
            old_lower["value"] == d.value and narrower and old_lower.get("trust_level") == "L2")
        # A same-value purity rewrite replaces only a recorded L2 propagation step.
        rewrite = (d.purity_rewrite and old_lower["value"] == d.value and (narrower or d.family == old_fam)
                   and old_lower.get("trust_level") == "L2"
                   and (old_lower.get("certificate") or {}).get("certificate_kind") == "propagation_step")
        if not (weaker or rewrite):
            raise RuntimeError(f"{path}: certified.d_lower already present and not weaker; refusing to overwrite")
        _supersede_lower(path, d, old_lower)
        return
    block = _dump({"d_lower": _bound_entry(d)})
    indented = "".join(("  " + line if line.strip() else line) for line in block.splitlines(keepends=True))
    lines = text.splitlines(keepends=True)
    idx = next((i for i, line in enumerate(lines) if line.rstrip("\n") == "certified:"), None)
    if idx is None:
        # No certified section: place it before history/disputes, else at end.
        pos = next((i for i, line in enumerate(lines)
                    if line.startswith("history:") or line.startswith("disputes:")), len(lines))
        if pos > 0 and not lines[pos - 1].endswith("\n"):
            lines[pos - 1] += "\n"
        lines.insert(pos, "certified:\n" + indented)
    else:
        lines.insert(idx + 1, indented)
    path.write_text("".join(lines), encoding="utf-8")



def _supersede_lower(path: Path, d: "DerivedBound", old_lower: dict[str, Any]) -> None:
    """Replace a weaker certified.d_lower and move the old bound into history (textual edit)."""
    supersede_lower_entry(path, _bound_entry(d), VERIFIED_AT)


def supersede_lower_entry(path: Path, entry: dict[str, Any], superseded_at: str) -> None:
    """Replace certified.d_lower by ``entry`` and append the old bound to history (textual edit).

    Unrelated lines keep their original formatting.
    """
    text = path.read_text(encoding="utf-8")
    lines = text.splitlines(keepends=True)
    cidx = next(i for i, l in enumerate(lines) if l.rstrip("\n") == "certified:")
    start = next(i for i in range(cidx + 1, len(lines)) if lines[i].rstrip("\n") == "  d_lower:")
    end = start + 1
    while end < len(lines):
        l = lines[end]
        if l.strip() == "" or (len(l) - len(l.lstrip(" ")) <= 2 and not l.startswith("   ")):
            break
        end += 1
    old_block = lines[start:end]
    new_block_txt = _dump({"d_lower": entry})
    new_block = ["  " + l if l.strip() else l for l in new_block_txt.splitlines(keepends=True)]
    lines[start:end] = new_block
    # history entry
    hist_txt = _dump([{"direction": "lower", "superseded_at": superseded_at,
                       "bound": yaml.safe_load("".join(old_block))["d_lower"]}])
    hist_lines = ["  " + l if l.strip() else l for l in hist_txt.splitlines(keepends=True)]
    hidx = next((i for i, l in enumerate(lines) if l.rstrip("\n") == "history: []"), None)
    if hidx is not None:
        lines[hidx:hidx + 1] = ["history:\n"] + hist_lines
    else:
        hidx = next((i for i, l in enumerate(lines) if l.rstrip("\n") == "history:"), None)
        if hidx is None:
            raise RuntimeError(f"{path}: no history key; refusing textual supersede")
        # Append after the existing history items, matching their indentation (some
        # files write the list items at column 0: "history:\n- direction: ...").
        flush = hidx + 1 < len(lines) and lines[hidx + 1].startswith("- ")
        if flush:
            hist_lines = [l[2:] if l.startswith("  ") else l for l in hist_lines]
        j = hidx + 1
        while j < len(lines) and (lines[j].startswith("  ") or (flush and lines[j].startswith("- "))):
            j += 1
        lines[j:j] = hist_lines
    path.write_text("".join(lines), encoding="utf-8")


def check_graph(repo_root: Path) -> list[str]:
    cells, diags = load_cells_from_directories([repo_root / "cells"], repo_root=repo_root)
    diags = list(diags) + list(validate_propagation_graph(cells))
    return [d.format() for d in diags]
