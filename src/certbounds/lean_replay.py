# SPDX-License-Identifier: MIT
"""Registry binding for the Lean propagation-DAG replay (`lean/CertBounds/ReplayQ4.lean`).

The Lean replay composes kernel-checked rule lemmas (lengthening, puncturing, subcode,
including the k = 1 -> 0 purity guard) from Lean seed theorems. The comparator only checks
that an exported theorem has the canonical statement of its cell; it does not know which
propagation chain the registry records. This module closes that gap structurally:

* it parses the replay source for its nodes (``<node>_meta``), its checked steps
  (``<child>_step : checkStep .<rule> (some <parent>_meta) ...``), the premise used by each
  ``<child>_with_purity`` proof, the seed each seed node is lifted from, and the exported
  ``CertBounds.Replay.<node>_d_lower`` statements;
* it rebuilds each cell's recorded lower-direction propagation chain from the cell records
  (the active ``propagation_step`` certificate, or the most recent historical one when the
  active bound is a ``lean_theorem``);
* it requires the Lean graph and the recorded graph to agree on rules, parents, parameters,
  distances and distance modes, and it requires every ancestor of a derived L3 replay bound
  to be an L3 ``lean_theorem`` lower bound in the registry.

Any mismatch fails closed. The additive replay (`ReplayQ4.lean`) proves additive-family
existence. The F4-linear replay (`LinearReplayQ4.lean`) mirrors it node for node and proves
F4-linear existence (``F4Linear.Linear*LowerBound``). ``linear_family_problems`` fails
closed when an L3 ``lean_theorem`` lower bound on a replay node is proved by a Lean
statement whose family is broader than the recorded scope family (for example an additive
statement under an ``fq_linear_stabilizer`` or ``fq2_hermitian`` scope).
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, Mapping

REPLAY_SOURCE = Path("lean/CertBounds/ReplayQ4.lean")
LINEAR_REPLAY_SOURCE = Path("lean/CertBounds/LinearReplayQ4.lean")
QUBIT_REPLAY_SOURCE = Path("lean/CertBounds/ReplayQ2.lean")
QUTRIT_REPLAY_SOURCE = Path("lean/CertBounds/ReplayQ3.lean")
REPLAY_DECL_PREFIX = "CertBounds.Replay."
LINEAR_REPLAY_DECL_PREFIX = "CertBounds.LinearReplay."
SEED_DECL_PREFIX = "CertBounds.Witnesses."

# Statement kind -> (replay source, export namespace prefix).  ``additive`` is the
# original q = 4 replay (additive-family existence); ``f4_linear`` is the F4-linear
# refinement; ``additive_q2`` is the qubit replay (``Meta.HoldsAt 2 1``) and
# ``additive_q3`` is the qutrit replay (``Meta.HoldsAt 3 1``), whose exports share the
# ``CertBounds.Replay`` namespace.
REPLAY_SOURCES: dict[str, tuple[Path, str]] = {
    "additive": (REPLAY_SOURCE, REPLAY_DECL_PREFIX),
    "f4_linear": (LINEAR_REPLAY_SOURCE, LINEAR_REPLAY_DECL_PREFIX),
    "additive_q2": (QUBIT_REPLAY_SOURCE, REPLAY_DECL_PREFIX),
    "additive_q3": (QUTRIT_REPLAY_SOURCE, REPLAY_DECL_PREFIX),
}
# Field (p, m) each replay source must use for every node.
REPLAY_SOURCE_FIELD: dict[str, tuple[int, int]] = {
    "additive": (2, 2),
    "f4_linear": (2, 2),
    "additive_q2": (2, 1),
    "additive_q3": (3, 1),
}

SINGLE_RULES = "lengthening|puncturing|subcode|shortening"
_NODE = r"(q\d+_n\d+_k\d+)"
# ``Holds`` is the q = 4 predicate (p = 2, m = 2); ``HoldsAt p m`` names the field explicitly.
_HOLDS = r"\.(Holds|HoldsAt \d+ \d+)"
_META_RE = re.compile(
    r"^def " + _NODE + r"_meta : Meta := ⟨(\d+),(\d+),(\d+),([^,]+),(true|false)⟩", re.M
)
_STEP_RE = re.compile(
    r"^theorem " + _NODE + r"_step : checkStep \.(" + SINGLE_RULES + r") "
    r"\(some " + _NODE + r"_meta\) " + _NODE + r"_meta = true",
    re.M,
)
_SUM_STEP_RE = re.compile(
    r"^theorem " + _NODE + r"_step : checkSum " + _NODE + r"_meta " + _NODE + r"_meta "
    + _NODE + r"_meta = true",
    re.M,
)
_WITH_PURITY_STEP_RE = re.compile(
    r"^theorem " + _NODE + r"_with_purity : " + _NODE + r"_meta" + _HOLDS + r" :=\s*"
    r"step_sound(?:_at (\d+) (\d+))? \.(" + SINGLE_RULES + r") " + _NODE + r"_meta " + _NODE + r"_meta "
    + _NODE + r"_step " + _NODE + r"_with_purity",
    re.M,
)
_WITH_PURITY_SUM_RE = re.compile(
    r"^theorem " + _NODE + r"_with_purity : " + _NODE + r"_meta" + _HOLDS + r" :=\s*"
    r"sum_sound(?:_at (\d+) (\d+))? " + _NODE + r"_meta " + _NODE + r"_meta " + _NODE + r"_meta "
    + _NODE + r"_step " + _NODE + r"_with_purity " + _NODE + r"_with_purity",
    re.M,
)
_SEED_RE = re.compile(
    r"^theorem " + _NODE + r"_with_purity : " + _NODE + r"_meta" + _HOLDS + r" :=\s*"
    r"(of_pure|of_lower) (Witnesses\." + _NODE + r"_(?:d_lower|f4_linear))",
    re.M,
)


def _field_q(field: tuple[int, int]) -> int:
    return field[0] ** field[1]


def _holds_field(holds: str) -> tuple[int, int]:
    """(p, m) named by ``Holds`` (q = 4) or ``HoldsAt p m``."""
    if holds == "Holds":
        return (2, 2)
    _, p, m = holds.split()
    return (int(p), int(m))
_EXPORT_RE = re.compile(
    r"^theorem (" + _NODE + r"_(?:d_lower|f4_linear)) :\s*(CertBounds\.(?:(?:Spec\.LowerBound|Pure\.PureLowerBound)"
    r"(?:\s+\d+){5}|F4Linear\.(?:LinearLowerBound|LinearPureLowerBound)(?:\s+\d+){3}))\s*:=",
    re.M,
)


def node_to_cell_id(node: str) -> str:
    m = re.fullmatch(r"q(\d+)_n(\d+)_k(\d+)", node)
    if not m:
        raise ValueError(f"bad replay node name {node!r}")
    return f"q{int(m.group(1))}-n{int(m.group(2))}-k{int(m.group(3))}"


@dataclass
class ReplayNode:
    node: str
    cell_id: str
    n: int
    k: int
    d: int
    purity: str
    pure_mode: bool
    rule: str | None = None  # None for seeds
    parent: str | None = None  # node name of the Lean premise (first summand for direct_sum)
    parent2: str | None = None  # second summand of a direct_sum step
    seed_decl: str | None = None
    seed_lift: str | None = None  # of_pure / of_lower
    export_statement: str | None = None

    @property
    def parents(self) -> list[str]:
        return [x for x in (self.parent, self.parent2) if x is not None]


@dataclass
class ReplayGraph:
    nodes: dict[str, ReplayNode] = field(default_factory=dict)
    problems: list[str] = field(default_factory=list)


def parse_replay_source(text: str, field: tuple[int, int] | None = None) -> ReplayGraph:
    """Parse a replay source.  ``field`` = (p, m) every node's predicate must use, if given."""
    g = ReplayGraph()

    def check_field(node: str, holds: str, sound_pm: tuple[str | None, str | None] = (None, None)) -> None:
        pm = _holds_field(holds)
        if field is not None and pm != field:
            g.problems.append(f"{node}: predicate {holds} is over (p, m)={pm}, the source requires {field}")
        if sound_pm != (None, None) and (int(sound_pm[0] or 0), int(sound_pm[1] or 0)) != pm:
            g.problems.append(f"{node}: soundness lemma field {sound_pm} differs from predicate {holds}")

    for m in _META_RE.finditer(text):
        node = m.group(1)
        if node in g.nodes:
            g.problems.append(f"{node}: duplicate _meta definition")
            continue
        g.nodes[node] = ReplayNode(
            node=node,
            cell_id=node_to_cell_id(node),
            n=int(m.group(2)),
            k=int(m.group(3)),
            d=int(m.group(4)),
            purity=m.group(5).strip(),
            pure_mode=m.group(6) == "true",
        )
    steps: dict[str, tuple[str, str, str | None]] = {}
    for m in _STEP_RE.finditer(text):
        child, rule, parent, child2 = m.groups()
        if child != child2:
            g.problems.append(f"{child}: step theorem checks a different child node {child2}")
        if child in steps:
            g.problems.append(f"{child}: duplicate step theorem")
        steps[child] = (rule, parent, None)
    for m in _SUM_STEP_RE.finditer(text):
        child, first, second, child2 = m.groups()
        if child != child2:
            g.problems.append(f"{child}: step theorem checks a different child node {child2}")
        if child in steps:
            g.problems.append(f"{child}: duplicate step theorem")
        steps[child] = ("direct_sum", first, second)
    proofs: dict[str, tuple[str, str, str | None]] = {}
    for m in _WITH_PURITY_STEP_RE.finditer(text):
        child, child_meta, holds, sp, sm, rule, parent, child_arg, step_name, premise = m.groups()
        if not (child == child_meta == child_arg == step_name):
            g.problems.append(f"{child}: with_purity proof mixes nodes")
        if premise != parent:
            g.problems.append(f"{child}: with_purity proof uses premise {premise}, step names {parent}")
        if (sp is None) != (holds == "Holds"):
            g.problems.append(f"{child}: step_sound{'_at' if sp else ''} does not match predicate {holds}")
        check_field(child, holds, (sp, sm) if sp is not None else (None, None))
        proofs[child] = (rule, parent, None)
    for m in _WITH_PURITY_SUM_RE.finditer(text):
        (child, child_meta, holds, sp, sm, first, second, child_arg, step_name,
         first_premise, second_premise) = m.groups()
        if not (child == child_meta == child_arg == step_name):
            g.problems.append(f"{child}: with_purity proof mixes nodes")
        if (first_premise, second_premise) != (first, second):
            g.problems.append(
                f"{child}: with_purity proof uses premises {first_premise}, {second_premise}; "
                f"step names {first}, {second}"
            )
        if (sp is None) != (holds == "Holds"):
            g.problems.append(f"{child}: sum_sound{'_at' if sp else ''} does not match predicate {holds}")
        check_field(child, holds, (sp, sm) if sp is not None else (None, None))
        proofs[child] = ("direct_sum", first, second)
    seeds: dict[str, tuple[str, str]] = {}
    for m in _SEED_RE.finditer(text):
        child, child_meta, holds, lift, decl, seed_node = m.groups()
        if child != child_meta or child != seed_node:
            g.problems.append(f"{child}: seed lift mixes nodes")
        check_field(child, holds)
        seeds[child] = (SEED_DECL_PREFIX + decl.split(".", 1)[1], lift)
    for child, (rule, parent, parent2) in steps.items():
        if child not in g.nodes or parent not in g.nodes or (parent2 is not None and parent2 not in g.nodes):
            g.problems.append(f"{child}: step references an undefined node")
            continue
        if proofs.get(child) != (rule, parent, parent2):
            g.problems.append(
                f"{child}: checked step ({rule} <- {parent}{', ' + parent2 if parent2 else ''}) is not the "
                f"step used by its with_purity proof ({proofs.get(child)})"
            )
        g.nodes[child].rule = rule
        g.nodes[child].parent = parent
        g.nodes[child].parent2 = parent2
    for child in proofs:
        if child not in steps:
            g.problems.append(f"{child}: with_purity proof has no checked step theorem")
    for node, (decl, lift) in seeds.items():
        if node in steps:
            g.problems.append(f"{node}: node is both a seed and a derived step")
        if node in g.nodes:
            g.nodes[node].seed_decl = decl
            g.nodes[node].seed_lift = lift
            rn = g.nodes[node]
            expected_purity = str(rn.d) if lift == "of_pure" else "1"
            if rn.purity != expected_purity:
                g.problems.append(f"{node}: seed purity {rn.purity} differs from the {lift} lift ({expected_purity})")
    for m in _EXPORT_RE.finditer(text):
        decl, node, stmt = m.groups()
        if node in g.nodes:
            g.nodes[node].export_statement = " ".join(stmt.split())
    for node, rn in g.nodes.items():
        if rn.rule is None and rn.seed_decl is None:
            g.problems.append(f"{node}: neither a seed nor a derived step")
    return g


def _step_tuple(p: Mapping[str, Any]) -> tuple[str, str] | tuple[str, str, str]:
    if p.get("rule") == "direct_sum":
        return "direct_sum", str(p.get("parent_cell_id")), str(p.get("second_parent_cell_id"))
    return str(p.get("rule")), str(p.get("parent_cell_id"))


def recorded_lower_chain_step(cell: Mapping[str, Any]) -> tuple[str, ...] | None:
    """Return (rule, parent_cell_id[, second_parent_cell_id]) of the recorded lower step, if any.

    Prefers the active bound; falls back to the most recent non-Lean historical lower
    entry (used when the active bound became a lean_theorem), stopping without a step if
    that entry is a direct ``stabilizer_and_lrat`` seed superseding an older step.
    """
    active = (cell.get("certified") or {}).get("d_lower")
    if isinstance(active, Mapping):
        cert = active.get("certificate") or {}
        kind = cert.get("certificate_kind")
        if kind in {"stabilizer_and_lrat", "stabilizer_cut_rank"}:
            return None
        if kind == "propagation_step":
            p = cert.get("propagation") or {}
            if p.get("direction") == "lower":
                return _step_tuple(p)
    hist = [h for h in cell.get("history") or [] if h.get("direction") == "lower"]
    for entry in reversed(hist):
        cert = (entry.get("bound") or {}).get("certificate") or {}
        kind = cert.get("certificate_kind")
        if kind == "lean_theorem":
            continue
        if kind in {"stabilizer_and_lrat", "stabilizer_cut_rank"}:
            return None
        if kind == "propagation_step":
            p = cert.get("propagation") or {}
            if p.get("direction") == "lower":
                return _step_tuple(p)
    return None


def _lower(cell: Mapping[str, Any]) -> Mapping[str, Any] | None:
    b = (cell.get("certified") or {}).get("d_lower")
    return b if isinstance(b, Mapping) else None


def _is_int_val(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _is_l3_lean_bound(b: Mapping[str, Any] | None) -> bool:
    if not isinstance(b, Mapping) or b.get("trust_level") != "L3":
        return False
    return (b.get("certificate") or {}).get("certificate_kind") == "lean_theorem"


def _step_from_bound(b: Mapping[str, Any] | None) -> tuple[str, ...] | None:
    if not isinstance(b, Mapping):
        return None
    cert = b.get("certificate") or {}
    if cert.get("certificate_kind") == "propagation_step":
        p = cert.get("propagation") or {}
        if p.get("direction") == "lower":
            return _step_tuple(p)
    return None


def _resolve_replay_cell(
    cell: Mapping[str, Any], cid: str
) -> tuple[Mapping[str, Any] | None, tuple[str, ...] | None, list[str]]:
    """Resolve ``(bound, recorded_step, problems)`` for a replay cell ``cid``.

    * When ``certified.d_lower`` is an L3 ``lean_theorem``, bind to ``certified.d_lower``
      and resolve its step via ``recorded_lower_chain_step(cell)``.
    * Otherwise, if ``history`` contains a superseded lower L3 ``lean_theorem`` entry
      ``hist_l3``, bind to the most recent such ``hist_l3`` iff active ``certified.d_lower``
      has ``trust_level in {"L2", "L3"}`` and ``active["value"] > hist_l3["value"]``,
      resolving the underlying ``propagation_step`` from ``history[:hist_idx]`` with
      ``value == hist_l3["value"]``.  Any non-strictly-larger override fails closed.
    * Otherwise (unpromoted L2 cell with no historical L3 ``lean_theorem``), bind to
      ``certified.d_lower`` and ``recorded_lower_chain_step(cell)``.
    """
    active = _lower(cell)
    if active is None:
        return None, None, [f"{cid}: cell has no certified d_lower"]
    if _is_l3_lean_bound(active):
        return active, recorded_lower_chain_step(cell), []

    raw_hist = cell.get("history") or []
    hist_l3_idx: int | None = None
    hist_l3: Mapping[str, Any] | None = None
    for idx in range(len(raw_hist) - 1, -1, -1):
        item = raw_hist[idx]
        if isinstance(item, Mapping) and item.get("direction") == "lower":
            cand = item.get("bound")
            if _is_l3_lean_bound(cand):
                hist_l3_idx = idx
                hist_l3 = cand
                break

    if hist_l3 is None:
        return active, recorded_lower_chain_step(cell), []

    assert hist_l3_idx is not None
    act_trust = active.get("trust_level")
    act_val = active.get("value")
    hist_val = hist_l3.get("value")
    if (
        act_trust not in {"L2", "L3"}
        or not _is_int_val(act_val)
        or not _is_int_val(hist_val)
        or act_val <= hist_val
    ):
        return (
            None,
            None,
            [
                f"{cid}: superseded L3 replay bound (d={hist_val}) requires a strictly larger "
                f"certified d_lower (got d={act_val}, trust={act_trust!r})"
            ],
        )

    step: tuple[str, ...] | None = None
    for idx in range(hist_l3_idx - 1, -1, -1):
        item = raw_hist[idx]
        if not isinstance(item, Mapping) or item.get("direction") != "lower":
            continue
        cand = item.get("bound")
        if isinstance(cand, Mapping) and cand.get("value") == hist_val:
            s = _step_from_bound(cand)
            if s is not None:
                step = s
                break
    return hist_l3, step, []


def _is_l3_lean_lower(cell: Mapping[str, Any], cid: str = "<cell>") -> bool:
    b, _step, probs = _resolve_replay_cell(cell, cid)
    return not probs and _is_l3_lean_bound(b)


def _iter_cell_l3_lower_bounds(cell: Mapping[str, Any]) -> Iterable[Mapping[str, Any]]:
    active = _lower(cell)
    if _is_l3_lean_bound(active):
        assert active is not None
        yield active
    for item in cell.get("history") or []:
        if isinstance(item, Mapping) and item.get("direction") == "lower":
            cand = item.get("bound")
            if _is_l3_lean_bound(cand):
                assert cand is not None
                yield cand


def check_replay_against_registry(
    graph: ReplayGraph,
    cells: Mapping[str, Mapping[str, Any]],
    *,
    canonical_statement: Any,
) -> list[str]:
    """Structural agreement between the Lean replay and the recorded propagation chains."""
    problems = list(graph.problems)
    for node, rn in sorted(graph.nodes.items()):
        cell = cells.get(rn.cell_id)
        if cell is None:
            problems.append(f"{rn.cell_id}: replay node has no registry cell")
            continue
        params = cell.get("parameters") or {}
        if (params.get("n"), params.get("k")) != (rn.n, rn.k):
            problems.append(f"{rn.cell_id}: replay parameters (n={rn.n}, k={rn.k}) differ from the cell")
        b, recorded, resolve_probs = _resolve_replay_cell(cell, rn.cell_id)
        if resolve_probs or b is None:
            problems.extend(resolve_probs)
            continue
        if b.get("value") != rn.d:
            problems.append(f"{rn.cell_id}: replay distance {rn.d} differs from certified d_lower {b.get('value')}")
        mode = (b.get("scope") or {}).get("distance_mode")
        if rn.rule is not None and rn.pure_mode != (rn.k == 0):
            problems.append(f"{rn.cell_id}: replay mode flag does not match k = 0 convention")
        if rn.k == 0 and mode != "pure":
            problems.append(f"{rn.cell_id}: k = 0 lower bound must be pure")
        if rn.export_statement is not None:
            q = params.get("q")
            try:
                expected = canonical_statement(q, rn.n, rn.k, "lower", b.get("value"), mode)
            except Exception as exc:  # fail closed
                problems.append(f"{rn.cell_id}: cannot generate canonical statement: {exc}")
            else:
                if rn.export_statement != expected:
                    problems.append(
                        f"{rn.cell_id}: exported replay statement {rn.export_statement!r} is not the canonical "
                        f"statement {expected!r}"
                    )
        if rn.rule is None:
            if recorded is not None:
                problems.append(f"{rn.cell_id}: Lean treats this node as a seed but the registry records a propagation step")
            continue
        if recorded is None:
            problems.append(f"{rn.cell_id}: Lean replay derives this node but the registry records no lower propagation step")
            continue
        lean_parents = tuple(
            graph.nodes[x].cell_id if x in graph.nodes else None for x in rn.parents
        )
        if recorded != (rn.rule, *lean_parents):
            problems.append(
                f"{rn.cell_id}: recorded step {recorded} differs from Lean replay step ({rn.rule}, "
                f"{', '.join(str(x) for x in lean_parents)})"
            )
    # Cycles in the Lean graph (a node may not be its own ancestor).
    for node in graph.nodes:
        if node in replay_ancestors(graph, node, include_self_cycle=True):
            problems.append(f"{node}: cycle in Lean replay graph")
    return problems


def replay_ancestors(graph: ReplayGraph, node: str, *, include_self_cycle: bool = False) -> list[str]:
    """All ancestors of ``node`` (both summands of direct sums), each listed once."""
    out: list[str] = []
    seen: set[str] = set() if include_self_cycle else {node}
    stack = list(reversed(graph.nodes[node].parents)) if node in graph.nodes else []
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        out.append(cur)
        seen.add(cur)
        if cur in graph.nodes:
            stack.extend(reversed(graph.nodes[cur].parents))
    return out


def derived_l3_replay_problems(
    graph: ReplayGraph,
    cells: Mapping[str, Mapping[str, Any]],
    *,
    decl_prefix: str = REPLAY_DECL_PREFIX,
    decl_suffix: str = "_d_lower",
    q: int | None = None,
) -> list[str]:
    """For every registry L3 lower bound proved by a Replay declaration, require L3 ancestors.

    ``q`` restricts the check to cells of that dimension (the q = 2 and q = 4 additive
    replays share the ``CertBounds.Replay`` namespace).
    """
    problems: list[str] = []
    by_cell = {rn.cell_id: rn for rn in graph.nodes.values()}
    for cid, cell in sorted(cells.items()):
        if q is not None and (cell.get("parameters") or {}).get("q") != q:
            continue
        matching_decls: list[str] = []
        for cand in _iter_cell_l3_lower_bounds(cell):
            decl = (cand.get("certificate") or {}).get("lean_decl")
            if isinstance(decl, str) and decl.startswith(decl_prefix) and decl not in matching_decls:
                matching_decls.append(decl)
        if not matching_decls:
            continue
        _resolved_b, _step, resolve_probs = _resolve_replay_cell(cell, cid)
        if resolve_probs:
            problems.extend(resolve_probs)
            continue
        rn = by_cell.get(cid)
        for decl in matching_decls:
            if rn is None or rn.export_statement is None:
                problems.append(f"{cid}: L3 replay declaration {decl} has no exported replay theorem")
                continue
            if decl != f"{decl_prefix}{rn.node}{decl_suffix}":
                problems.append(f"{cid}: lean_decl {decl} does not name this cell's replay theorem")
        if rn is None or rn.export_statement is None:
            continue
        for anc in replay_ancestors(graph, rn.node):
            anc_cid = graph.nodes[anc].cell_id
            anc_cell = cells.get(anc_cid)
            if anc_cell is None or not _is_l3_lean_lower(anc_cell, anc_cid):
                problems.append(
                    f"{cid}: ancestor {anc_cid} in the replay chain is not an L3 lean_theorem lower bound"
                )
    return problems


def _plain_cells(
    cells: Mapping[str, tuple[str, Mapping[str, Any]]] | Mapping[str, Mapping[str, Any]],
) -> dict[str, Mapping[str, Any]]:
    plain: dict[str, Mapping[str, Any]] = {}
    for cid, value in cells.items():
        if isinstance(value, tuple) and len(value) == 2 and isinstance(value[1], Mapping):
            plain[cid] = value[1]
        elif isinstance(value, Mapping):
            plain[cid] = value
    return plain


def statement_for_kind(kind: str, canonical_statement: Any) -> Any:
    """Canonical-statement generator for a replay flavour."""
    from certbounds.lean_l3 import hermitian_canonical_statement, linear_canonical_statement

    if kind == "f4_linear":
        def gen(q: Any, n: int, k: int, direction: str, value: int, mode: str = "degenerate") -> str:
            if direction != "lower":
                raise ValueError("linear replay statements are lower bounds")
            return linear_canonical_statement(n, k, value, mode)
        return gen
    if kind == "hermitian":
        def gen_h(q: Any, n: int, k: int, direction: str, value: int, mode: str = "degenerate") -> str:
            if direction != "lower":
                raise ValueError("Hermitian statements are lower bounds")
            return hermitian_canonical_statement(n, k, value, mode)
        return gen_h
    return canonical_statement


def graph_agreement_problems(additive: ReplayGraph, linear: ReplayGraph) -> list[str]:
    """The F4-linear replay must mirror the additive replay's nodes, steps and seeds."""
    problems: list[str] = []
    if set(additive.nodes) != set(linear.nodes):
        missing = sorted(set(additive.nodes) - set(linear.nodes))
        extra = sorted(set(linear.nodes) - set(additive.nodes))
        problems.append(f"linear replay node set differs (missing {missing}, extra {extra})")
    for node in sorted(set(additive.nodes) & set(linear.nodes)):
        a, b = additive.nodes[node], linear.nodes[node]
        for attr in ("n", "k", "d", "purity", "pure_mode", "rule", "parent", "parent2"):
            if getattr(a, attr) != getattr(b, attr):
                problems.append(
                    f"{node}: linear replay {attr}={getattr(b, attr)!r} differs from additive replay {getattr(a, attr)!r}"
                )
        if (a.seed_decl is None) != (b.seed_decl is None):
            problems.append(f"{node}: linear replay seed status differs from additive replay")
    return problems


def replay_diagnostics(
    repo_root: Path,
    cells: Mapping[str, tuple[str, Mapping[str, Any]]] | Mapping[str, Mapping[str, Any]],
) -> list[Any]:
    """Gate hook: replay/registry agreement plus the L3-ancestor rule, as Diagnostics.

    ``cells`` may be the ``cell_id -> (path, record)`` map returned by
    ``load_cells_from_directories`` or a plain ``cell_id -> record`` map. When the replay
    source is absent there is nothing to bind and no diagnostic is produced.
    """
    from certbounds.diagnostics import Diagnostic
    from certbounds.lean_l3 import canonical_statement

    plain = _plain_cells(cells)
    graphs: dict[str, ReplayGraph] = {}
    out: list[Any] = []
    for kind, (rel, prefix) in REPLAY_SOURCES.items():
        source = repo_root / rel
        if not source.is_file():
            continue
        graph = parse_replay_source(source.read_text(encoding="utf-8"), REPLAY_SOURCE_FIELD.get(kind))
        graphs[kind] = graph
        problems = check_replay_against_registry(
            graph, plain, canonical_statement=statement_for_kind(kind, canonical_statement)
        )
        problems += derived_l3_replay_problems(
            graph,
            plain,
            decl_prefix=prefix,
            decl_suffix="_f4_linear" if kind == "f4_linear" else "_d_lower",
            q=_field_q(REPLAY_SOURCE_FIELD[kind]),
        )
        out += [
            Diagnostic(path=str(rel), location="replay", code="lean_replay_mismatch", message=msg)
            for msg in problems
        ]
    if "additive" in graphs and "f4_linear" in graphs:
        out += [
            Diagnostic(
                path=str(LINEAR_REPLAY_SOURCE),
                location="replay",
                code="lean_replay_mismatch",
                message=msg,
            )
            for msg in graph_agreement_problems(graphs["additive"], graphs["f4_linear"])
        ]
    if "f4_linear" in graphs:
        out += [
            Diagnostic(
                path=str(LINEAR_REPLAY_SOURCE),
                location="replay",
                code="lean_replay_family_scope",
                message=msg,
            )
            for msg in linear_family_problems(graphs["f4_linear"], plain)
        ]
    return out


def _bound_statement_kind(bound: Mapping[str, Any], q: Any) -> str | None:
    """Statement kind proved by an L3 lean_theorem lower bound, from its declaration."""
    if bound.get("trust_level") != "L3":
        return None
    cert = bound.get("certificate") or {}
    if cert.get("certificate_kind") != "lean_theorem":
        return None
    decl = cert.get("lean_decl")
    if not isinstance(decl, str):
        return None
    if decl.endswith("_hermitian"):
        return "hermitian"
    if decl.endswith("_f4_linear"):
        return "f4_linear"
    if decl.endswith("_d_lower"):
        return "additive"
    return None


# Statement kinds that justify a registry scope family (q = 4).
_KIND_COVERS: dict[str, frozenset[str]] = {
    "hermitian": frozenset({"fq2_hermitian", "fq_linear_stabilizer", "css", "graph_state", "additive_stabilizer", "general_quantum"}),
    "f4_linear": frozenset({"fq_linear_stabilizer", "css", "graph_state", "additive_stabilizer", "general_quantum"}),
    "additive": frozenset({"additive_stabilizer", "general_quantum"}),
}


def linear_family_problems(
    linear: ReplayGraph, cells: Mapping[str, Mapping[str, Any]]
) -> list[str]:
    """Family-scope check for L3 lower bounds on linear-replay nodes (q = 4).

    An L3 ``lean_theorem`` lower bound must be proved by a Lean statement whose family is
    at least as narrow as the recorded scope family: an ``fq_linear_stabilizer`` scope
    needs an F4-linear (or Hermitian) statement, and an ``fq2_hermitian`` scope needs a
    Hermitian-family statement.  A derived linear replay bound additionally needs every
    ancestor's L3 statement to justify the ancestor's own recorded family.
    """
    problems: list[str] = []
    for node, rn in sorted(linear.nodes.items()):
        cell = cells.get(rn.cell_id)
        b, _step, resolve_probs = _resolve_replay_cell(cell or {}, rn.cell_id)
        if resolve_probs or not b:
            continue
        q = ((cell or {}).get("parameters") or {}).get("q")
        if q != 4:
            continue
        kind = _bound_statement_kind(b, q)
        if kind is None:
            continue
        fam = (b.get("scope") or {}).get("code_family")
        if fam is not None and fam not in _KIND_COVERS[kind]:
            problems.append(
                f"{rn.cell_id}: L3 lower bound proved by a {kind} Lean statement does not justify "
                f"scope.code_family={fam}"
            )
        decl = (b.get("certificate") or {}).get("lean_decl")
        if isinstance(decl, str) and decl.startswith(LINEAR_REPLAY_DECL_PREFIX) and rn.rule is not None:
            for anc in replay_ancestors(linear, node):
                anc_cid = linear.nodes[anc].cell_id
                anc_cell = cells.get(anc_cid) or {}
                anc_b, _anc_step, anc_probs = _resolve_replay_cell(anc_cell, anc_cid)
                anc_kind = (
                    None
                    if anc_probs or anc_b is None
                    else _bound_statement_kind(anc_b, (anc_cell.get("parameters") or {}).get("q"))
                )
                anc_fam = ((anc_b or {}).get("scope") or {}).get("code_family")
                if anc_kind is None or (anc_fam is not None and anc_fam not in _KIND_COVERS[anc_kind]):
                    problems.append(
                        f"{rn.cell_id}: ancestor {anc_cid} has no L3 statement justifying "
                        f"its scope family {anc_fam!r}"
                    )
    return problems


def family_scope_warnings(
    graph: ReplayGraph, cells: Mapping[str, Mapping[str, Any]]
) -> list[str]:
    """List replay nodes whose registry scope claims a family narrower than additive."""
    out: list[str] = []
    for node, rn in sorted(graph.nodes.items()):
        b = _lower(cells.get(rn.cell_id) or {})
        fam = ((b or {}).get("scope") or {}).get("code_family")
        if fam not in (None, "additive_stabilizer"):
            out.append(f"{rn.cell_id}: scope.code_family={fam}")
    return out
