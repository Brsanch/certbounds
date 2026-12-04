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

Any mismatch fails closed. The Lean theorems prove additive-family existence; this module
does not claim anything about F_4-linear families (see ``family_scope_warnings``).
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, Mapping

REPLAY_SOURCE = Path("lean/CertBounds/ReplayQ4.lean")
REPLAY_DECL_PREFIX = "CertBounds.Replay."
SEED_DECL_PREFIX = "CertBounds.Witnesses."

_NODE = r"(q\d+_n\d+_k\d+)"
_META_RE = re.compile(
    r"^def " + _NODE + r"_meta : Meta := ⟨(\d+),(\d+),(\d+),([^,]+),(true|false)⟩", re.M
)
_STEP_RE = re.compile(
    r"^theorem " + _NODE + r"_step : checkStep \.(lengthening|puncturing|subcode) "
    r"\(some " + _NODE + r"_meta\) " + _NODE + r"_meta = true",
    re.M,
)
_WITH_PURITY_STEP_RE = re.compile(
    r"^theorem " + _NODE + r"_with_purity : " + _NODE + r"_meta\.Holds :=\s*"
    r"step_sound \.(lengthening|puncturing|subcode) " + _NODE + r"_meta " + _NODE + r"_meta "
    + _NODE + r"_step " + _NODE + r"_with_purity",
    re.M,
)
_SEED_RE = re.compile(
    r"^theorem " + _NODE + r"_with_purity : " + _NODE + r"_meta\.Holds :=\s*"
    r"of_pure (Witnesses\." + _NODE + r"_d_lower)",
    re.M,
)
_EXPORT_RE = re.compile(
    r"^theorem (" + _NODE + r"_d_lower) :\s*(CertBounds\.(?:Spec\.LowerBound|Pure\.PureLowerBound)"
    r"(?:\s+\d+){5})\s*:=",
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
    parent: str | None = None  # node name of the Lean premise
    seed_decl: str | None = None
    export_statement: str | None = None


@dataclass
class ReplayGraph:
    nodes: dict[str, ReplayNode] = field(default_factory=dict)
    problems: list[str] = field(default_factory=list)


def parse_replay_source(text: str) -> ReplayGraph:
    g = ReplayGraph()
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
    steps: dict[str, tuple[str, str, str]] = {}
    for m in _STEP_RE.finditer(text):
        child, rule, parent, child2 = m.groups()
        if child != child2:
            g.problems.append(f"{child}: step theorem checks a different child node {child2}")
        steps[child] = (rule, parent, child2)
    proofs: dict[str, tuple[str, str]] = {}
    for m in _WITH_PURITY_STEP_RE.finditer(text):
        child, child_meta, rule, parent, child_arg, step_name, premise = m.groups()
        if not (child == child_meta == child_arg == step_name):
            g.problems.append(f"{child}: with_purity proof mixes nodes")
        if premise != parent:
            g.problems.append(f"{child}: with_purity proof uses premise {premise}, step names {parent}")
        proofs[child] = (rule, parent)
    seeds: dict[str, str] = {}
    for m in _SEED_RE.finditer(text):
        child, child_meta, decl, seed_node = m.groups()
        if child != child_meta or child != seed_node:
            g.problems.append(f"{child}: seed lift mixes nodes")
        seeds[child] = SEED_DECL_PREFIX + decl.split(".", 1)[1]
    for child, (rule, parent, _) in steps.items():
        if child not in g.nodes or parent not in g.nodes:
            g.problems.append(f"{child}: step references an undefined node")
            continue
        if proofs.get(child) != (rule, parent):
            g.problems.append(
                f"{child}: checked step ({rule} <- {parent}) is not the step used by its with_purity proof "
                f"({proofs.get(child)})"
            )
        g.nodes[child].rule = rule
        g.nodes[child].parent = parent
    for child, (rule, parent) in proofs.items():
        if child not in steps:
            g.problems.append(f"{child}: with_purity proof has no checked step theorem")
    for node, decl in seeds.items():
        if node in steps:
            g.problems.append(f"{node}: node is both a seed and a derived step")
        if node in g.nodes:
            g.nodes[node].seed_decl = decl
    for m in _EXPORT_RE.finditer(text):
        decl, node, stmt = m.groups()
        if node in g.nodes:
            g.nodes[node].export_statement = " ".join(stmt.split())
    for node, rn in g.nodes.items():
        if rn.rule is None and rn.seed_decl is None:
            g.problems.append(f"{node}: neither a seed nor a derived step")
    return g


def recorded_lower_chain_step(cell: Mapping[str, Any]) -> tuple[str, str] | None:
    """Return (rule, parent_cell_id) of the cell's recorded lower propagation step, if any.

    Prefers the active bound; falls back to the most recent historical lower
    propagation_step (used when the active bound became a lean_theorem).
    """
    active = (cell.get("certified") or {}).get("d_lower")
    if isinstance(active, Mapping):
        cert = active.get("certificate") or {}
        if cert.get("certificate_kind") == "propagation_step":
            p = cert.get("propagation") or {}
            if p.get("direction") == "lower":
                return str(p.get("rule")), str(p.get("parent_cell_id"))
    hist = [h for h in cell.get("history") or [] if h.get("direction") == "lower"]
    for entry in reversed(hist):
        cert = (entry.get("bound") or {}).get("certificate") or {}
        if cert.get("certificate_kind") == "propagation_step":
            p = cert.get("propagation") or {}
            if p.get("direction") == "lower":
                return str(p.get("rule")), str(p.get("parent_cell_id"))
    return None


def _lower(cell: Mapping[str, Any]) -> Mapping[str, Any] | None:
    b = (cell.get("certified") or {}).get("d_lower")
    return b if isinstance(b, Mapping) else None


def _is_l3_lean_lower(cell: Mapping[str, Any]) -> bool:
    b = _lower(cell)
    if not b or b.get("trust_level") != "L3":
        return False
    return (b.get("certificate") or {}).get("certificate_kind") == "lean_theorem"


def check_replay_against_registry(
    graph: ReplayGraph,
    cells: Mapping[str, Mapping[str, Any]],
    *,
    canonical_statement: Any,
) -> list[str]:
    """Structural agreement between the Lean replay and the recorded propagation chains."""
    problems = list(graph.problems)
    by_cell = {rn.cell_id: rn for rn in graph.nodes.values()}
    for node, rn in sorted(graph.nodes.items()):
        cell = cells.get(rn.cell_id)
        if cell is None:
            problems.append(f"{rn.cell_id}: replay node has no registry cell")
            continue
        params = cell.get("parameters") or {}
        if (params.get("n"), params.get("k")) != (rn.n, rn.k):
            problems.append(f"{rn.cell_id}: replay parameters (n={rn.n}, k={rn.k}) differ from the cell")
        b = _lower(cell)
        if b is None:
            problems.append(f"{rn.cell_id}: cell has no certified d_lower")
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
        recorded = recorded_lower_chain_step(cell)
        if rn.rule is None:
            if recorded is not None:
                problems.append(f"{rn.cell_id}: Lean treats this node as a seed but the registry records a propagation step")
            continue
        if recorded is None:
            problems.append(f"{rn.cell_id}: Lean replay derives this node but the registry records no lower propagation step")
            continue
        parent_node = graph.nodes.get(rn.parent or "")
        lean_parent = parent_node.cell_id if parent_node else None
        if recorded != (rn.rule, lean_parent):
            problems.append(
                f"{rn.cell_id}: recorded step {recorded} differs from Lean replay step ({rn.rule}, {lean_parent})"
            )
    # Cycles / missing roots in the Lean graph.
    for node in graph.nodes:
        seen: set[str] = set()
        cur: str | None = node
        while cur is not None:
            if cur in seen:
                problems.append(f"{node}: cycle in Lean replay graph")
                break
            seen.add(cur)
            rn = graph.nodes.get(cur)
            cur = rn.parent if rn is not None else None
    return problems


def replay_ancestors(graph: ReplayGraph, node: str) -> list[str]:
    out: list[str] = []
    seen = {node}
    cur = graph.nodes[node].parent
    while cur is not None and cur not in seen:
        out.append(cur)
        seen.add(cur)
        cur = graph.nodes[cur].parent if cur in graph.nodes else None
    return out


def derived_l3_replay_problems(
    graph: ReplayGraph,
    cells: Mapping[str, Mapping[str, Any]],
) -> list[str]:
    """For every registry L3 lower bound proved by a Replay declaration, require L3 ancestors."""
    problems: list[str] = []
    by_cell = {rn.cell_id: rn for rn in graph.nodes.values()}
    for cid, cell in sorted(cells.items()):
        b = _lower(cell)
        if not b or b.get("trust_level") != "L3":
            continue
        decl = (b.get("certificate") or {}).get("lean_decl")
        if not isinstance(decl, str) or not decl.startswith(REPLAY_DECL_PREFIX):
            continue
        rn = by_cell.get(cid)
        if rn is None or rn.export_statement is None:
            problems.append(f"{cid}: L3 replay declaration {decl} has no exported replay theorem")
            continue
        if decl != f"{REPLAY_DECL_PREFIX}{rn.node}_d_lower":
            problems.append(f"{cid}: lean_decl {decl} does not name this cell's replay theorem")
        for anc in replay_ancestors(graph, rn.node):
            anc_cell = cells.get(graph.nodes[anc].cell_id)
            if anc_cell is None or not _is_l3_lean_lower(anc_cell):
                problems.append(
                    f"{cid}: ancestor {graph.nodes[anc].cell_id} in the replay chain is not an L3 lean_theorem lower bound"
                )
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

    source = repo_root / REPLAY_SOURCE
    if not source.is_file():
        return []
    plain: dict[str, Mapping[str, Any]] = {}
    for cid, value in cells.items():
        if isinstance(value, tuple) and len(value) == 2 and isinstance(value[1], Mapping):
            plain[cid] = value[1]
        elif isinstance(value, Mapping):
            plain[cid] = value
    graph = parse_replay_source(source.read_text(encoding="utf-8"))
    problems = check_replay_against_registry(graph, plain, canonical_statement=canonical_statement)
    problems += derived_l3_replay_problems(graph, plain)
    return [
        Diagnostic(
            path=str(REPLAY_SOURCE),
            location="replay",
            code="lean_replay_mismatch",
            message=msg,
        )
        for msg in problems
    ]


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
