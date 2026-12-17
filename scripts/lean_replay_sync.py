#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate the Lean propagation replays from the registry and promote replayed cells to L3.

The replays (`lean/CertBounds/ReplayQ4.lean`, `LinearReplayQ4.lean`, `ReplayQ2.lean`) are
explicit compositions of kernel-checked rule lemmas, one node per registry cell.  A cell
is replayable when it is a Lean seed (a constructive witness theorem exists for its
certified value) or when its recorded lower propagation step (the active
``propagation_step``, or the most recent one in ``history`` once the active bound is a
``lean_theorem``) has only replayable premises.  The Lean metadata (n, k, d, purity, mode)
follows the registry values and the rule lemmas' purity arithmetic, so a node whose
recorded step is not valid in Lean fails the kernel ``decide`` and the build.

Subcommands:
  generate [--q Q]     rewrite the replay sources from the registry
  singleton-uppers [--everywhere]
                       add the L3 Singleton d_upper where the certified d_lower meets it
                       (or, with --everywhere, to every certified-lower cell)
  promote --lean-commit SHA [--dry-run]
                       move each replayed cell's active L2 lower bound to history and
                       record the L3 ``lean_theorem`` (seed witness or replay export)

`./certify propagate` / `verify-diff` then check the replay against the recorded chains
(`certbounds.lean_replay`) and the comparator checks each declaration's statement.
"""

from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from certbounds.lean_replay import recorded_lower_chain_step  # noqa: E402
from certbounds.propagation import load_cells_from_directories  # noqa: E402
from certbounds.propagation_backfill import supersede_lower_entry  # noqa: E402

INF = None  # Lean ⊤

# Lean seed witnesses: cell id -> (lift, additive decl suffix, linear decl suffix or None,
# registry statement decl).  ``of_pure`` seeds carry purity d; ``of_lower`` purity 1.
SEEDS: dict[str, dict[str, Any]] = {
    "q4-n11-k3": {"lift": "of_pure", "linear": True, "registry_decl": "CertBounds.Witnesses.q4_n11_k3_hermitian"},
    "q4-n9-k1": {"lift": "of_pure", "linear": True, "registry_decl": "CertBounds.Witnesses.q4_n9_k1_f4_linear"},
    "q4-n11-k2": {"lift": "of_pure", "linear": True, "registry_decl": "CertBounds.Witnesses.q4_n11_k2_f4_linear"},
    "q4-n4-k0": {"lift": "of_pure", "linear": True, "registry_decl": "CertBounds.Witnesses.q4_n4_k0_hermitian"},
    "q4-n2-k0": {"lift": "of_pure", "linear": True, "registry_decl": "CertBounds.Witnesses.q4_n2_k0_hermitian"},
    "q2-n2-k0": {"lift": "of_pure", "linear": False, "registry_decl": "CertBounds.Witnesses.q2_n2_k0_d_lower"},
    "q2-n4-k2": {"lift": "of_pure", "linear": False, "registry_decl": "CertBounds.Witnesses.q2_n4_k2_d_lower"},
    "q2-n5-k1": {"lift": "of_pure", "linear": False, "registry_decl": "CertBounds.Witnesses.q2_n5_k1_d_lower"},
    "q2-n6-k0": {"lift": "of_pure", "linear": False, "registry_decl": "CertBounds.Witnesses.q2_n6_k0_d_lower"},
    "q2-n7-k1": {"lift": "of_pure", "linear": False, "registry_decl": "CertBounds.Witnesses.q2_n7_k1_d_lower"},
    "q2-n8-k3": {"lift": "of_pure", "linear": False, "registry_decl": "CertBounds.Witnesses.q2_n8_k3_d_lower"},
    "q2-n9-k1": {"lift": "of_lower", "linear": False, "registry_decl": "CertBounds.Witnesses.q2_n9_k1_d_lower"},
}
SEED_VALUES: dict[str, int] = {
    "q4-n11-k3": 5, "q4-n9-k1": 5, "q4-n11-k2": 5, "q4-n4-k0": 3, "q4-n2-k0": 2,
    "q2-n2-k0": 2, "q2-n4-k2": 2, "q2-n5-k1": 3, "q2-n6-k0": 4, "q2-n7-k1": 3, "q2-n8-k3": 3,
    "q2-n9-k1": 3,
}

_Q3_SEED_RE = re.compile(
    r"^theorem\s+(?:CertBounds\.Witnesses\.)?(q3_n(\d+)_k(\d+))_d_lower\s*:\s*"
    r"CertBounds\.(Pure\.PureLowerBound|Spec\.LowerBound)\s+3\s+1\s+\d+\s+\d+\s+(\d+)\s*:=",
    re.M,
)


def _register_q3_seeds(repo_root: Path) -> None:
    for rel in ("lean/CertBounds/Witnesses/Q3Algebraic.lean", "lean/CertBounds/Witnesses/Q3Seeds.lean"):
        p = repo_root / rel
        if not p.is_file():
            continue
        for m in _Q3_SEED_RE.finditer(p.read_text(encoding="utf-8")):
            tag, n_s, k_s, pred, d_s = m.groups()
            cid = f"q3-n{int(n_s)}-k{int(k_s)}"
            lift = "of_pure" if pred == "Pure.PureLowerBound" else "of_lower"
            SEEDS[cid] = {
                "lift": lift,
                "linear": False,
                "registry_decl": f"CertBounds.Witnesses.{tag}_d_lower",
            }
            SEED_VALUES[cid] = int(d_s)


_register_q3_seeds(ROOT)
SEED_MODES = {cid: ("degenerate" if s["lift"] == "of_lower" else "pure") for cid, s in SEEDS.items()}
SEED_IMPORTS = {
    4: ["CertBounds.Witnesses.Q4N9K1", "CertBounds.Witnesses.Q4N11K2", "CertBounds.Witnesses.Q4N11K3",
        "CertBounds.Witnesses.Q4SmallHermitian"],
    3: ["CertBounds.Witnesses.Q3Seeds"],
    2: ["CertBounds.Witnesses.Q2Seeds"],
}
VERIFIED_AT = "2026-12-11T00:00:00Z"


@dataclass
class Node:
    cid: str
    q: int
    n: int
    k: int
    d: int
    purity: int | None  # None = ⊤
    pure_mode: bool
    rule: str | None = None
    parents: list[str] = field(default_factory=list)
    family: str = ""
    mode: str = ""

    @property
    def name(self) -> str:
        return self.cid.replace("-", "_")


def _params(cid: str) -> tuple[int, int, int]:
    q, n, k = (int(x[1:]) for x in cid.split("-"))
    return q, n, k


def _lower(cell: dict[str, Any]) -> dict[str, Any] | None:
    b = (cell.get("certified") or {}).get("d_lower")
    return b if isinstance(b, dict) else None


def _pmin(a: int | None, b: int | None) -> int | None:
    if a is None:
        return b
    if b is None:
        return a
    return min(a, b)


def child_purity(rule: str, parents: list[Node], child_n: int, child_k: int) -> int | None:
    """Purity metadata exactly as the Lean rule lemmas (ReplayStep.checkStep / checkSum)."""
    a = parents[0]
    if rule == "lengthening":
        return 1
    if rule == "puncturing":  # puncturePurity a.n a.k a.purity
        if a.k == a.n - 1:
            return INF
        return None if a.purity is None else max(1, a.purity - 1)
    if rule == "subcode":  # min a.purity a.d
        return _pmin(a.purity, a.d)
    if rule == "shortening":  # shortenPurity a.n a.k a.d
        return INF if a.k + 1 == a.n - 1 else a.d - 1
    if rule == "direct_sum":
        return _pmin(a.purity, parents[1].purity)
    raise ValueError(rule)


def plan(repo_root: Path) -> dict[int, list[Node]]:
    """Replayable nodes per q, in a topological order (premises first)."""
    loaded, diags = load_cells_from_directories([repo_root / "cells"], repo_root=repo_root)
    if diags:
        raise SystemExit("; ".join(d.format() for d in diags))
    cells = {cid: rec for cid, (_p, rec) in loaded.items()}
    nodes: dict[str, Node] = {}
    visiting: set[str] = set()

    def build(cid: str) -> Node | None:
        if cid in nodes:
            return nodes[cid]
        if cid in visiting or cid not in cells:
            return None
        cell = cells[cid]
        b = _lower(cell)
        if b is None:
            return None
        q, n, k = _params(cid)
        scope = b.get("scope") or {}
        kind = (b.get("certificate") or {}).get("certificate_kind")
        if cid in SEEDS:
            seed = SEEDS[cid]
            if b.get("value") != SEED_VALUES[cid] or scope.get("distance_mode") != SEED_MODES[cid]:
                return None
            if kind not in {"stabilizer_and_lrat", "lean_theorem"}:
                return None
            d = SEED_VALUES[cid]
            node = Node(cid, q, n, k, d, d if seed["lift"] == "of_pure" else 1,
                        SEED_MODES[cid] == "pure", family=str(scope.get("code_family")),
                        mode=str(scope.get("distance_mode")))
            nodes[cid] = node
            return node
        step = recorded_lower_chain_step(cell)
        if step is None:
            return None
        if kind not in {"propagation_step", "lean_theorem"}:
            return None
        rule, *parent_ids = step
        visiting.add(cid)
        parents = [build(p) for p in parent_ids]
        visiting.discard(cid)
        if any(p is None for p in parents):
            return None
        assert all(p is not None for p in parents)
        pn = [p for p in parents if p is not None]
        if rule == "direct_sum" and len(pn) != 2:
            return None
        d = b.get("value")
        if not isinstance(d, int):
            return None
        node = Node(cid, q, n, k, d, child_purity(rule, pn, n, k), k == 0, rule,
                    [p.cid for p in pn], family=str(scope.get("code_family")),
                    mode=str(scope.get("distance_mode")))
        nodes[cid] = node
        return node

    for cid in sorted(cells, key=lambda c: _params(c)):
        if _params(cid)[0] in SEED_IMPORTS:
            build(cid)
    order: list[Node] = []
    done: set[str] = set()

    def visit(node: Node) -> None:
        if node.cid in done:
            return
        for p in node.parents:
            visit(nodes[p])
        done.add(node.cid)
        order.append(node)

    seeds_first = sorted((x for x in nodes.values() if x.rule is None), key=lambda x: (x.q, x.n, x.k))
    derived = sorted((x for x in nodes.values() if x.rule is not None), key=lambda x: (x.q, x.n, x.k))
    for node in seeds_first + derived:
        visit(node)
    out: dict[int, list[Node]] = {}
    for node in order:
        out.setdefault(node.q, []).append(node)
    return out


def _purity_lean(p: int | None) -> str:
    return "⊤" if p is None else str(p)


def _meta(node: Node) -> str:
    return f"⟨{node.n},{node.k},{node.d},{_purity_lean(node.purity)},{'true' if node.pure_mode else 'false'}⟩"


def _pm(q: int) -> tuple[int, int]:
    return {2: (2, 1), 3: (3, 1), 4: (2, 2)}[q]


def render(nodes: list[Node], q: int, flavour: str) -> str:
    """flavour: 'additive' (namespace Replay) or 'linear' (namespace LinearReplay, q = 4)."""
    p, m = _pm(q)
    linear = flavour == "linear"
    ns = "CertBounds.LinearReplay" if linear else "CertBounds.Replay"
    step_import = "CertBounds.LinearReplayStep" if linear else "CertBounds.ReplayStep"
    imports = [step_import] + (["CertBounds.LinearSeeds"] if linear else []) + SEED_IMPORTS[q]
    opens = "open Spec Pure F4Linear" if linear else "open Spec Pure"
    holds = ".Holds" if q == 4 else f".HoldsAt {p} {m}"
    at = "" if q == 4 else f"_at {p} {m}"
    what = "F₄-linear existence" if linear else "Additive existence"
    lines = [
        "/- SPDX-License-Identifier: MIT -/",
        "/- Generated by scripts/lean_replay_sync.py from the registry's recorded propagation steps. -/",
        *[f"import {i}" for i in imports],
        "",
        f"namespace {ns}",
        opens,
        "",
    ]
    for node in nodes:
        if node.rule is None:
            decl_suffix = "f4_linear" if linear else "d_lower"
            lift = SEEDS[node.cid]["lift"]
            extra = " (by decide)" if lift == "of_lower" else ""
            lines += [
                f"def {node.name}_meta : Meta := {_meta(node)}",
                f"theorem {node.name}_with_purity : {node.name}_meta{holds} := "
                f"{lift} Witnesses.{node.name}_{decl_suffix}{extra}",
                "",
            ]
    if linear:
        for node in nodes:
            if node.rule is None:
                lines += [
                    f"theorem {node.name}_f4_linear : CertBounds.F4Linear.LinearPureLowerBound {node.n} {node.k} {node.d} :=",
                    f"  Witnesses.{node.name}_f4_linear",
                    "",
                ]
    for node in nodes:
        if node.rule is None:
            continue
        parents = [n.replace("-", "_") for n in node.parents]
        if node.rule == "direct_sum":
            a, b = parents
            src = f"`{node.parents[0]}` + `{node.parents[1]}`"
            lines += [
                f"/-- {what} replay of {src} by direct sum. -/",
                f"def {node.name}_meta : Meta := {_meta(node)}",
                f"theorem {node.name}_step : checkSum {a}_meta {b}_meta {node.name}_meta = true := by decide +kernel",
                f"theorem {node.name}_with_purity : {node.name}_meta{holds} :=",
                f"  sum_sound{at} {a}_meta {b}_meta {node.name}_meta {node.name}_step {a}_with_purity {b}_with_purity",
            ]
        else:
            (a,) = parents
            lines += [
                f"/-- {what} replay of `{node.parents[0]}` by {node.rule}. -/",
                f"def {node.name}_meta : Meta := {_meta(node)}",
                f"theorem {node.name}_step : checkStep .{node.rule} (some {a}_meta) {node.name}_meta = true := by decide +kernel",
                f"theorem {node.name}_with_purity : {node.name}_meta{holds} :=",
                f"  step_sound{at} .{node.rule} {a}_meta {node.name}_meta {node.name}_step {a}_with_purity",
            ]
        lines.append("")
        if linear:
            name = f"{node.name}_f4_linear"
            if node.k == 0:
                stmt = f"CertBounds.F4Linear.LinearPureLowerBound {node.n} 0 {node.d}"
            else:
                stmt = f"CertBounds.F4Linear.LinearLowerBound {node.n} {node.k} {node.d}"
        else:
            name = f"{node.name}_d_lower"
            if node.k == 0:
                stmt = f"CertBounds.Pure.PureLowerBound {p} {m} {node.n} 0 {node.d}"
            else:
                stmt = f"CertBounds.Spec.LowerBound {p} {m} {node.n} {node.k} {node.d}"
        proof = (f"to_pureLowerBound_zero {node.name}_with_purity" if node.k == 0
                 else f"to_lowerBound {node.name}_with_purity (by decide)")
        lines += [f"theorem {name} : {stmt} :=", f"  {proof}", f"#print axioms {name}", ""]
    lines.append(f"end {ns}")
    return "\n".join(lines) + "\n"


def cmd_generate(repo_root: Path, q_values: set[int]) -> int:
    by_q = plan(repo_root)
    q4 = by_q.get(4, [])
    q3 = by_q.get(3, [])
    q2 = by_q.get(2, [])
    out: dict[str, str] = {}
    if 4 in q_values:
        out["lean/CertBounds/ReplayQ4.lean"] = render(q4, 4, "additive")
        out["lean/CertBounds/LinearReplayQ4.lean"] = render(q4, 4, "linear")
    if 3 in q_values:
        out["lean/CertBounds/ReplayQ3.lean"] = render(q3, 3, "additive")
    if 2 in q_values:
        out["lean/CertBounds/ReplayQ2.lean"] = render(q2, 2, "additive")
    for rel, text in out.items():
        (repo_root / rel).write_text(text, encoding="utf-8")
        print(f"wrote {rel}")
    for q, nodes in sorted(by_q.items()):
        derived = [n for n in nodes if n.rule is not None]
        print(f"q={q}: {len(nodes)} replay nodes ({len(nodes) - len(derived)} seeds, {len(derived)} derived)")
    return 0


def _chain_text(node: Node, nodes: dict[str, Node]) -> tuple[str, list[str]]:
    """Human description of the recorded DAG below ``node`` and its seeds."""
    steps: list[str] = []
    seeds: list[str] = []
    seen: set[str] = set()

    def walk(n: Node) -> None:
        if n.cid in seen:
            return
        seen.add(n.cid)
        if n.rule is None:
            seeds.append(n.cid)
            return
        for p in n.parents:
            walk(nodes[p])
        if n.rule == "direct_sum":
            steps.append(f"direct_sum {n.parents[0]} + {n.parents[1]} -> {n.cid}")
        else:
            steps.append(f"{n.rule} {n.parents[0]} -> {n.cid}")

    walk(node)
    # Name the final step only: the full DAG is the recorded propagation steps of the
    # ancestors, and listing it in every cell overflows the grid feed size cap.
    final = steps[-1]
    if len(steps) > 1:
        final += f" ({len(steps)} recorded steps in all)"
    return final, seeds


def _l3_entry(node: Node, nodes: dict[str, Node], lean_commit: str, old: dict[str, Any]) -> dict[str, Any]:
    q, n, k, d = node.q, node.n, node.k, node.d
    # Over prime q = 3 (p = 3, m = 1), ZMod 3 additive stabilizer codes coincide with F_3-linear
    # stabilizer codes; narrower subfamilies (graph_state, fq2_hermitian) stay preserved on the
    # superseded L2 record in history so the L3 theorem scope never overclaims.
    fam = "fq_linear_stabilizer" if q == 3 else node.family
    mode = node.mode
    if node.rule is None:
        decl = SEEDS[node.cid]["registry_decl"]
        if decl.endswith("_hermitian"):
            stmt = f"CertBounds.F4Linear.HermitianPureLowerBound {n} {k} {d}"
            what = (f"Lean 4 kernel-checked Hermitian-family pure lower bound d >= {d} for [[{n}, {k}]]_{q} "
                    f"({stmt}: the stabilizer is the psi-image of an F_16-linear Hermitian self-orthogonal "
                    f"subspace and every nonzero element of N(S) has weight >= {d}), from the stabilizer of the "
                    f"L2 stabilizer_and_lrat certificate, checked by the information-set Hermitian witness checker "
                    f"in the kernel; standard axioms only.")
        elif q == 3:
            p, m = _pm(q)
            if mode == "pure":
                stmt = f"CertBounds.Pure.PureLowerBound {p} {m} {n} {k} {d}"
                prop = f"every nonzero element of N(S) has weight >= {d}"
            else:
                stmt = f"CertBounds.Spec.LowerBound {p} {m} {n} {k} {d}"
                prop = f"every element of N(S) \\ S has weight >= {d}"
            checker_desc = (
                "parametric Z-only diagonal stabilizer construction (CertBounds.Witnesses.Q3Algebraic)"
                if d == 1
                else "qutrit dual syndrome-minor witness checker over ZMod 3 (CertBounds.QutritSyndromeWitness)"
            )
            what = (f"Lean 4 kernel-checked {mode} lower bound d >= {d} for [[{n}, {k}]]_{q} ({stmt}: {prop}), "
                    f"from the stabilizer of the L2 stabilizer_and_lrat certificate, checked by the "
                    f"{checker_desc} in the kernel; standard axioms only.")
        else:
            p, m = _pm(q)
            if mode == "pure":
                stmt = f"CertBounds.Pure.PureLowerBound {p} {m} {n} {k} {d}"
                prop = f"every nonzero element of N(S) has weight >= {d}"
            else:
                stmt = f"CertBounds.Spec.LowerBound {p} {m} {n} {k} {d}"
                prop = f"every element of N(S) \\ S has weight >= {d}"
            what = (f"Lean 4 kernel-checked {mode} lower bound d >= {d} for [[{n}, {k}]]_{q} ({stmt}: {prop}), "
                    f"from the stabilizer of the L2 stabilizer_and_lrat certificate with explicit logical "
                    f"operators, checked by the qubit witness checker (CertBounds.QubitWitness) in the kernel; "
                    f"standard axioms only.")
    else:
        chain, seeds = _chain_text(node, nodes)
        if q == 4 and fam in {"fq_linear_stabilizer", "css"}:
            decl = f"CertBounds.LinearReplay.{node.name}_f4_linear"
            stmt = (f"CertBounds.F4Linear.LinearPureLowerBound {n} 0 {d}" if k == 0
                    else f"CertBounds.F4Linear.LinearLowerBound {n} {k} {d}")
            flavour = ("F_4-linear", "the F_4-linear replay (CertBounds.LinearReplay)",
                       "every rule is proved to preserve omega-closure")
            body = "an additive stabilizer code whose stabilizer is closed under multiplication by omega in F_4 and "
        else:
            p, m = _pm(q)
            decl = f"CertBounds.Replay.{node.name}_d_lower"
            stmt = (f"CertBounds.Pure.PureLowerBound {p} {m} {n} 0 {d}" if k == 0
                    else f"CertBounds.Spec.LowerBound {p} {m} {n} {k} {d}")
            flavour = ("additive", "the additive replay (CertBounds.Replay)",
                       "each step applies a kernel-checked rule lemma")
            body = "an additive stabilizer code where "
        prop = (f"every nonzero stabilizer element has weight >= {d}" if k == 0
                else f"every element of N(S) \\ S has weight >= {d}")
        what = (f"Lean 4 kernel-checked {flavour[0]} {mode} lower bound d >= {d} for [[{n}, {k}]]_{q} "
                f"({stmt}: there is {body}{prop}), by {flavour[1]} of the recorded propagation DAG "
                f"ending in {chain}, starting from the Lean seed{'s' if len(seeds) > 1 else ''} {', '.join(seeds)}; "
                f"{flavour[2]}; standard axioms only.")
    credits: dict[str, Any] = {}
    old_credits = old.get("credits") or {}
    for role_key in ("construction", "curation"):
        if old_credits.get(role_key):
            credits[role_key] = old_credits[role_key]
    credits["verification"] = [{"name": "CertBounds L3 Lean comparator", "role": "system"}]
    entry: dict[str, Any] = {
        "value": d,
        "trust_level": "L3",
        "verification_id": f"lean:{decl}",
        "scope": {"code_family": fam, "distance_mode": mode, "assumptions": [], "proves": what},
        "certificate": {"certificate_kind": "lean_theorem", "lean_decl": decl, "lean_commit": lean_commit},
        "credits": credits,
        "verified_at": VERIFIED_AT,
    }
    if old.get("source_claim_id"):
        entry["source_claim_id"] = old["source_claim_id"]
    return entry


def cmd_promote(repo_root: Path, lean_commit: str, dry_run: bool, q_values: set[int]) -> int:
    by_q = plan(repo_root)
    nodes = {n.cid: n for ns in by_q.values() for n in ns}
    changed = 0
    for node in sorted(nodes.values(), key=lambda x: (x.q, x.n, x.k)):
        if node.q not in q_values:
            continue
        q, n, k = node.q, node.n, node.k
        path = repo_root / "cells" / f"q={q:02d}" / f"n={n:04d}" / f"k={k:04d}.yaml"
        cell = yaml.safe_load(path.read_text(encoding="utf-8"))
        old = _lower(cell)
        assert old is not None
        if old.get("trust_level") == "L3":
            continue
        entry = _l3_entry(node, nodes, lean_commit, old)
        print(f"{'would promote' if dry_run else 'promote'}: {node.cid} d>={node.d} -> {entry['certificate']['lean_decl']}")
        if not dry_run:
            supersede_lower_entry(path, entry, VERIFIED_AT)
        changed += 1
    print(f"{changed} cell(s) {'to promote' if dry_run else 'promoted'}")
    return 0


def _singleton_upper_entry(q: int, n: int, k: int) -> dict[str, Any]:
    name = f"CertBounds.Cells.q{q}_n{n}_k{k}_d_upper"
    if k == 0:
        value = n // 2 + 1
        proves = (f"Lean 4 kernel-checked pure-distance quantum Singleton bound 2(d - 1) <= n for additive "
                  f"stabilizer states (CertBounds.Pure.pure_quantum_singleton, standard axioms only) "
                  f"instantiated at [[{n}, 0]]_{q} gives pure d <= {value}.")
        mode = "pure"
    else:
        value = (n - k) // 2 + 1
        proves = (f"Lean 4 kernel-checked quantum Singleton bound 2(d - 1) <= n - k for additive stabilizer "
                  f"codes (CertBounds.quantum_singleton, standard axioms only) instantiated at [[{n}, {k}]]_{q} "
                  f"gives d <= {value}.")
        mode = "degenerate"
    return {
        "value": value,
        "trust_level": "L3",
        "verification_id": f"lean:{name}",
        "scope": {"code_family": "additive_stabilizer", "distance_mode": mode, "assumptions": [],
                  "proves": proves},
        "certificate": {"certificate_kind": "closed_form_bound", "bound_formula": "quantum_singleton",
                        "lean_decl": name},
        "credits": {"verification": [{"name": "CertBounds L3 Lean comparator", "role": "system"}]},
        "verified_at": VERIFIED_AT,
    }


def cmd_singleton_uppers(repo_root: Path, q_values: set[int], dry_run: bool, everywhere: bool = False) -> int:
    """Add the L3 Singleton d_upper to cells with a certified d_lower and no certified d_upper.

    By default only where the certified d_lower meets it (exact cells).  With ``everywhere``
    it is added to every such cell, the registry practice since the Singleton-as-L3 badge
    fix, except where a claimed (literature) upper is already tighter than the Singleton
    ceiling.  Regenerate `lean/CertBounds/Cells.lean` afterwards with
    `scripts/lean_l3_comparator.py --write-cells`.
    """
    added = 0
    for path in sorted((repo_root / "cells").rglob("*.yaml")):
        cell = yaml.safe_load(path.read_text(encoding="utf-8"))
        q, n, k = (cell["parameters"][x] for x in ("q", "n", "k"))
        if q not in q_values:
            continue
        cert = cell.get("certified") or {}
        low = cert.get("d_lower")
        if not isinstance(low, dict) or "d_upper" in cert:
            continue
        entry = _singleton_upper_entry(q, n, k)
        if everywhere:
            claimed_up = (cell.get("claimed") or {}).get("d_upper")
            if isinstance(claimed_up, dict) and claimed_up.get("value", entry["value"]) < entry["value"]:
                continue
        elif low.get("value") != entry["value"]:
            continue
        print(f"{'would add' if dry_run else 'add'}: {cell['cell_id']} d<={entry['value']} (L3 Singleton)")
        added += 1
        if dry_run:
            continue
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines(keepends=True)
        cidx = next(i for i, ln in enumerate(lines) if ln.rstrip("\n") == "certified:")
        start = next(i for i in range(cidx + 1, len(lines)) if lines[i].rstrip("\n") == "  d_lower:")
        end = start + 1
        while end < len(lines) and (lines[end].startswith("   ") or lines[end].strip() == ""):
            end += 1
        block = yaml.safe_dump({"d_upper": entry}, sort_keys=False, allow_unicode=True, width=100)
        lines[end:end] = ["  " + ln if ln.strip() else ln for ln in block.splitlines(keepends=True)]
        path.write_text("".join(lines), encoding="utf-8")
    print(f"{added} Singleton upper bound(s) {'to add' if dry_run else 'added'}")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    pg = sub.add_parser("generate")
    pg.add_argument("--q", type=int, action="append", choices=[2, 3, 4], help="replays to write (default: all)")
    pp = sub.add_parser("promote")
    pp.add_argument("--lean-commit", required=True)
    pp.add_argument("--dry-run", action="store_true")
    pp.add_argument("--q", type=int, action="append", choices=[2, 3, 4], help="dimensions to promote (default: all)")
    ps = sub.add_parser("singleton-uppers")
    ps.add_argument("--q", type=int, action="append", choices=[2, 3, 4, 5, 7, 8, 9], help="dimensions (default: all)")
    ps.add_argument("--dry-run", action="store_true")
    ps.add_argument("--everywhere", action="store_true",
                    help="add to every certified-lower cell, not only exact ones")
    args = ap.parse_args(argv)
    if args.cmd == "singleton-uppers":
        return cmd_singleton_uppers(ROOT, set(args.q or [2, 3, 4, 5, 7, 8, 9]), args.dry_run, args.everywhere)
    q_values = set(args.q or [2, 3, 4])
    if args.cmd == "generate":
        return cmd_generate(ROOT, q_values)
    if len(args.lean_commit) != 40 or any(c not in "0123456789abcdef" for c in args.lean_commit):
        raise SystemExit("--lean-commit must be a full 40-hex commit id")
    return cmd_promote(ROOT, args.lean_commit, args.dry_run, q_values)


if __name__ == "__main__":
    raise SystemExit(main())
