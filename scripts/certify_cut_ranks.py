#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Rebuild pure-distance L2 seeds, propagate, and update paper coverage."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds.cut_rank import KIND, verify_cut_rank
from certbounds.propagation_backfill import (
    apply_derived_lower_bounds, cell_path, compute_derived_lower_bounds, supersede_lower_entry,
)
from certbounds.schemas import default_schemas_dir, load_schema_bundle, validate_record_schema
from certbounds.semantics import jcs_sha256
from certbounds.stabilizer import default_field_spec, rref_fp
from certbounds import propagation_backfill as backfill
from scripts.certify_closed_literature import make_circulant_graph_state
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-11T20:55:00Z"

# Independent circulant witnesses for the parameters in arXiv:0801.3773, Table 6.
# Digits use the canonical field encoding. Each string is the first adjacency row.
GRAPHS = (
    (2, 23, 8, "01110101100000011010111"),
    (2, 24, 8, "001111001100100110011110"),
    (2, 25, 8, "0111110001001100100011111"),
    (2, 30, 12, "001100001101111111110110000110"),
    (3, 18, 8, "011121020102012111"),
    (3, 19, 8, "0111001011110100111"),
    (3, 20, 8, "00012100202020012100"),
    (3, 22, 9, "0111112202101202211111"),
    (3, 23, 9, "01100210201111020120011"),
    (3, 24, 9, "010111222101110122211101"),
    (4, 16, 8, "0312120030021213"),
    (4, 17, 8, "01122133223312211"),
    (4, 18, 8, "001133122322133110"),
)


def binary_28_8() -> dict:
    """arXiv:quant-ph/9608006, Table II and Theorem 12, in the basis 1, omega."""
    def shifts(left, right, count):
        for i in range(count):
            yield [int(s[(j - i) % 7]) for s in (left, right) for j in range(7)]

    # The first three shifts span the smaller code. The length-14 self-dual
    # code is its own dual. Take (u,u) and (0,v) and their omega multiples.
    a = list(shifts("1011100", "1322103", 3))
    b = list(shifts("1000000", "3132002", 7))
    rows = [u + u for u in b] + [[0] * 14 + v for v in a]
    omega = (0, 2, 3, 1)
    generators = [
        {"x": [v & 1 for v in word], "z": [v >> 1 for v in word]}
        for row in rows for word in (row, [omega[v] for v in row])
    ]
    return {"linearity": "fq_linear", "generators": generators}


def shorten_binary(first: str, k: int) -> dict:
    """Restrict the graph stabilizer to words vanishing on the first k sites."""
    n = len(first)
    # x is zero on the removed sites. Solve the remaining k equations on xG.
    checks = [[int(first[(j - i) % n]) for i in range(k, n)] for j in range(k)]
    reduced, pivots = rref_fp(checks, 2)
    if len(pivots) != k:
        raise ValueError("Shortening constraints are dependent")
    rows = []
    for f in range(n - k):
        if f in pivots:
            continue
        x = [int(i == f) for i in range(n - k)]
        for row, p in zip(reduced, pivots):
            x[p] = row[f]
        z = [sum(x[i] * int(first[(j - i) % n]) for i in range(n-k)) % 2 for j in range(n-k)]
        rows.append({"x": x, "z": z})
    return {"linearity": "fq_linear", "generators": rows}


def seeds():
    for q, n, d, first in GRAPHS:
        yield q, n, 0, d, make_circulant_graph_state(list(map(int, first)))
    yield 2, 28, 8, 6, binary_28_8()
    # Direct rechecks avoid circular dependencies on earlier lengthenings.
    first = next(row for q, n, _, row in GRAPHS if (q, n) == (2, 30))
    for k in (4, 5):
        yield 2, 30 - k, k, 12 - k, shorten_binary(first, k)


def certificate(q, n, k, d, tableau):
    return {
        "cert_schema_version": "1.2", "certificate_kind": KIND,
        "field_spec": default_field_spec(q),
        "parameters": dict(q=q, n=n, k=k, d_target=d, distance_mode="pure"),
        "stabilizer": tableau,
    }


def propagate(root: Path) -> int:
    """Choose alternate parents where default tie breaks conflict with history."""
    cells, errors = backfill.load_cells_from_directories([root / "cells"], repo_root=root)
    if errors:
        raise ValueError([e.format() for e in errors])
    rules = frozenset({"lengthening", "puncturing", "subcode", "shortening"})
    proposals = backfill._closure(cells, 30, rules, None, set(), {})
    # A history entry pointing from a longer code to a shorter one rules out
    # using the reverse puncture here. Recheck every alternate edge together.
    for n, k in ((25, 2), (25, 3), (25, 4), (26, 2), (26, 3), (27, 2), (29, 7)):
        if step := proposals.get(f"q2-n{n}-k{k}"):
            step.rule, step.parent_cell_id = "subcode", f"q2-n{n}-k{k+1}"
    for q, n in ((2, 28), (3, 20)):
        if step := proposals.get(f"q{q}-n{n}-k1"):
            step.rule, step.parent_cell_id = "shortening", f"q{q}-n{n+1}-k0"
    merged, _ = backfill._merge_proposals(cells, proposals)
    errors = backfill.validate_propagation_graph(merged)
    if errors:
        raise ValueError([e.format() for e in errors])
    apply_derived_lower_bounds(root, list(proposals.values()), verified_at=STAMP)
    extra = compute_derived_lower_bounds(root)
    apply_derived_lower_bounds(root, extra, verified_at=STAMP)
    return len(proposals) + len(extra)


def two_block_graph():
    """Two cyclic blocks of eight sites. The off-diagonal blocks are transposes."""
    a, b, c = "02022202", "01202021", "12222210"
    rows = []
    for i in range(16):
        x = [int(i == j) for j in range(16)]
        if i < 8:
            z = [int(row[(j-i) % 8]) for row in (a, c) for j in range(8)]
        else:
            z = [int(c[(i-j) % 8]) for j in range(8)] + [int(b[(j-i) % 8]) for j in range(8)]
        rows.append({"x": x, "z": z})
    return 3, 16, 0, 7, {"linearity": "graph_state_fq", "generators": rows}


def install(witnesses, stamp: str, *, source_label: str | None = None,
            construction: dict[str, str] | None = None) -> int:
    bundle = load_schema_bundle(default_schemas_dir())
    updates = []
    for seed in witnesses:
        q, n, k, d, _ = seed
        path = cell_path(ROOT, q, n, k)
        cert = certificate(*seed)
        errors = validate_record_schema(cert, "certificate", path.name, bundle)
        if not errors:
            errors = verify_cut_rank(cert, str(path))
        if errors:
            raise ValueError([diag.format() for diag in errors])
        digest = jcs_sha256(cert)
        print(f"Checked [[{n},{k},{d}]]_{q}  {digest}", flush=True)
        cell = yaml.safe_load(path.read_bytes())
        if d > cell["certified"]["d_upper"]["value"]:
            raise ValueError(f"Conflicting upper bound in {path}")
        if d <= cell["certified"]["d_lower"]["value"]:
            continue
        source = ("Binary construction from arXiv:quant-ph/9608006, Theorem 12 and Table II"
                  if k else "Circulant graph witness for parameters in arXiv:0801.3773, Table 6")
        if k in (4, 5):
            source = "Direct binary syndrome check of a shortening of the length-30 circulant state"
        if (q, n) == (3, 16):
            source = "Two-block graph construction over GF(3) with exhaustive cut checks"
        if source_label is not None:
            source = source_label
        entry = {
            "value": d, "trust_level": "L2", "verification_id": digest,
            "scope": {
                "code_family": ("additive_stabilizer" if seed[4]["linearity"] == "fp_additive"
                                else "fq_linear_stabilizer"),
                "distance_mode": "pure",
                "assumptions": [],
                "proves": (f"{source}. Full rank on every support of size {d-1} excludes all "
                           f"nonzero normalizer words of weight below {d} for [[{n}, {k}]]_{q}."),
            },
            "certificate": {"certificate_kind": KIND, "artifact_id": digest},
            "credits": {"verification": [{"name": "Codex", "role": "agent"}]},
            "verified_at": stamp,
        }
        if construction is not None:
            entry["credits"]["construction"] = [construction]
        key = digest.split(":")[1]
        dest = ROOT / "certificates" / "sha256" / key[:2] / f"{key}.cert.json"
        updates.append((path, entry, dest, cert))
    for path, entry, dest, cert in updates:
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists():
            dest.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        elif json.loads(dest.read_bytes()) != cert:
            raise ValueError(f"Unexpected existing artifact at {dest}")
        supersede_lower_entry(path, entry, stamp)
    return len(updates)


def main() -> None:
    count = install(seeds(), STAMP)
    derived = propagate(ROOT)
    # Retain the puncturing at distance six as a historical proof.
    count += install([two_block_graph()], "2026-12-11T21:20:00Z")
    extra = compute_derived_lower_bounds(ROOT)
    apply_derived_lower_bounds(ROOT, extra, verified_at="2026-12-11T21:20:00Z")
    derived += len(extra)
    sync = sync_literature_claims(ROOT)
    print(f"{count} seeds, {derived} derived, {len(sync['changed_files'])} claims")


if __name__ == "__main__":
    main()
