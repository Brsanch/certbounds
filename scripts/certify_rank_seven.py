#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Regenerate the signed orbit witness and coupled plane certificates."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds import ternary_planes
from certbounds.propagation_backfill import apply_derived_lower_bounds, compute_derived_lower_bounds
from scripts import certify_binary_cases, certify_cut_ranks
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-11T22:56:00Z"


def vector(x):
    return tuple(x // 3**j % 3 for j in range(7))


def step(v):
    a, b, c, d, e, f, g = v
    return ((a+b) % 3, (b+c) % 3, c, d, (f-e) % 3, (g-f) % 3, -g % 3)


def witness():
    xs, zs = [], []
    for length, x, z in ((2, 82, 305), (6, 128, 1229), (6, 285, 738)):
        u, v = vector(x), vector(z)
        for _ in range(length):
            xs.append(u)
            zs.append(v)
            u, v = step(u), tuple(-a % 3 for a in step(v))
    rows = [{"x": list(x), "z": list(z)} for x, z in zip(zip(*xs), zip(*zs), strict=True)]
    return 3, 14, 7, 4, {"linearity": "fq_linear", "generators": rows}


def main():
    certify_cut_ranks.install([witness()], STAMP, source_label="Signed ternary line orbits of lengths two, six and six")
    certify_binary_cases.install(((11, 0, 6), (15, 0, 8)), STAMP, profile=ternary_planes)
    steps = compute_derived_lower_bounds(ROOT)
    apply_derived_lower_bounds(ROOT, steps, verified_at=STAMP)
    sync = sync_literature_claims(ROOT)
    print(f"{len(steps)} derived, {len(sync['changed_files'])} synchronized claims")


if __name__ == "__main__":
    main()
