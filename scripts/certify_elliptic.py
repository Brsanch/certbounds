#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Regenerate the length-24 ququart stabilizer and its explicit subcodes."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds.propagation_backfill import apply_derived_lower_bounds, compute_derived_lower_bounds
from certbounds.stabilizer import rref_fp
from scripts.certify_arcs import additive
from scripts.certify_curves import power
from scripts.certify_cut_ranks import install
from scripts.certify_frobenius import extend, local_bases, mul
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-13T19:30:00Z"
EXTENDED = "2026-12-13T19:40:00Z"
WEIGHTS = "2ee446622ee55dd664433992"


def columns():
    # y^2 + xy = x^3 + 6. Use the space of 7O + (0,7).
    for x in range(16):
        for y in range(16):
            if mul(y, y) ^ mul(x, y) != power(x, 3) ^ 6:
                continue
            if not x:
                yield [0]*7 + [1]
                continue
            yield [1, x, y, mul(x, x), mul(x, y), power(x, 3), mul(mul(x, x), y),
                   mul(y ^ 7, power(x, 14))]
    yield [0]*6 + [1, 0]


def seeds():
    pairs = [(p, int(c, 16)) for p, c in zip(columns(), WEIGHTS, strict=True)]
    yield from additive(pairs, 8, 0, local_bases())


def partner(rows):
    """Pair to one with the last row and to zero with every earlier row."""
    n = len(rows[0]["x"])
    eqs = []
    for r in rows:
        coeff = []
        for x, z in zip(r["x"], r["z"], strict=True):
            coeff.extend((z >> 1, (z ^ (z >> 1)) & 1, x >> 1, (x ^ (x >> 1)) & 1))
        eqs.append(coeff + [0])
    eqs[-1][-1] = 1
    reduced, pivots = rref_fp(eqs, 2)
    if len(pivots) != len(eqs) or 4*n in pivots:
        raise ValueError("dependent pairing constraints")
    v = [0]*(4*n)
    for i, row in zip(pivots, reduced, strict=True):
        v[i] = row[-1]
    return {key: [v[j] + 2*v[j+1] for j in range(offset, 4*n, 4)]
            for key, offset in (("x", 0), ("z", 2))}


def entangle(rows):
    # extend picks a new orthogonal vector outside the current span,
    # including when that span already contains one hyperbolic pair.
    old = len(rows)
    for _ in range(2):
        rows = extend(rows)
        rows = rows + [partner(rows)]
    labels = [(0, 0)]*old + [(1, 0), (0, 3), (2, 0), (0, 1)]
    return [dict(x=r["x"]+[x], z=r["z"]+[z]) for r, (x, z) in zip(rows, labels, strict=True)]


def extended_seeds():
    rows = next(seeds())[-1]["generators"]
    for n in range(25, 31):
        rows = entangle(rows)
        sub = rows
        for k in range(32-n, -1, -1):
            if k == 0 or (n, k) in {(29, 1), (30, 1), (30, 2)}:
                yield 4, n, k, 8, dict(linearity="fp_additive", generators=sub)
            if k:
                sub = extend(extend(sub))


def install_and_propagate(witnesses, stamp, label):
    count = install(witnesses, stamp, source_label=label)
    derived = compute_derived_lower_bounds(ROOT, q_values={4})
    apply_derived_lower_bounds(ROOT, derived, verified_at=stamp)
    sync = sync_literature_claims(ROOT)
    print(f"{count} direct, {len(derived)} derived, {len(sync['changed_files'])} claims")


def finish():
    install_and_propagate(extended_seeds(), EXTENDED, "Elliptic stabilizer extended by symplectic pairs")


if __name__ == "__main__":
    install_and_propagate(seeds(), STAMP, "Two-pole elliptic evaluation over GF(16)")
    finish()
