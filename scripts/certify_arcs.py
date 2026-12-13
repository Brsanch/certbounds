#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Ququart stabilizers from a plane arc and two cyclic blocks over GF(16)."""

from itertools import combinations_with_replacement
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds.propagation_backfill import apply_derived_lower_bounds, compute_derived_lower_bounds
from scripts.certify_curves import mask, power
from scripts.certify_cut_ranks import install
from scripts.certify_frobenius import binary_tableau, extend, local_bases, mul
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-13T19:05:00Z"
# (x, y, z, c), one multiplier per orbit of length seven.
ORBITS = ((1, 0, 0, 2), (1, 15, 13, 13), (1, 8, 15, 6), (1, 11, 8, 9))
# (frequency, first block, second block) in the Fourier basis.
SPECTRUM = ((4, 7, 4), (5, 2, 10), (9, 3, 13), (11, 15, 4), (13, 1, 2))
# GF(16) digits, zero deletes the site. Even supports use GF(4) weights.
WEIGHTS = {
    26: "176667671671600717177101101771",
    27: "db50bd4d749d0b7b3b36067e255292",
    28: "617617676667100776676611166766",
    29: "94b7dbb32b67236659b3e2b720e22e",
    30: "1" * 30,
}


def plane():
    for x, y, z, c in ORBITS:
        for _ in range(7):
            yield (x, y, z), c
            x, y, z = z, x ^ z, y


def blocks():
    for side in (1, 2):
        for j in range(15):
            x = power(2, -j % 15)
            yield [mul(t[side], power(x, t[0])) for t in SPECTRUM]


def check_moments(pairs, exponent):
    for i in range(len(pairs[0][0])):
        for j in range(len(pairs[0][0])):
            s = 0
            for p, c in pairs:
                s ^= mul(c, mul(p[i], power(p[j], exponent)))
            if s:
                raise ValueError("nonzero moment")


def hermitian(pairs):
    check_moments(pairs, 4)
    sub = [0, 1, 6, 7]
    coord = {x ^ mul(2, z): (i, j) for i, x in enumerate(sub) for j, z in enumerate(sub)}
    rows = [dict(x=[], z=[]) for _ in range(2 * len(pairs[0][0]))]
    for point, c in pairs:
        if c not in sub[1:]:
            raise ValueError("expected a nonzero subfield weight")
        for j, h in enumerate(point):
            for i, t in enumerate((h, mul(2, h))):
                u, v = coord[t]
                rows[2*j+i]["x"].append(u)
                rows[2*j+i]["z"].append(sub.index(mul(c, sub[v])))
    return dict(linearity="fq_linear", generators=rows)


def additive(pairs, d, low, bases):
    check_moments(pairs, 2)
    if any(not c or power(c, 5) == 1 for _, c in pairs):
        raise ValueError("expected noncube weights")
    rows = binary_tableau([p for p, _ in pairs], [mask(c) for _, c in pairs], bases)
    n = len(pairs)
    k = n - 2 * len(pairs[0][0])
    yield 4, n, k, d, dict(linearity="fp_additive", generators=rows)
    while k > low:
        rows = extend(extend(rows))
        k -= 1
        yield 4, n, k, d, dict(linearity="fp_additive", generators=rows)


def seeds():
    bases = local_bases()
    arc = [([mul(a, b) for a, b in combinations_with_replacement(p, 2)], c) for p, c in plane()]
    yield from additive(arc, 6, 15, bases)
    for n, weights in WEIGHTS.items():
        pairs = [(p, int(c, 16)) for p, c in zip(blocks(), weights, strict=True) if c != "0"]
        if len(pairs) != n:
            raise ValueError("wrong support size")
        if n % 2:
            yield from additive(pairs, 5, 16 if n == 27 else 17, bases)
        else:
            yield 4, n, n - 10, 5, hermitian(pairs)


def main():
    count = install(seeds(), STAMP, source_label="Weighted plane arc or two cyclic evaluation blocks")
    derived = compute_derived_lower_bounds(ROOT, q_values={4})
    apply_derived_lower_bounds(ROOT, derived, verified_at=STAMP)
    sync = sync_literature_claims(ROOT)
    print(f"{count} direct, {len(derived)} derived, {len(sync['changed_files'])} claims")


if __name__ == "__main__":
    main()
