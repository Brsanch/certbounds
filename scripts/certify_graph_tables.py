#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Regenerate pure graph witnesses for finite rows in the literature supplement."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "src"), str(ROOT)]

from certbounds.stabilizer import rref_fp
from scripts.certify_cut_ranks import certificate
from scripts.certify_literature_matrices import install


# Independent wheels matching arXiv:0712.1979v4, Tables I–III. Rim in cyclic order,
# then hub. Binary labels are packed with vertex zero in the low bit.
BINARY = (
    (9, 3, [21, 46, 73]),
    (10, 4, [219, 365]),
    (11, 4, [149, 302]),
    (12, 4, [99, 277, 558]),
    (13, 4, [99, 277, 553, 2221]),
    (14, 4, [99, 277, 558, 3084, 13450]),
    (15, 4, [99, 277, 1079, 2106, 4747, 8349]),
    (16, 3, [21, 43, 74, 131, 526, 1030, 2313, 4109, 16646]),
)
TERNARY = (
    (7, 3, "0221011 1021111 2202101"),
    (8, 3, "01111100 22011021 00110021"),
    (8, 4, "02112010 12211221"),
    (9, 4, "100122121 001110110"),
    (10, 3, "2122120021 1100120110 2102011011 1000220111 2110010001"),
    (10, 4, "1222210111 1110101221 1022121101"),
    (11, 4, "10120001101 11122101211 12111222211 22001022210"),
    (12, 4, "111110011011 210211000121 101102120201 100001011211"),
    (13, 4, "0110122020210 2021212101110 0201210100221 2101111201210 0100011101010"),
)


def graph(q, n, d, labels, edges):
    """Generate (x, xA) for a basis of the label space's dot-product annihilator."""
    if any(len(r) != n or any(v not in range(q) for v in r) for r in labels):
        raise ValueError("Invalid graph label")
    reduced, pivots = rref_fp(labels, q)
    if len(pivots) != len(labels):
        raise ValueError("Dependent graph labels")
    rows = []
    for free in range(n):
        if free in pivots:
            continue
        x = [int(i == free) for i in range(n)]
        for pivot, row in zip(pivots, reduced, strict=True):
            x[pivot] = -row[free] % q
        z = [0]*n
        for i, j in edges:
            z[i] = (z[i] + x[j]) % q
            z[j] = (z[j] + x[i]) % q
        rows.append(dict(x=x, z=z))
    return certificate(q, n, len(labels), d, dict(linearity="fq_linear", generators=rows))


def cycle(n):
    return [(i, (i+1) % n) for i in range(n)]


def wheel(n):
    return cycle(n-1) + [(i, n-1) for i in range(n-1)]


def witnesses():
    source = "independent wheel labels matching arxiv:0712.1979v4, Table "
    for n, d, masks in BINARY:
        labels = [[(m >> i) & 1 for i in range(n)] for m in masks]
        yield graph(2, n, d, labels, wheel(n)), source + ("III" if n == 16 else "II")
    for n, d, words in TERNARY:
        labels = [list(map(int, word)) for word in words.split()]
        yield graph(3, n, d, labels, wheel(n)), source + ("I" if n == 7 else "II")

    yield graph(3, 5, 3, [[1]*5], cycle(5)), "the pentagon of arxiv:0801.0831v1, equation (22)"
    for n in (3, 4, 6):
        edges = [(0, 1), (2, 1)] if n == 3 else [(i, i+1) for i in range(0, n, 2)]
        # Bar graph labels have zero sum separately on each side of the partition.
        labels = [[(int(i == j) - int(i == j % 2)) % 3 for i in range(n)] for j in range(2, n)]
        yield graph(3, n, 2, labels, edges), "the bar graph construction of arxiv:0712.1979v4, Appendix B"


if __name__ == "__main__":
    count = install(witnesses(), verified_at="2026-12-14T05:51:48Z")
    print(f"Installed {count} pure graph certificates")
