#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Ququart stabilizers from polynomials modulo the constant binary line."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from scripts.certify_elliptic import install_and_propagate
from scripts.certify_frobenius import local_bases
from scripts.certify_trace32 import mul

STAMP = "2026-12-13T22:11:00Z"
# Upper triangles in order 01, 02, 03, 12, 13, 23, low bit first.
QUADRATICS = {
    16: (12,)*16,
    17: (46, 57, 27, 14, 15, 23, 33, 35, 12, 15, 53, 22, 12, 44, 44, 23, 35),
    18: (44, 50, 43, 14, 63, 15, 49, 58, 49, 43, 54, 23, 14, 58, 18, 29, 18, 18),
    19: (29, 13, 57, 29, 49, 23, 46, 28, 63, 46, 23, 29, 43, 33, 57, 49, 22, 53, 26),
    20: (50, 41, 18, 18, 54, 58, 14, 23, 54, 44, 15, 13, 50, 50, 18, 50, 33, 22, 13, 12),
    21: (12, 23, 28, 29, 23, 13, 60, 60, 23, 18, 50, 27, 12, 35, 15, 12, 60, 33, 23, 60, 54),
    22: (27, 49, 53, 50, 41, 29, 35, 12, 15, 14, 15, 41, 39, 43, 60, 13, 58, 22, 53, 49, 49, 53),
    23: (46, 23, 50, 13, 19, 63, 35, 28, 13, 18, 53, 39, 50, 46, 58, 37, 22, 49, 29, 60, 14, 29, 14),
}
# One form per pair {2i, 2i+1} in integer encoding.
QUARTIC = (54, 35, 18, 60, 63, 15, 28, 23, 60, 46, 22, 63, 33, 22, 12)
NEW_LENGTHS = (21, 23, 25, 26, 27, 28, 29, 30)


def site(x, r):
    """Values of the 5r−1 message basis vectors modulo the span of 1."""
    block = [1, 2, 4, 8]
    power = 1
    for _ in range(1, r):
        power = mul(power, x)
        block.extend(mul(power, 1 << i) >> 1 for i in range(5))
    return block


def tableau(blocks, masks):
    """Realize each alternating form in the standard ququart Pauli basis."""
    bases = local_bases()
    rows = [dict(x=[], z=[]) for _ in blocks[0]]
    for block, mask in zip(blocks, masks, strict=True):
        for row, v in zip(rows, block, strict=True):
            a, b, c, d = ((u & v).bit_count() & 1 for u in bases[mask])
            row["x"].append(a + 2*c)
            row["z"].append((3*b) ^ d)
    return dict(linearity="fp_additive", generators=rows)


def quadratic(n):
    if not 16 <= n <= 32:
        raise ValueError("length must be between 16 and 32")
    k = 16 + n % 8
    points = [*range(k), *range(32-(n-k), 32)]
    masks = QUADRATICS[k] + (12,)*(n-k)
    return 4, n, n-7, 4, tableau([site(x, 3) for x in points], masks)


def quartic():
    masks = [m for m in QUARTIC for _ in range(2)]
    return 4, 30, 18, 6, tableau([site(x, 5) for x in range(30)], masks)


def seeds():
    for n in NEW_LENGTHS:
        yield quadratic(n)
    yield quartic()


if __name__ == "__main__":
    install_and_propagate(seeds(), STAMP, "GF(32) polynomial evaluations modulo the constant binary line")
