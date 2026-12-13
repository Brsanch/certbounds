#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Build ququart additive stabilizers from odd-degree binary trace quotients."""

from functools import cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from scripts.certify_elliptic import install_and_propagate
from scripts.certify_frobenius import extend

STAMP = "2026-12-13T21:30:00Z"

# Length, evaluation dimension, smallest subcode dimension to install.
# Two ranges start below the largest dimension because of prior coverage.
TARGETS = (
    (26, 5, 13), (27, 5, 14), (30, 5, 17),
    (19, 6, 0), *((n, 6, n-15) for n in range(25, 31)),
    (20, 7, 0), (21, 7, 0), (22, 7, 0), (23, 7, 4),
    (27, 7, 9), (28, 7, 9), (29, 7, 10), (30, 7, 11),
    (23, 8, 0), (24, 8, 0), (25, 8, 0), (26, 8, 4),
    (27, 8, 5), (28, 8, 6), (29, 8, 7), (30, 8, 8),
    (26, 9, 0), (27, 9, 0), (28, 9, 0), (29, 9, 5), (30, 9, 6),
    (29, 10, 0), (30, 10, 0),
)


def mul(x, y):
    """Multiply in the polynomial basis modulo u^5 + u^2 + 1."""
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x & 32:
            x ^= 37
        y >>= 1
    return z


def pairing(a, x, y):
    t = mul(a, mul(mul(x, y), x ^ y))
    result = 0
    for _ in range(5):
        result ^= t
        t = mul(t, t)
    return result


@cache
def quotient(a):
    """Take two orthogonal hyperbolic pairs and convert to GF(4) Paulis."""
    basis = []
    for _ in range(2):
        space = [x for x in range(1, 32) if all(not pairing(a, x, v) for v in basis)]
        pair = next((x, y) for x in space for y in space if pairing(a, x, y))
        basis.extend(pair)
    table = []
    for x in range(32):
        v, w, y, z = (pairing(a, x, b) for b in basis)
        # Trace-dual basis to 1, omega is omega+1, 1.
        table.append((w ^ (2*z), (3*v) ^ y))
    return tuple(table)


def evaluations(n, r):
    """Encode monomials in order, with five binary coefficient rows each."""
    rows = [dict(x=[], z=[]) for _ in range(5*r)]
    for x in range(n):
        weight = 1
        for b in range(n, 32):
            weight = mul(weight, x ^ b)
        table = quotient(weight)
        power = 1
        for j in range(r):
            for i in range(5):
                u, v = table[mul(power, 1 << i)]
                rows[5*j+i]["x"].append(u)
                rows[5*j+i]["z"].append(v)
            power = mul(power, x)
    return rows


def seeds():
    for n, r, stop in TARGETS:
        rows = evaluations(n, r)
        if len(rows) % 2:
            rows = extend(rows)
        for k in range(n-len(rows)//2, stop-1, -1):
            if (n, r) not in {(19, 6), (30, 7)} or k == stop:
                yield 4, n, k, r+1, dict(linearity="fp_additive", generators=rows)
            if k > stop:
                rows = extend(extend(rows))


if __name__ == "__main__":
    install_and_propagate(seeds(), STAMP, "Binary alternating trace quotients of GF(32) evaluations")
