#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Regenerate trace evaluations with one binary dependence."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds.stabilizer import rref_fp
from scripts.certify_elliptic import install_and_propagate
from scripts.certify_trace32 import mul, quotient

# n, r, omitted-site mask, low-to-high coefficients of H and exponent e.
# The polynomial H^e takes its values in the local radicals.
DATA = (
    (22, 7, 537031751, (19, 19, 22), 3),
    (20, 3, 605234595, (3, 19, 16), 1),
    (22, 3, 68248867, (15, 14, 7), 1),
    (24, 3, 1122599, (19, 28), 2),
)


def power(x, e):
    v = 1
    for _ in range(e):
        v = mul(v, x)
    return v


def locus(omit, coefficients, exponent):
    for x in range(32):
        if (omit >> x) & 1:
            continue
        v = 0
        for c in reversed(coefficients):
            v = mul(x, v) ^ c
        if not v:
            raise ValueError("kernel polynomial vanishes on the evaluation set")
        yield x, power(v, exponent)


def seeds():
    for n, r, mask, coeff, e in DATA:
        rows = [dict(x=[], z=[]) for _ in range(5*r)]
        for x, f in locus(mask, coeff, e):
            table = quotient(power(f, 28))  # f^(-3)
            for j in range(r):
                for i in range(5):
                    u, v = table[mul(1 << i, power(x, j))]
                    rows[5*j+i]["x"].append(u)
                    rows[5*j+i]["z"].append(v)
        columns = [[(v[part][x] >> i) & 1 for v in rows]
                   for x in range(n) for part in ("x", "z") for i in (0, 1)]
        _, indices = rref_fp(columns, 2)
        if len(indices) != 5*r - 1:
            raise ValueError("expected exactly one binary dependence")
        tab = dict(linearity="fp_additive", generators=[rows[i] for i in indices])
        yield 4, n, n-len(indices)//2, r+1, tab


if __name__ == "__main__":
    install_and_propagate(seeds(), "2026-12-13T21:46:00Z",
                          "GF(32) trace evaluation with a polynomial in the local radicals")
