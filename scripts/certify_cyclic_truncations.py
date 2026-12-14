#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay Hermitian truncations from arxiv:2108.08088v1, Examples 5, 6, 7 and 13."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "src"), str(ROOT)]

from certbounds.stabilizer import FiniteField, default_field_spec
from scripts.certify_cut_ranks import certificate
from scripts.certify_literature_matrices import install
from certbounds.propagation_backfill import apply_derived_lower_bounds, compute_derived_lower_bounds


def cyclic_dual(f, n, divisor):
    """Solve orthogonality to the shifts of a monic polynomial, constant term first."""
    dim = len(divisor)-1
    if divisor[-1] != 1:
        raise ValueError("Expected a monic divisor")
    rows = []
    for i in range(dim):
        row = [int(i == j) for j in range(dim)]
        for j in range(n):
            v = 0
            for t, a in enumerate(divisor[:-1]):
                v = f.sub(v, f.mul(row[j+t], a))
            row.append(v)
        if row[n:] != row[:dim]:
            raise ValueError("The recurrence did not close")
        rows.append(row[:n])
    return rows


def generator(example, f, keep=60):
    # The element x is encoded by p and satisfies x²+x+1=0 or x²=x+1.
    e = [f.pow(f.p, t) for t in range(f.q-1)]
    if example == 5:
        return cyclic_dual(f, 43, [1, 0, e[2], 1, 1, e[1], 0, 1])
    if example == 6:
        return cyclic_dual(f, 51, [1, e[2], e[2], 0, e[2], 1, e[1], 0, e[2], 1])
    if example == 13:
        rows = cyclic_dual(f, 73, [2, e[5], e[2], e[7], e[3], e[6], e[1], 1])
        return [r[:keep] for r in rows]
    if example != 7:
        raise ValueError("Unknown example")
    left = [[1]*5 + [0]*5, [0]*5 + [1]*5]
    left.extend([e[j] for j in powers] for powers in (
        (7, 6, 5, 4, 0, 1, 3, 5, 4, 0),
        (3, 1, 4, 5, 0, 6, 7, 4, 5, 0),
        (6, 7, 5, 2, 4, 2, 6, 7, 3, 0),
    ))
    return [r + [int(i == j) for j in range(5)] for i, r in enumerate(left)]


def independent(f, rows):
    """Select a basis after deleting zero-weight coordinates."""
    pivots = {}
    for row in rows:
        v = row
        for j, b in pivots.items():
            v = [f.sub(a, f.mul(v[j], c)) for a, c in zip(v, b, strict=True)]
        pivot = next((i for i, a in enumerate(v) if a), None)
        if pivot is not None:
            pivots[pivot] = [f.mul(a, f.inv(v[pivot])) for a in v]
            yield row


def truncate(f, rows, weights):
    # Truncation can lower the row rank, as at length nine in Example 7.
    scale = {a: next(b for b in range(f.q) if f.pow(b, f.p+1) == a) for a in range(f.p)}
    short = [[f.mul(a, scale[w]) for a, w in zip(r, weights, strict=True) if w] for r in rows]
    return list(independent(f, short))


# Each nonzero digit selects a column and gives its multiplier's norm.
# The 24- and 25-site rows are independent consequences, outside the stated list.
WEIGHTS = (
    (5, 14, 0, 6, "1010001110110000001101110001010000000000000"),
    (5, 18, 4, 5, "1110011000011110001010100111110010000000000"),
    (5, 20, 6, 5, "1011011111000110001100011111011010000000000"),
    (5, 22, 8, 5, "1111100001010011001011111110111101000000000"),
    (5, 24, 10, 5, "1111110101001110101011100101011111100000000"),
    (5, 26, 12, 5, "1001011110011111111111111001111010010000000"),
    (5, 28, 14, 5, "1111010111111011011011011111101011110000000"),
    (5, 30, 16, 5, "1111100110110111111111111011011001111100000"),
    (6, 18, 0, 6, "100000101110100010000100111101000110001011000000000"),
    (6, 22, 4, 6, "110000111001110011000110100011100101001110100000000"),
    (6, 24, 6, 6, "111000110010011011100111101100110100101100010000000"),
    (6, 26, 8, 6, "101100100000111110110101010101111111011000101000000"),
    (6, 30, 12, 6, "111100110111101111110111001011011100011101001000000"),
    (7, 9, 1, 5, "122110000020211"),
    (7, 12, 2, 5, "211221221211000"),
    (7, 15, 5, 5, "211222112112211"),
    (13, 24, 10, 6, "20010200011100002202100200000200100000100210110000222000102001"),
    (13, 25, 11, 6, "200100200010000001000020201001101000021110021201022012200010"),
    (13, 26, 12, 6, "120020001102202021022120202200012010012000001200020000100000"),
    (13, 27, 13, 6, "211211200000000000000100012100012010211001120102100012100010"),
    (13, 28, 14, 6, "212010110000002101000220210001102001021200002120010111010000"),
    (13, 29, 15, 6, "101101001122202020022200010002220020202221100101101000000000"),
    (13, 30, 16, 6, "200210012222020000211022020101102210000101111200210010000000"),
)
STAMP = "2026-12-14T06:01:30Z"


def witnesses():
    for example, n, k, d, digits in WEIGHTS:
        q = 2 if example in (5, 6) else 3
        f = FiniteField.from_field_spec(default_field_spec(q*q))
        rows = generator(example, f, keep=62 if n == 24 and example == 13 else 60)
        short = truncate(f, rows, list(map(int, digits)))
        if (n - k != 2*len(short) or not short or len(short[0]) != n):
            raise ValueError(f"Unexpected truncation parameters for Example {example}, n={n}")
        source = f"Hermitian truncation for arxiv:2108.08088v1, Example {example}"
        if example == 13 and n < 26:
            source = (f"independent weight-{n} truncation using the divisor from arxiv:2108.08088v1, "
                      f"Example 13 and the first {len(digits)} columns")
        yield certificate(q, n, k, d, dict(
            linearity="fq2_hermitian", hermitian_fq2_generators=short,
        )), source


def shortened_ternary():
    """Take the kernel of site zero before deleting it from the length-30 check code."""
    f = FiniteField.from_field_spec(default_field_spec(9))
    parent = next(c for c, _ in witnesses()
                  if (c["parameters"]["q"], c["parameters"]["n"]) == (3, 30))
    rows = parent["stabilizer"]["hermitian_fq2_generators"]
    pivot = next(i for i, r in enumerate(rows) if r[0])
    checks = []
    for i, r in enumerate(rows):
        if i == pivot:
            continue
        scale = f.mul(r[0], f.inv(rows[pivot][0]))
        checks.append([f.sub(a, f.mul(scale, b)) for a, b in zip(r[1:], rows[pivot][1:], strict=True)])
    return certificate(3, 29, 17, 5, dict(
        linearity="fq2_hermitian", hermitian_fq2_generators=checks,
    ))


def register():
    # Example 7 at length nine already has a pure Hermitian proof from the
    # circulant family. Keep the independent matrix available in witnesses().
    count = install(((cert, src) for cert, src in witnesses() if cert["parameters"]["n"] != 9),
                    verified_at=STAMP)
    steps = compute_derived_lower_bounds(ROOT)
    apply_derived_lower_bounds(ROOT, steps, verified_at=STAMP)
    later = "2026-12-14T06:29:06Z"
    count += install([(shortened_ternary(), "independent one-site shortening of q3-n30-k16")],
                     verified_at=later)
    extra = compute_derived_lower_bounds(ROOT, rules=["lengthening"], q_values=[3])
    apply_derived_lower_bounds(ROOT, extra, verified_at=later)
    print(f"Installed {count} Hermitian truncations and {len(steps)+len(extra)} propagation steps")


if __name__ == "__main__":
    register()
