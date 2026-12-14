#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the printed truncation and a corrected interval for arxiv:2108.08088v1."""

from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "scripts")]

from certbounds.cut_rank import cyclic_supports
from certbounds.stabilizer import FiniteField, default_field_spec, rref_fp
from certify_cyclic_truncations import generator, independent, truncate


def puncture_basis(f, rows):
    """Expand each weighted Gram entry into two ternary equations."""
    constraints = []
    n = len(rows[0])
    for i, x in enumerate(rows):
        for y in rows[:i+1]:
            products = [f.mul(a, f.pow(b, 3)) for a, b in zip(x, y, strict=True)]
            constraints.extend(([v % 3 for v in products], [v // 3 for v in products]))
    reduced, pivots = rref_fp(constraints, 3)
    for j in range(n):
        if j in pivots:
            continue
        v = [int(i == j) for i in range(n)]
        for row, pivot in zip(reduced, pivots, strict=True):
            v[pivot] = -row[j] % 3
        yield v


def distribution(basis):
    """Record a complete histogram and one word per weight, using two bit planes."""
    def pack(row, digit):
        return sum((value == digit) << i for i, value in enumerate(row))

    planes = [(pack(row, 1), pack(row, 2)) for row in basis]
    a = b = 0
    counts = Counter({0: 1})
    samples = {}
    for index in range(1, 3**len(basis)):
        # Each carried digit wraps from 2 to 0, also an increment modulo 3.
        for c, d in planes:
            z, w = ~(a | b), ~(c | d)
            a, b = (a & w) | (z & c) | (b & d), (b & w) | (z & d) | (a & c)
            if index % 3:
                break
            index //= 3
        weight = (a | b).bit_count()
        counts[weight] += 1
        if weight not in samples:
            samples[weight] = [((a >> i) & 1) + 2*((b >> i) & 1) for i in range(len(basis[0]))]
    return counts, samples


def rank_function(f):
    """Precompute GF(9) operations for repeated rank checks."""
    div = [[f.mul(x, f.inv(y)) if y else 0 for y in range(9)] for x in range(9)]
    sub = [[[f.sub(x, f.mul(k, y)) for y in range(9)] for x in range(9)] for k in range(9)]

    def rank(columns):
        pivots = {}
        for col in columns:
            for j, pivot in pivots.items():
                if col[j]:
                    table = sub[div[col[j]][pivot[j]]]
                    col = [table[x][y] for x, y in zip(col, pivot, strict=True)]
            pos = next((j for j, a in enumerate(col) if a), None)
            if pos is not None:
                pivots[pos] = col
            if len(pivots) == 7:
                break
        return len(pivots)

    return rank


def check_parent(f, parent, rank):
    """A cyclic shift of the dual preserves column ranks on shifted supports."""
    if len(list(independent(f, parent))) != 7:
        raise ValueError("Unexpected parent rank")
    rotated = [r[1:]+r[:1] for r in parent]
    if len(list(independent(f, parent + rotated))) != 7:
        raise ValueError("Unverified cyclic symmetry")
    columns = list(zip(*parent, strict=True))
    count = 0
    for sites, period in cyclic_supports(73, 5):
        if rank(columns[i] for i in sites) != 5:
            raise ValueError(f"Dependent columns at {sites}")
        count += period
    if count != comb(73, 5):
        raise ValueError("Incomplete column replay")
    return count


def check_word(f, parent, digits, n, rank):
    """Check Hermitian self-orthogonality and exhibit a six-site logical support."""
    rows = truncate(f, parent, digits)
    if len(rows) != 7 or any(len(row) != n for row in rows):
        raise ValueError(f"Unexpected check dimensions at length {n}")
    for x in rows:
        for y in rows:
            gram = 0
            for a, b in zip(x, y, strict=True):
                gram = f.add(gram, f.mul(a, f.pow(b, 3)))
            if gram:
                raise ValueError("Nonzero Hermitian product")

    cols = list(zip(*rows, strict=True))
    for sites in combinations(range(n), 6):
        # The dual has a word here, and a stabilizer zero off this set must vanish.
        if rank(cols[i] for i in sites) < 6 and rank(cols[i] for i in range(n) if i not in sites) == 7:
            return sites
    raise ValueError(f"No logical support found at length {n}")


def check():
    f = FiniteField.from_field_spec(default_field_spec(9))
    parent = generator(13, f, keep=73)
    rank = rank_function(f)
    print("Parent five-column supports covered", check_parent(f, parent, rank))
    for length, dim, start, stop in ((60, 11, 25, 54), (62, 13, 24, 56)):
        rows = [r[:length] for r in parent]
        basis = list(puncture_basis(f, rows))
        if len(basis) != dim:
            raise ValueError("Unexpected puncture code dimension")
        counts, words = distribution(basis)
        if set(counts) != {0, *range(start, stop+1)} or counts[0] != 1:
            raise ValueError("Unexpected puncture code weights")
        print(length, "puncture distribution", sorted(counts.items()))
        for n in sorted(words):
            sites = check_word(f, rows, words[n], n, rank)
            print(f"Pure [[{n},{n-14},6]]_3", "".join(map(str, words[n])), sites)


if __name__ == "__main__":
    check()
