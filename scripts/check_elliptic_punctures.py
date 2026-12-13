#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the maximal elliptic puncture theorem by exact elimination."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.check_elliptic_family import CURVES, FiniteField, default_field_spec, evaluate, rank_gf


def nullspace(rows, mul, sub, inv):
    """Right kernel over the quadratic field, with a canonical free-variable basis."""
    rows = list(rows)
    n = len(rows[0])
    pivots = {}
    for j in range(n):
        pos = next((i for i, row in enumerate(rows) if row[j]), None)
        if pos is None:
            continue
        row = rows.pop(pos)
        factors = mul[inv[row[j]]]
        v = pivots[j] = [factors[x] for x in row]
        for w in rows:
            if w[j]:
                scale = mul[w[j]]
                w[j:] = [sub[x][scale[y]] for x, y in zip(w[j:], v[j:])]
    for free in sorted(set(range(n)) - set(pivots)):
        w = [int(i == free) for i in range(n)]
        for j, row in reversed(pivots.items()):
            for k in range(j+1, n):
                w[j] = sub[w[j]][mul[w[k]][row[k]]]
        yield w


def order(point, m, a, field):
    """Add a fixed point repeatedly on the displayed smooth Weierstrass models."""
    if point is None:
        return 1
    e = int(field.p == 2)
    x, y = point
    u, v = point
    add, sub, mul = field.add, field.sub, field.mul
    for r in range(2, m+1):
        if x == u and add(add(y, v), e) == 0:
            return r
        if x == u:
            xx = mul(x, x)
            slope = mul(add(add(add(xx, xx), xx), a), field.inv(add(add(y, y), e)))
        else:
            slope = mul(sub(y, v), field.inv(sub(x, u)))
        u = sub(sub(mul(slope, slope), x), u)
        v = sub(sub(mul(slope, sub(x, u)), y), e)
    raise ValueError("order exceeds q+1")


def check(q):
    field = FiniteField.from_field_spec(default_field_spec(q*q))
    curve = (0, 0) if q == 2 else CURVES[q]
    elements = range(q*q)
    mul = [[field.mul(x, y) for y in elements] for x in elements]
    sub = [[field.sub(x, y) for y in elements] for x in elements]
    inv = [0] + [field.inv(x) for x in range(1, q*q)]
    conjugate = [field.pow(x, q) for x in elements]
    fixed = [x for x in elements if x == conjugate[x]]
    m, n = q+1, (q+1)**2
    points = [pt for pt, _ in evaluate(q, field, None, curve=curve)]
    if len(points) != n:
        raise ValueError("not maximal")
    counts = Counter()
    for point in points:
        cols = [p for _, p in evaluate(q, field, point, curve=curve)]
        rows = list(zip(*cols))
        products = [[mul[x][conjugate[y]] for x, y in zip(u, v)]
                    for u, v in product(rows, repeat=2)]
        basis = list(nullspace(products, mul, sub, inv))
        r = order(point, m, curve[0], field)
        if len(basis) != 1 + int(r > 1) or any(x not in fixed for w in basis for x in w):
            raise ValueError("unexpected kernel")
        # One vector per projective point, with the first nonzero coefficient one.
        weights = [basis[0]]
        if r > 1:
            weights = [basis[1]] + [[sub[x][mul[c][y]] for x, y in zip(*basis)] for c in fixed]
        zeros = [frozenset(i for i, x in enumerate(w) if not x) for w in weights]
        parts = [z for z in zeros if z]
        if r == 1:
            if parts:
                raise ValueError("missing full support")
        elif (len(parts) != r or any(len(z)*r != n for z in parts)
              or len(set().union(*parts)) != n):
            raise ValueError("wrong support partition")
        if q == 2 and r > 1:
            for z in parts:
                kept = [v for i, v in enumerate(cols) if i not in z]
                if len(kept) != 6 or any(rank_gf(list(t), field) != 3 for t in combinations(kept, 3)):
                    raise ValueError("failed the six-site exception")
        counts[r] += 1
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    for q in (2, *CURVES):
        print(q, check(q))
