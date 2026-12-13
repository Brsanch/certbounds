#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Verify explicit examples of the maximal elliptic family in docs/design/elliptic.md."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from certbounds.stabilizer import FiniteField, default_field_spec, rank_gf

# y^2 + eps*y = x^3 + a*x + b, eps=1 in characteristic two, zero otherwise.
CURVES = {3: (1, 0), 4: (0, 8), 5: (0, 1), 7: (1, 0), 8: (0, 0)}
DIGITS = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ-_"
# (q, n), T (None denotes the origin), weights in full point order,
# dependent support indexed from zero after deleting the zero weights.
EXAMPLES = (
    ((3, 16), None, "1222222122222211",
     (3, 4, 12, 13)),
    ((3, 8), (0, 0), "1222200200000021",
     (3, 4, 5, 6)),
    ((3, 12), (1, 4), "1110011012121101",
     (1, 2, 3, 7)),
    ((4, 25), None, "1111111177776666666677771",
     (11, 12, 19, 20, 23)),
    ((4, 20), (2, 0), "1111160611077076110667601",
     (0, 7, 9, 11, 19)),
    ((5, 36), None, "114433333223333224432222443222233331",
     (11, 18, 23, 28, 29, 32)),
    ((5, 24), (0, 1), "140432403203240200434020043404032401",
     (2, 6, 8, 12, 18, 23)),
    ((5, 30), (2, 2), "142414341423210202332010442304223301",
     (1, 6, 15, 25, 27, 28)),
    ((5, 18), (4, 0), "112211221110000001100000110001100001",
     (0, 8, 9, 11, 14, 16)),
    ((7, 64), None, "1115566665511664663355555555332233113333331133223355555555666641",
     (4, 8, 18, 30, 42, 43, 44, 50)),
    ((7, 32), (0, 0), "1113333333311004000022000022004400440000004400440022000022000041",
     (0, 4, 7, 8, 11, 16, 21, 31)),
    ((7, 48), (1, 3), "1112536343555605204042020425023510630206204102240453040552501051",
     (0, 4, 11, 12, 21, 37, 41, 42)),
    ((7, 56), (2, 20), "2001122222221350525300415151422143522323435242213500415151523501",
     (2, 4, 5, 8, 24, 28, 39, 47)),
    ((8, 81), None, "1111zzzzzzzz1111QQQQmmmmmmmmQQQQQQQQzzzzzzzzmmmmmmmmzzzzzzzzQQQQmmmmQQQQQQQQmmmm1",
     (0, 13, 16, 22, 26, 39, 54, 62, 74)),
    ((8, 54), (0, 0), "1111n0y0ny0z1111y00QRn0Rn0m00RRy0Ry0n0nyn00zn00Rm0Rny0ny0zy00QRy0Rm0Ryy00R0Qn0Rn1",
     (5, 6, 11, 12, 22, 30, 41, 50, 53)),
    ((8, 72), (6, 58), "nRyy1QRzn0RzmyzQ0R1Qy0m1nm0yRnRzR0myznRnRmyymzQyRQnzymymRnzQ0nz1RzR1Rzm0myzzy0m01",
     (4, 11, 15, 28, 29, 36, 59, 66, 70)),
)


def evaluate(q, field, point, *, curve=None):
    """Use the sections of qO+T. At a pole take the top allowed coefficient."""
    a, b = CURVES[q] if curve is None else curve
    add, sub, mul, power = field.add, field.sub, field.mul, field.pow
    even = field.p == 2
    order = q + int(point is None)
    poles = [0, *range(2, order+1)]
    for x in range(q*q):
        rhs = add(add(power(x, 3), mul(a, x)), b)
        for y in range(q*q):
            if add(mul(y, y), y if even else 0) != rhs:
                continue
            row = [power(x, j//2) if j % 2 == 0 else mul(y, power(x, (j-3)//2)) for j in poles]
            if point is not None:
                u, v = point
                if (x, y) == point:
                    row = [0]*q + [1]
                elif x != u:
                    row.append(mul(add(add(y, v), int(even)), field.inv(sub(x, u))))
                elif even:
                    row.append(mul(x, x))
                else:
                    # Derivative at the other point above u.
                    x2 = mul(x, x)
                    row.append(mul(add(add(add(x2, x2), x2), a), field.inv(add(y, y))))
            yield (x, y), row
    yield None, [0]*(order-1) + [1] + [0]*int(point is not None)


def full_weights(field, points):
    """Normalized residues for all rational points, with the origin last."""
    xs = [x for x, _ in points[:-1]]
    support = set(xs)
    by_x = {}
    for x in support:
        derivative = 1
        for z in support - {x}:
            derivative = field.mul(derivative, field.sub(x, z))
        if field.p != 2:
            derivative = field.sub(0, field.mul(xs.count(x), derivative))
        by_x[x] = field.inv(derivative)
    return [by_x[x] for x in xs] + [1]


def verify(example):
    (q, n), point, digits, indices = example
    field = FiniteField.from_field_spec(default_field_spec(q*q))
    m = q+1
    points, cols = zip(*evaluate(q, field, point))
    if len(points) != m*m or point not in points or any(len(p) != m for p in cols):
        raise ValueError("wrong curve or pole")
    if n not in {m*m} | {m*m - m*m//r for r in range(2, m+1) if m % r == 0}:
        raise ValueError("unexpected support size")
    weights = [DIGITS.index(c) for c in digits]
    sites = [(p, c) for p, c in zip(cols, weights, strict=True) if c]
    if len(sites) != n or any(c >= q*q or field.pow(c, q) != c for _, c in sites):
        raise ValueError("invalid weights")
    # Scale each column by a norm preimage. The resulting generator has m rows.
    norms = {field.pow(x, m): x for x in range(1, q*q)}
    matrix = [[field.mul(x, norms[c]) for x in p] for p, c in sites]
    if rank_gf(matrix, field) != m:
        raise ValueError("rank deficient")
    for i in range(m):
        for j in range(m):
            s = 0
            for p in matrix:
                s = field.add(s, field.mul(p[i], field.pow(p[j], q)))
            if s:
                raise ValueError("nonzero Hermitian product")
    if n == m*m and (point is not None or weights != full_weights(field, points)):
        raise ValueError("unexpected full-length residues")
    # Independence on m-1 sites follows from Riemann-Roch, not enumeration.
    if (len(set(indices)) != len(indices) or len(indices) != m or min(indices) < 0
            or max(indices) >= n or rank_gf([matrix[i] for i in indices], field) != m-1):
        raise ValueError("invalid dependence witness")
    return q, n, n-2*m, m


if __name__ == "__main__":
    for example in EXAMPLES:
        q, n, k, d = verify(example)
        print(f"[[{n},{k},{d}]]_{q} verified rank, Hermitian products and dependence")
