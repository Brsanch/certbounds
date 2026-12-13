#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check finite positive-defect examples by direct products and group arithmetic."""

from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.check_elliptic_punctures import FiniteField, default_field_spec, evaluate, nullspace


def ordinary_binary(field, q, b, point):
    """Evaluate q(O)+(point) on y²+xy=x³+b, b nonzero. The pole basis ends in
    (y+v+u)/(x+u) for point=(u,v), with tangent value at its negative.
    """
    mul, power = field.mul, field.pow
    bound = q + int(point is None)
    for x, y in product(range(q*q), repeat=2):
        if mul(y, y) ^ mul(x, y) != power(x, 3) ^ b:
            continue
        row = [1]
        for i in range(2, bound+1):
            row.append(power(x, i//2) if i % 2 == 0 else mul(y, power(x, (i-3)//2)))
        if point is not None:
            u, v = point
            if point == (x, y):
                row = [0]*q + [1]
            elif x != u:
                row.append(mul(y ^ v ^ u, field.inv(x ^ u)))
            else:
                row.append(mul(mul(u, u) ^ y, field.inv(u)))
        yield (x, y), row
    yield None, [0]*(bound-1) + [1] + [0]*int(point is not None)


def group_add(field, a, p, t):
    """Group law for odd-characteristic short Weierstrass models."""
    if p is None or t is None:
        return t if p is None else p
    x, y = p
    u, v = t
    add, sub, mul = field.add, field.sub, field.mul
    if x == u:
        if add(y, v) == 0:
            return None
        xx = mul(x, x)
        slope = mul(add(add(add(xx, xx), xx), a), field.inv(add(y, y)))
    else:
        slope = mul(sub(y, v), field.inv(sub(x, u)))
    X = sub(sub(mul(slope, slope), x), u)
    return X, sub(mul(slope, sub(x, X)), y)


def check(q, a, b):
    field = FiniteField.from_field_spec(default_field_spec(q*q))
    m = q+1
    elements = range(q*q)
    mul = [[field.mul(x, y) for y in elements] for x in elements]
    sub = [[field.sub(x, y) for y in elements] for x in elements]
    inv = [0] + [field.inv(x) for x in range(1, q*q)]
    conj = [field.pow(x, q) for x in elements]

    def columns(point):
        if field.p == 2:
            if a != 0 or b == 0:
                raise ValueError("expected ordinary binary model")
            return ordinary_binary(field, q, b, point)
        if field.add(mul[4 % field.p][field.pow(a, 3)], mul[27 % field.p][field.pow(b, 2)]) == 0:
            raise ValueError("singular curve")
        return evaluate(q, field, point, curve=(a, b))

    points = [p for p, _ in columns(None)]
    n = len(points)
    delta = m*m-n
    if delta <= 0:
        raise ValueError("expected positive defect")
    supports = {}
    for point in points:
        rows = list(zip(*(col for _, col in columns(point))))
        products = [[mul[x][conj[y]] for x, y in zip(r, s)]
                    for r, s in product(rows, repeat=2)]
        basis = list(nullspace(products, mul, sub, inv))
        if basis:
            if len(basis) != 1 or any(conj[c] != c for c in basis[0]):
                raise ValueError("wrong relation space")
            supports[point] = {p for p, c in zip(points, basis[0]) if c}
    if field.p == 2:
        if supports:
            raise ValueError("ordinary binary exception failed")
        return n, {}

    def add(p, t):
        return group_add(field, a, p, t)

    multiples = {}
    for p in points:
        t = None
        for _ in range(m):
            t = add(t, p)
        multiples[p] = t
    torsion = [p for p, t in multiples.items() if t is None]
    if bool(supports) != (len(torsion) == delta):
        raise ValueError("exceptional curve criterion failed")
    if supports:
        q0 = next(iter(supports))
        if {add(q0, t) for t in multiples.values()} != set(supports):
            raise ValueError("exceptional classes do not form the required coset")
        for t, mt in multiples.items():
            if {add(p, t) for p in supports[q0]} != supports[add(q0, mt)]:
                raise ValueError("support translation failed")
            if t in supports.get(mt, set()):
                raise ValueError("reflection zero failed")
    return n, dict(Counter(map(len, supports.values())))


# (q,a,b) with elements in the repository's default polynomial basis.
MODELS = [(4, 0, 6), (5, 0, 5), (5, 2, 1), (5, 7, 0), (5, 5, 7),
          (5, 1, 0), (5, 2, 5), (5, 1, 1), (5, 7, 6), (5, 5, 0)]

if __name__ == "__main__":
    for model in MODELS:
        print(model, check(*model))
