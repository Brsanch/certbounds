#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare the class number formula to an enumeration of odd elliptic curves."""

from collections import Counter
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.check_elliptic_family import FiniteField, default_field_spec


def class_number(d):
    """Unweighted Kronecker number via all reduced positive forms, including imprimitive."""
    if d >= 0 or d % 4 not in (0, 1):
        raise ValueError("expected a negative discriminant")
    count = 0
    for a in range(1, isqrt((-d)//3)+1):
        for b in range(1-a, a+1):
            c, rem = divmod(b*b-d, 4*a)
            if rem == 0 and (a < c or a == c and b >= 0):
                count += 1
    return count


def predicted(q):
    """For an odd prime power return the compatible curve count by positive defect."""
    m = q+1
    counts = {}
    for delta in range(1, 4*q):
        if m*m % delta:
            continue
        a = delta // gcd(m, delta)
        counts[delta] = class_number(delta*(delta-4*q)//(a*a))
    return counts


def models(field):
    """One model y²=x³+A x²+B x+C per ordinary isomorphism class, allowing
    supersingular models too in characteristic above three.
    """
    p = field.p
    if p == 2:
        raise ValueError("odd characteristic required")
    seen = set()
    for a, b in product(range(field.q), repeat=2):
        if (a, b) in seen:
            continue
        if p == 3:
            if not a or not b:
                continue
            pair = (2, 6)
            model = a, 0, b
        else:
            if field.add(field.mul(4, field.pow(a, 3)), field.mul(27 % p, field.pow(b, 2))) == 0:
                continue
            pair = (4, 6)
            model = 0, a, b
        for u in range(1, field.q):
            seen.add((field.mul(a, field.pow(u, pair[0])), field.mul(b, field.pow(u, pair[1]))))
        yield model


def census(q):
    """Determine membership directly by counting multiples in each rational group."""
    field = FiniteField.from_field_spec(default_field_spec(q*q))
    add, sub, mul = field.add, field.sub, field.mul
    roots = [[] for _ in range(q*q)]
    for y in range(q*q):
        roots[mul(y, y)].append(y)

    def killed(x, y, a, b):
        # Begin at O and add a fixed affine point q+1 times.
        t = None
        for _ in range(q+1):
            if t is None:
                t = x, y
                continue
            u, v = t
            if u != x:
                slope = mul(sub(v, y), field.inv(sub(u, x)))
            elif add(v, y) == 0:
                t = None
                continue
            else:
                numerator = add(mul(x, add(mul(3 % field.p, x), add(a, a))), b)
                slope = mul(numerator, field.inv(add(y, y)))
            z = sub(sub(sub(mul(slope, slope), a), x), u)
            t = z, sub(mul(slope, sub(x, z)), y)
        return t is None

    counts = Counter()
    for a, b, c in models(field):
        size = torsion = 1
        for x in range(q*q):
            rhs = add(mul(add(mul(add(x, a), x), b), x), c)
            for y in roots[rhs]:
                size += 1
                torsion += killed(x, y, a, b)
        delta = (q+1)**2-size
        if delta == torsion:
            counts[delta] += 1
    if counts != predicted(q):
        raise ValueError("torsion census and class numbers disagree")
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    for q in (3, 5, 7, 9):
        counts = census(q)
        pairs = sum(((q+1)**2//d-1)*v for d, v in counts.items())
        print(q, counts, sum(counts.values()), pairs)
