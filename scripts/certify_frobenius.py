#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Regenerate additive ququart witnesses and the ternary partial spread ceilings."""

from itertools import combinations, permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds import ternary_spread
from certbounds.propagation_backfill import apply_derived_lower_bounds, compute_derived_lower_bounds
from scripts import certify_binary_cases, certify_cut_ranks
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-13T05:32:00Z"
# Upper triangles in the order 01,02,03,12,13,23 (low bit first).
FORMS = {
    (13, 4): [22, 60, 27, 50, 63, 50, 49, 50, 41, 14, 14, 50, 22],
    (15, 4): [15, 13, 54, 60, 22, 35, 43, 14, 60, 50, 41, 57, 28, 26, 58],
    (17, 4): [18, 60, 26, 28, 39, 19, 12, 44, 19, 18, 22, 27, 37, 12, 50, 43, 23],
    (12, 5): [39]*4 + [41]*4 + [14]*4,
    (13, 5): [41, 39, 49, 49, 60, 13, 13, 50, 22, 39, 49, 14, 14],
    (15, 5): [60, 22, 13, 41, 13, 39, 27, 63, 14, 14, 41, 39, 14, 14, 14],
    (16, 5): [14]*16,
    (16, 6): [14]*16,
    (17, 7): [14]*17,
}


def mul(a, b):
    """GF(16) in the polynomial basis mod X^4 + X + 1."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        a = (a << 1) ^ (19 if a & 8 else 0)
        b >>= 1
    return result


def curve(x, t):
    if x == 16:
        return [0]*(t-1) + [1]
    v = [1]
    for _ in range(t-1):
        v.append(mul(v[-1], x))
    return v


def arc(n, d):
    if (n, d) == (15, 4):
        return [curve(x, 3) for x in range(14)] + [[0, 1, 0]]
    return [curve(x, d-1) for x in range(n)]


def wedge(a, b):
    return sum(1 << k for k, (i, j) in enumerate(combinations(range(4), 2))
               if ((a >> i & b >> j) ^ (a >> j & b >> i)) & 1)


def local_bases():
    bases = {}
    for a, b, c, e in permutations(range(1, 16), 4):
        m = wedge(a, b) ^ wedge(c, e)
        pf = (m & (m >> 5)) ^ ((m >> 1) & (m >> 4)) ^ ((m >> 2) & (m >> 3))
        if pf & 1:
            bases.setdefault(m, (a, b, c, e))
    if len(bases) != 28:
        raise ValueError("incomplete local bases")
    return bases


def binary_tableau(points, masks, bases):
    """Translate syndrome columns into binary rows of ququart X,Z symbols."""
    rows = [dict(x=[], z=[]) for _ in range(4 * len(points[0]))]
    for point, m in zip(points, masks, strict=True):
        a, b, c, e = bases[m]
        for j, h in enumerate(point):
            u, v, w, y = [mul(h, b0) for b0 in (a, b, c, e)]
            for i in range(4):
                row = rows[4*j+i]
                row["x"].append(((u >> i) & 1) + 2*((w >> i) & 1))
                # The dual basis to (1, omega) is (1+omega, 1).
                row["z"].append((3*((v >> i) & 1)) ^ ((y >> i) & 1))
    return rows


def join(a, b):
    """Share the cubic's span at 15 and infinity, omitted in both blocks."""
    points = []
    for side, n in enumerate((a, b)):
        for x in range(n):
            _, u, v, w = curve(x, 4)
            pair = [u ^ 15, v ^ mul(15, 15)]
            extra = [0, 0] + pair if side else pair + [0, 0]
            points.append([1, w] + extra)
    return points, FORMS[a, 5] + FORMS[b, 5]


def extend(rows):
    """Append one commuting independent binary row, in trace-dual coordinates."""
    n = len(rows[0]["x"])
    basis = {}

    def reduce(v):
        for i in sorted(basis):
            if v >> i & 1:
                v ^= basis[i]
        return v

    def pack(row):
        return sum((x + 4*(z >> 1) + 8*((z ^ (z >> 1)) & 1)) << (4*i)
                   for i, (x, z) in enumerate(zip(row["x"], row["z"], strict=True)))

    vectors = [pack(row) for row in rows]
    low = sum(3 << (4*i) for i in range(n))
    for v in vectors:
        r = reduce(((v & low) << 2) | ((v >> 2) & low))
        if not r:
            raise ValueError("dependent generator")
        basis[(r & -r).bit_length()-1] = r
    kernel = []
    for j in range(4*n):
        if j not in basis:
            v = 1 << j
            for i in sorted(basis, reverse=True):
                v |= ((basis[i] & v).bit_count() & 1) << i
            kernel.append(v)
    basis.clear()
    for v in vectors:
        r = reduce(v)
        basis[(r & -r).bit_length()-1] = r
    w = next(v for v in kernel if reduce(v))
    xs = [(w >> (4*i)) & 3 for i in range(n)]
    zs = [(w >> (4*i+2)) & 3 for i in range(n)]
    return rows + [dict(x=xs, z=[(3*(z & 1)) ^ (z >> 1) for z in zs])]


def additive_seeds():
    bases = local_bases()
    # The last entry for each block is the smallest dimension checked directly.
    for (n, d), masks in FORMS.items():
        rows = binary_tableau(arc(n, d), masks, bases)
        k = n - 2*(d-1)
        stop = {(13, 5): 4, (15, 5): 6, (16, 5): 7, (16, 6): 4, (17, 7): 2}.get((n, d), k)
        while True:
            yield 4, n, k, d, dict(linearity="fp_additive", generators=rows)
            if k == stop:
                break
            rows = extend(extend(rows))
            k -= 1
    for a, b in ((12, 12), (12, 13), (13, 13), (12, 15), (13, 15), (15, 15)):
        n = a+b
        rows = binary_tableau(*join(a, b), bases)
        yield 4, n, n-12, 5, dict(linearity="fp_additive", generators=rows)
        # Use explicit subcodes to avoid invalid linear premises or historical cycles.
        if n in (26, 27, 28, 30):
            k = 17 if n == 30 else 13
            for _ in range(2 * (n-12-k)):
                rows = extend(rows)
            yield 4, n, k, 5, dict(linearity="fp_additive", generators=rows)


def linear_seeds():
    # Hermitian weights in the subfield (0,1,6,7), with last position infinity.
    weight = {8: "10011302303000001", 10: "32233120303000001",
              12: "33111221213000001", 14: "23223332223210001",
              16: "21131312231111101"}
    sub = [0, 1, 6, 7]
    coord = {x ^ mul(2, z): (i, j) for i, x in enumerate(sub) for j, z in enumerate(sub)}
    for n in range(21, 31):
        a = 14 if n < 23 else 16
        b = n + 2 - n % 2 - a
        rows = [dict(x=[], z=[]) for _ in range(8)]
        for side, size in enumerate((a, b)):
            scalar = 6 if side and n % 2 else 1
            for x, digit in enumerate(weight[size]):
                if digit == "0" or (x == 16 and (side or n % 2 == 0)):
                    continue
                w = mul(scalar, sub[int(digit)])
                if x == 16:
                    w ^= 6
                point = curve(x, 3) + [side]
                for j, h in enumerate(point):
                    for i, t in enumerate([h, mul(2, h)]):
                        u, v = coord[t]
                        rows[2*j+i]["x"].append(u)
                        rows[2*j+i]["z"].append(sub.index(mul(w, sub[v])))
        yield 4, n, n-8, 4, dict(linearity="fq_linear", generators=rows)


def main():
    seeds = list(additive_seeds()) + list(linear_seeds())
    count = certify_cut_ranks.install(seeds, STAMP, source_label="Finite-field evaluation and local alternating forms")
    certify_binary_cases.install(ternary_spread.TARGETS, STAMP, profile=ternary_spread)
    derived = compute_derived_lower_bounds(ROOT, q_values={4})
    apply_derived_lower_bounds(ROOT, derived, verified_at=STAMP)
    sync = sync_literature_claims(ROOT)
    print(f"{count} direct, {len(derived)} derived, {len(sync['changed_files'])} claims")


if __name__ == "__main__":
    main()
