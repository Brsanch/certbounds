"""Generate the normalized lifts for a seven-site pencil.

The output rows contain seven lifts of the common vector followed by
three transverse differences. See docs/design/ternary_rank11.md.
"""

from itertools import combinations, permutations, product

if not __debug__:
    raise SystemExit("rank-eleven replay requires assertions")

# Affine plane F_3^2, indexed by x+3y. Normalize each row independently.
plane = range(9)
add = [[(x + y) % 3 + 3 * ((x // 3 + y // 3) % 3) for y in plane] for x in plane]
neg = [add[x][x] for x in plane]
affine = [
    tuple(add[t][add[(0, i, neg[i])[x % 3]][(0, j, neg[j])[x // 3]]] for x in plane)
    for i in plane[1:]
    for j in plane[1:]
    if j not in (i, neg[i])
    for t in plane
]
assert len(affine) == 432
normalized = {
    (a, b): [g for g in affine if g[a] == 0 and g[b] == 1]
    for a, b in permutations(plane, 2)
}
assert all(len(gs) == 6 for gs in normalized.values())


def canonical(row):
    return min(tuple(g[x] for x in row) for g in normalized[row[:2]])


sites = range(7)
rows = sorted({canonical((0, 1) + r) for r in permutations(plane[2:], 5)})
assert len(rows) == 420
triples = list(combinations(sites, 3))
collinear = [
    sum(1 << i for i, (a, b, c) in enumerate(triples) if add[r[a]][r[b]] == neg[r[c]])
    for r in rows
]
assert all(t.bit_count() == 5 for t in collinear)

# Global permutations of the three pairs and their members.
perms = [
    p for p in permutations(sites) if all(p[i] // 2 == p[i + 1] // 2 for i in (0, 2, 4))
]
assert len(perms) == 48
index = {r: i for i, r in enumerate(rows)}
images = [[index[canonical(tuple(r[i] for i in p))] for p in perms] for r in rows]
least = list(map(min, images))
later = [
    sum(1 << j for j in range(i + 1, len(rows)) if t & collinear[j] == 0)
    for i, t in enumerate(collinear)
]


def frames():
    """Sorted four-cliques with necessary first and second row minima."""
    for a, first in enumerate(least):
        if first != a:
            continue
        fixed = [p for p, x in enumerate(images[a]) if x == a]
        e = later[a]
        while e:
            b = (e & -e).bit_length() - 1
            e &= e - 1
            if least[b] < a or any(images[b][p] < b for p in fixed):
                continue
            f = later[b] & e
            while f:
                c = (f & -f).bit_length() - 1
                f &= f - 1
                if least[c] < a:
                    continue
                g = later[c] & f
                while g:
                    d = (g & -g).bit_length() - 1
                    g &= g - 1
                    if least[d] >= a:
                        yield a, b, c, d


def coefficients(columns, size, zero=False):
    # Signed sums up to overall negation.
    return [
        tuple(zip(sub, (1,) + tail))
        for sub in combinations(columns, size)
        for tail in product((1, -1), repeat=size - 1)
        if not zero or (1 + sum(tail)) % 3 == 0
    ]


def value(row, coeff):
    v = 0
    for i, sign in coeff:
        v = add[v][row[i] if sign == 1 else neg[row[i]]]
    return v


def zeros(size):
    cs = coefficients(sites, size, zero=True)
    return [sum(1 << k for k, c in enumerate(cs) if value(r, c) == 0) for r in rows]


zero4, zero5 = zeros(4), zeros(5)


def row_options(group):
    """Each option sends D(k), D(w) to the coordinate axes in this row."""
    others = [j for j in sites if j // 2 != group]
    coeffs = [coefficients(others, s) for s in (1, 2, 3)]
    options = []
    for r in rows:
        choices = []
        for g in normalized[r[2 * group], r[2 * group + 1]]:
            image = tuple(g[x] for x in r)
            transverse = add[g.index(3)][neg[g.index(0)]]
            masks = []
            for cs in coeffs:
                mask = 0
                for k, c in enumerate(cs):
                    x = value(image, c)
                    if x >= 3:
                        mask |= 1 << (6 * k + x - 3)
                masks.append(mask)
            choices.append((*masks, transverse))
        options.append(choices)
    return options


tables = [row_options(i) for i in range(3)]


def differences(a, b, c, d):
    # A sum on s external columns may not agree off-axis in s+1 rows.
    # The transverse representative is arbitrary in the first row.
    m1, m2, m3, x = a[0]
    for n1, n2, n3, y in b:
        if m1 & n1:
            continue
        for p1, p2, p3, z in c:
            if (m1 | n1) & p1 or m2 & n2 & p2:
                continue
            seen1 = m1 | n1 | p1
            seen2 = (m2 & n2) | ((m2 | n2) & p2)
            seen3 = m3 & n3 & p3
            for q1, q2, q3, w in d:
                if not (seen1 & q1 or seen2 & q2 or seen3 & q3):
                    yield pack((x, y, z, w))


# Encode F and the common vector by nine trits, the last trit for k.
base = 9**4


def pack(v):
    return v[0] + 9 * v[1] + 81 * v[2] + 729 * v[3]


def add_block(a, b):
    return (
        add[a % 9][b % 9]
        + 9 * add[(a // 9) % 9][(b // 9) % 9]
        + 81 * ((a // 81 + b // 81) % 3)
    )


low = [[add_block(a, b) for b in range(243)] for a in range(243)]
high = [[243 * add_block(a, b) for b in range(81)] for a in range(81)]


def plus(a, b):
    return low[a % 243][b % 243] + high[a // 243][b // 243]


opposite = [plus(x, x) for x in range(3 * base)]


def pair_sums(y, i, v):
    # v plus the span of the two lifts of k.
    a, b = y[2 * i : 2 * i + 2]
    return [
        plus(plus(v, s), t) for s in (0, a, opposite[a]) for t in (0, b, opposite[b])
    ]


def compatible(xs, ys, forbidden):
    return not any(
        forbidden[plus(a, b)] or forbidden[plus(a, opposite[b])] for a in xs for b in ys
    )


def main():
    forbidden = [False] * (3 * base)
    forbidden[0] = True
    for i in range(4):
        for x in plane[1:]:
            forbidden[x * 9**i] = True
    total = clean = possible = tuples = anchors = 0
    for ids in frames():
        total += 1
        a, b, c, d = ids
        x, y, z, w = zero4[a], zero4[b], zero4[c], zero4[d]
        if (x & y & (z | w)) or (z & w & (x | y)):
            continue
        if zero5[a] & zero5[b] & zero5[c] & zero5[d]:
            continue
        clean += 1
        choices = []
        for table in tables:
            options = list(differences(*(table[i] for i in ids)))
            if not options:
                break
            choices.append(options)
        if len(choices) != 3:
            continue
        possible += 1
        tuples += len(choices[0]) * len(choices[1]) * len(choices[2])
        lifts = [pack(r) + base for r in zip(*(rows[i] for i in ids))]
        pairs = [
            [(v, pair_sums(lifts, i, v)) for v in vs] for i, vs in enumerate(choices)
        ]
        # Two active pairs leave room for one more site, internal or external.
        for u in lifts:
            forbidden[u] = forbidden[opposite[u]] = True
        for x, xs in pairs[0]:
            for y, ys in pairs[1]:
                if not compatible(xs, ys, forbidden):
                    continue
                for z, zs in pairs[2]:
                    if compatible(xs, zs, forbidden) and compatible(ys, zs, forbidden):
                        print(*lifts, x, y, z)
                        anchors += 1
        for u in lifts:
            forbidden[u] = forbidden[opposite[u]] = False
    assert (total, clean, possible, tuples, anchors) == (
        353627,
        115277,
        12492,
        42138,
        6308,
    )


if __name__ == "__main__":
    main()
