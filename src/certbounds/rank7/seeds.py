"""Nine uncovered points in PG(3,3) meeting every plane, up to frame symmetry."""

from itertools import combinations, permutations, product

V = list(product(range(3), repeat=2))
ZERO = (0, 0)


def negative(x):
    return tuple(-t % 3 for t in x)


def normal(x):
    return min(x, negative(x))


def difference(x, y):
    return tuple((i - j) % 3 for i, j in zip(x, y))


def dot(x, y):
    return sum(i * j for i, j in zip(x, y)) % 3


points = sorted({normal(x + y) for x, y in product(V, repeat=2) if x != ZERO != y and x != y})
planes = sorted({normal(x + y) for x, y in product(V, repeat=2) if x != ZERO or y != ZERO})
assert len(points) == 28 and len(planes) == 40
index = {x: i for i, x in enumerate(points)}


def actions():
    for x, y in product(V, repeat=2):
        if x == ZERO or x > negative(x) or y in (ZERO, x, negative(x)):
            continue
        # Linear map with independent columns x,y. A global sign acts trivially.
        basis = {
            (r, s): tuple((r * i + s * j) % 3 for i, j in zip(x, y)) for r, s in V
        }
        for i, j, k in permutations(range(3)):
            image = []
            for point in points:
                p = (basis[point[:2]], basis[point[2:]], ZERO)
                dest = difference(p[i], p[k]) + difference(p[j], p[k])
                image.append(index[normal(dest)])
            assert sorted(image) == list(range(28))
            yield image


def representatives():
    group = list(actions())
    assert len(group) == 144
    meet = [sum(1 << i for i, y in enumerate(planes) if not dot(x, y)) for x in points]
    seen = bytearray(1 << 25)  # One bit per 28-bit subset.
    covered = 0
    for holes in combinations(range(28), 9):
        a, b, c, d, e, f, g, h, i = holes
        hits = meet[a] | meet[b] | meet[c] | meet[d] | meet[e] | meet[f] | meet[g] | meet[h] | meet[i]
        if hits != (1 << 40) - 1:
            continue
        covered += 1
        mask = sum(1 << j for j in holes)
        if seen[mask >> 3] & (1 << (mask % 8)):
            continue
        for perm in group:
            key = sum(1 << perm[j] for j in holes)
            seen[key >> 3] |= 1 << (key % 8)
        yield holes
    assert covered == sum(x.bit_count() for x in seen) == 2_981_304


def main():
    encoded = [a + 3 * b + 9 * c + 27 * d for a, b, c, d in points]
    count = 0
    for holes in representatives():
        print(count, *(v for i, v in enumerate(encoded) if i not in holes))
        count += 1
    assert count == 21_166


if __name__ == "__main__":
    main()
