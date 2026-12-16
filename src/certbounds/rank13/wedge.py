"""Validate the six arrays and solve their orientation equations."""

from itertools import combinations, product


def rank(a):
    b = {}
    for x in a:
        x = list(x)
        for i in range(len(x)):
            if not x[i]:
                continue
            if i not in b:
                b[i] = [(v * x[i]) % 3 for v in x]
                break
            x = [(u - x[i] * v) % 3 for u, v in zip(x, b[i])]
    return len(b)


def wedge(x, y):
    return [(x[i] * y[j] - x[j] * y[i]) % 3 for i, j in combinations(range(5), 2)]


def weights(L):
    a = [wedge(x, y) for x, y in L]
    for s in product((1, -1), repeat=11):
        if all((r[0] + sum(i * j for i, j in zip(s, r[1:]))) % 3 == 0 for r in zip(*a)):
            yield (1,) + s


def representatives():
    from pathlib import Path

    rows = Path(__file__).with_name("arcs.txt").read_text().splitlines()
    assert len(rows) == 6
    for line in rows:
        r = [tuple(map(int, a)) for a in line.split()]
        assert len(r) == 24 and all(len(x) == 5 and set(x) <= {0, 1, 2} for x in r)
        L = list(zip(r[::2], r[1::2]))
        assert all(rank(sum(t, ())) == 5 for t in combinations(L, 3))
        assert all(rank(sum(t, ())) == 4 for t in combinations(L, 2))
        yield L
