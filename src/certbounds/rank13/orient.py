"""Enumerate local ranks, layouts and orientations for a disjoint pair of short checks."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

I = (1, 0, 0, 1)
O = (0,) * 4
D = ((1, 0), (0, 1), (1, 1), (1, 2))


def det(m):
    a, b, c, d = m
    return (a * d - b * c) % 3


def diff(a, b):
    return tuple((x - y) % 3 for x, y in zip(a, b))


def neg(a):
    return tuple((-x) % 3 for x in a)


@lru_cache(None)
def mul(a, b):
    return tuple((x * b[j] + y * b[j + 2]) % 3 for x, y in zip(a[::2], a[1::2]) for j in (0, 1))


@lru_cache(None)
def inv(m):
    assert det(m)
    a, b, c, d = m
    return tuple(x * det(m) % 3 for x in (d, -b, -c, a))


G = [x for x in product(range(3), repeat=4) if det(x)]


@lru_cache(None)
def spreads(t):
    if t == 0:
        return ((),)

    def more(L, rem):
        if len(L) == t:
            yield L
        else:
            for i, R in enumerate(rem):
                yield from more(L + (R,), [v for v in rem[i + 1 :] if det(diff(v, R))])

    S = set(more((O, I), [x for x in G if det(diff(x, I))]))
    T = []
    while S:
        R = min(S)
        T.append(R)
        for x, y in product(R, repeat=2):
            if x == y:
                continue
            for g in G:
                h = inv(mul(g, diff(y, x)))
                A = tuple(sorted(mul(mul(g, diff(z, x)), h) for z in R if z != x and z != y))
                S.discard((O, I) + A)
    return T


def rank1(C, B, r):
    x = (0, -r % 3) if B[0] else (r, 0)
    return (C + x, (0, 0) + B)


def options(F, b, canonical):
    yield (-1, (), ())
    for i, c in enumerate(D):
        U = set(range(3)) - {det(mul(c, M) + b) for M in F}
        for n in range(1, len(U) + 1):
            for R in combinations(sorted(U), n):
                if canonical and R != tuple(range(n)):
                    continue
                L = tuple(rank1(c, b, r) for r in R)
                yield i, R, L


def layouts(t, z):
    for F in spreads(t):
        first = tuple(((1, 0) + f[:2], (0, 1) + f[2:]) for f in F)
        opts = [list(options(F, b, t == 0 and i < 2)) for i, b in enumerate(D)]
        for T in product(*opts):
            if sum(len(x[1]) for x in T) != 8 - t - z:
                continue
            groups = Counter()
            for i, R, _ in T:
                groups[i] += len(R)
            if max(groups.values()) + z < 2:
                continue
            if not t:
                seq = tuple(dict.fromkeys(i for i, R, _ in T if R))
                if len(seq) < 2 or seq != tuple(range(len(seq))):
                    continue
            base = first + sum((v for _, _, v in T), ())
            if not z:
                yield base
            else:
                yield base + (((0, 0, 1, 0), (0, 0, 0, 1)),)
                if not t:
                    for b, (_, R, _) in zip(D, T):
                        if not R:
                            yield base + (((0, 0) + b, O),)


@lru_cache(None)
def wedge(X):
    a, b = X
    return tuple((a[i] * b[j] - a[j] * b[i]) % 3 for i, j in combinations(range(4), 2))


@lru_cache(None)
def sums(G, first):
    out = defaultdict(list)
    pools = [(1,) if (i == 0 and first) or w == (0,) * 6 else (1, 2) for i, w in enumerate(G)]
    for p in product(*pools):
        v = tuple(sum(x * y for x, y in zip(a, p)) % 3 for a in zip(*G))
        out[v[:5]].append((v[-1], p))
    return out


def oriented(t, z):
    for L in layouts(t, z):
        W = tuple(map(wedge, L))
        first = sums(W[:4], True)
        second = sums(W[4:], False)
        for a, items in first.items():
            for d, p in items:
                for e, q in second.get(neg(a), ()):
                    if (d + e) % 3:
                        yield tuple((x, y if j == 1 else neg(y)) for (x, y), j in zip(L, p + q))
