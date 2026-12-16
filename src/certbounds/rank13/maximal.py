"""Check all possible thirteenth lines over the ternary field."""

from itertools import combinations, product

from wedge import rank, representatives


def points():
    return [v for v in product(range(3), repeat=5) if any(v) and next(x for x in v if x) == 1]


def norm(u):
    a = next(x for x in u if x)
    return tuple(x * a % 3 for x in u)


if __name__ == "__main__":
    P = points()
    lines = {
        tuple(
            sorted(
                [
                    u,
                    v,
                    norm(tuple((a + b) % 3 for a, b in zip(u, v))),
                    norm(tuple((a - b) % 3 for a, b in zip(u, v))),
                ]
            )
        )
        for u, v in combinations(P, 2)
    }
    assert len(P) == 121 and len(lines) == 1210
    for i, L in enumerate(representatives(), 1):
        pairs = [x + y for x, y in combinations(L, 2)]
        clear = [t[:2] for t in lines if all(rank(t[:2] + x) == 4 for x in L)]
        more = [t for t in clear if all(rank(t + p) == 5 for p in pairs)]
        print("rep", i, "disjoint", len(clear), "extensions", len(more))
        assert not more
