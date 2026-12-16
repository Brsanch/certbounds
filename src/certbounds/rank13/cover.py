"""Realize each normalized leaf by explicit changes of frame."""

from collections import Counter
from itertools import product
from sys import stdin

from wedge import representatives


def add(v, w, s=1):
    return tuple((x + s * y) % 3 for x, y in zip(v, w))


def line(v, w):
    return {
        tuple((x * i + y * j) % 3 for x, y in zip(v, w))
        for i, j in product(range(3), repeat=2)
        if i or j
    }


def normalized(A, L):
    proj = {x: min(add(x, a) for a in list(A) + [(0,) * 5]) for W in L for x in W}
    count = Counter(proj.values())
    assert Counter(count.values()) == {2: 2, 3: 12, 4: 12}
    special = [W for W in L if any(count[proj[x]] == 2 for x in W)]
    assert len(special) == 2
    for B, C in (special, special[::-1]):
        for z in B:
            if count[proj[z]] != 2:
                continue
            (w,) = (x for x in C if proj[x] == proj[z])
            e = add(w, z, 2)
            assert e in A
            label = {}
            for T in L:
                if T in (B, C):
                    continue
                for M in (B, C):
                    lifts = [(x, add(y, x, 2)) for x in M for y in T if proj[x] == proj[y]]
                    assert len(lifts) == 2
                    for x, p in lifts:
                        assert p in A
                        label[(id(T), x)] = p
            for T in L:
                if T in (B, C):
                    continue
                for u, v in product(
                    [x for x in B if (id(T), x) in label], [x for x in C if (id(T), x) in label]
                ):
                    pairs = []
                    for a, b in product(range(3), repeat=2):
                        U, V = add(u, z, a), add(v, w, b)
                        (R,) = (R for R in L if (id(R), U) in label and (id(R), V) in label)
                        pairs.append((label[(id(R), U)], label[(id(R), V)]))
                    for d in A - {e, add(e, e)}:
                        lookup = {
                            tuple((i * x + j * y) % 3 for x, y in zip(e, d)): i + 3 * j
                            for i, j in product(range(3), repeat=2)
                        }
                        assert len(lookup) == 9
                        yield tuple((lookup[p] - 1) * 8 + lookup[q] - 1 for p, q in pairs)


if __name__ == "__main__":
    targets = {tuple(map(int, t.split())) for t in stdin}
    assert len(targets) == 352
    remaining = targets.copy()
    for i, L in enumerate(representatives(), 1):
        lines = [line(x, y) for x, y in L]
        archive = {v for A in lines for v in normalized(A, [B for B in lines if A != B])}
        print(i, len(archive), len(targets & archive))
        remaining -= archive
    print("uncovered", len(remaining))
    assert not remaining
