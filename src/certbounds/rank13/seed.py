"""Enumerate signed projective normals up to a common invertible transformation."""

from itertools import permutations, product

from linear import kernel


def cross(x, y):
    return tuple((x[i] * y[j] - x[j] * y[i]) % 3 for i, j in [(1, 2), (2, 0), (0, 1)])


def key(T):
    # Every ordered basis of signed normals gives a coordinate list. Inverse
    # transpose on row changes permits a common scalar, including reversal.
    def frame(a, b, c):
        dual = (cross(b, c), cross(c, a), cross(a, b))
        det = sum(x * y for x, y in zip(a, dual[0])) % 3
        if det:
            return tuple(
                sorted(tuple(det * sum(x * y for x, y in zip(v, w)) % 3 for w in dual) for v in T)
            )

    return min(k for triple in permutations(T, 3) if (k := frame(*triple)))


if __name__ == "__main__":
    seen = set()
    total = 0
    P = [x for x in product(range(3), repeat=3) if any(x) and next(c for c in x if c) == 1]
    a, b, c = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    for i, H in enumerate(
        [[a, b, (1, 1, 0), (1, 2, 0)], [a, b, (1, 1, 0), c], [a, b, c, (1, 1, 1)]]
    ):
        W = [v for v in P if v not in H]
        for p in product((1, 2), repeat=8):
            T = [tuple(x * s % 3 for x in v) for v, s in zip(W, (1,) + p)]
            if any(sum(x) % 3 for x in zip(*T)):
                continue
            total += 1
            orbit = key(T)
            if orbit in seen:
                continue
            seen.add(orbit)
            L = [
                next((x, y) for x in P for y in product(range(3), repeat=3) if cross(x, y) == t)
                for t in T
            ]
            C = [list(x) for x in zip(*sum(L, ()))]
            piv, _ = kernel(C)
            equations = [[x[j ^ 1] * (-1) ** j for j in range(18)] for x in C]
            equations += [[int(j == k) for j in range(18)] for k in piv]
            _, F = kernel(equations)
            assert len(F) == 12 and len(kernel(C + F)[0]) == 15
            print(i, "".join(map(str, p)), *sum(C + F, []))
    assert total == 31 and len(seen) == 6
