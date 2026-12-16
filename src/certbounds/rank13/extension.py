"""Count projective classes without a translate vanishing on any four sites."""

from functools import cache
from itertools import combinations

from linear import kernel
from wedge import rank, representatives, weights


@cache
def values(t):
    vals = [0]
    for k in t:
        vals += [(i + j * k) % 3 for j in (1, 2) for i in vals]
    return vals


def masks(A):
    a, b, c = [values(tuple(x[7:])) for x in A]
    m = [0] * 27
    for j, (x, y, z) in enumerate(zip(a, b, c)):
        m[x + 3 * y + 9 * z] |= 1 << j
    a, b, c = [values(tuple((-v) % 3 for v in x[:7])) for x in A]
    return [m[x + 3 * y + 9 * z] for x, y, z in zip(a, b, c)]


def supports(C, F, k):
    for T in combinations(range(12), k):
        idx = [2 * i + j for i in T for j in range(2)]
        piv, ker = kernel([[x[j] for j in idx] for x in C])
        assert len(piv) == 5
        yield [[sum(x[j] * v for j, v in zip(idx, z)) % 3 for x in F] for z in ker]


def trial(C):
    piv, _ = kernel(C)
    equations = [[x[j ^ 1] * (-1) ** j for j in range(24)] for x in C]
    equations += [[int(j == k) for j in range(24)] for k in piv]
    _, F = kernel(equations)
    assert len(F) == 14 and rank(C + F) == 19 and rank(C) == 5
    assert all(
        sum(y[j ^ 1] * x[j] * (-1) ** j for j in range(24)) % 3 == 0 for x in C for y in C + F
    )
    bins = [(1 << 2187) - 1] * 2187
    for A in supports(C, F, 4):
        bins = [b & ~m for b, m in zip(bins, masks(A))]

    assert not (bins[0] & 1)
    count = sum(b.bit_count() for b in bins)
    assert count % 2 == 0
    return count // 2


if __name__ == "__main__":
    counts = []
    for L in representatives():
        for signs in weights(L):
            C = [
                list(x)
                for x in zip(
                    *(z for (u, v), e in zip(L, signs) for z in (u, [e * x % 3 for x in v]))
                )
            ]
            counts.append(trial(C))
    assert counts == [0, 0, 2, 1, 0]
    print("deep projective classes", *counts)
