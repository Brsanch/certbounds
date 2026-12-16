"""Select orientations with two-dimensional radical for the single short word case."""

from itertools import product

from eight import axes, columns, reps
from linear import kernel


def sp(x, y):
    return sum(x[j] * y[j ^ 1] * (-1) ** j for j in range(16)) % 3


def dot(x, y):
    return sum(u * v for u, v in zip(x, y)) % 3


if __name__ == "__main__":
    for i, L in enumerate(reps(2)):
        raw = list(zip(*columns(axes(L, 2))))
        for sign in product((1, 2), repeat=7):
            V = [
                [v * ((1,) + sign)[j // 2] % 3 if j % 2 else v for j, v in enumerate(z)]
                for z in raw
            ]
            piv, K0 = kernel([[sp(x, y) for y in V] for x in V])
            if len(K0) != 2:
                continue
            K = [[dot(x, col) for col in zip(*V)] for x in K0]
            pairs = V[piv[0]], V[piv[1]]
            assert sp(*pairs) != 0 and all(not sp(x, y) for x in V for y in K)
            idx, _ = kernel(K)
            _, F = kernel(
                [[v[j ^ 1] * (-1) ** j for j in range(16)] for v in V]
                + [[int(j == k) for j in range(16)] for k in idx]
            )
            assert len(F) == 10 and len(kernel(F + V)[0]) == 14
            print(i, "".join(map(str, sign)), *sum(K + list(pairs) + F, []))
