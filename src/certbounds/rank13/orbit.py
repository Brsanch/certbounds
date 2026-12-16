"""Certify equivalences by actual invertible row changes preserving the shortened stabilizer."""

from functools import lru_cache
from itertools import chain, product

from linear import kernel
from orient import D, G, O, det, diff, inv, mul, neg, oriented, wedge


@lru_cache(None)
def code(x):
    return sum(v * 3**i for i, v in enumerate(x))


@lru_cache(None)
def token(X):
    a, b = X
    if wedge(X) != (0,) * 6:
        return code(wedge(X))
    assert b == O
    return 729 + min(code(a), code(neg(a)))


def label(L):
    return min(tuple(sorted(token(P) for P in L)), tuple(sorted(token((x, neg(y))) for x, y in L)))


@lru_cache(None)
def act(v, g, h, u):
    a, b = v[:2], v[2:]
    return mul(a, g) + tuple((i + j) % 3 for i, j in zip(mul(b, h), mul(a, u)))


def transform(L, g, h, u):
    return tuple((act(x, g, h, u), act(y, g, h, u)) for x, y in L)


@lru_cache(None)
def actions(F):
    out = []
    for x, y in product(F, repeat=2):
        if x == y or not det(diff(y, x)):
            continue
        for g in G:
            h = mul(inv(diff(y, x)), g)
            assert det(h)
            A = tuple(sorted(mul(mul(inv(g), diff(z, x)), h) for z in F if z != x and z != y))
            if F[2:] == A:
                out.append((g, h, neg(mul(x, h))))
    return out


def reps(t, z):
    U = {label(L): L for L in oriented(t, z)}
    while U:
        _, L = U.popitem()
        yield L
        if t:
            F = tuple(x[2:] + y[2:] for x, y in L[:t])
            for g, h, u in actions(F):
                U.pop(label(transform(L, g, h, u)), None)
        else:
            for h in G:
                seq = []
                for i, b in enumerate(D):
                    for x, y in L:
                        if x[:2] == (0, 0):
                            continue
                        b1 = mul(y[2:], h)
                        if b1 in (b, neg(b)) and x[:2] not in seq:
                            seq.append(x[:2])
                for g in G:
                    if not all(mul(c, g) in (D[i], neg(D[i])) for i, c in enumerate(seq)):
                        continue
                    for u in product(range(3), repeat=4):
                        U.pop(label(transform(L, g, h, u)), None)


def basis(L):
    V = list(zip(*sum(L, ())))
    assert len(kernel(V)[0]) == 4
    p, _ = kernel(V[:2])
    Q = [tuple(x[j ^ 1] * (-1) ** j % 3 for j in range(16)) for x in V]
    _, F = kernel(Q + [[int(i == k) for i in range(16)] for k in p])
    assert len(F) == 10
    assert len(kernel(V + F)[0]) == 14
    return V + F


if __name__ == "__main__":
    for t in (6, 5, 4, 3, 2, 0):
        for z in (0, 1):
            for j, L in enumerate(reps(t, z)):
                print(t, z, j, *chain.from_iterable(basis(L)), flush=True)
