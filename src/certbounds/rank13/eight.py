"""Classify eight pairs of columns and compute all deep cosets."""

from functools import lru_cache
from itertools import permutations, product

if not __debug__:
    raise SystemExit("Enable assertions")
I = (1, 0, 0, 1)
O = (0, 0, 0, 0)


def det(M):
    a, b, c, d = M
    return (a * d - b * c) % 3


G = [M for M in product(range(3), repeat=4) if det(M)]
assert len(G) == 48


@lru_cache(None)
def inv(M):
    assert det(M)
    a, b, c, d = M
    return tuple(x * det(M) % 3 for x in (d, -b, -c, a))


@lru_cache(None)
def mul(A, B):
    a, b, c, d = A
    u, v, x, y = B
    return tuple(x % 3 for x in (a * u + b * x, a * v + b * y, c * u + d * x, c * v + d * y))


@lru_cache(None)
def diff(A, B):
    return tuple((a - b) % 3 for a, b in zip(A, B))


def rank(cols):
    piv = {}
    for c in cols:
        c = list(c)
        for i in range(len(c)):
            if c[i] == 0:
                continue
            if i not in piv:
                piv[i] = [x * c[i] % 3 for x in c]
                break
            c = [(x - c[i] * y) % 3 for x, y in zip(c, piv[i])]
    return len(piv)


def columns(Z):
    return [tuple(a for M in X for a in M[j::2]) for X in Z for j in (0, 1)]


def spreads():
    def extend(chosen, opts):
        if len(chosen) == 5:
            yield chosen
        else:
            for i, M in enumerate(opts):
                yield from extend(chosen + ((M,),), [P for P in opts[i + 1 :] if det(diff(M, P))])

    yield from extend((), [M for M in G if det(diff(M, I))])


def axes(L, k):
    return (
        [tuple(I if i == j else O for i in range(k)) for j in range(k)]
        + [(I,) * k]
        + [(I,) + X for X in L]
    )


def equiv(L, k, universe):
    Z = axes(L, k)
    found = set()
    n = k + 6
    for step, pm in enumerate(permutations(range(n), k + 1), 1):
        perm = list(pm) + [j for j in range(n) if j not in pm]
        a = [list(row) for row in zip(*columns(Z[i] for i in perm))]
        for i in range(2 * k):
            j = next(j for j in range(i, 2 * k) if a[j][i])
            a[i], a[j] = a[j], a[i]
            a[i] = [v * a[i][i] % 3 for v in a[i]]
            for j in range(2 * k):
                if i != j:
                    a[j] = [(x - a[j][i] * y) % 3 for x, y in zip(a[j], a[i])]

        def block(i, j):
            return tuple(a[2 * i + r][2 * j + s] for r, s in product(range(2), repeat=2))

        tail = []
        for j in range(k + 1, n):
            blocks = [mul(inv(block(i, k)), block(i, j)) for i in range(k)]
            tail.append(tuple(mul(M, inv(blocks[0])) for M in blocks[1:]))
        for g in G:
            norm = tuple(sorted(tuple(mul(mul(g, M), inv(g)) for M in X) for X in tail))
            found.add(norm)
        assert found <= universe
        if found == universe:
            break
    assert L in found
    return found


def cosets(L, k):
    m = list(zip(*columns(axes(L, k))))
    assert all(m[i][j] == (i == j) for i, j in product(range(2 * k), repeat=2))
    syndrome = []
    n = k + 6
    for i in range(n):
        opts = []
        for x in range(1, 9):
            if i >= k:
                s = x * 9 ** (i - k)
            else:
                s = sum(
                    ((-m[2 * i][j] * (x % 3) - m[2 * i + 1][j] * (x // 3)) % 3) * 3 ** (j - 2 * k)
                    for j in range(2 * k, 2 * n)
                )
            opts.append(divmod(s, 729))
        syndrome.append(opts)

    def table(x):
        return tuple(
            sum(((x // z + y // z) % 3) * z for z in (1, 3, 9, 27, 81, 243)) for y in range(729)
        )

    add = {x: table(x) for site in syndrome for pair in site for x in pair}
    opts = [[(add[a], add[b]) for a, b in site] for site in syndrome]
    depths = bytearray([6]) * (9**6)

    def search(start, depth, a, b):
        j = a * 729 + b
        if depth < depths[j]:
            depths[j] = depth
        if depth == 5:
            return
        for i in range(start, n):
            for A, B in opts[i]:
                search(i + 1, depth + 1, A[a], B[b])

    search(0, 0, 0, 0)
    assert len(depths) == 3**12
    return depths


def reps(k):
    U = set(spreads())
    assert k == 2 and len(U) == 252
    while U:
        L = min(U)
        U.difference_update(equiv(L, k, U))
        yield L


if __name__ == "__main__":
    results = []
    for L in reps(2):
        d = cosets(L, 2)
        deep = [tuple(x // 3**j % 3 for j in range(12)) for x, v in enumerate(d) if v == 6]
        results.append((len(deep), rank(deep)))
    print("count and rank", results)
    assert results == [(0, 0), (0, 0), (16, 4)]
