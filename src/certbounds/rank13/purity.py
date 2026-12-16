"""Exceptional triples on nine sites and covering radii on ten sites."""

from array import array
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb

from eight import G, I, O, columns, det, diff, inv, mul, rank


def rank2(M):
    return 2 if det(M) else int(M != O)


def pair(X, Y, defect):
    P, Q = X
    R, S = Y
    # With first, second and third axis respectively.
    return (
        det(diff(mul(Q, inv(P)), mul(S, inv(R))))
        and det(diff(Q, S))
        and rank2(diff(P, R)) == 2 - defect
    )


def triple(X, Y, Z):
    P, Q = X
    R, S = Y
    U, V = Z
    A = mul(diff(R, P), inv(diff(S, Q)))
    B = mul(diff(U, P), inv(diff(V, Q)))
    return 4 + rank2(diff(A, B))


def arrays(s):
    # Last s sites are exceptional. Axes occupy 0,1,2. Diagonal is 3.
    diagonal = (I, I)
    pool = [X for X in product(G, repeat=2) if pair(diagonal, X, s == 7)]
    adj = {X: {Y for Y in pool if pair(X, Y, s == 7)} for X in pool}
    counts = Counter()

    def extend(chosen, candidates):
        # chosen[0] is the diagonal. Next two sites have indices
        # 3+len(chosen) and greater.
        counts[len(chosen)] += 1
        if len(chosen) == 6:
            yield chosen[1:]
            return
        for X in candidates:
            if len(chosen) > 1 and 3 + len(chosen) != 9 - s and X <= chosen[-1]:
                continue
            if len(chosen) == 5:
                yield from extend(chosen + (X,), [])
                continue
            good = []
            for Y in candidates:
                if Y not in adj[X]:
                    continue
                if all(triple(Z, X, Y) == 6 - int(i >= 9 - s) for i, Z in enumerate(chosen, 3)):
                    good.append(Y)
            if len(good) >= 5 - len(chosen):
                yield from extend(chosen + (X,), good)

    out = list(extend((diagonal,), pool))
    print("exceptional", s, "first choices", len(pool), "solutions", len(out), flush=True)
    return out


def sites(L):
    return (
        [tuple(I if i == j else O for i in range(4)) for j in range(4)]
        + [(I,) * 4]
        + [(I,) + X for X in L]
    )


def lifts(projections):
    D = defaultdict(list)
    for C in projections:
        D[tuple(x for x, y in C)].append(tuple(y for x, y in C))
    found = set()
    for P, B in D.items():
        for Q, R in product(B, repeat=2):
            L = tuple(zip(P, Q, R))
            if all(rank(columns(Z)) == 8 for Z in combinations(sites(L), 4)):
                found.add(L)
    print(
        "five-block keys",
        len(D),
        "matching choices",
        sum(len(v) ** 2 for v in D.values()),
        "lifts",
        len(found),
        flush=True,
    )
    assert len(found) == 126
    return found


def orbit(L, all_lifts):
    # For each selected first five sites normalize by actual row and column operations.
    Z = sites(L)
    found = set()
    for step, pm in enumerate(permutations(range(10), 5), 1):
        perm = list(pm) + [j for j in range(10) if j not in pm]
        a = [list(row) for row in zip(*columns(Z[i] for i in perm))]
        for i in range(8):
            j = next(j for j in range(i, 8) if a[j][i])
            a[i], a[j] = a[j], a[i]
            a[i] = [v * a[i][i] % 3 for v in a[i]]
            for j in range(8):
                if i != j:
                    a[j] = [(x - a[j][i] * y) % 3 for x, y in zip(a[j], a[i])]

        def block(i, j):
            return tuple(a[2 * i + r][2 * j + s] for r, s in product(range(2), repeat=2))

        tail = []
        for j in range(5, 10):
            blocks = [mul(inv(block(i, 4)), block(i, j)) for i in range(4)]
            tail.append(tuple(mul(M, inv(blocks[0])) for M in blocks[1:]))
        for g in G:
            norm = tuple(sorted(tuple(mul(mul(g, M), inv(g)) for M in X) for X in tail))
            found.add(norm)
        assert found <= all_lifts
        if found == all_lifts:
            break
    assert found == all_lifts
    print("frames tried", step, "orbit", len(found), flush=True)


def cosets(L):
    m = list(zip(*columns(sites(L))))
    assert all(m[i][j] == (i == j) for i, j in product(range(8), repeat=2))
    # Remove first eight entries via rows, flatten 12 remaining trits to two six-trit indices.
    syndrome = []
    for i in range(10):
        opts = []
        for x in range(1, 9):
            if i >= 4:
                s = x * 9 ** (i - 4)
            else:
                s = sum(
                    ((-m[2 * i][j] * (x % 3) - m[2 * i + 1][j] * (x // 3)) % 3) * 3 ** (j - 8)
                    for j in range(8, 20)
                )
            opts.append(divmod(s, 729))
        syndrome.append(opts)

    def table(x):
        return tuple(
            sum(((x // k + y // k) % 3) * k for k in (1, 3, 9, 27, 81, 243)) for y in range(729)
        )

    add = {x: table(x) for site in syndrome for pair in site for x in pair}
    opts = [[(add[a], add[b]) for a, b in site] for site in syndrome]
    counts = array("I", [0]) * (9**6)

    def search(start, depth, a, b):
        counts[a * 729 + b] += 1
        if depth == 0:
            return
        for i in range(start, 10):
            for A, B in opts[i]:
                search(i + 1, depth - 1, A[a], B[b])

    search(0, 2, 0, 0)
    short = [bool(x) for x in counts]
    counts = array("I", [0]) * (9**6)
    search(0, 5, 0, 0)
    assert sum(counts) == sum(comb(10, j) * 8**j for j in range(6))
    hist = Counter((s, v) for s, v in zip(short, counts))
    assert sum(short) == 2961 and len(counts) == 531441
    print("cosets", len(counts), "short", sum(short), "minimum", min(v for s, v in hist if not s))
    assert min(counts) > 0 and min(v for s, v in hist if not s) == 12


if __name__ == "__main__":
    for s in range(3, 8):
        assert not arrays(s)
    A = arrays(0)
    assert len(A) == 126
    L = lifts(A)
    orbit(min(L), L)
    cosets(min(L))
