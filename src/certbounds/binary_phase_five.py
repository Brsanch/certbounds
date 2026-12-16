"""Integer verification of the coset inequalities for the weight-five singleton."""

from functools import cache
from itertools import combinations
from math import comb

U = range(32)
PAIRS = list(combinations(range(5), 2))
GROUPS = [(b, c) for c in (0, 2, 4) for b in range((5 - c) // 2 + 1)]
COUNTS = [comb(5, c) * comb(5 - c, b) * 2**c for b, c in GROUPS]
MISSING = [
    (4, 8, 12),
    (4, 8, 16),
    (1, 4, 8),
    (1, 2, 4),
    (1, 4, 5),
    (1, 4, 9),
    (1, 2, 5),
    (1, 5, 9),
    (16,),
    (1,),
]
BINS = [
    (i, b, c) for i in range(17) for b, c in GROUPS if not i + b + c or i + b + c >= 6
]


def parity(x):
    return bin(x).count("1") % 2


def singleton_set(s):
    if s not in (8, 12):
        raise ValueError("invalid singleton count")
    return {x for x in U if ((x & 3) == 3) ^ (s == 12 and (x & 12) == 12)}


def orbits(s):
    """Partition every possible missing set using invertible transvections."""
    Y = singleton_set(s)
    valid = set(combinations(sorted(set(U) - Y - {0}), 7 - s // 2))
    moves = []
    for a in range(1, 32):
        for b in range(1, 32):
            if parity(a & b):
                continue
            mu = [x ^ (a * parity(x & b)) for x in U]
            if {mu[y] for y in Y} == Y:
                moves.append(mu)
    covered = set()
    sizes = []
    for D in MISSING:
        if len(D) != 7 - s // 2:
            continue
        active = [D]
        orbit = {D}
        while active:
            key = active.pop()
            for mu in moves:
                v = tuple(sorted(mu[y] for y in key))
                if v not in orbit:
                    active.append(v)
                    orbit.add(v)
        if covered.intersection(orbit):
            raise ValueError("invalid missing-label orbit partition")
        covered.update(orbit)
        sizes.append(len(orbit))
    if covered != valid:
        raise ValueError("invalid missing-label orbit partition")
    return sizes


def weights(D):
    """Reconstruct the shortening weights from missing and singleton labels."""
    Y = singleton_set(12 if len(D) == 1 else 8)
    w = [0]
    for k in range(1, 32):
        a = sum(parity(k & u) for u in Y)
        if a % 2:
            raise ValueError("inconsistent shortening weights")
        w.append(16 - a // 2 - sum(parity(k & u) for u in D))
    if min(w[1:]) < 9 or w.count(16) > 1:
        raise ValueError("inconsistent shortening weights")
    return w


def sq(u):
    """Pack the ten products of pairs of distinct coordinates into bits."""
    return sum(((u >> i) & (u >> j) & 1) << r for r, (i, j) in enumerate(PAIRS))


@cache
def representatives(s):
    """Index alternating forms modulo contractions of the common cubic part."""
    Y = singleton_set(s)
    contractions = set()
    for k in U:
        v = 0
        for u in Y:
            if parity(k & u):
                v ^= sq(u)
        contractions.add(v)
    tab = [min(x ^ v for v in contractions) for x in range(1024)]
    direct = [0]
    for x in sorted(set(tab)):
        if x not in direct:
            direct = direct + [tab[x ^ z] for z in direct]
    if len(direct) * len(contractions) != 1024 or set(direct) != set(tab):
        raise ValueError("incomplete quotient of alternating forms")
    return direct


def spaces(p):
    """Intersect with the low hyperplane and add at most one outer coset."""
    if p == 0:
        yield (0,)
        return
    for H in spaces(p - 1):
        yield H
        for v in range(1 << (p - 1)):
            if v == min(v ^ h for h in H):
                yield H + tuple(((1 << (p - 1)) | v) ^ h for h in H)


@cache
def images(size):
    if size not in (32, 128):
        raise ValueError("invalid subspace enumeration")
    out = list(spaces(size.bit_length() - 1))
    if len(out) != {32: 374, 128: 29212}[size]:
        raise ValueError("invalid subspace enumeration")
    return out


def options(w):
    """Scale derivative bounds by eight for each nonzero even word."""
    E = [k for k in U if k and w[k] % 2 == 0]
    if len(E) not in (15, 31) or any(w[k] not in (10, 12, 14, 16) for k in E):
        raise ValueError("unsupported even weight or count")
    even = len(E) == 31
    caps = [4 if w[k] == 16 else 2 for k in E]
    return E, even, caps


def phase_options(w, E, s):
    """All absolute phase sums and scaled derivatives at each polar index."""
    vals = []
    for q in representatives(s):
        f = [(w[u] + 2 * parity(sq(u) & q)) % 4 for u in U]
        derivatives = []
        for k in E:
            if any((f[v ^ k] - f[v]) % 2 for v in U):
                raise ValueError("invalid phase derivative")
            bias = sum(1 if f[v ^ k] == f[v] else -1 for v in U)
            if bias % 4:
                raise ValueError("invalid phase derivative")
            derivatives.append(bias // 4)
        choices = set()
        for linear in U:
            z = [(f[v] + 2 * parity(v & linear)) % 4 for v in U]
            A, B = sorted([abs(z.count(0) - z.count(2)), abs(z.count(1) - z.count(3))])
            d = tuple(
                -x if parity(linear & k) else x
                for k, x in zip(E, derivatives, strict=True)
            )
            choices.add(((A, B), d))
        vals.append(tuple(choices))
    return vals


def kraw(n, j, i):
    return sum(
        (-1) ** t * 3 ** (j - t) * comb(i, t) * comb(n - i, j - t) for t in range(j + 1)
    )


def inside(b, c, j, ell):
    if ell > 5 - c:
        return 0
    return (
        2**ell
        * sum((-1) ** a * comb(b, a) * comb(5 - b - c, ell - a) for a in range(ell + 1))
        * sum((-1) ** a * comb(c, a) * comb(5 - c - ell, j - a) for a in range(j + 1))
    )


def character_rows():
    """Sum both lifts for normalizer equalities and shadow inequalities."""
    rows = {}
    for i in range(9):
        for ell in range(6):
            for j in range((5 - ell) // 2 + 1):
                shadow = ell % 2 == 1
                if i + j + ell > (8 if shadow else 5):
                    continue
                key = ("C" if shadow else "B") + str(i) + str(j) + str(ell)
                row = []
                for a, b, c in BINS:
                    left = inside(b, c, j, ell)
                    right = inside(5 - b - c, c, j, ell)
                    k = kraw(16, i, a)
                    if shadow:
                        row.append(-((-1) ** (a + b + c)) * k * (left - right))
                    else:
                        row.append(
                            16384 * int((a, b, c) == (i, j, ell)) - k * (left + right)
                        )
                rows[key] = row
    return rows


def prices(terms, rows):
    """Minimize coefficients by internal type and residue, correcting identity once."""
    cost = [0] * len(BINS)
    for tag, x in terms.items():
        if tag not in rows or type(x) is not int or (x < 0 and tag[0] != "B"):
            raise ValueError("invalid character multiplier")
        for i, v in enumerate(rows[tag]):
            cost[i] += x * v
    sign_prices = {}
    for i, (a, b, c) in enumerate(BINS):
        if i == 0:
            continue
        key = (b, c, a % 4)
        sign_prices[key] = min(sign_prices.get(key, cost[i]), cost[i])
    delta = cost[0] - sign_prices[0, 0, 0]
    return delta, [[sign_prices[b, c, r] for r in range(4)] for b, c in GROUPS]


def local_costs(prices4, offset, even, types):
    """Lower bound the residue cost for a coset with absolute phase sums (a,b)."""
    result = {}
    for a, b in types:
        if even and a != 0:
            raise ValueError("invalid phase sums or residue cost")
        candidates = []
        for u, z in zip(prices4, offset, strict=True):
            d0, d1 = abs(u[0] - u[2]), abs(u[1] - u[3])
            if even:
                v = min(32 * (u[0] + u[2]) - b * d0, 32 * (u[1] + u[3]) - b * d1)
            else:
                v = 16 * sum(u) - a * min(d0, d1) - b * max(d0, d1)
            if v % 2:
                raise ValueError("invalid phase sums or residue cost")
            candidates.append(v // 2 - z)
        result[a, b] = min(candidates)
    return result


def verify_cut(cut, rows, even, caps, choices, types):
    """One integer score per polar index. A positive sum excludes the image."""
    terms, offset, mu = cut
    if not (len(offset) == 6 and all(type(z) is int for z in offset)):
        raise ValueError("invalid offset or derivative multiplier")
    if not (len(mu) == len(caps) and all(type(z) is int and z >= 0 for z in mu)):
        raise ValueError("invalid offset or derivative multiplier")
    delta, pr = prices(terms, rows)
    low = local_costs(pr, offset, even, types)
    constant = delta + sum(n * z for n, z in zip(COUNTS, offset, strict=True))
    constant -= 256 * sum(c * m for c, m in zip(caps, mu, strict=True))
    nonzero = [(i, v) for i, v in enumerate(mu) if v]
    return [
        constant
        + 256 * min(low[t] + sum(v * d[i] for i, v in nonzero) for t, d in group)
        for group in choices
    ]


def verify_case(i, cuts, rows):
    D = MISSING[i]
    s = 12 if len(D) == 1 else 8
    w = weights(D)
    E, even, caps = options(w)
    choices = phase_options(w, E, s)
    types = {t for group in choices for t, d in group}
    todo = images(len(choices))
    for cut in cuts:
        gaps = verify_cut(cut, rows, even, caps, choices, types)
        todo = [L for L in todo if sum(gaps[x] for x in L) <= 0]
    if todo:
        raise ValueError(f"uncovered image for missing labels {D}")


def verify(cert: list) -> None:
    """Check the complete orbit cover and exclude every possible polar image."""
    if len(cert) != len(MISSING) or len(MISSING) != 10:
        raise ValueError("missing weight-five case")
    if orbits(8) != [7, 28, 336, 448, 56, 336, 448, 112] or orbits(12) != [1, 18]:
        raise ValueError("incomplete orbit decomposition")
    rows = character_rows()
    for i, cuts in enumerate(cert):
        verify_case(i, cuts, rows)
