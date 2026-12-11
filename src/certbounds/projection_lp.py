"""Ternary additive MDS exclusions by small projection fibers and exact LP."""

from __future__ import annotations

from itertools import combinations, permutations, product

from certbounds.lp_bounds import LpRows, build_general_rows

PROFILE = "ternary_mds_projection_v1"
Matrix = tuple[int, int, int, int]
IDENTITY = (1, 0, 0, 1)
SIGNS = (1, 1, 1, 1, -1, -1, -1, -1)


def _det(a: Matrix) -> int:
    return (a[0]*a[3] - a[1]*a[2]) % 3


def _diff(a: Matrix, b: Matrix) -> Matrix:
    return (a[0]-b[0], a[1]-b[1], a[2]-b[2], a[3]-b[3])


def _frames():
    """Every unordered set of eight GL(2,3) maps with invertible differences."""
    def extend(prefix, remaining):
        needed = 8-len(prefix)
        if not needed:
            yield prefix
            return
        for i, a in enumerate(remaining):
            if len(remaining)-i < needed:
                break
            tail = [b for b in remaining[i+1:] if _det(_diff(a, b))]
            yield from extend(prefix+(a,), tail)

    yield from extend((), [a for a in product(range(3), repeat=4) if _det(a)])


def _oriented_frames():
    """Fix the first map by changing the basis of the outside label space."""
    for maps in _frames():
        if IDENTITY not in maps:
            continue
        # All possible sign counts are 1, 4, 7. The sum of the eight
        # matrices is zero (pointwise, all nonzero output vectors occur).
        # A singleton sign would force its invertible matrix to vanish.
        for plus in combinations([a for a in maps if a != IDENTITY], 3):
            minus = tuple(a for a in maps if a != IDENTITY and a not in plus)
            frame = (IDENTITY, *plus, *minus)
            pairs = tuple(zip(SIGNS, frame, strict=True))
            if any(sum(e*a[j] for e, a in pairs) % 3 for j in range(4)):
                continue
            if sum(e*_det(a) for e, a in pairs) % 3:
                yield frame


def _compatible(t, u) -> bool:
    # The two outside sites are disjoint. Their inside lifts must commute.
    if any(sum(e*(a[i]*b[j+2] - a[i+2]*b[j])
               for e, a, b in zip(SIGNS, t, u, strict=True)) % 3
           for i in (0, 1) for j in (0, 1)):
        return False

    def image(a, v):
        x, y = v
        return (a[0]*x + a[1]*y) % 3, (a[2]*x + a[3]*y) % 3

    # For two occupied outside sites, three inside zeros are forbidden.
    vectors = list(product(range(3), repeat=2))[1:]
    for x in vectors:
        for y in vectors:
            counts = [0]*9
            for a, b in zip(t, u, strict=True):
                r, s = image(a, x)
                v, w = image(b, y)
                i = 3*((r+v) % 3) + (s+w) % 3
                counts[i] += 1
                if counts[i] > 2:
                    return False
    return True


def _check_three_sites() -> tuple[int, ...]:
    """A first outside site requires two distinct compatible partners."""
    first = list(_oriented_frames())
    others = [(IDENTITY, *plus, *minus) for f in first
              for plus in permutations(f[1:4]) for minus in permutations(f[4:])]
    counts = tuple(sum(_compatible(t, u) for u in others) for t in first)
    if not counts or any(c >= 2 for c in counts):
        raise ValueError("ternary projection obstruction failed")
    return counts


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if (any(type(x) is not int for x in (n, k, d))
            or (n, k, d) not in ((11, 3, 5), (11, 5, 4))):
        raise ValueError("unsupported ternary projection parameters")
    impure = build_general_rows(3, n, k, d)
    impure.ub_names.append("impure")
    impure.ub_rows.append([-int(0 < j < d) for j in range(n+1)])
    impure.ub_rhs.append(-2)  # v and -v
    if k == 3:
        _check_three_sites()
        return [impure]

    # For k=5 the array has strength three, so every nonzero word
    # has at most two zeros. A two-site fiber forces a word with one zero.
    pure = build_general_rows(3, n, k, d)
    pure.eq_names.append("projection_injective")
    pure.eq_rows.append([int(0 < j < 9) for j in range(n+1)])
    pure.eq_rhs.append(0)
    pure.ub_names.append("odd_fiber")
    pure.ub_rows.append([-int(j == 10) for j in range(n+1)])
    pure.ub_rhs.append(-1)
    return [impure, pure]
