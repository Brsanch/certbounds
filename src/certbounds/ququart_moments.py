"""Binary alternating forms on projective GRS checks over GF(16)."""

from collections import Counter
from itertools import combinations

_PAIRS = tuple(combinations(range(4), 2))


def _wedge(x: int, y: int) -> list[int]:
    """Coefficients of B(x,y) in the six upper-triangle entries of B."""
    return [(((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1 for i, j in _PAIRS]


def _kernel(t: int, points: tuple[int | None, ...]) -> list[int]:
    """Generate all assignments of alternating forms whose pullbacks sum to zero."""
    # Import here because the stabilizer validator itself uses the profile registry.
    from certbounds.stabilizer import FiniteField, rref_fp

    field = FiniteField(2, 4, (1, 1, 0, 0, 1))
    # Each monomial X^j Y^(t-1-j) is multiplied by each binary basis element.
    # None denotes (1,0), where only X^(t-1) is nonzero.
    words = []
    for j in range(t):
        values = [int(j == t - 1) if x is None else field.pow(x, j) for x in points]
        for scalar in (1, 2, 4, 8):
            words.append([field.mul(scalar, y) for y in values])

    equations = [
        [bit for x, y in zip(u, v, strict=True) for bit in _wedge(x, y)]
        for u, v in combinations(words, 2)
    ]
    reduced, pivots = rref_fp(equations, 2)
    free = sorted(set(range(6 * len(points))) - set(pivots))
    if len(free) != 16:
        raise ValueError("unexpected GRS alternating kernel dimension")

    # Set each free bit in turn, then take the span. Six consecutive bits
    # encode the alternating matrix on one site.
    assignments = [0]
    for j in free:
        vec = (1 << j) | sum(row[j] << i for row, i in zip(reduced, pivots, strict=True))
        assignments += [x ^ vec for x in assignments]
    return assignments


def _nonsingular() -> set[int]:
    """Identify invertible alternating forms by checking for nonzero radical vectors."""
    good = set(range(64))
    for x in range(1, 16):
        columns = [sum(bit << i for i, bit in enumerate(_wedge(x, y))) for y in (1, 2, 4, 8)]
        good = {b for b in good if any((b & c).bit_count() % 2 for c in columns)}
    if len(good) != 28:
        raise ValueError("unexpected number of nonsingular alternating forms")
    return good


def _supports(t: int, points: tuple[int | None, ...], good: set[int]) -> Counter[int]:
    """Allow a zero form exactly at a deleted site. Reject every other singular form."""
    counts: Counter[int] = Counter()
    assignments = _kernel(t, points)
    if len(assignments) != 65_536 or len(set(assignments)) != 65_536:
        raise ValueError("incomplete GRS alternating kernel")
    for assignment in assignments:
        weight = 0
        for i in range(len(points)):
            form = assignment >> (6 * i) & 63
            if form:
                if form not in good:
                    break
                weight += 1
        else:
            counts[weight] += 1
    return counts


def check_moments() -> None:
    """Exclude t=5 at lengths 13, 14 and 17 and t=4 at length 14."""
    good = _nonsingular()
    # Every five-row candidate extends by zero forms to the full line.
    if _supports(5, (*range(16), None), good) != {0: 1, 16: 170}:
        raise ValueError("unexpected five-row GRS support distribution")
    # A projectivity sends the three deleted sites to infinity, 0 and 1.
    if _supports(4, tuple(range(2, 16)), good) != {0: 1, 11: 200, 12: 150, 13: 360}:
        raise ValueError("unexpected four-row GRS support distribution")
