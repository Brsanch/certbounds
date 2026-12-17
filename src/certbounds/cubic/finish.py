"""Check all remaining discrete alternatives from the cubic reductions."""

from fractions import Fraction as F

from .common import pair_cap, shortening, small_forms
from .duals import require
from .seventeen import rank17
from .twelve import finish as twelve25


def _fourteen25() -> list:
    size = 1 << 14
    even = [(w, r, cap) for w, r, cap, _ in small_forms(14) if 5 * size // 8 < size - 2 * w < size]
    require(even == [(size // 8, 3, size // 4)] and pair_cap(3) == 4, "even first moment")
    half = size // 2
    mixed = [form for form in small_forms(13) if half - 2 * form[0] > 9 * half // 16]
    require([r for w, r, *_ in mixed] == [0, 3, 5], "mixed bias")
    weight, _, special, ordinary = mixed[-1]
    require(
        all(x % (half // 8) == 0 for x in (half - 2 * weight, special, ordinary)), "Walsh lattice"
    )
    for t in range(7):
        require(pair_cap(2 * t + 2) <= 3 * (1 << t), "quadratic first moment")
    return [even, mixed]


def _fourteen26() -> list:
    size = 1 << 14
    trials = []
    for w, r, special, ordinary in small_forms(14):
        if w > 3836:
            continue
        for c1 in (0, 1):
            upper = (size - 2 * w) * c1
            if w:
                upper += special + (pair_cap(r) - c1 - 1) * ordinary
            lower = max(4 * w + 15616 + F(25728 * c1, 17), F(68 * w - 58624 + 37504 * c1, 5))
            require(upper < lower, "mixed first moment")
            trials.append((w, r, c1, upper, lower.numerator, lower.denominator))
    return [shortening(), trials]


def _twelve26() -> list:
    trials = []
    for w, r, special, ordinary in small_forms(12):
        if not w or 4096 - 2 * w < 2144:
            continue
        upper = special + (pair_cap(r) - 1) * ordinary
        lower = 10880 if 4096 - 2 * w == 2304 else F(32448, 5)
        require(upper < lower, "translated first moment")
        trials.append((w, r, upper))
    return trials


def replay(n: int, k: int) -> list:
    if n - k == 17:
        return rank17(n)
    return {
        (25, 11): _fourteen25,
        (25, 13): twelve25,
        (26, 12): _fourteen26,
        (26, 14): _twelve26,
    }[n, k]()
