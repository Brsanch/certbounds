"""Larger cubic weights and third moments for check rank seventeen."""

from fractions import Fraction as F
from math import comb, prod

from .common import small_forms
from .duals import kraw, require

_SIZE = 1 << 17


def _projection_parity() -> list:
    """Induct on g_h in the zero-site generating function, for either parity."""
    diagonal = []
    for e in (0, 1):
        powers = []
        for i in range(7):
            for h in range(i):
                # [z^i] (1+z)^e z^h (2+z)^h
                coeff = sum(
                    comb(h, i - h - j) << (2 * h - i + j)
                    for j in range(e + 1)
                    if 0 <= i - h - j <= h
                )
                require((coeff << powers[h]) % (1 << (18 - 2 * i)) == 0, "earlier term")
            powers.append(max(0, 17 - 2 * i - i))
        require(powers[6] + 6 > 17 - 2 * 6 and comb(26, 6) % 2 == 0, "full projections")
        diagonal.append(powers)
    return diagonal


def _hyperplane(n: int) -> tuple[int, int]:
    if n == 26:
        roots = (15, 19, 23)
        coeff = (96, -12, 0, 3)
        counts = {7: 2, 11: 26}
        lower = (_SIZE // 4) * (96 - 3 * 12)
    else:
        roots = (16, 20, 24)
        coeff = (87, -9, 3, 3)
        counts = {0: 1, 4: 1, 8: 9, 12: 120}
        lower = (_SIZE // 2) * (87 - 4 * 9)
    upper = 0
    for i in range(n + 1):
        p = 32 * prod(r - i for r in roots)
        require(p == sum(x * kraw(n, j, i) for j, x in enumerate(coeff)), "hyperplane moments")
        if i in counts:
            upper += p * counts[i]
        elif i % 4 == roots[0] % 4 and i >= 4:
            require(p <= 0, "zero set weight")
    require(upper < lower, "affine zero hyperplane")
    return lower, upper


def _restriction(bits: int, v: F, limit: int) -> list:
    """Bound effective bits or the normalized absolute Walsh sum."""
    require(2 * v * (1 - v) < F(7, 16) * (1 - F(1, 32)), "large derivatives")
    w = 16 * v - 3
    require(w < 5 and 2 * w * (1 - w / 10) < 3 * (1 - F(1, 16)), "sixteen slices")
    require(4 + 1 + 3 <= limit, "four-bit derivative")
    w = 4 * v - F(1, 2)
    # One zero slice leaves two nonzero quadratics below w-1/4 each.
    t = max(t for t in range(1, (bits - 3) // 2 + 1) if F(1, 2) - F(1, 2 ** (t + 1)) < w - F(1, 4))
    norm = 1 + 2 * (1 << t) + (1 << (2 * t))
    require(norm <= (9 if bits == 16 else 25), "quadratic slice norm")

    # No zero slice. Enumerate the minimum and the number of *other*
    # slices of relative weight >= 1/4, then bound the new coordinates.
    require(w < F(3, 4), "smallest slice")
    trials = []
    for weight, r, *_ in small_forms(bits - 3):
        if weight == 0:
            continue
        minimum = F(weight, 1 << (bits - 3))
        for heavy in range(3):
            if (3 - heavy) * minimum + F(heavy, 4) >= w:
                continue
            extra = 0
            if heavy:
                cap = w - (3 - heavy) * minimum - F(heavy - 1, 4)
                s = next(j for j in range(bits) if 1 - 2 * cap >= F(1, 2 ** (j + 1)))
                extra = 2 * s * heavy
            require(3 + r + extra <= limit, "conditional bias")
            trials.append((weight, r, heavy, extra))
    require(bool(trials), "minimum slice trials")
    return [norm, trials]


def rank17(n: int) -> list:
    if n == 28:
        cases = [r for w, r, *_ in small_forms(17) if _SIZE - 2 * w >= 72448]
        require(max(cases) <= 7 and (1 << 7) * _SIZE**2 < 3542016**2, "third moment")
        return cases

    if n == 26:
        bounds = _restriction(16, F(265, 1000), 8)
        require(2 * max(bounds[0], 1 << 4) < 40, "odd third moment")
        return [_projection_parity(), _hyperplane(n), bounds]

    require(n == 27, "rank seventeen length")
    half = _SIZE // 2
    mixed = [r for w, r, *_ in small_forms(16) if 100 * (half - 2 * w) > 59 * half]
    require(max(mixed) <= 5 and 4 * (1 << 5) < 36**2, "mixed third moment")
    bounds = _restriction(17, F(293, 1000), 10)
    four = [r for w, r, *_ in small_forms(17) if 100 * (_SIZE - 2 * w) > 55 * _SIZE]
    pairs4 = comb(4, 2) * ((n - 4) * 3 + 2 * 4)
    pairs6 = comb(6, 3)
    require(max(four) <= 7 and 128 + 2 * (pairs4 + 3 * pairs6) < 35**2, "weight four")
    require(1024 + 2 * 3 * pairs6 < 35**2, "ten bits")
    require(3 * pairs6 < (35 - bounds[0]) ** 2, "absolute Walsh sum")
    return [mixed, _hyperplane(n), bounds, four, pairs4, pairs6]
