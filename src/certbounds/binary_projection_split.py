"""Full-projection parity and split character rows for binary [[23,9,d>=6]].

See docs/design/binary_projection_split.md for the parity argument and the
character calculation. Neither the case split nor the rows depend on the dual.
"""

from functools import cache
from math import comb

from certbounds.lp_bounds import GENERAL_PROFILE, LpRows, _krawtchouk_q2_table

PROFILE = "binary_projection_split_v1"
PARAMETERS = (23, 9, 6)

# Binomial coefficients of 256 * C((t-e)/2, 5) for e = 0, 1.
_PARITY_ROWS = ((0, 7, -14, 18, -16, 8), (-63, 63, -56, 42, -24, 8))


def check_parity(n: int, m: int, j: int) -> None:
    """Check that U_j / 2^(m-2j) is even for either zero-count parity."""
    for e in (0, 1):
        row = _PARITY_ROWS[e]
        if len(row) != j + 1 or row[j] != 8 or 8 * (1 << (m - 2 * j + 1)) != 256:
            raise ValueError("invalid projection parity normalization")
        for t in range(e, n + 1, 2):
            value = sum(c * comb(t, i) for i, c in enumerate(row))
            if value != 256 * comb((t - e) // 2, j):
                raise ValueError("invalid projection parity identity")
        # Each U_i is divisible by 2^(m-2i) by counting projection fibers.
        if any(c * (1 << (m - 2 * i)) % 256 for i, c in enumerate(row[:j])):
            raise ValueError("invalid projection parity divisibility")


def forced_weights(n: int, k: int, d: int) -> tuple[int, ...]:
    """Return every nonconstant odd coefficient of the incidence congruence."""
    if any(type(v) is not int for v in (n, k, d)) or (n, k, d) != PARAMETERS:
        raise ValueError(f"{PROFILE} requires (n, k, d_target) = {PARAMETERS}")
    j = d - 1
    # Full j-site projections occur an even number of times. At d > j the
    # incidence sum over short stabilizers is therefore even, including A_0.
    if not 2 * j <= n - k < 3 * j or comb(n, j) % 2 != 1:
        raise ValueError("full-projection parity does not force a positive weight")
    check_parity(n, n - k, j)
    return tuple(i for i in range(1, j + 1) if comb(n - i, j - i) % 2)


def split_case(n: int, k: int, d: int, w: int, *, extra_shadow: bool = False) -> LpRows:
    """Pair by a word of weight w, optionally retaining shadow terms at d."""
    # An unordered pair {s,s+h}, with wt(h)=w. The smaller Z count is b.
    # Even c expresses commutation. No weight is assumed minimal.
    pairs = [(a, b, c) for a in range(n - w + 1)
             for c in range(0, w + 1, 2) for b in range((w - c) // 2 + 1)]
    rows = LpRows(2, n, d - 1, ["identity_pair"], [[1] + [0] * (len(pairs) - 1)], [1],
                  [], [], [], k=k, profile=GENERAL_PROFILE, variables=len(pairs))
    size = 1 << (n - k)
    outside = _krawtchouk_q2_table(2, n - w)

    @cache
    def inside(b: int, c: int, j: int, ell: int) -> int:
        # Pick the ell X/Y sites first. On the remaining sites select j Zs.
        if ell > w - c:
            return 0
        xy = sum((-1)**r * comb(b, r) * comb(w - b - c, ell - r) for r in range(ell + 1))
        z = sum((-1)**r * comb(c, r) * comb(w - c - ell, j - r) for r in range(j + 1))
        return (1 << ell) * xy * z

    # Below d the normalizer equals the stabilizer. Shadow counts are
    # nonnegative even at d, where the two spaces need no longer agree.
    limit = d - 1 + int(extra_shadow)
    for i in range(limit + 1):
        for j in range(min(w, limit - i) + 1):
            for ell in range(min(w - j, limit - i - j) + 1):
                normalizer, shadow = [], []
                for a, b, c in pairs:
                    b2 = w - b - c
                    f = outside[i][a] * inside(b, c, j, ell)
                    g = outside[i][a] * inside(b2, c, j, ell)
                    count = int(a == i and c == ell) * (int(b == j) + int(b2 == j))
                    normalizer.append(size * count - f - g)
                    # For odd w the partner's weight has opposite parity.
                    shadow.append(-(-1)**(a + b + c) * (f + (-1)**w * g))
                if i + j + ell < d:
                    rows.eq_names.append(f"B_{i}_{j}_{ell}")
                    rows.eq_rows.append(normalizer)
                    rows.eq_rhs.append(0)
                rows.ub_names.append(f"C_{i}_{j}_{ell}")
                rows.ub_rows.append(shadow)
                rows.ub_rhs.append(0)
    return rows


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    """Cover each possible short word forced by the five-site parity sum."""
    return [split_case(n, k, d, w) for w in forced_weights(n, k, d)]
