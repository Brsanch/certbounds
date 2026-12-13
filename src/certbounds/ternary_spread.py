"""Ternary partial spread bounds including impure codes. See docs/design/ternary_spread.md."""

from certbounds.lp_bounds import GENERAL_PROFILE, LpRows

PROFILE = "ternary_partial_spread_v1"
TARGETS = ((29, 24, 3), (30, 23, 4))


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) not in TARGETS:
        raise ValueError("unsupported ternary partial spread parameters")
    pivots = d - 3
    lines = n - pivots
    dim = n - k - 2 * pivots
    # Variables are a unit and the numbers of hyperplanes with j whole lines.
    points = (3 ** (dim - 1) - 1) // 2
    max_whole = (points - lines) // 3
    pure = LpRows(
        q=3, n=n, k=k, z=d-1, profile=GENERAL_PROFILE, variables=max_whole + 2,
        eq_names=["unit", "hyperplanes", "incidences"],
        eq_rows=[[1] + [0] * (max_whole + 1), [0] + [1] * (max_whole + 1),
                 [0, *range(max_whole + 1)]],
        eq_rhs=[1, (3**dim - 1) // 2, lines * ((3 ** (dim - 2) - 1) // 2)],
        ub_names=[], ub_rows=[], ub_rhs=[],
    )
    # Variables are a unit, number of disjoint small stabilizers, remaining lines.
    # After removing their supports and the pivots the quotient has dimension
    # at most dim - 1 and at least zero, so their number cannot exceed dim.
    impure = LpRows(
        q=3, n=n, k=k, z=d-1, profile=GENERAL_PROFILE, variables=3,
        eq_names=["unit"], eq_rows=[[1, 0, 0]], eq_rhs=[1],
        ub_names=["disjoint", "coverage", "packing"],
        ub_rows=[[0, 1, 0], [0, 1-d, -1], [0, 0, 8]],
        ub_rhs=[dim, -lines, 3 ** (dim - 1) - 1],
    )
    return [pure, impure]
