"""Pair capacities for the shadow of a binary self-dual stabilizer."""

from math import comb

from certbounds.lp_bounds import LpRows, _krawtchouk_q2_table, build_general_rows

PROFILE = "binary_shadow_pairs_v1"
TARGETS = ((19, 0, 8),)


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) not in TARGETS:
        raise ValueError("unsupported self-dual shadow packing parameters")
    rows = build_general_rows(2, n, k, d)
    table = _krawtchouk_q2_table(2, n)
    # Each pair of sites with a symbol prescribed at its first site
    # occurs in at most one weight-five shadow word. A weight-three
    # shadow word forbids any pair meeting its support.
    capacity = 3 * comb(n, 2)
    blocked = capacity - 3 * comb(n-3, 2)
    rows.ub_names.append("shadow_pair_capacity")
    rows.ub_rows.append([
        (-1)**i * (capacity * table[1][i] + blocked * table[3][i] + 10 * table[5][i])
        for i in range(n+1)
    ])
    rows.ub_rhs.append(capacity * (1 << n))
    return [rows]
