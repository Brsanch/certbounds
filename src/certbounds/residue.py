"""Four-site uniformity forces a weight of residue two. See docs/design/residue.md."""

from certbounds import binary_lp
from certbounds.lp_bounds import LpRows

PROFILE = "binary_residue_v1"
TARGETS = ((27, 15, 5), (28, 14, 6))


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) not in TARGETS:
        raise ValueError("unsupported binary residue parameters")
    cases = binary_lp.build_cases(n, k, d)
    if len(cases) != 4 or d < 5:
        raise ValueError("expected four parity and purity cases at distance at least five")
    for case in cases:
        if "pure" in case.eq_names:
            # On each of four two-site fibers sum binom(weight,2). Their
            # mixed difference equals |S|/16, which is nonzero modulo 3.
            case.ub_names.append("weight_two_mod_three")
            case.ub_rows.append([-int(j % 3 == 2) for j in range(n+1)])
            case.ub_rhs.append(-1)
    return cases
