"""Binary stabilizer exclusions by integral shadows and refined weight counts."""

from __future__ import annotations

from copy import deepcopy
from functools import lru_cache
from math import comb

from certbounds import binary_lp
from certbounds.lp_bounds import LpRows, _krawtchouk_q2_table

PROFILE = "binary_refined_shadow_v1"

# Coefficients of K_0,...,K_{d-1}, odd indicator, signed K_1,...,K_t.
# Checked below, including the right hand side and all integer slack columns.
CONGRUENCES = {
    (14, 3, 5): (1, -2, -14, -9, -59, 360, 128, 1300, -478),
    (15, 4, 5): (1, 0, -10, -24, 3, -252, 34, -22, 1350),
    (15, 7, 4): (1, -7, -3, 23, 132, -132, -90),
}


def _check_congruence(n: int, k: int, d: int) -> None:
    """Eliminate the pure, mixed-parity branch over the integer lattice."""
    size = 1 << (n-k)
    weights = CONGRUENCES[n, k, d]
    table = _krawtchouk_q2_table(2, n)
    rows = table[:d] + [[i % 2 for i in range(n+1)]]
    for j, value in enumerate(weights[d+1:], 1):
        # Signed moment = size * C_j for integer shadow multiplicity C_j.
        if value * size % (2*size):
            raise ValueError("nonzero shadow slack residue")
        rows.append([(-1)**i * x for i, x in enumerate(table[j])])

    def column(i):
        return sum(c * row[i] for c, row in zip(weights, rows, strict=True))

    rhs = weights[0] * size + weights[d] * (size//2) - column(0)
    if rhs % (2*size) == 0 or any(column(i) % (2*size) for i in range(d, n+1)):
        raise ValueError("failed mixed-parity congruence")


def _le(lp, name, row, rhs):
    lp.ub_names.append(name)
    lp.ub_rows.append(row)
    lp.ub_rhs.append(rhs)


def _split(lp, name, row, scale, cut):
    """Split a quantity row.A / scale known to be an integer."""
    left = deepcopy(lp)
    _le(left, name + "_low", row, scale * cut)
    _le(lp, name + "_high", [-x for x in row], -scale * (cut+1))
    return [left, lp]


def _refine(base: LpRows, w: int) -> tuple[LpRows, list[int]]:
    """Condition on a minimum stabilizer word u of even weight w.

    A variable counts unordered pairs {v,v+u}. Index by outside weight a,
    matching nonzeros b and differing nonzeros c inside the support of u.
    """
    n, h, size = base.n, base.n-w, 1 << (base.n-base.k)
    bins = [(a, b, c) for a in range(h+1) for c in range(0, w+1, 2)
            for b in range((w-c)//2+1)
            if a+b+c == 0 or a+b+c >= w]

    def lift(row):
        return [row[a+b+c] + row[a+w-b] for a, b, c in bins]

    lp = LpRows(base.q, n, base.z, base.eq_names.copy(), list(map(lift, base.eq_rows)),
                base.eq_rhs.copy(), base.ub_names.copy(), list(map(lift, base.ub_rows)),
                base.ub_rhs.copy(), k=base.k, profile=base.profile, variables=len(bins))
    if w == 4:
        # With minimum normalizer weight four, each weight-four sum has
        # at most three partitions into two disjoint labeled pairs.
        k3 = _krawtchouk_q2_table(2, n)[3]
        _le(lp, "triple_collisions", lift([(-1)**i * v - size * int(i == 4)
                                         for i, v in enumerate(k3)]), n*size)

    @lru_cache(None)
    def inside(b, c, j, l):
        # [y^j z^l] (1+y+2z)^(w-b-c) (1+y-2z)^b (1-y)^c
        if l > w-c:
            return 0
        return (2**l * sum((-1)**s * comb(b, s) * comb(w-b-c, l-s)
                           for s in range(min(b, l)+1))
                * sum((-1)**s * comb(c, s) * comb(w-c-l, j-s)
                      for s in range(min(c, j)+1)))

    outside = _krawtchouk_q2_table(2, h)
    for i in range(h+1):
        for j in range(w+1):
            for l in range(0, w-j+1, 2):
                # Both the normalizer and its parity translate commute with u.
                row, shadow = [], []
                for a, b, c in bins:
                    b2 = w-b-c
                    coeff = outside[i][a] * (inside(b, c, j, l) + inside(b2, c, j, l))
                    count = int(a == i and c == l) * (int(b == j) + int(b2 == j))
                    row.append(size * count - coeff)
                    shadow.append(-(-1)**(a+b+c) * coeff)
                _le(lp, f"normalizer_{i}_{j}_{l}", row, 0)
                _le(lp, f"shadow_{i}_{j}_{l}", shadow, 0)
    first = _krawtchouk_q2_table(2, n)[1]
    return lp, lift([(-1)**i * v for i, v in enumerate(first)])


def _length_sixteen(cases: list[LpRows]) -> list[LpRows]:
    """Force a forbidden spectrum in each pure branch. See the Fourier proof."""
    even, mixed = cases[1], cases[3]
    # With support {0,10,12,16}, B_4 = 900 is impossible by the quadratic
    # weight test on the full words. Check all integer alternatives by LP.
    outside = [-int(i not in (0, 10, 12, 16)) for i in range(17)]
    other = deepcopy(even)
    _le(other, "outside_even", outside, -1)
    k4 = _krawtchouk_q2_table(2, 16)[4]
    low = deepcopy(even)
    _le(low, "few_fours", k4, 899*256)
    _le(even, "many_fours", [-x for x in k4], -901*256)

    # The mixed spectrum forces a single in the parity-translated syndrome
    # of any single. Hence at least one shadow word of weight one or two.
    table = _krawtchouk_q2_table(2, 16)
    _le(mixed, "outside_mixed_or_near_shadow",
        [-256 * int(i not in (0, 10, 11, 12, 15, 16))
         - (-1)**i * (table[1][i] + table[2][i]) for i in range(17)], -256)
    return [cases[0], cases[2], other, low, even, mixed]


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    cases = binary_lp.build_cases(n, k, d)
    if (n, k, d) == (16, 8, 4):
        return _length_sixteen(cases)
    if (n, k, d) not in CONGRUENCES:
        raise ValueError("unsupported refined parameters")
    _check_congruence(n, k, d)
    if d == 4:
        return cases[:3]

    # Even impure, then even pure. A_6 cannot straddle consecutive integers.
    result = [cases[0]]
    if n == 14:
        result.extend(_split(cases[1], "sixes", [int(i == 6) for i in range(n+1)], 1, 3))
    else:
        result.append(cases[1])

    # Mixed impure. Exhaust the four possible minimum weights.
    for w in range(1, 5):
        lp = deepcopy(cases[2])
        if w in (1, 3):
            _le(lp, "present", [-int(i == w) for i in range(n+1)], -1)
        else:
            lp, raw = _refine(lp, w)
        if w == 4 and n == 14:
            result.extend(_split(lp, "shadow_singletons", raw, 1 << (n-k), 0))
        else:
            result.append(lp)
    return result
