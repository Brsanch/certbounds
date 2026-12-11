"""Exact Farkas cases for binary additive stabilizers, including degeneracy."""

from __future__ import annotations

import hashlib
import json
from typing import Sequence

from certbounds.lp_bounds import LpRows, _krawtchouk_q2_table, build_general_rows, rows_sha256, verify_farkas

PROFILE = "binary_stabilizer_cases_v1"


def _pure_rows(rows: LpRows) -> None:
    n, m, d = rows.n, rows.n - rows.k, rows.z + 1
    # The syndrome columns of all 3n single errors are distinct and nonzero.
    # Their Gram sum vanishes by commutation, so the h unused nonzero columns
    # span a self-orthogonal row code of dimension at most floor(h/2).
    holes = (1 << m) - 1 - 3 * n
    if d >= 3 and 0 <= holes < 2 * m:
        # Every nonzero functional killing the holes is 1 on 2^(m-1)
        # used columns, twice the weight of its corresponding stabilizer.
        rows.ub_names.append("hole_annihilator")
        rows.ub_rows.append([-int(i == 1 << (m - 2)) for i in range(n + 1)])
        rows.ub_rhs.append(1 - (1 << (m - holes // 2)))

    if d >= 5:
        # The parity coset has pairwise distance >= 5. A singleton
        # excludes all triples. Otherwise each site-symbol pair occurs
        # in at most one triple, giving C_3 + n C_1 <= n.
        table = _krawtchouk_q2_table(2, n)
        rows.ub_names.append("shadow_triples")
        rows.ub_rows.append([(-1)**i * (table[3][i] + n * table[1][i])
                             for i in range(n + 1)])
        rows.ub_rhs.append(n << m)

    if d >= 4 and (1 << (m - 2)) == 1 + 3 * (n - 1):
        # Modulo any site's two syndrome columns, singles on the remaining
        # sites exhaust the nonzero quotient. Each non-full word misses some
        # site, so its functional descends to such a quotient.
        delta = 1 << (m - 4)
        rows.eq_names.append("perfect_quotient")
        rows.eq_rows.append([int(i not in (0, delta, n)) for i in range(n + 1)])
        rows.eq_rhs.append(0)
        # The full words are ternary with pairwise distance >= delta.
        if delta <= n and 3 * delta > 2 * n:
            rows.ub_names.append("ternary_plotkin")
            rows.ub_rows.append([0] * n + [3 * delta - 2 * n])
            rows.ub_rhs.append(3 * delta)


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    """The profile fixes every split. Artifacts cannot select or omit leaves."""
    if (any(type(v) is not int for v in (n, k, d)) or not 4 <= n <= 30
            or not 0 <= k <= n - 4 or not 3 <= d <= n - k + 1):
        raise ValueError("unsupported binary stabilizer parameters")
    cases = []
    if k == 0:
        # A sum of shadow counts with integer coefficients is integral.
        # These constants choose where to split, never a claimed value.
        coeff, cut = ((220, 55, 10, 1), 343) if n == 25 else ((6, 1), 9)
        table = _krawtchouk_q2_table(2, n)
        row = [(-1)**i * sum(c * table[2*j+1][i] for j, c in enumerate(coeff))
               for i in range(n + 1)]
        for sign in (1, -1):
            lp = build_general_rows(2, n, k, d)
            lp.ub_names.append("integer_shadow_split")
            lp.ub_rows.append([sign * x for x in row])
            lp.ub_rhs.append((cut if sign == 1 else -cut - 1) * (1 << n))
            cases.append(lp)
        return cases

    for odd in (0, 1 << (n - k - 1)):
        for pure in (False, True):
            lp = build_general_rows(2, n, k, d)
            lp.eq_names.append("weight_parity")
            lp.eq_rows.append([j % 2 for j in range(n + 1)])
            lp.eq_rhs.append(odd)
            low = [int(0 < j < d) for j in range(n + 1)]
            if pure:
                lp.eq_names.append("pure")
                lp.eq_rows.append(low)
                lp.eq_rhs.append(0)
                _pure_rows(lp)
            else:
                lp.ub_names.append("impure")
                lp.ub_rows.append([-v for v in low])
                lp.ub_rhs.append(-1)
            cases.append(lp)
    return cases


def cases_sha256(cases: Sequence[LpRows], profile: str = PROFILE) -> str:
    data = [profile, *map(rows_sha256, cases)]
    return "sha256:" + hashlib.sha256(json.dumps(data, separators=(",", ":")).encode()).hexdigest()


def verify_cases(cases: Sequence[LpRows], y_eq: Sequence[int], y_ub: Sequence[int]) -> tuple[bool, str]:
    e = u = 0
    for i, rows in enumerate(cases):
        a, b = e + len(rows.eq_rows), u + len(rows.ub_rows)
        ok, reason = verify_farkas(rows, y_eq[e:a], y_ub[u:b])
        if not ok:
            return False, f"case {i} failed ({reason})"
        e, u = a, b
    if not cases or e != len(y_eq) or u != len(y_ub):
        return False, "wrong number of case multipliers"
    return True, "all binary stabilizer cases excluded"
