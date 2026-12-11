"""Exact seven-dimensional hyperplane sections for pure [[13,5,4]]_2."""

from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from operator import xor

from certbounds import binary_lp
from certbounds.lp_bounds import LpRows, _krawtchouk_q2_table

PROFILE = "binary_sections_v1"

# The first three lines are independent. The fourth meets their span
# in 1+4+16, and a second point is the last basis vector of the section.
BASE = ((1, 2, 3), (4, 8, 12), (16, 32, 48), (21, 64, 85))


def _symmetries():
    """Invertible linear substitutions stabilizing BASE as an unordered set."""
    for first in permutations((1, 4, 16)):
        for second in product((2, 3), repeat=3):
            for last in (64, 85):
                basis = [x for a, b in zip(first, second) for x in (a, a*b)] + [last]
                yield [reduce(xor, (v for i, v in enumerate(basis) if x >> i & 1), 0)
                       for x in range(128)]


def _available(lines):
    used = [x for line in lines for x in line]
    forbidden = {x ^ y for x in used for y in used}
    return [x for x in range(1, 128) if x not in forbidden]


def _sections(lines, symmetries, last=()):
    """Order the extra lines lexicographically, pruning by prefix stabilizers."""
    points = _available(lines)
    if len(lines) >= 5:
        yield lines, points, symmetries
    if len(lines) == 8:
        return
    for a, b in combinations(points, 2):
        c = a ^ b
        line = a, b, c
        if c <= b or c not in points or line <= last:
            continue
        fixed = []
        for f in symmetries:
            image = tuple(sorted((f[a], f[b], f[c])))
            if image < line:
                break
            if image == line:
                fixed.append(f)
        else:
            yield from _sections(lines + (line,), fixed, line)


def _singles(points, used, needed, total=0):
    """Choose the singleton intersections, enforcing their zero sum."""
    if needed == 1:
        if total in points:
            yield (total,)
        return
    for i, x in enumerate(points):
        if len(points)-i < needed:
            break
        tail = [y for y in points[i+1:] if x ^ y not in used]
        for rest in _singles(tail, used | {x}, needed-1, total ^ x):
            yield (x, *rest)


@lru_cache(maxsize=16384)
def _wedge(a, b):
    """Upper triangle of ab^T + ba^T as a 21-bit word."""
    return sum((((a >> i & 1)*(b >> j & 1)) ^ ((a >> j & 1)*(b >> i & 1))) << k
               for k, (i, j) in enumerate(combinations(range(7), 2)))


def _possible_lift(lines, singles):
    # The first outside point on the first crossing line fixes the
    # eighth basis vector. A later outside pair is y and y+p in this chart.
    used = {x for line in lines for x in line} | set(singles)
    available = set(range(1, 128)) - used
    pivot = singles[0]
    choices = {p: [y for y in available if y < (y ^ p) and y ^ p in available
                   and y ^ pivot in available and y ^ pivot ^ p in available]
               for p in singles[1:]}
    order = sorted(choices, key=lambda p: len(choices[p]))
    # After the current choice, the possible remaining wedge sums lie
    # in the span of the following columns, even ignoring independence.
    basis, suffix = {}, {}
    for p in reversed(order):
        suffix[p] = basis.copy()
        for i in range(7):
            word = _wedge(p, 1 << i)
            while word:
                top = word.bit_length()
                if top not in basis:
                    basis[top] = word
                    break
                word ^= basis[top]

    def extend(index, domains, target):
        if index == len(order):
            return target == 0
        p = order[index]
        span = suffix[p]
        for a in domains[p]:
            residual = target ^ _wedge(p, a)
            word = residual
            while word and word.bit_length() in span:
                word ^= span[word.bit_length()]
            if word:
                continue
            next_domains = {}
            for q in order[index+1:]:
                # Every outside sum must avoid zero and every inside point.
                allowed = [b for b in domains[q] if a ^ b in available
                           and a ^ b ^ p in available and a ^ b ^ q in available
                           and a ^ b ^ p ^ q in available]
                if not allowed:
                    break
                next_domains[q] = allowed
            else:
                if extend(index+1, next_domains, residual):
                    return True
        return False

    return extend(0, choices, reduce(xor, (_wedge(a, b) for a, b, _ in lines)))


@lru_cache(maxsize=1)
def check_sections() -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Eliminate rank-seven sections with five or more whole lines."""
    counts, lifts = [0]*3, [0]*3
    for lines, points, group in _sections(BASE, list(_symmetries())):
        h = len(lines)
        if h == 8:
            raise ValueError("eight lines survived")
        counts[h-5] += 1
        used = {x for line in lines for x in line}
        for singles in _singles(points, used, 13-h):
            if any(tuple(sorted(f[x] for x in singles)) < singles for f in group):
                continue
            lifts[h-5] += 1
            if _possible_lift(lines, singles):
                raise ValueError("section lift survived")
    return tuple(counts), tuple(lifts)


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if (any(type(x) is not int for x in (n, k, d)) or (n, k, d) != (13, 5, 4)):
        raise ValueError("unsupported binary section parameters")
    check_sections()
    base = binary_lp.build_cases(n, k, d)
    cases = base[:3]
    table = _krawtchouk_q2_table(2, n)
    # A hyperplane contains at most five lines. If five, their span has
    # dimension six, and all three hyperplanes on that span have those five.
    for singleton in (0, 1):
        for sign, rhs in ((1, 42), (-1, -45)):
            lp = binary_lp.build_cases(n, k, d)[3]
            lp.eq_names.append("at_most_five")
            lp.eq_rows.append([int(1 <= j <= 7) for j in range(14)])
            lp.eq_rhs.append(0)
            for i in range(1, 2+singleton):
                lp.eq_names.append(f"coset_{i}")
                lp.eq_rows.append([(-1)**j * x for j, x in enumerate(table[i])])
                lp.eq_rhs.append(256*int(singleton and i == 1))
            lp.ub_names.append("multiple_of_three")
            lp.ub_rows.append([sign*int(j == 8) for j in range(14)])
            lp.ub_rhs.append(rhs)
            cases.append(lp)
    return cases
