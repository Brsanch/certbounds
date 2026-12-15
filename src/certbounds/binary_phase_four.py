"""The two parity cases of a unique weight-four short stabilizer at (21,7)."""

from collections import defaultdict
from functools import cache
from itertools import product
from math import comb


def _coeff(n, r, i, q=2):
    """Coefficient of x^r in (1+(q-1)x)^(n-i) (1-x)^i."""
    return sum(
        (-1) ** t * (q - 1) ** (r - t) * comb(i, t) * comb(n - i, r - t)
        for t in range(r + 1)
    )


def _sign(p, q):
    # I,Z,X,Y are 0,1,2,3. Unequal nonidentity symbols anticommute.
    return (-1) ** sum(x * y != 0 and x != y for x, y in zip(p, q, strict=True))


def _weight(q):
    return 4 - q.count(0)


def _check_shadow(b, c, terms):
    """Fix a shadow on the four sites, and sum both lifts of each check."""
    shadow = (2,) * c + (1,) * b + (0,) * (4 - b - c)

    def orbit(q):
        # Sort within the shadow classes. X/Y are interchangeable on I,Z.
        return tuple(
            s
            for u in (2, 1, 0)
            for s in sorted(
                2 if k == 3 and u != 2 else k
                for j, k in zip(shadow, q, strict=True)
                if j == u
            )
        )

    classes = defaultdict(list)
    for q in product(range(4), repeat=4):
        classes[orbit(q)].append(q)

    @cache
    def inside(q, p):
        return sum(_sign(q, y) for y in classes[p])

    @cache
    def outside(a, i):
        return _coeff(17, i, a, 4)

    for tag, value in terms:
        if type(value) is not int:
            raise ValueError("non-integer internal shadow multiplier")
        if tag == ["T"]:
            continue
        if tag == ["Rmax"]:
            if value < 0:
                raise ValueError("negative collision multiplier")
            continue
        i, *p = tag
        if (
            not 0 <= i <= 17
            or tuple(p) not in classes
            or (i + _weight(p) >= 6 and value < 0)
        ):
            raise ValueError("invalid internal shadow term")

    def pair(a, q):
        other = tuple(x ^ 1 for x in q)
        total = 0
        for tag, value in terms:
            if tag == ["T"]:
                score = 1 - 8192 * int(a == 0 and _weight(q) == 0)
            elif tag == ["Rmax"]:
                # The target has four X/Y entries and two exterior errors.
                score = outside(a, 2) * sum(
                    _sign(v, x) for v in (q, other) for x in product((2, 3), repeat=4)
                )
                score -= 32768 * 4 * int(a == 0 and _weight(q) == 0)
            else:
                i, *p = tag
                target = tuple(p)
                score = sum(
                    16384 * int(a == i and orbit(v) == target)
                    - outside(a, i) * inside(v, target)
                    for v in (q, other)
                )
            total += value * score
        return total

    if pair(0, (0,) * 4) <= 0:
        raise ValueError("internal shadow identity margin")
    for q in classes:
        if _sign(q, (1,) * 4) != 1:
            continue
        for a in range(18):
            if (-1) ** (a + _weight(q)) != _sign(q, shadow) or a + min(
                _weight(q), 4 - q.count(1)
            ) < 6:
                continue
            if pair(a, q) < 0:
                raise ValueError("negative internal shadow coefficient")


def check_even(duals: dict) -> None:
    """The six shadow types, up to local symmetries and addition by h."""
    for c in (0, 2, 4):
        for b in range((4 - c) // 2 + 1):
            key = f"{b}{c}"
            if key not in duals:
                raise ValueError("missing internal shadow")
            _check_shadow(b, c, duals[key])


# Counts of even-shortening cosets in (internal Z count, X/Y count, parity)
# order and the fixed tangents used to bound the signed second moment.
GROUPS = [(b, c, p) for c in (0, 2, 4) for b in range((4 - c) // 2 + 1) for p in (0, 1)]
COUNTS = (1, 1, 4, 4, 3, 3, 24, 24, 24, 24, 8, 8)
PRICES = (40, 40, -16, -40, -40, -40, -32, 8, -56, 20, 8, 64)
BINS = [
    (a, b, c)
    for a in range(18)
    for b, c, p in GROUPS
    if p == a % 2 and (a + b + c == 0 or a + b + c >= 6)
]


def _lifts(x):
    a, b, c = x
    return (x, (a, 4 - b - c, c))


def _character(v, t):
    a, b, c = v
    i, j, ell = t
    if ell > 4 - c:
        return 0
    return _coeff(17, i, a, 4) * 2**ell * _coeff(4 - c, ell, b) * _coeff(4 - ell, j, c)


def _index(x):
    a, b, c = x
    return GROUPS.index((b, c, a % 2))


def _moment(x):
    a, b, c = x
    z = 2 * PRICES[_index(x)] * (-1) ** (a // 2)
    if x == BINS[0]:
        z -= (
            sum(n * t * t for n, t in zip(COUNTS, PRICES, strict=True))
            + 8192
            + 3 * 4096
        )
    elif b == c == 0 and a % 2 == 0:
        z -= 4096 if a == 16 else 2048
    return z


def mixed_rows():
    """Map labels to (integer row, is_inequality). All RHSs are zero."""
    rows = {}
    for i in range(18):
        for b, c, p in GROUPS:
            if p:
                continue
            t = i, b, c
            key = f"{i}.{b}.{c}"
            rows["B" + key] = (
                [
                    sum(16384 * (v == t) - _character(v, t) for v in _lifts(x))
                    for x in BINS
                ],
                sum(t) >= 6,
            )
            rows["C" + key] = (
                [
                    -sum((-1) ** sum(v) * _character(v, t) for v in _lifts(x))
                    for x in BINS
                ],
                True,
            )
    rows["R"] = (
        [
            sum(_character(v, (2, 0, 4)) for v in _lifts(x))
            - 32768 * 4 * (x == BINS[0])
            for x in BINS
        ],
        True,
    )
    for i, n in enumerate(COUNTS):
        rows[f"N{i}"] = (
            [int(_index(x) == i) - 64 * n * (x == BINS[0]) for x in BINS],
            False,
        )
    rows["M"] = ([_moment(x) for x in BINS], True)
    return rows


def check_mixed(terms: dict) -> None:
    rows = mixed_rows()
    total = [0] * len(BINS)
    for tag, x in terms.items():
        if tag not in rows or type(x) is not int or (rows[tag][1] and x < 0):
            raise ValueError("invalid mixed-parity term")
        total = [a + x * b for a, b in zip(total, rows[tag][0], strict=True)]
    if total[0] <= 0 or min(total[1:]) < 0:
        raise ValueError("mixed-parity contradiction failed")
