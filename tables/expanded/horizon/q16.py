"""Field-linear inputs for the descent from 16 to 4.

The w-prefixed rows are from the distance atlas (doi:10.5281/zenodo.25509625).
All certificates below are checked from their points and weights. No atlas
endpoint or external field tables are needed.
"""

from __future__ import annotations

import json
from pathlib import Path

from .checks.fields import get_field


_DATA = Path(__file__).parent / "q16_data" / "witnesses.json"
_COMMON = {"kind", "p", "m", "n", "t", "pts", "w"}
_EXTRAS = {
    "hermitian_grs": set(),
    "elliptic_hermitian": {"coeffs_2", "Q_pt"},
    "hermitian_fiber_ag": {"r"},
    "hyperelliptic_ag": {"genus", "is_char2", "twist", "poly"},
}


def _require(condition, message):
    if not condition:
        raise ValueError("q16: " + message)


def _integer(x, low, high):
    return type(x) is int and low <= x <= high


def _points(raw, order):
    points = []
    for pt in raw:
        _require(type(pt) is list and len(pt) == 2
                 and all(_integer(c, 0, order-1) for c in pt), "invalid affine point")
        points.append(tuple(pt))
    _require(len(set(points)) == len(points), "duplicate point")
    return points


def _elliptic(F, points, t):
    # y^2 + y = x^3 + 10 is smooth (affine y derivative 1 and a simple
    # point at infinity O). In characteristic two -(x,y) = (x,y+1).
    add, mul, power = F.add, F.mul, F.pow
    for x, y in points:
        _require(add(mul(y, y), y) == add(power(x, 3), 10), "point off elliptic curve")

    def plus(p, r):
        if p is None:
            return r
        x, y = p
        u, v = r
        if x == u:
            if y != v:
                return None
            slope = mul(x, x)
        else:
            slope = mul(add(y, v), F.inv(add(x, u)))
        z = add(mul(slope, slope), add(x, u))
        return z, add(add(mul(slope, add(x, z)), y), 1)

    # L(tO) has dimension t. A nonzero function in that space vanishes
    # on t distinct evaluation points only if their sum is O. Enumerate
    # all attainable sums by cardinality, processing each site just once.
    sums = [{None}] + [set() for _ in range(t)]
    for i, point in enumerate(points):
        for size in range(min(i+1, t), 0, -1):
            sums[size].update(plus(p, point) for p in sums[size-1])
    _require(sums[t] and None not in sums[t], "elliptic divisor test failed")
    rows = [[1] * len(points)]
    for order in range(2, t+1):
        if order % 2:
            rows.append([mul(power(x, (order-3)//2), y) for x, y in points])
        else:
            rows.append([power(x, order//2) for x, _ in points])
    return rows


def _css(record, t):
    # Two one-point curves y^r + y = x^5 with r = 2,4. The unique pole
    # has semigroup <r,5> and genus (r-1)(5-1)/2. The first t monomials
    # span L(mO) for the last pole order m. The dual Goppa bound is m-2g+2.
    if record["kind"] == "hyperelliptic_ag":
        r = 2
        poly = record["poly"]
        _require(record["is_char2"] is True and _integer(record["genus"], 2, 2)
                 and _integer(record["twist"], 1, 1)
                 and poly == [0, 0, 0, 0, 0, 1] and all(type(x) is int for x in poly),
                 "unsupported hyperelliptic curve")
    else:
        _require(_integer(record["r"], 4, 4), "invalid Hermitian curve")
        r = 4
    F = get_field(2, 4)
    points = _points(record["pts"], 16)
    for x, y in points:
        _require(F.add(F.pow(y, r), y) == F.pow(x, 5), "point off CSS curve")
    mons = sorted((r*i + 5*j, i, j) for i in range(t) for j in range(r))[:t]
    pole = mons[-1][0]
    d = pole - 4*(r-1) + 2
    _require(pole < len(points) and d >= 2, "invalid evaluation divisor")
    H = [[F.mul(F.pow(x, i), F.pow(y, j)) for x, y in points] for _, i, j in mons]
    _require(F.rank(H) == t, "deficient CSS rank")
    # H and H diag(w) have equal ranks and identical dual distances.
    for i, row in enumerate(H):
        for other in H[:i+1]:
            dot = 0
            for a, b, scale in zip(row, other, record["w"], strict=True):
                dot = F.add(dot, F.mul(F.mul(a, b), scale))
            _require(dot == 0, "nonzero weighted CSS product")
    return d


def _hermitian(record, t):
    F = get_field(2, 8)
    if record["kind"] == "hermitian_grs":
        points = record["pts"]
        _require(all(_integer(x, 0, 256) for x in points)
                 and len(set(points)) == len(points), "invalid projective points")
        # Homogeneous evaluation at (x:1), with 256 denoting (1:0).
        # Every t columns are independent by the Vandermonde determinant.
        H = [[F.pow(x, j) if x != 256 else int(j == t-1) for x in points] for j in range(t)]
    else:
        coeffs = record["coeffs_2"]
        _require(coeffs == [0, 0, 1, 0, 10] and all(type(x) is int for x in coeffs)
                 and record["Q_pt"] is None and t >= 2, "unsupported elliptic divisor")
        H = _elliptic(F, _points(record["pts"], 256), t)
    roots = {F.pow(v, 17): v for v in range(1, 256)}
    _require(all(w in roots for w in record["w"]), "invalid norm")
    H = [[F.mul(x, roots[w]) for x, w in zip(row, record["w"], strict=True)] for row in H]
    _require(F.rank(H) == t and F.verify_hermitian_orth(H), "invalid Hermitian check matrix")
    return t + 1


def check_record(record):
    """Return (n, k, d) for a verified pure field-linear construction."""
    _require(type(record) is dict and type(record.get("kind")) is str, "invalid record")
    kind = record["kind"]
    _require(kind in _EXTRAS and set(record) == _COMMON | _EXTRAS[kind], "invalid schema")
    n, t = record["n"], record["t"]
    _require(_integer(record["p"], 2, 2) and _integer(record["m"], 4, 4)
             and _integer(n, 2, 100) and _integer(t, 1, n//2), "invalid parameters")
    hermitian = kind in {"hermitian_grs", "elliptic_hermitian"}
    _require(type(record["pts"]) is list and type(record["w"]) is list
             and len(record["pts"]) == len(record["w"]) == n
             and all(_integer(w, 1, 255 if hermitian else 15) for w in record["w"]),
             "invalid sites or weights")
    d = _hermitian(record, t) if hermitian else _css(record, t)
    return n, n - 2*t, d


def _unique(pairs):
    obj = dict(pairs)
    _require(len(obj) == len(pairs), "duplicate key")
    return obj


def _bad_number(token):
    raise ValueError(f"q16: invalid number {token!r}")


def verify_q16(engine) -> int:
    records = json.loads(_DATA.read_bytes(), object_pairs_hook=_unique,
                         parse_constant=_bad_number, parse_float=_bad_number)
    _require(type(records) is dict and len(records) == 27, "incomplete proof set")
    checked = [(wid, check_record(records[wid])) for wid in sorted(records)]
    for wid, (n, k, d) in checked:
        engine.add_lower(16, n, k, d, d, True, f"q16/{wid}")
    return len(checked)
