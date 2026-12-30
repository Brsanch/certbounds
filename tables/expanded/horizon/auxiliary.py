"""Algebraic parent codes for the horizon's dependent constructions.

The w-prefixed certificates are from the stabilizer distance atlas
(doi:10.5281/zenodo.25509625). The remaining certificates give explicit
points and weights for q=16. Only checked matrices enter the closure.
"""

from collections import Counter
from pathlib import Path

from .checks.fields import factor_pp, get_field
from .checks.hz_antipodal import verify_hz_antipodal_witness
from .common import decode, ensure
from .propagation import MAX_N_BY_Q


_DATA = Path(__file__).parent / "auxiliary_data" / "witnesses.json"
_COUNTS = {"hermitian_grs": 140, "elliptic_hermitian": 205, "elliptic_ag_g1": 1,
           "hyperelliptic_ag": 18, "hz_antipodal": 47}
_FIELDS = {factor_pp(q): q for q in MAX_N_BY_Q}
_COMMON = {"kind", "p", "m", "n", "t", "pts", "w"}
_EXTRA = {
    "hermitian_grs": set(),
    "elliptic_hermitian": {"coeffs_2", "Q_pt"},
    "elliptic_ag_g1": {"coeffs_2"},
    "hyperelliptic_ag": {"genus", "poly", "is_char2", "twist"},
}


def _vector(values, length, order, least=0):
    return (type(values) is list and len(values) == length
            and all(type(x) is int and least <= x < order for x in values))


def _affine(record, field):
    pts = record["pts"]
    ensure(all(_vector(p, 2, field.q) for p in pts), "invalid affine site")
    points = [tuple(p) for p in pts]
    ensure(len(set(points)) == len(points), "duplicate affine site")
    return points


def _elliptic_matrix(w, F):
    """Check L(tO) or L((t-1)O+Q), with the exact divisor test for MDS."""
    add, sub, mul, neg, power = F.add, F.sub, F.mul, F.neg, F.pow
    t = w["t"]
    co = w["coeffs_2"]
    ensure(_vector(co, 5, F.q) and t >= 2, "invalid Weierstrass input")
    a1, a2, a3, a4, a6 = co

    def scale(k, x):
        return mul(k % F.p, x)

    # Integral Weierstrass discriminant, valid also in characteristics 2 and 3.
    b2 = add(power(a1, 2), scale(4, a2))
    b4 = add(scale(2, a4), mul(a1, a3))
    b6 = add(power(a3, 2), scale(4, a6))
    b8 = sub(add(mul(b2, a6), mul(a2, power(a3, 2))),
             add(mul(mul(a1, a3), a4), power(a4, 2)))
    delta = sub(scale(9, mul(mul(b2, b4), b6)), mul(power(b2, 2), b8))
    delta = sub(delta, add(scale(8, power(b4, 3)), scale(27, power(b6, 2))))
    ensure(delta != 0, "singular elliptic curve")

    def minus(point):
        x, y = point
        return x, neg(add(y, add(mul(a1, x), a3)))

    def plus(left, right):
        if left is None:
            return right
        if right is None:
            return left
        x, y = left
        u, v = right
        if x != u:
            slope = mul(sub(v, y), F.inv(sub(u, x)))
        else:
            if minus(left) == right:
                return None
            # Implicit differentiation of the generalized Weierstrass equation.
            num = add(add(scale(3, power(x, 2)), scale(2, mul(a2, x))), a4)
            slope = mul(sub(num, mul(a1, y)), F.inv(sub(y, minus(left)[1])))
        z = sub(add(power(slope, 2), mul(a1, slope)), add(a2, add(x, u)))
        return minus((z, add(y, mul(slope, sub(z, x)))))

    def check_point(point):
        x, y = point
        lhs = mul(y, add(y, add(mul(a1, x), a3)))
        rhs = add(mul(x, add(mul(x, add(x, a2)), a4)), a6)
        ensure(lhs == rhs, "site off elliptic curve")

    pts = _affine(w, F)
    for point in pts:
        check_point(point)
    Q = w.get("Q_pt")
    if Q is not None:
        ensure(_vector(Q, 2, F.q), "invalid elliptic divisor")
        Q = tuple(Q)
        check_point(Q)
        ensure(Q != minus(Q) and all(x != Q[0] for x, _ in pts),
               "invalid elliptic pole or denominator")

    if w["kind"] == "elliptic_hermitian":
        # A function with t distinct zeros here requires their group sum
        # to equal Q (or O when Q is absent). Every such sum belongs to
        # t*P + <sites - P>. Build that small subgroup by exact closure.
        P = pts[0]
        subgroup, known = [None], {None}
        for point in pts[1:]:
            step = plus(point, minus(P))
            if step not in known:
                for old in subgroup:  # Include new entries until closed under +step.
                    new = plus(old, step)
                    if new not in known:
                        subgroup.append(new)
                        known.add(new)
        target = Q
        for _ in range(t):
            target = plus(target, minus(P))
        ensure(target not in known, "elliptic divisor separation failed")

    # x,y have pole orders 2,3 at O. For a second pole include
    # (y-y(-Q))/(x-x(Q)), of order one at Q and O.
    rows = [[1] * len(pts)]
    for order in range(2, t + 1 - int(Q is not None)):
        if order % 2:
            rows.append([mul(power(x, (order-3)//2), y) for x, y in pts])
        else:
            rows.append([power(x, order//2) for x, _ in pts])
    if Q is not None:
        rows.append([mul(sub(y, minus(Q)[1]), F.inv(sub(x, Q[0]))) for x, y in pts])
    return rows


def _hermitian(w, q):
    F = get_field(w["p"], 2*w["m"])
    t, pts = w["t"], w["pts"]
    if w["kind"] == "hermitian_grs":
        ensure(_vector(pts, w["n"], F.q + 1) and len(set(pts)) == len(pts),
               "invalid projective sites")
        # Homogeneous evaluation at (x:1) and possibly (1:0). The
        # Vandermonde determinant gives independence of any t columns.
        H = [[F.pow(x, i) if x != F.q else int(i == t-1) for x in pts] for i in range(t)]
    else:
        H = _elliptic_matrix(w, F)
    roots = {F.pow(x, q+1): x for x in range(1, F.q)}
    ensure(_vector(w["w"], w["n"], F.q, 1) and all(x in roots for x in w["w"]),
           "invalid norm weights")
    scales = [roots[x] for x in w["w"]]
    H = [[F.mul(v, a) for v, a in zip(row, scales, strict=True)] for row in H]
    ensure(len(H) == t and F.rank(H) == t and F.verify_hermitian_orth(H),
           "Hermitian rank or orthogonality")
    # Genus-one Goppa alone gives t. The MDS cases prove t+1.
    return t if w["kind"] == "elliptic_ag_g1" else t + 1


def _squarefree(poly, F):
    a = poly[:]
    b = [F.mul(i % F.p, c) for i, c in enumerate(poly) if i]
    while True:
        while b and not b[-1]:
            b.pop()
        if not b:
            return len(a) == 1
        while len(a) >= len(b):
            scale = F.mul(a[-1], F.inv(b[-1]))
            offset = len(a) - len(b)
            for i, c in enumerate(b):
                a[offset+i] = F.sub(a[offset+i], F.mul(scale, c))
            a.pop()
        a, b = b, a


def _hyperelliptic(w, q):
    F = get_field(w["p"], w["m"])
    mul, add, power = F.mul, F.add, F.pow
    g, poly, twist, t = w["genus"], w["poly"], w["twist"], w["t"]
    char2 = F.p == 2
    ensure(type(g) is int and g in (2, 3) and w["is_char2"] is char2
           and type(twist) is int and 1 <= twist < q and (not char2 or twist == 1)
           and type(poly) is list and len(poly) in (2*g+2, 2*g+3)
           and _vector(poly, len(poly), q) and poly[-1], "invalid hyperelliptic input")
    degree = len(poly) - 1
    ensure(degree % 2 if char2 else _squarefree(poly, F), "singular or unsupported curve")
    pts = _affine(w, F)
    for x, y in pts:
        value = 0
        for c in reversed(poly):
            value = add(mul(value, x), c)
        ensure(add(mul(y, y), y if char2 else 0) == mul(twist, value),
               "site off hyperelliptic curve")

    # deg D=t+g-1 >= 2g gives dimension t. Odd degree has one pole
    # with semigroup <2,2g+1>. Even degree splits the pole budget
    # equally, with any odd unit assigned to one rational infinity.
    m = t + g - 1
    ensure(2*g <= m < len(pts), "invalid divisor degree")
    h = m // 2
    H = [[power(x, i) for x, _ in pts] for i in range(h+1)]
    H.extend([mul(y, power(x, i)) for x, y in pts] for i in range((m-degree)//2+1))
    if degree % 2 == 0 and m % 2:
        lead = mul(twist, poly[-1])
        gamma = next((z for z in range(1, q) if power(z, 2) == lead), None)
        ensure(gamma is not None, "infinity does not split")
        H.append([mul(power(x, h-g), F.sub(y, mul(gamma, power(x, g+1)))) for x, y in pts])
    ensure(len(H) == t and F.rank(H) == t, "hyperelliptic rank")
    ensure(_vector(w["w"], len(pts), q, 1), "invalid CSS weights")
    # H and H diag(w) have equal rank and the same dual Goppa bound.
    for i, row in enumerate(H):
        for other in H[:i+1]:
            acc = 0
            for a, b, weight in zip(row, other, w["w"], strict=True):
                acc = add(acc, mul(weight, mul(a, b)))
            ensure(acc == 0, "weighted CSS orthogonality")
    return m - 2*g + 2


def check_record(w):
    """Derive (q,n,k,d) for one pure field-linear witness."""
    ensure(type(w) is dict and type(w.get("kind")) is str and w["kind"] in _COUNTS,
           "unknown auxiliary witness")
    if w["kind"] == "hz_antipodal":
        ensure(set(w) == {"kind", "p", "m", "q", "n", "k", "d", "alpha", "b", "tau",
                          "is_pure", "fq_linear", "rows"}, "invalid HZ schema")
        result = verify_hz_antipodal_witness(w, get_field=get_field)
        ensure(result["ok"], f"antipodal proof failed: {result['failure']}")
        return tuple(result["derived"][key] for key in ("q", "n", "k", "d"))
    required = _COMMON | _EXTRA[w["kind"]]
    ensure(set(w) in (required, required | {"q", "k", "d"}), "invalid algebraic schema")
    p, m, n, t = (w[key] for key in ("p", "m", "n", "t"))
    ensure(type(p) is type(m) is type(n) is type(t) is int and (p, m) in _FIELDS,
           "invalid field or parameter types")
    q = _FIELDS[p, m]
    ensure(2 <= 2*t <= n <= MAX_N_BY_Q[q] and type(w["pts"]) is list and len(w["pts"]) == n,
           "invalid dimensions")
    k = n - 2*t
    d = _hyperelliptic(w, q) if w["kind"] == "hyperelliptic_ag" else _hermitian(w, q)
    if "q" in w:
        ensure(all(type(w[key]) is int for key in ("q", "k", "d"))
               and (w["q"], w["k"], w["d"]) == (q, k, d), "incorrect algebraic claim")
    return q, n, k, d


def verify_auxiliary(engine):
    records = decode(_DATA.read_bytes())
    ensure(type(records) is dict and len(records) == sum(_COUNTS.values()),
           "incomplete auxiliary witness set")
    verified = [(key, check_record(w)) for key, w in sorted(records.items())]
    ensure(Counter(w["kind"] for w in records.values()) == _COUNTS, "auxiliary family counts")
    for key, (q, n, k, d) in verified:
        engine.add_lower(q, n, k, d, d, True, f"auxiliary/{key}")
    return len(verified)
