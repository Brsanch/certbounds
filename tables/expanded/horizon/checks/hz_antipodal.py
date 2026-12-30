"""Explicit AME stabilizers by paired projections, arXiv:2609.11796v2 §§S3–S5.

The witness has an n by 2n matrix [X | Z] over K=GF(q). Interpret a site as
X + theta Z in F=K[theta], theta^2=alpha nonsquare. Rows are ordered by left
label x=0,...,q-1 and then by allowed multiplier 1,theta. Right labels are
infinity,1,...,q-1. Remove the first r antipodal pairs (ordered by the smaller
integer in the field encoding), keeping multipliers theta at x and 1 at -x.
For odd n also remove the left border and keep multiplier theta there.

The exact distance test is a structural certificate. We verify a scaled
Cauchy factorization and the local norm identities of Lemma S4, not a random
sample of minors. Here is why those checks suffice.

After removing nonzero column scales, right rows apply functionals to the
kernels (v-y)^(-1) and -1 at infinity. The border evaluates at zero. Each
sign class uses evaluations at +/-theta x with invertible coefficient rows
(u,v),(v,u). Either alone has opposite norms. An active deleted pair gives
a single nonzero row in the K-span of theta(u,v),(v,u), also of opposite
norms by the quadratic checks below.

For any s such rows and s columns a right null vector would yield a nonzero
combination f/D of the kernels. Here D is the product of the finite pole
factors, and deg f < s. Distinct simple poles and the optional constant
give independence. Write f(t)=P(t^2)+t Q(t^2). Then H(T)=P*bar(P)-T Q*bar(Q)
is nonzero of degree < s by degree parity (bar acts on coefficients).
A singleton at +/-z forces opposite norms for f(z),f(-z), since D has
coefficients in K and bar(z)=-z. Their sum is 2H(z^2). A pair forces P,Q
both to vanish at z^2, giving a double root. The border gives a root at 0.
Distinct classes give distinct roots, for at least s roots with multiplicity.
This contradiction proves invertibility.

A word with l nonzero retained left and h nonzero right sites uses at most
s=l+r+(n mod 2) such rows after compression. If its weight is <=floor(n/2),
then s<=q-h. A nonzero combination would vanish on at least s columns,
impossible. The full-rank isotropic matrix thus gives a pure [[n,0,floor(n/2)+1]]
stabilizer. Equality follows by projecting onto ceil(n/2)-1 sites, whose
2*(ceil(n/2)-1) K coordinates are fewer than n.
"""
from __future__ import annotations

from typing import Any

KIND = "hz_antipodal"


def verify_hz_shortened(w: dict[str, Any], *, get_field: Any) -> dict[str, Any]:
    """Replay a pure even HZ parent, then shorten at k sites.

    The parent has dimension zero. Each quantum shortening removes a
    physical site, adds one logical site and costs one unit of distance.
    The integer Singleton ceiling agrees with the resulting lower bound.
    The off-grid matrix stays inside the certificate, never in the grid.
    """
    kind = "hz_shortened"

    def fail(stage: str, message: str) -> dict[str, Any]:
        return {"ok": False, "kind": kind, "category": "witness", "checks_passed": [],
                "derived": None, "failure": {"stage": stage, "message": message, "detail": {}}}

    if (not isinstance(w, dict) or w.get("kind") != kind
            or any(type(w.get(a)) is not int for a in ("p", "m", "q", "n", "k", "d"))
            or w.get("is_pure") is not True or w.get("pure", True) is not True
            or w.get("fq_linear") is not True):
        return fail("header", "Expected integer parameters and a pure Fq-linear child")
    parent = w.get("parent")
    result = verify_hz_antipodal_witness(parent, get_field=get_field)
    if not result["ok"]:
        error = result["failure"]
        return fail("parent", f"{error['stage']}: {error['message']}")
    facts = result["derived"]
    k = w["k"]
    if (any(w[a] != parent[a] for a in ("p", "m", "q"))
            or facts["n"] % 2 or not 1 <= k < facts["n"] // 2
            or w["n"] != facts["n"] - k or w["d"] != facts["d"] - k):
        return fail("shortening", "Claim does not follow by pure quantum shortening")
    return {"ok": True, "kind": kind, "category": "witness", "failure": None,
            "checks_passed": [*result["checks_passed"], "quantum_shortening"],
            "derived": {**facts, "n": w["n"], "k": k, "d": w["d"], "value": w["d"],
                        "parent_n": facts["n"], "shortenings": k}}


# Bound field table allocations before computing p**m.
_FIELDS = {3: (3, 1), 5: (5, 1), 7: (7, 1), 9: (3, 2), 11: (11, 1),
           13: (13, 1), 17: (17, 1), 19: (19, 1), 23: (23, 1),
           25: (5, 2), 27: (3, 3), 29: (29, 1), 31: (31, 1)}


def _check_factorization(w: dict[str, Any], K: Any) -> str | None:
    """Check the pole factorization independently of the rational generator."""
    alpha, q, n = w["alpha"], w["q"], w["n"]
    if alpha in {K.mul(x, x) for x in range(q)}:
        return "alpha must be a nonsquare"
    tau, b = tuple(w["tau"]), tuple(w["b"])
    zero, one, theta = (0, 0), (1, 0), (0, 1)

    def add(x, y):
        return K.add(x[0], y[0]), K.add(x[1], y[1])

    def neg(x):
        return K.neg(x[0]), K.neg(x[1])

    def mul(x, y):
        return (K.add(K.mul(x[0], y[0]), K.mul(alpha, K.mul(x[1], y[1]))),
                K.add(K.mul(x[0], y[1]), K.mul(x[1], y[0])))

    def norm(x):
        return K.sub(K.mul(x[0], x[0]), K.mul(alpha, K.mul(x[1], x[1])))

    def inv(x):
        return mul((K.inv(norm(x)), 0), (x[0], K.neg(x[1])))

    def isotropic(x, y):
        return K.add(norm(x), norm(y)) == 0

    if norm(tau) != alpha or norm(b) != 2:
        return "invalid kernel or border norm"
    half = (K.inv(2), 0)
    ratio = mul(tau, inv(theta))
    u = mul(half, add(one, ratio))
    v = mul(half, add(one, neg(ratio)))
    if mul(u, u) == mul(v, v) or not isotropic(u, v):
        return "singular pair or singleton norm mismatch"
    # A K-quadratic form vanishes on the full span iff it vanishes at
    # the two basis vectors and their sum. The pair determinant above
    # also ensures nonzero combinations never yield the zero functional.
    a, c = mul(theta, u), mul(theta, v)
    if not isotropic(a, c) or not isotropic(add(a, v), add(c, u)):
        return "mixed-row norm mismatch"

    r = (2 * q - n) // 2
    reps = [x for x in range(1, q) if x < K.neg(x)]
    constrained = {x: theta for x in reps[:r]}
    constrained.update({K.neg(x): one for x in reps[:r]})
    if n % 2:
        constrained[0] = theta
    left = [x for x in range(q) if x not in constrained]
    if len(left) != n - q:
        return "invalid sign classes"
    i = 0
    for x in range(q):
        # At infinity the kernel is -1 and its column scale is -b.
        # At x=0 the row scale is -b/2.
        right = [b]
        for y in range(1, q):
            if x == 0:
                f = inv((K.neg(y), 0))
            else:
                plus = inv((K.neg(y), x))
                minus = inv((K.neg(y), K.neg(x)))
                f = add(mul(u, plus), mul(v, minus))
            right.append(mul((K.add(y, y), 0), f))
        if x == 0:
            right = [mul(neg(mul(half, b)), z) for z in right]
        for t in ([constrained[x]] if x in constrained else [one, theta]):
            expected = [t if x == col else zero for col in left] + [mul(t, z) for z in right]
            actual = w["rows"][i]
            if expected != list(zip(actual[:n], actual[n:])):
                return f"Cauchy factorization mismatch at row {i}"
            i += 1
    return None if i == n else "invalid basis dimension"


def verify_hz_antipodal_witness(w: Any, *, get_field: Any) -> dict[str, Any]:
    """Verify a witness using get_field(p, m)."""
    passed = []

    def fail(stage, message):
        return {"ok": False, "kind": KIND, "category": "witness", "checks_passed": passed,
                "derived": None, "failure": {"stage": stage, "message": message, "detail": {}}}

    if not isinstance(w, dict) or w.get("kind") != KIND:
        return fail("kind", f"expected kind {KIND}")
    if any(type(w.get(a)) is not int for a in ("p", "m", "q", "n", "k", "d", "alpha")):
        return fail("header", "missing or noninteger parameter")
    p, m, q, n = w["p"], w["m"], w["q"], w["n"]
    if _FIELDS.get(q) != (p, m) or not q <= n <= 2 * q:
        return fail("header", "expected odd prime power q<=31 and q<=n<=2q")
    d = n // 2 + 1
    if w["k"] != 0 or w["d"] != d:
        return fail("params", f"expected k=0 and d={d}")
    if any(w.get(flag, True) is not True for flag in ("pure", "is_pure", "fq_linear")):
        return fail("params", "expected a pure Fq-linear code")
    passed.append("header")

    def vector(row, size):
        return (isinstance(row, list) and len(row) == size
                and all(type(x) is int and 0 <= x < q for x in row))

    if not 0 < w["alpha"] < q or any(not vector(w.get(a), 2) for a in ("tau", "b")):
        return fail("schema", "invalid quadratic-extension data")
    rows = w.get("rows")
    if not isinstance(rows, list) or len(rows) != n or any(not vector(row, 2*n) for row in rows):
        return fail("schema", "expected an n by 2n [X|Z] matrix over Fq")
    passed.append("schema")
    K = get_field(p, m)
    if K.rank(rows) != n:
        return fail("matrix_rank", "stabilizer does not have rank n")
    passed.append("matrix_rank")
    add, sub, mul = K.add_tbl, K.sub_tbl, K.mul_tbl
    for i, a in enumerate(rows):
        for j in range(i):
            b = rows[j]
            acc = 0
            for t in range(n):
                acc = add[acc][sub[mul[a[t]][b[n+t]]][mul[a[n+t]][b[t]]]]
            if acc:
                return fail("commutation", f"nonzero symplectic product for rows {i}, {j}")
    passed.append("commutation")
    error = _check_factorization(w, K)
    if error:
        return fail("mixed_rows", error)
    passed.append("mixed_rows")
    return {"ok": True, "kind": KIND, "category": "witness", "checks_passed": passed,
            "derived": {"q": q, "n": n, "k": 0, "d": d, "is_pure": True, "fq_linear": True,
                        "family": "fq_linear_stabilizer", "mode": "pure",
                        "direction": "lower", "value": d}, "failure": None}
