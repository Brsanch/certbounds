"""Explicit parents for cross-alphabet and nested constructions."""

from itertools import combinations

from .checks.fields import get_field, factor_pp
from .checks.structured import validate
from .common import DATA, decode, ensure, parse_cell


def quaternary(key, proof):
    """Prove purity through distance d by all (d-1)-site syndrome ranks."""
    q, n, k = parse_cell(key)
    ensure(set(proof) == {"n", "k", "d", "g", "origin"}, "matrix schema")
    d = proof["d"]
    ensure(all(type(proof[x]) is int for x in ("n", "k", "d")), "matrix parameters")
    ensure((q, n, k) == (4, proof["n"], proof["k"]) and 2 <= d <= (n-k)//2+1,
           "matrix dimensions")
    g = proof["g"]
    F = get_field(2, 2)
    ensure(len(g) == n-k and all(len(r) == 2*n and all(
        type(a) is int and 0 <= a < 4 for a in r) for r in g), "generator shape")
    ensure(F.rank(g) == n-k, "generator rank")
    for i, row in enumerate(g):
        for other in g[:i]:
            dot = 0
            for j in range(n):
                dot = F.add(dot, F.sub(F.mul(row[j], other[j+n]), F.mul(row[j+n], other[j])))
            ensure(dot == 0, "noncommuting quaternary rows")
    # Order and signs of the two syndrome columns do not affect their rank.
    columns = list(zip(*g, strict=True))
    for support in combinations(range(n), d-1):
        cut = [columns[j] for i in support for j in (i, i+n)]
        ensure(F.rank(cut) == len(cut), f"{key} deficient syndrome rank on {support}")
    return d


def css_code(q, n, k):
    """Evaluate a pair of orthogonal generalized Reed-Solomon check matrices."""
    ensure(0 <= k <= n-2 and (n-k) % 2 == 0 and n <= q, "CSS dimensions")
    F = get_field(*factor_pp(q))
    t = (n-k)//2
    scales = []
    for x in range(n):
        v = 1
        for y in range(n):
            if x != y:
                v = F.mul(v, F.sub(x, y))
        scales.append(F.inv(v))
    # Distinct points and nonzero column scales make every t-column minor
    # a nonzero scaled Vandermonde. Check all cross products exactly.
    ensure(all(scales), "zero column")
    X = [[F.pow(x, i) for x in range(n)] for i in range(t)]
    Z = [[F.mul(z, a) for z, a in zip(scales, r)] for r in X]
    ensure(F.rank(X) == F.rank(Z) == t, "CSS rank")
    for x in X:
        for z in Z:
            dot = 0
            for a, b in zip(x, z):
                dot = F.add(dot, F.mul(a, b))
            ensure(dot == 0, "CSS orthogonality")
    return t+1


def verify_support(engine):
    seeds = decode((DATA / "trace-and-frobenius.json").read_bytes())
    ensure(len(seeds) == 207, "trace and Frobenius inventory")
    for key, fact in sorted(validate(seeds).items()):
        engine.add_lower(fact["q"], fact["n"], fact["k"], fact["d"],
                         fact["d"] if fact["is_pure"] else 1, fact["fq_linear"],
                         "trace-and-frobenius.json#" + key)
    matrices = decode((DATA / "quaternary.json").read_bytes())
    ensure(len(matrices) == 24, "quaternary inventory")
    for key, proof in sorted(matrices.items()):
        d = quaternary(key, proof)
        engine.add_lower(*parse_cell(key), d, d, True, "quaternary.json#" + key)
    codes = decode((DATA / "css.json").read_bytes())
    ensure(len(set(codes)) == len(codes) == 125, "CSS inventory")
    parents = {}
    for key in codes:
        q, n, k = parse_cell(key)
        d = css_code(q, n, k)
        parents[key] = engine.specific_lower(q, n, k, d, d, True, "css.json#" + key)
    return parents
