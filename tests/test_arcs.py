"""Check the geometry, the old cyclic parent and the actual distance of each matrix."""

from functools import reduce
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb
from operator import xor

import pytest
import yaml

from certbounds.semantics import jcs_sha256
from certbounds.stabilizer import rref_fp


@pytest.fixture
def arc(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts import certify_arcs
    return certify_arcs


def kernel(arc, rows):
    """Systematic right nullspace over GF(16)."""
    a = [list(r) for r in rows]
    pivots = []
    n = len(a[0])
    for j in range(n):
        i = len(pivots)
        h = next((h for h in range(i, len(a)) if a[h][j]), None)
        if h is None:
            continue
        a[i], a[h] = a[h], a[i]
        inv = arc.power(a[i][j], 14)
        a[i] = [arc.mul(x, inv) for x in a[i]]
        for t, r in enumerate(a):
            if t != i and r[j]:
                a[t] = [x ^ arc.mul(r[j], y) for x, y in zip(r, a[i])]
        pivots.append(j)
    free = sorted(set(range(n)) - set(pivots))
    return [[a[pivots.index(j)][f] if j in pivots else int(j == f)
             for j in range(n)] for f in free]


def test_plane(arc):
    points, weights = zip(*arc.plane())
    mul, power = arc.mul, arc.power
    assert len(points) == len({tuple(mul(x, power(next(t for t in p if t), 14)) for x in p)
                               for p in points}) == 28
    lines = [v for v in product(range(16), repeat=3) if next((t for t in v if t), 0) == 1]
    assert len(lines) == 273
    assert max(sum(reduce(xor, map(mul, v, p)) == 0 for p in points) for v in lines) == 3
    sextics = [[reduce(mul, (p[j] for j in idx)) for p in points]
               for idx in combinations_with_replacement(range(3), 6)]
    relation, = kernel(arc, sextics)
    assert tuple(mul(x, weights[-1]) for x in relation) == weights
    assert all(x and power(x, 5) != 1 for x in weights)
    cols = [[mul(a, b) for a, b in combinations_with_replacement(p, 2)] for p in points]
    assert not kernel(arc, [[mul(p[i], power(p[j], 4)) for p in cols]
                            for i, j in product(range(6), repeat=2)])
    cubes = {power(x, 3) for x in range(1, 16)}
    assert {a for a in range(1, 16) if all(mul(a, c) not in cubes for c in weights)} == cubes
    # Independent binary calculation. Pull back each of six local wedge forms per site.
    forms = []
    for p in cols:
        vectors = [mul(y, t) for y in p for t in (1, 2, 4, 8)]
        for b, c in combinations(range(4), 2):
            forms.append([((x >> b & 1) & (y >> c & 1)) ^ ((x >> c & 1) & (y >> b & 1))
                          for x, y in combinations(vectors, 2)])
    assert len(rref_fp(forms, 2)[1]) == 164
    with pytest.raises(ValueError, match="nonzero moment"):
        arc.check_moments(list(zip(cols[1:], weights[1:])), 2)


def test_blocks(arc):
    # Coefficient exponents in ascending order from the codetables_url in arcs.md.
    u = [3, 4, 12, 1, 0, 9, 2, 13, 14, 6, 0] + [None] * 4
    v = [8, 14, 8, 6, 3, 11, 12, 10, 13, 14, 5, 8, 8, 4, 9]
    mul, power = arc.mul, arc.power
    sites = list(arc.blocks())
    assert len({e for e, _, _ in arc.SPECTRUM}) == 5
    for i in range(5):
        coeffs = [power(2, e*i) for e, _, _ in arc.SPECTRUM]
        assert [reduce(xor, map(mul, coeffs, p)) for p in sites] == [
            power(2, b) if b is not None else 0 for w in (u, v) for b in w[-i:]+w[:-i]]
    h = kernel(arc, [[mul(p[i], power(p[j], 4)) for p in sites]
                     for i, j in product(range(5), repeat=2)])
    assert len(h) == 10 and all(power(x, 4) == x for r in h for x in r)
    assert all(reduce(xor, (mul(x, power(y, 2)) for x, y in zip(r, s))) == 0
               for r, s in product(h, repeat=2))


def test_archived_codes(arc, repo_root):
    from scripts.certify_cut_ranks import certificate

    supports = (442, 442, 91, 94, 94, 91, 91, 91, 182, 91)
    count = 0
    for (q, n, k, d, tab), mask in zip(arc.seeds(), supports, strict=True):
        cert = certificate(q, n, k, d, tab)
        digest = jcs_sha256(cert)
        key = digest.split(":")[1]
        path = repo_root / "certificates" / "sha256" / key[:2] / f"{key}.cert.json"
        assert json.loads(path.read_bytes()) == cert
        data = yaml.safe_load((repo_root / f"cells/q=04/n={n:04d}/k={k:04d}.yaml").read_bytes())
        refs = [data["certified"]["d_lower"]] + [
            h["bound"] for h in data["history"] if h["direction"] == "lower"]
        assert any(b.get("verification_id") == digest and b["value"] == d for b in refs)
        rows = tab["generators"]
        if tab["linearity"] == "fq_linear":
            # Multiply by X modulo X^2 + X + 1.
            rows = rows + [{s: [[0, 2, 3, 1][x] for x in r[s]] for s in ("x", "z")} for r in rows]

        def rank(support):
            cols = [[(r[c][i] >> b) & 1 for r in rows] for i in range(n)
                    if (support >> i) & 1 for c in ("x", "z") for b in range(2)]
            return len(rref_fp(cols, 2)[1])

        assert mask.bit_count() == d and mask < 1 << n
        assert rank(-1) == len(rows) == 2 * (n-k)
        assert 4 * d - rank(mask) > len(rows) - rank(~mask)
        count += comb(n, d-1)
    assert count == 365_743


def test_elliptic_and_conventional_routes(arc):
    from scripts.certify_curves import evaluation
    from scripts.certify_cut_ranks import certificate, verify_cut_rank

    for n, points, weights in (
        (20, arc.blocks(), "676177177167600661660100000010"),
        (24, arc.blocks(), "670711166666600711661100011167"),
        (25, evaluation(5, 25, 1), "1111111177776666666677771"),
    ):
        pairs = [(p, int(c)) for p, c in zip(points, weights, strict=True) if c != "0"]
        cert = certificate(4, n, n-10, 5, arc.hermitian(pairs))
        assert not verify_cut_rank(cert, "alternative construction")


def test_twisted_inputs(arc, tmp_path):
    from scripts.check_ququart_parents import WORDS, parse
    for (_, n), word in WORDS.items():
        assert len(word) == 64 and 64-word.count("0") == n
        assert set(word) <= set("0123")
    fake = tmp_path / "bad.html"
    fake.write_text("stabilizer matrix:\n" + ("[" + "0 "*64 + "|" + "0 "*64 + "]\n")*34)
    with pytest.raises(ValueError, match="unexpected matrix"):
        parse(fake, 47)
