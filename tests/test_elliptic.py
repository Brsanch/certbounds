"""Reproduce the two-pole matrices, maximal elliptic examples and linearity obstruction."""

import json
from math import comb

import pytest
import yaml

from certbounds.semantics import jcs_sha256
from certbounds.stabilizer import rref_fp


def test_maximal_elliptic(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.check_elliptic_family import CURVES, EXAMPLES, verify

    expected = set()
    for q in CURVES:
        m = q+1
        for n in {m*m} | {m*m-m*m//r for r in range(2, m+1) if m % r == 0}:
            expected.add((q, n, n-2*m, m))
    assert {verify(example) for example in EXAMPLES} == expected
    assert len(EXAMPLES) == len(expected) == 16
    key, point, digits, support = EXAMPLES[0]
    with pytest.raises(ValueError, match="nonzero Hermitian"):
        verify((key, point, "2"+digits[1:], support))
    with pytest.raises(ValueError, match="full-length residues"):
        verify((key, point, digits.translate(str.maketrans("12", "21")), support))
    with pytest.raises(ValueError, match="dependence"):
        verify((key, point, digits, (0,)*4))


def test_two_poles(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_cut_ranks import certificate
    from scripts.certify_curves import ELLIPTIC, evaluation
    from scripts.certify_elliptic import WEIGHTS, columns, extended_seeds, seeds
    from scripts.certify_frobenius import mul

    # Shortening at T removes the pole coordinate. A common cube multiplier
    # accounts for the different choice of local bases in the old witness.
    assert list(columns())[0] == [0]*7 + [1]
    assert [v[:-1] for v in list(columns())[1:]] == list(evaluation(7, 23, 1))[1:]
    assert mul(2, mul(2, 2)) == 8
    assert "0" + "".join(f"{mul(8, int(c, 16)):x}" for c in WEIGHTS[1:]) == ELLIPTIC[7, 23]

    count = 0
    masks = (703, 703, 1271, 6379, 6517, 11068, 68430, 68430, None)
    masks += (None, None, None, None, 3923968, None, 7323648, 7323648, None)
    for seed, mask in zip([*seeds(), *extended_seeds()], masks, strict=True):
        q, n, k, d, tab = seed
        cert = certificate(*seed)
        digest = jcs_sha256(cert)
        key = digest.split(":")[1]
        path = repo_root / "certificates" / "sha256" / key[:2] / f"{key}.cert.json"
        assert json.loads(path.read_bytes()) == cert
        data = yaml.safe_load((repo_root / f"cells/q=04/n={n:04d}/k={k:04d}.yaml").read_bytes())
        refs = [data["certified"]["d_lower"]] + [
            h["bound"] for h in data["history"] if h["direction"] == "lower"]
        assert any(b.get("verification_id") == digest and b["value"] == d for b in refs)
        rows = tab["generators"]
        assert (q, d) == (4, 8) and 24 <= n <= 30

        def rank(support):
            cols = [[(r[c][i] >> b) & 1 for r in rows] for i in range(n)
                    if (support >> i) & 1 for c in ("x", "z") for b in range(2)]
            return len(rref_fp(cols, 2)[1])

        assert rank(-1) == len(rows) == 2 * (n-k)
        if k:
            assert mask.bit_count() == d and mask < 1 << n
            assert 4*d - rank(mask) > len(rows) - rank(~mask)
        else:
            assert mask is None
        count += comb(n, d-1)
    assert count == 15_554_466


def adjoint_dimension(rows):
    """Solve A_i X = X^T A_i on binary check labels for all sites i."""
    b = len(rows)
    pivots = {}
    for site in range(len(rows[0]["x"])):
        # Trace of the product in the basis 1, omega of GF(4).
        def pairing(v, w):
            return ((v & 1)*(w >> 1) ^ (v >> 1)*(w & 1) ^ (v >> 1)*(w >> 1))

        pairs = [(r["x"][site], r["z"][site]) for r in rows]
        a = [sum((pairing(x, v) ^ pairing(z, u)) << j for j, (u, v) in enumerate(pairs))
             for x, z in pairs]
        for j in range(b):
            for i in range(j):
                # X is packed by columns. Compare entries ij and ji of A_i X.
                eq = (a[i] << (j*b)) ^ (a[j] << (i*b))
                while eq:
                    h = eq.bit_length()-1
                    if h not in pivots:
                        pivots[h] = eq
                        break
                    eq ^= pivots[h]
    return b*b-len(pivots)


def test_local_scalars(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_arcs import seeds as arcs
    from scripts.certify_curves import ququart
    from scripts.certify_elliptic import seeds

    targets = {(21, 7), (21, 9), (23, 9), (23, 11), (24, 12), (25, 13), (25, 15),
               (26, 10), (27, 11), (28, 12), (30, 12), (30, 14)}
    measured = {}
    for _, n, k, d, tab in [*ququart(), *seeds()]:
        if (n, k) in targets or (n, k, d) == (24, 8, 8):
            assert (n, k) not in measured
            measured[n, k] = adjoint_dimension(tab["generators"])
    assert measured == {pair: 1 for pair in targets | {(24, 8)}}
    controls = {}
    for _, n, k, _, tab in arcs():
        if (n, k) in {(26, 16), (30, 20)}:
            rows = tab["generators"]
            expanded = rows + [{c: [[0, 2, 3, 1][x] for x in r[c]] for c in "xz"} for r in rows]
            controls[n, k] = adjoint_dimension(expanded)
    assert controls == {(26, 16): 2, (30, 20): 2}


def test_curve_pool_linearity(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from certbounds.stabilizer import FiniteField, default_field_spec, rank_gf
    from scripts.certify_curves import evaluation
    from scripts.certify_elliptic import columns

    field = FiniteField.from_field_spec(default_field_spec(16))
    old_count = 0
    for g, r, size, sizes in [
        (1, 6, 25, (21, 23, 24, 25)),
        (1, 7, 25, (21,)),
        (1, 7, 24, (23,)),
        (2, 8, 33, (26, 27, 28, 30)),
        (2, 9, 33, (30,)),
        (1, 8, 24, (24,)),
        (1, 5, 25, (25,)),
    ]:
        if (g, r) == (1, 8):
            pool = list(columns())
        else:
            d = r-g+1
            pool = list(evaluation(d, sizes[0], g))
            assert all(list(evaluation(d, n, g)) == pool for n in sizes)
            if r != 5:
                old_count += sum(comb(size, n) for n in sizes)
        assert len(pool) == size and all(len(p) == r and any(p) for p in pool)
        assert rank_gf(pool, field) == r
        products = [[field.mul(x, field.pow(y, 4)) for x in p for y in p] for p in pool]
        assert rank_gf(products, field) == size - int(r == 5)
        for n in sizes:
            lower = n-r-g+1
            assert 2*lower > n and 5*lower > 4*(n-r+2)
    assert old_count == 5_653_514
