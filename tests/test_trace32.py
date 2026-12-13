"""Check the binary trace family, its exact distances and field of linearity."""

from copy import deepcopy
import json
from math import comb

import yaml

from certbounds.cut_rank import _ququart_interpolation, verify_cut_rank
from certbounds.semantics import jcs_sha256
from certbounds.stabilizer import rref_fp, validate_stabilizer_tableau


def endomorphism_dimension(rows):
    """Dimension of the binary block-diagonal stabilizer of the row space."""
    bits = [[(u >> b) & 1 for pair in zip(row["x"], row["z"], strict=True)
             for u in pair for b in (0, 1)] for row in rows]
    reduced, pivots = rref_fp(bits, 2)
    n = len(bits[0]) // 4
    # Each free column gives one equation characterizing membership in C.
    relations = [[j] + [p for p, v in zip(pivots, reduced, strict=True) if v[j]]
                 for j in range(4*n) if j not in pivots]
    basis = {}
    for v in bits:
        # Symbols for the four output bits at each site use disjoint nibbles.
        linear = [sum(v[j//4*4+i] << (4*j+i) for i in range(4)) for j in range(4*n)]
        for rel in relations:
            equation = 0
            for j in rel:
                equation ^= linear[j]
            while equation:
                pivot = equation.bit_length()
                if pivot not in basis:
                    basis[pivot] = equation
                    break
                equation ^= basis[pivot]
    return 16*n - len(basis)


def test_trace_quotients(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_trace32 import mul, pairing, quotient

    def trace_product(v, w):
        return ((v & 1)*(w >> 1) ^ (v >> 1)*(w & 1) ^ (v >> 1)*(w >> 1))

    for a in range(1, 32):
        table = quotient(a)
        assert len(set(table)) == 16
        radical = next(x for x in range(1, 32) if table[x] == (0, 0))
        assert mul(a, mul(radical, mul(radical, radical))) == 1
        for i, (x, z) in enumerate(table):
            for j, (u, v) in enumerate(table):
                assert table[i ^ j] == (x ^ u, z ^ v)
                assert pairing(a, i, j) == trace_product(x, v) ^ trace_product(z, u)


def test_trace_witnesses(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_cut_ranks import certificate
    from scripts.certify_trace32 import seeds

    # Support masks for words of weight d, logical whenever k is positive.
    masks = (
        63, 119, 63, 878, 127, 247, 253, 127, 191,
        351, 255, 831, 255, 763, 2003, 3322, 479, 255,
        831, 3135, 3135, 255, 863, 3307, 383, 255, 831,
        703, 1662, 831, 1531, 1531, 3511, 1951, 895, 1663,
        2495, 2527, 895, 991, 2035, 3830, 13286, 20275, 991,
        1279, 3054, 3311, 511, 3998, 7804, 1531, 2807, 6967,
        959, 3983, 6719, 1981, 5807, 5807, 3327, 3327, 12543,
        3327, 3951, 10236, 18143, 73081, 3951, 1535, 2815, 2815,
        13119, 197439, 1535, 3581, 9695, 3063, 3903, 11774, 24556,
        24556, 125711, 16357, 14075, 24046, 77175, 77175, 129372, 129372,
    )
    covered = 0
    seen = set()
    for seed, mask in zip(seeds(), masks, strict=True):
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
        assert q == 4 and not verify_cut_rank(cert, "trace")
        rows = tab["generators"]
        assert endomorphism_dimension(rows) == 1

        def rank(sites):
            cols = [[(r[c][i] >> b) & 1 for r in rows] for i in range(n)
                    if (sites >> i) & 1 for c in ("x", "z") for b in range(2)]
            return len(rref_fp(cols, 2)[1])

        assert mask.bit_count() == d and mask < 1 << n
        assert 4*d - rank(mask) > (len(rows) - rank(~mask) if k else 0)
        covered += comb(n, d-1)
        seen.add((n, k))
    assert len(seen) == 90 and covered == 482_592_018
    # A diagonal copy of the binary four-space admits every common 4x4 map.
    control = [dict(x=[i, i], z=[j, j]) for i, j in [(1, 0), (2, 0), (0, 1), (0, 2)]]
    assert endomorphism_dimension(control) == 16


def test_interpolation_requires_the_actual_matrix(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_cut_ranks import certificate
    from scripts.certify_trace32 import seeds

    cert = next(certificate(*s) for s in seeds() if s[1:3] == (30, 4))
    tab = cert["stabilizer"]
    checked, errors = validate_stabilizer_tableau(
        cert["field_spec"], cert["parameters"], tab, display_path="test")
    assert not errors
    rows = checked.g_tilde
    assert _ququart_interpolation(rows, 30, 10)
    assert not _ququart_interpolation(rows[:49], 30, 10)
    assert not _ququart_interpolation([r[:4] + r[:4] + r[8:] for r in rows], 30, 10)
    assert not _ququart_interpolation([[0] + r[1:] for r in rows], 30, 10)
    for j in (6, 49):
        altered = deepcopy(rows)
        altered[j][-1] ^= 1
        assert not _ququart_interpolation(altered, 30, 10)

    # An invertible row operation preserves the code, but the large instance
    # then has neither a recognized interpolation proof nor a small cut count.
    gen = tab["generators"]
    gen[49], gen[48] = gen[48], gen[49]
    assert any("support limit" in d.message for d in verify_cut_rank(cert, "test"))
    gen[49], gen[48] = gen[48], gen[49]
    saved = gen[-1]
    gen[-1] = gen[0]
    assert verify_cut_rank(cert, "test")
    gen[-1] = saved
    gen[-1]["x"][0] ^= 1
    assert verify_cut_rank(cert, "test")


def test_distance_nine_code_has_no_proper_distance_nine_enlargement(repo_root, monkeypatch):
    """Cover all 2^40 syndromes using four 20-bit projections."""
    from itertools import combinations

    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_trace32 import seeds

    tab = next(t for _, n, k, _, t in seeds() if (n, k) == (30, 10))
    rows = tab["generators"]
    assert len(rows) == 40
    cols = [[(v[key][s] >> i) & 1 for v in rows]
            for s in range(30) for key in ("x", "z") for i in range(2)]

    def projection(start):
        # Reduce modulo the 20 independent columns of five fixed sites.
        base, pivots = rref_fp(cols[4*start:4*start+20], 2)
        assert len(pivots) == 20
        free = [j for j in range(40) if j not in pivots]
        result = []
        for j in range(40):
            unit = [int(j == i) for i in range(40)]
            v = base[pivots.index(j)] if j in pivots else unit
            result.append([v[i] for i in free])
        return result

    def packed(bits):
        return sum(b << i for i, b in enumerate(bits))

    def image(v, basis):
        value = 0
        for i, u in enumerate(basis):
            if (v >> i) & 1:
                value ^= u
        return value

    def missing(start, matrix):
        basis = [packed(v) for v in matrix]
        spaces = []
        for s in range(30):
            block = [image(packed(v), basis) for v in cols[4*s:4*s+4]]
            if start <= s < start+5:
                assert not any(block)
                continue
            space = [0]
            for x in block:
                space += [v ^ x for v in space]
            spaces.append(space)
        seen = bytearray(1 << 20)
        for a, b, c in combinations(spaces, 3):
            for x in a:
                for y in b:
                    t = x ^ y
                    for z in c:
                        seen[t ^ z] = 1
        return {x for x, bit in enumerate(seen) if not bit}

    starts = (0, 5, 10, 15)
    projections = [projection(s) for s in starts]
    a, b, c, d = [missing(s, m) for s, m in zip(starts, projections, strict=True)]
    assert (len(a), len(b), len(c), len(d)) == (510, 493, 487, 495)
    # The first two projections together are an isomorphism. Express the
    # last two in those coordinates and rule out simultaneous omissions.
    matrix, pivots = rref_fp([w+x+y+z for w, x, y, z in zip(*projections, strict=True)], 2)
    assert list(pivots) == list(range(40))
    basis = [packed(v[40:]) for v in matrix]
    left = [image(x, basis[:20]) for x in a]
    right = [image(y, basis[20:]) for y in b]
    residual = [(u ^ v) >> 20 for u in left for v in right if ((u ^ v) & ((1 << 20)-1)) in c]
    assert len(residual) == 114
    assert d.isdisjoint(residual)


def test_trace_kernel(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_cut_ranks import certificate
    from scripts.certify_trace32 import mul
    from scripts.certify_trace_kernel import DATA, locus, power, seeds

    def multiply(f, h):
        product = [0] * (len(f)+len(h)-1)
        for i, a in enumerate(f):
            for j, b in enumerate(h):
                product[i+j] ^= mul(a, b)
        return product

    def trim(f):
        while f and f[-1] == 0:
            f.pop()

    for case, seed in zip(DATA, seeds(), strict=True):
        n, r, omitted, coefficients, exponent = case
        points = dict(locus(omitted, coefficients, exponent))
        assert len(points) == n and all(points.values())
        f = [1]
        for _ in range(exponent):
            f = multiply(f, coefficients)
        assert len(f) <= r
        cube = multiply(f, multiply(f, f))
        p = [1]
        for x in points:
            p = multiply(p, [x, 1])
        derivative = [v if i % 2 else 0 for i, v in enumerate(p) if i]
        trim(derivative)
        assert 0 <= len(derivative)-len(cube) <= n-3*r+1
        if r == 7:
            # The quadratic is irreducible. Check the two cosets by
            # reducing (x+X)^11 modulo the quadratic at all finite x.
            assert all(mul(22, mul(x, x)) ^ mul(19, x) ^ 19 for x in range(32))
            for x in range(32):
                u, v = 1, 0
                for _ in range(11):
                    # X^2 = 12 X + 12.
                    u, v = mul(x, u) ^ mul(12, v), u ^ mul(x ^ 12, v)
                assert (x in points) == bool(v)
        while len(derivative) >= len(cube):
            c = mul(derivative[-1], power(cube[-1], 30))
            shift = len(derivative)-len(cube)
            for i, v in enumerate(cube):
                derivative[i+shift] ^= mul(c, v)
            trim(derivative)
        assert not derivative
        q, length, k, d, tab = seed
        assert (q, length, k, d) == (4, n, n-(5*r-1)//2, r+1)
        cert = certificate(*seed)
        assert not verify_cut_rank(cert, "kernel")
        digest = jcs_sha256(cert)
        key = digest.split(":")[1]
        path = repo_root / "certificates" / "sha256" / key[:2] / f"{key}.cert.json"
        assert json.loads(path.read_bytes()) == cert
        data = yaml.safe_load((repo_root / f"cells/q=04/n={n:04d}/k={k:04d}.yaml").read_bytes())
        refs = [data["certified"]["d_lower"]] + [
            h["bound"] for h in data["history"] if h["direction"] == "lower"]
        assert any(b.get("verification_id") == digest and b["value"] == d for b in refs)
        if r == 3:
            assert data["certified"]["d_upper"]["value"] == d
        rows = tab["generators"]
        assert endomorphism_dimension(rows) == 1
        cols = [[(v[c][s] >> j) & 1 for v in rows] for s in range(n)
                for c in ("x", "z") for j in range(2)]
        assert 4*d - len(rref_fp(cols[:4*d], 2)[1]) > len(rows) - len(rref_fp(cols[4*d:], 2)[1])


def test_binary_quotients(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from certbounds.cut_rank import _binary_failure
    from scripts.certify_binary_quotients import quadratic, quartic, seeds
    from scripts.certify_cut_ranks import certificate

    for seed in [*map(quadratic, range(16, 33)), quartic()]:
        q, n, k, d, tab = seed
        cert = certificate(*seed)
        rows = tab["generators"]
        assert q == 4 and len(rows) == 2*(n-k) == 5*(d-1)-1
        assert endomorphism_dimension(rows) == 1
        if n <= 30:
            assert not verify_cut_rank(cert, "binary quotient")
        else:
            # The two extra lengths are outside the registry checker limit.
            checked, errors = validate_stabilizer_tableau(
                cert["field_spec"], cert["parameters"], tab, display_path="test")
            assert not errors
            assert _binary_failure(checked.g_tilde, n, 4, d-1) is None
        cols = [[(v[c][s] >> j) & 1 for v in rows] for s in range(n)
                for c in ("x", "z") for j in range(2)]
        assert 4*d - len(rref_fp(cols[:4*d], 2)[1]) > len(rows) - len(rref_fp(cols[4*d:], 2)[1])

    installed = list(seeds())
    assert len(installed) == 9
    for seed in installed:
        _, n, k, d, _ = seed
        cert = certificate(*seed)
        digest = jcs_sha256(cert)
        key = digest.split(":")[1]
        path = repo_root / "certificates" / "sha256" / key[:2] / f"{key}.cert.json"
        assert json.loads(path.read_bytes()) == cert
        data = yaml.safe_load((repo_root / f"cells/q=04/n={n:04d}/k={k:04d}.yaml").read_bytes())
        assert data["certified"]["d_lower"]["verification_id"] == digest
        assert data["certified"]["d_lower"]["value"] == data["certified"]["d_upper"]["value"] == d


def test_quartic_parity(repo_root, monkeypatch):
    """The sum of local Pfaffians vanishes on the whole commutation kernel."""
    from itertools import combinations
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_binary_quotients import site

    pivots = {}
    kernel = []
    for x in range(32):
        block = site(x, 5)
        for index, (a, b) in enumerate(combinations(range(4), 2)):
            # Pull one elementary alternating form back to the 24 checks.
            col = sum((((v >> a & w >> b) ^ (v >> b & w >> a)) & 1) << j
                      for j, (v, w) in enumerate(combinations(block, 2)))
            relation = 1 << (6*x + index)
            while col:
                p = col.bit_length()
                if p not in pivots:
                    pivots[p] = col, relation
                    break
                u, v = pivots[p]
                col ^= u
                relation ^= v
            else:
                kernel.append(relation)
    assert len(pivots) == 136 and len(kernel) == 56

    def total(v):
        return sum(((b & b >> 5) ^ (b >> 1 & b >> 4) ^ (b >> 2 & b >> 3)) & 1
                   for b in (v >> (6*x) for x in range(32))) % 2

    assert not any(map(total, kernel))
    assert not any(total(u ^ v) for u, v in combinations(kernel, 2))
