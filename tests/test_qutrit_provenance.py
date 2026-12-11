"""Replay the two prior-work comparisons documented in docs/design/cut_rank.md."""

from itertools import combinations, product
import json

import yaml

from certbounds.cut_rank import verify_cut_rank
from certbounds.stabilizer import rref_fp

# Mohamed Farhan S., doi:10.5281/zenodo.23295497, qutrit/q3_16_9_4.txt.
# CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). Separators omitted.
FARHAN = [list(map(int, row)) for row in (
    "10102020102020100121021212122121",
    "01010202010102022120121010212012",
    "10211021000000000121012110111011",
    "01110111000000001000100001210121",
    "00000000101210121022102201210121",
    "00000000011101110121012110001000",
    "00000000000000001122221122211112",
)]


def witness(root, n):
    cell = yaml.safe_load((root / f"cells/q=03/n={n:04d}/k={n-7:04d}.yaml").read_bytes())
    lower = cell["certified"]["d_lower"]
    key = lower["certificate"]["artifact_id"].split(":")[1]
    cert = json.loads((root / "certificates" / "sha256" / key[:2] / f"{key}.cert.json").read_bytes())
    assert not verify_cut_rank(cert, key)
    return lower, cert, [r["x"] + r["z"] for r in cert["stabilizer"]["generators"]]


def test_farhan_local_clifford_equivalence(repo_root):
    lower, _, rows = witness(repo_root, 16)
    assert lower["credits"]["construction"][0]["doi"] == "10.5281/zenodo.23295497"
    perm = [1, 6, 3, 8, 5, 2, 7, 4, 12, 9, 14, 11, 16, 13, 10, 15]
    blocks = "0120 0211 0212 0120 0210 0122 0121 0210 1201 2202 1001 1201 2102 1101 2002 2102"
    assert sorted(perm) == list(range(1, 17))
    transformed = []
    for row in rows:
        x, z = [], []
        for site, block in zip(perm, blocks.split(), strict=True):
            a, b, c, d = map(int, block)
            assert (a*d - b*c) % 3 == 1
            u, v = row[site-1], row[site-1+16]
            x.append((a*u + c*v) % 3)
            z.append((b*u + d*v) % 3)
        transformed.append(x + z)
    assert rref_fp(transformed, 3) == rref_fp(FARHAN, 3)


def span(rows):
    columns = list(zip(*rows, strict=True))
    for coeffs in product(range(3), repeat=len(rows)):
        yield [sum(a*b for a, b in zip(coeffs, col, strict=True)) % 3 for col in columns]


def weight_eight_count(rows):
    n = len(rows[0]) // 2
    return sum(sum(bool(v[i] or v[i+n]) for i in range(n)) == 8 for v in span(rows))


def test_farhan_punctures_and_distinct_registry_witness(repo_root):
    lower, cert, rows = witness(repo_root, 12)
    assert "construction" not in lower["credits"]
    assert weight_eight_count(rows) == 78

    # Solve the simultaneous isotropy equations for all column multipliers.
    products = [[u[i]*v[i+16] - u[i+16]*v[i] for i in range(16)]
                for u, v in combinations(FARHAN, 2)]
    reduced, pivots = rref_fp(products, 3)
    basis = []
    for free in sorted(set(range(16)) - set(pivots)):
        vector = [int(i == free) for i in range(16)]
        for pivot, row in zip(pivots, reduced, strict=True):
            vector[pivot] = -row[free] % 3
        basis.append(vector)
    assert len(basis) == 3
    words = [w for w in span(basis) if w.count(0) == 4]
    assert len(words) == 8 and [2, 1, 2, 0] * 4 in words
    for w in words:
        keep = [i for i, a in enumerate(w) if a]
        generators = [{"x": [v[i] for i in keep], "z": [w[i]*v[i+16] % 3 for i in keep]}
                      for v in FARHAN]
        cert["stabilizer"]["generators"] = generators
        assert not verify_cut_rank(cert, "puncture")
        assert weight_eight_count([g["x"] + g["z"] for g in generators]) == 50
