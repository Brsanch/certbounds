"""Reproduce the archived matrices and distinguish individual from universal distance."""

from itertools import combinations
import json
from math import comb
from random import Random

import yaml

from certbounds.cut_rank import _binary_failure
from certbounds.semantics import jcs_sha256
from certbounds.stabilizer import rref_fp


def test_binary_prefixes():
    rng = Random(712)
    for width in (2, 4):
        for n in range(3, 9):
            for t in range(1, n + 1):
                rows = [[rng.randrange(2) for _ in range(width*n)] for _ in range(width*t+2)]
                def fails(sites):
                    cols = [[r[i*width+j] for r in rows] for i in sites for j in range(width)]
                    return len(rref_fp(cols, 2)[1]) != t*width
                assert _binary_failure(rows, n, width, t) == next(
                    (s for s in combinations(range(n), t) if fails(s)), None)
    # A dependency occurring only on the very last support must be visited.
    rows = [[int(i == j) for j in range(120)] for i in range(119)]
    rows.append([0]*120)
    for j in range(23, 29):
        rows[4*j][119] = 1
    assert _binary_failure(rows, 30, 4, 7) == tuple(range(23, 30))


# One support of a minimum logical word per explicit tableau, in generator order.
SUPPORTS = (
    39, 39, 2059, 131079, 15, 32779, 135, 263, 519, 263, 268435463, 203,
    117, 117, 203, 203, 302, 302, 302, 302, 302, 302, 111, 189,
    63, 207, 63, 63, 207, 207, 63, 63, 63, 207, 414, 819,
    819, 13059, 63, 207, 414, 783, 494, 494, 351, 351, 351, 635,
    3483, 942, 942, 1906, 14869, 6547, 6547, 253, 253, 253, 829, 247,
    247, 505, 1657, 63, 399, 111, 111, 246, 822, 63, 207, 126,
    126,
)


def test_evaluations(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_curves import ququart, ternary
    from scripts.certify_cut_ranks import certificate

    count = 0
    for (q, n, k, d, tab), mask in zip([*ternary(), *ququart()], SUPPORTS, strict=True):
        cert = certificate(q, n, k, d, tab)
        digest = jcs_sha256(cert)
        key = digest.split(":")[1]
        assert json.loads((repo_root / "certificates" / "sha256" / key[:2] /
                           f"{key}.cert.json").read_bytes()) == cert
        data = yaml.safe_load((repo_root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml").read_bytes())
        refs = [data["certified"]["d_lower"]] + [
            h["bound"] for h in data["history"] if h["direction"] == "lower"]
        assert any(b.get("verification_id") == digest and b["value"] == d for b in refs)
        rows = tab["generators"]
        p = 3 if q == 3 else 2
        bits = 1 if q == 3 else 2
        assert mask.bit_count() == d and mask < 1 << n

        def rank(support):
            cols = [[(r[c][i] >> b) % p for r in rows] for i in range(n)
                    if (support >> i) & 1 for c in ("x", "z") for b in range(bits)]
            return len(rref_fp(cols, p)[1])

        assert rank(-1) == len(rows) == bits * (n-k)
        assert 2 * bits * d - rank(mask) > len(rows) - rank(~mask)
        count += comb(n, d-1)
    assert count == 9_046_379
