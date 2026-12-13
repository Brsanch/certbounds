"""Additive cut ranks, trace coordinates and both ternary incidence cases."""

from copy import deepcopy
from itertools import combinations
import json

import pytest
import yaml

from certbounds import ternary_spread
from certbounds.lrat import verify_certificate_math
from certbounds.semantics import jcs_sha256, validate_cell_semantics


def record(root, q, n, k, side, expected=None):
    path = root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"
    cell = yaml.safe_load(path.read_bytes())
    digest = cell["certified"][side]["verification_id"]
    if expected is not None and digest != jcs_sha256(expected):
        # Propagation also prefers a narrower family at equal distance.
        active = cell["certified"][side]
        target = expected["parameters"]["d_target"]
        if active["value"] == target:
            assert expected["stabilizer"]["linearity"] == "fp_additive"
            assert active["scope"]["code_family"] == "fq_linear_stabilizer"
            assert active["certificate"]["certificate_kind"] == "propagation_step"
        else:
            assert active["value"] > target
        digest = jcs_sha256(expected)
        assert any(h["direction"] == "lower" and h["bound"].get("verification_id") == digest
                   for h in cell["history"])
    key = digest.split(":")[1]
    proof = json.loads((root / "certificates" / "sha256" / key[:2] / (key+".cert.json")).read_bytes())
    assert jcs_sha256(proof) == digest
    return path, cell, proof


def test_constructions(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_frobenius import additive_seeds, linear_seeds
    from scripts.certify_cut_ranks import certificate

    seen = set()
    mds = set()
    for q, n, k, d, tab in [*additive_seeds(), *linear_seeds()]:
        _, cell, cert = record(repo_root, q, n, k, "d_lower", certificate(q, n, k, d, tab))
        assert cert == certificate(q, n, k, d, tab)
        assert not verify_certificate_math(cert)
        if n-k == 2*(d-1):
            assert cell["certified"]["d_upper"]["value"] == d
            mds.add((n, k, d))
        seen.add((n, k))
    assert len(seen) == 37
    assert mds == {(13, 7, 4), (15, 9, 4), (17, 11, 4), (12, 4, 5), (13, 5, 5),
                   (15, 7, 5), (16, 8, 5), (16, 6, 6), (17, 5, 7)}


def test_frobenius_trace_and_power_sums(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_frobenius import mul, FORMS

    def power(x, k):
        a = 1
        for _ in range(k):
            a = mul(a, x)
        return a

    def trace(v):
        return v ^ power(v, 2) ^ power(v, 4) ^ power(v, 8)

    dual = (9, 4, 2, 1)
    assert 6 not in {power(x, 3) for x in range(16)}
    assert [[trace(mul(x, 1 << i)) for i in range(4)] for x in dual] == [
        [int(i == j) for i in range(4)] for j in range(4)]
    m = sum(trace(mul(6, mul(a ^ b, mul(a, b)))) << i
            for i, (a, b) in enumerate(combinations(dual, 2)))
    assert FORMS[17, 7] == [m]*17
    for exponent in range(16):
        total = 0
        for x in range(16):
            total ^= power(x, exponent)
        assert total == int(exponent == 15)


def test_additive_scope_and_failures(repo_root, schema_bundle):
    path, cell, cert = record(repo_root, 4, 17, 5, "d_lower")
    assert cert["stabilizer"]["linearity"] == "fp_additive"
    cell["certified"]["d_lower"]["scope"]["code_family"] = "fq_linear_stabilizer"
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root/"certificates"], repo_root=repo_root)
    assert any(e.code == "family_linearity_mismatch" for e in errors)
    short = deepcopy(cert)
    short["stabilizer"]["generators"].pop()
    assert verify_certificate_math(short)
    corrupt = deepcopy(cert)
    corrupt["stabilizer"]["generators"][0]["x"][0] ^= 1
    assert verify_certificate_math(corrupt)
    # An isotropic full-rank stabilizer with a zero site must still fail a support test.
    cert["parameters"].update(n=3, k=1, d_target=2)
    cert["stabilizer"]["generators"] = [
        dict(x=[0]*3, z=[(v if i == j else 0) for i in range(3)])
        for j in (0, 1) for v in (1, 2)]
    assert any("syndrome" in e.message for e in verify_certificate_math(cert))


@pytest.mark.parametrize(("n", "k", "d"), [(29, 24, 3), (30, 23, 4)])
def test_partial_spread(n, k, d, repo_root, schema_bundle):
    path, cell, cert = record(repo_root, 3, n, k, "d_upper")
    assert cell["certified"]["d_lower"]["value"] == cell["certified"]["d_upper"]["value"] == d-1
    assert not verify_certificate_math(cert)
    pure, impure = ternary_spread.build_cases(n, k, d)
    assert pure.eq_rhs == [1, 121, 377]
    assert pure.eq_rows[-1] == [0, 0, 1, 2, 3]
    assert impure.ub_rhs == [5, -29, 80]
    for key in ("y_eq", "y_ub"):
        bad = deepcopy(cert)
        bad["lp_farkas"][key] = ["0"] * len(bad["lp_farkas"][key])
        assert verify_certificate_math(bad)
    for key, val in (("q", 2), ("n", 28), ("k", 21), ("d_target", d+1), ("distance_mode", "pure")):
        bad = deepcopy(cert)
        bad["parameters"][key] = val
        assert verify_certificate_math(bad)
    cell["certified"]["d_upper"]["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root/"certificates"], repo_root=repo_root)
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)
