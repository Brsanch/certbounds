"""Check the uniform-projection argument and all four binary case duals."""

from copy import deepcopy
from itertools import product
import json
from math import comb

import pytest
import yaml

from certbounds import binary_lp, residue
from certbounds.lrat import verify_certificate_math
from certbounds.semantics import jcs_sha256


def test_mixed_difference():
    # Four independent columns and their sum mod 4 give strength four.
    totals = {}
    for a, b in product((0, 1), repeat=2):
        values = ((a, b, c, d, (a+b+c+d) % 4) for c, d in product(range(4), repeat=2))
        totals[a, b] = sum(comb(5 - v.count(0), 2) for v in values)
    assert totals[1, 1] - totals[1, 0] - totals[0, 1] + totals[0, 0] == 16
    with pytest.raises(ValueError):
        residue.build_cases(27, 15, 4)


@pytest.mark.parametrize("n,k,d", residue.TARGETS)
def test_residue_certificates(n, k, d, repo_root):
    cases = residue.build_cases(n, k, d)
    original = binary_lp.build_cases(n, k, d)
    assert len(cases) == 4
    for i, case in enumerate(cases):
        if i in (0, 2):
            assert case == original[i]
        else:
            assert case.ub_names[-1] == "weight_two_mod_three"
            assert case.ub_rhs[-1] == -1
            assert case.ub_rows[-1] == [-int(j % 3 == 2) for j in range(n+1)]
    cell = yaml.safe_load((repo_root / f"cells/q=02/n={n:04d}/k={k:04d}.yaml").read_bytes())
    assert cell["certified"]["d_lower"]["value"] == cell["certified"]["d_upper"]["value"] == d-1
    digest = cell["certified"]["d_upper"]["verification_id"]
    h = digest.split(":")[1]
    cert = json.loads((repo_root / "certificates" / "sha256" / h[:2] / (h+".cert.json")).read_bytes())
    assert jcs_sha256(cert) == digest
    assert cert["lp_farkas"]["encoding_profile"] == residue.PROFILE
    assert not verify_certificate_math(cert)
    for name in ("y_eq", "y_ub"):
        bad = deepcopy(cert)
        bad["lp_farkas"][name].pop()
        assert verify_certificate_math(bad)
    wrong = deepcopy(cert)
    wrong["parameters"]["distance_mode"] = "pure"
    assert verify_certificate_math(wrong)


def test_shadow_pair_capacity(repo_root):
    from certbounds import shadow_pairs
    from certbounds.lp_bounds import _krawtchouk_q2_table

    case, = shadow_pairs.build_cases(19, 0, 8)
    assert case.ub_rhs[-1] == 513 * 2**19
    table = _krawtchouk_q2_table(2, 19)
    assert case.ub_rows[-1] == [
        (-1)**i * (513*table[1][i] + 153*table[3][i] + 10*table[5][i])
        for i in range(20)]
    for params in [(19, 1, 8), (19, 0, 7), (19, False, 8)]:
        with pytest.raises(ValueError):
            shadow_pairs.build_cases(*params)
    cell = yaml.safe_load((repo_root / "cells/q=02/n=0019/k=0000.yaml").read_bytes())
    assert cell["certified"]["d_lower"]["value"] == cell["certified"]["d_upper"]["value"] == 7
    digest = cell["certified"]["d_upper"]["verification_id"]
    h = digest.split(":")[1]
    cert = json.loads((repo_root / "certificates" / "sha256" / h[:2] / (h+".cert.json")).read_bytes())
    assert cert["lp_farkas"]["encoding_profile"] == shadow_pairs.PROFILE
    assert jcs_sha256(cert) == digest
    assert not verify_certificate_math(cert)
    bad = deepcopy(cert)
    bad["lp_farkas"]["y_ub"][-1] = "0"
    assert verify_certificate_math(bad)
