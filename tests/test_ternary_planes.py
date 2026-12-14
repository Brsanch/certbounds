"""Positive controls, scope restrictions and end-to-end coupled plane replays."""

from copy import deepcopy
from itertools import product
import json
import math
from unittest.mock import patch

import pytest
import yaml

from certbounds import ternary_planes, ternary_shortening, ternary_spread
from certbounds.lrat import verify_certificate_math
from certbounds.semantics import validate_cell_semantics


def load(repo_root, n, k, side):
    path = repo_root / f"cells/q=03/n={n:04d}/k={k:04d}.yaml"
    cell = yaml.safe_load(path.read_bytes())
    key = cell["certified"][side]["verification_id"].split(":")[1]
    cert = json.loads((repo_root / "certificates" / "sha256" / key[:2] / (key + ".cert.json")).read_bytes())
    return path, cell, cert


def test_three_orbits():
    # Cross-check the support criterion by enumerating the entire stabilizer
    # and applying the four-weight term of the MacWilliams transform.
    from pathlib import Path
    root = Path(__file__).resolve().parents[1]
    _, cell, cert = load(root, 14, 7, "d_lower")
    assert cell["certified"]["d_lower"]["value"] == cell["certified"]["d_upper"]["value"] == 4
    assert not verify_certificate_math(cert)
    rows = cert["stabilizer"]["generators"]
    columns = list(zip(*(r["x"] + r["z"] for r in rows), strict=True))
    counts = [0]*15
    for coeffs in product(range(3), repeat=7):
        word = [sum(a*b for a, b in zip(coeffs, c, strict=True)) % 3 for c in columns]
        counts[sum(bool(x or z) for x, z in zip(word[:14], word[14:], strict=True))] += 1
    assert counts == [1] + [0]*9 + [84, 392, 686, 504, 520]
    for i, expected in enumerate([1, 0, 0, 0, 2254]):
        total = sum(counts[w] * (-1)**j * 8**(i-j) * math.comb(w, j) * math.comb(14-w, i-j)
                    for j in range(i+1) for w in range(15))
        assert total == 3**7 * expected
    rows[0]["x"][0] = (rows[0]["x"][0]+1) % 3
    assert verify_certificate_math(cert)


def test_extension_control():
    assert ternary_planes.check_planes(4) == ((180, 264, 1), (174, 210, 1), (189, 300, 1))
    with patch.object(ternary_planes.subprocess, "run", side_effect=FileNotFoundError):
        with pytest.raises(ValueError, match="unavailable"):
            ternary_planes.check_planes.__wrapped__(4)


@pytest.mark.parametrize("n, counts", [
    (11, ((1054, 5300), (1011, 4275), (1038, 4452))),
    (15, ((17967, 15960), (18180, 16554), (18346, 18754),
          (18006, 15369), (18756, 18432), (17877, 10683))),
])
def test_coupled_plane_ceiling(n, counts, repo_root, schema_bundle):
    path, cell, cert = load(repo_root, n, 0, "d_upper")
    assert ternary_planes.check_planes(n//2) == tuple((*row, 0) for row in counts)
    assert cell["certified"]["d_upper"]["value"] == cell["certified"]["d_lower"]["value"] == n//2
    assert not verify_certificate_math(cert)
    for key, val in (("q", 2), ("n", 13), ("k", 2), ("d_target", n//2), ("distance_mode", "degenerate")):
        mutant = deepcopy(cert)
        mutant["parameters"][key] = val
        assert verify_certificate_math(mutant)
    mutant = deepcopy(cert)
    proof = mutant["lp_farkas"]
    proof["y_eq"] = ["0"]*len(proof["y_eq"])
    proof["y_ub"] = ["0"]*len(proof["y_ub"])
    assert verify_certificate_math(mutant)
    cell["certified"]["d_upper"]["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root / "certificates"],
                                     repo_root=repo_root)
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)


@pytest.mark.parametrize("profile,n,k,d", [
    (ternary_shortening, 11, 2, 5),
    (ternary_spread, 29, 24, 3),
    (ternary_spread, 30, 23, 4),
])
def test_ternary_case_generators_preserve_certificates(profile, n, k, d, repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_binary_cases import certificate

    _, _, stored = load(repo_root, n, k, "d_upper")
    assert certificate(n, k, d, profile=profile) == stored


def test_shortening_replay_and_binding(repo_root, schema_bundle):
    path, cell, cert = load(repo_root, 11, 2, "d_upper")
    check = ternary_shortening
    assert cert["lp_farkas"]["encoding_profile"] == check.PROFILE
    assert check.check_shortening() == (check.PURE, check.IMPURE)
    assert not verify_certificate_math(cert)
    for key, value in (("q", 2), ("n", 12), ("k", 0), ("d_target", 6), ("distance_mode", "pure")):
        mutant = deepcopy(cert)
        mutant["parameters"][key] = value
        assert verify_certificate_math(mutant)
    for key in ("y_eq", "y_ub"):
        assert cert["lp_farkas"][key]
    mutant = deepcopy(cert)
    for key in ("y_eq", "y_ub"):
        mutant["lp_farkas"][key] = ["0"] * len(mutant["lp_farkas"][key])
    assert verify_certificate_math(mutant)
    cell["certified"]["d_upper"]["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root / "certificates"],
                                     repo_root=repo_root)
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)


def test_distance_six_dual_cannot_replace_the_finite_replay(repo_root):
    _, _, cert = load(repo_root, 11, 2, "d_upper")
    with patch.object(ternary_shortening, "check_shortening", side_effect=ValueError("replay failed")):
        errors = verify_certificate_math(cert)
    assert [(e.code, e.message) for e in errors] == [("lp_parameters_invalid", "replay failed")]


def test_shortening_rejects_incomplete_replay():
    check = ternary_shortening
    expected = (2, 6, 5, 4, 3, 0)
    assert check._counts(["3 2 1 1 0", "3 3 3 2 0"], expected) == expected
    for bad in ([], ["6 5 4 3 0"], ["3 2 1 1 0", "3 3 3 2 1"],
                ["3 2 1 1 0", "3 3 3 1 0"], ["3 2 1 1", "3 3 3 2 0"]):
        with pytest.raises(ValueError):
            check._counts(bad, expected)
    with patch.object(check.subprocess, "run", side_effect=FileNotFoundError):
        with pytest.raises(ValueError, match="unavailable"):
            check.check_shortening.__wrapped__()
