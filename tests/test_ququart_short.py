"""Exercise the short ququart exclusion and the exact dual it accompanies."""

from copy import deepcopy
import json
import subprocess
from unittest.mock import patch

import pytest
import yaml

from certbounds import ququart_short as short
from certbounds.lrat import verify_certificate_math
from certbounds.semantics import validate_cell_semantics


def test_exhaustion():
    counts = short.check_projection()
    assert counts[:3] == (3, 22, 341)
    assert counts[3:8] == (245, 1311, 3114, 1165, 861)
    assert counts[8:] == (861, 0, 0, 0, 0)


@pytest.mark.parametrize("n,k,upper", [(7, 1, 3), (8, 0, 4)])
def test_short_certificate(repo_root, schema_bundle, n, k, upper):
    path = repo_root / f"cells/q=04/n={n:04d}/k={k:04d}.yaml"
    cell = yaml.safe_load(path.read_bytes())
    entry = cell["certified"]["d_upper"]
    assert entry["value"] == upper == cell["certified"]["d_lower"]["value"]
    assert entry["trust_level"] == "L2"
    assert entry["scope"]["code_family"] == "additive_stabilizer"
    old = [e["bound"] for e in cell["history"] if e["direction"] == "upper"][-1]
    assert old["value"] == upper + 1 and old["trust_level"] == "L3"
    digest = entry["certificate"]["artifact_id"].removeprefix("sha256:")
    cert = json.loads((repo_root / f"certificates/sha256/{digest[:2]}/{digest}.cert.json").read_bytes())
    mode = "degenerate" if k else "pure"
    assert cert["parameters"] == dict(q=4, n=n, k=k, d_target=upper+1, distance_mode=mode)
    assert cert["lp_farkas"]["encoding_profile"] == short.PROFILE
    assert not verify_certificate_math(cert)
    for key, val in (("q", 2), ("distance_mode", "pure" if k else "degenerate"), ("n", n+1)):
        mutant = deepcopy(cert)
        mutant["parameters"][key] = val
        assert verify_certificate_math(mutant)
    for key in ("rows_sha256", "multipliers"):
        mutant = deepcopy(cert)
        lp = mutant["lp_farkas"]
        if key == "multipliers":
            for y in ("y_eq", "y_ub"):
                lp[y] = ["0"] * len(lp[y])
        else:
            lp[key] = "sha256:" + "0"*64
        assert verify_certificate_math(mutant)
    entry["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root / "certificates"],
                                     repo_root=repo_root)
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)


@pytest.mark.parametrize("params", [(7, True, 4), (8, 0, 5.0), (9, 3, 4), (7, 1, 3), (8, 1, 5)])
def test_range(params):
    with pytest.raises(ValueError, match="unsupported"):
        short.build_cases(*params)


def test_checker_fails_closed():
    with patch.object(subprocess, "run", side_effect=FileNotFoundError):
        with pytest.raises(ValueError, match="unavailable"):
            short.check_projection.__wrapped__()
    for values in ((), short.EXPECTED[:-1], (*short.EXPECTED[:-1], 1)):
        answer = subprocess.CompletedProcess([], 0, " ".join(map(str, values)))
        with patch.object(subprocess, "run", return_value=answer):
            with pytest.raises(ValueError, match="unexpected"):
                short.check_projection.__wrapped__()
