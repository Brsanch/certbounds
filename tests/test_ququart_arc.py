"""Replay the ququart finite obstruction, duals and envelope restrictions."""

from copy import deepcopy
import json
import subprocess
from unittest.mock import patch

import pytest
import yaml

from certbounds import ququart_arc
from certbounds.lrat import verify_certificate_math
from certbounds.semantics import validate_cell_semantics

# (n,k,d_upper) after the exclusion. Include both n−t=14 and n−t=15.
CASES = (
    (18, 10, 4), (19, 9, 5), (20, 8, 6), (21, 7, 7), (22, 6, 8),
    (19, 11, 4), (20, 10, 5), (21, 9, 6), (22, 8, 7), (23, 7, 8),
    (24, 6, 9), (25, 5, 10), (26, 4, 11),
)


def load(repo_root, n, k):
    path = repo_root / f"cells/q=04/n={n:04d}/k={k:04d}.yaml"
    cell = yaml.safe_load(path.read_bytes())
    entry = cell["certified"]["d_upper"]
    digest = entry["certificate"]["artifact_id"].removeprefix("sha256:")
    cert = repo_root / f"certificates/sha256/{digest[:2]}/{digest}.cert.json"
    return path, cell, json.loads(cert.read_bytes())


def test_arc_replay():
    count, fields, rejected, overlap, functions = ququart_arc.check_arc()
    assert (count, fields, rejected) == (3470, 4, 80)
    assert (overlap, functions) == (6, 2058)


@pytest.mark.parametrize("n,k,upper", CASES)
def test_arc_certificates(repo_root, n, k, upper):
    _, cell, cert = load(repo_root, n, k)
    bound = cell["certified"]["d_upper"]
    assert (bound["trust_level"], bound["value"]) == ("L2", upper)
    assert bound["scope"]["code_family"] == "additive_stabilizer"
    assert bound["scope"]["distance_mode"] == "degenerate"
    old = [e["bound"] for e in cell["history"] if e["direction"] == "upper"]
    assert old[-1]["value"] == upper + 1
    assert cert["lp_farkas"]["encoding_profile"] == ququart_arc.PROFILE
    assert cert["parameters"] == dict(q=4, n=n, k=k, d_target=upper+1, distance_mode="degenerate")
    assert not verify_certificate_math(cert)


@pytest.mark.parametrize("n,k,d", [
    (17, 9, 5),   # Enough checks but only seventeen sites after projection.
    (18, 12, 4),  # Only three blocks.
    (18, 10, 4), (18, 10, 6), (18, 9, 5), (28, 0, 15), (18, 10, 5.0),
])
def test_arc_range(n, k, d):
    with pytest.raises(ValueError):
        ququart_arc.build_cases(n, k, d)


def test_arc_rejects_wrong_scope_and_bad_duals(repo_root, schema_bundle):
    path, cell, cert = load(repo_root, 18, 10)
    for key, val in (("q", 2), ("distance_mode", "pure"), ("d_target", 4)):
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
            lp[key] = "sha256:" + "f"*64
        assert verify_certificate_math(mutant)
    cell["certified"]["d_upper"]["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root / "certificates"],
                                     repo_root=repo_root)
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)


def test_arc_checker_failures_are_fatal():
    # Call the uncached entry so other tests can keep their valid replay.
    with patch.object(subprocess, "run", side_effect=FileNotFoundError):
        with pytest.raises(ValueError, match="unavailable"):
            ququart_arc.check_arc.__wrapped__()
    for answer in ("", "3469 4 80 6 2058", "3470 4 80 14 2058", "3470 4 80 6 0"):
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, answer)):
            with pytest.raises(ValueError, match="unexpected"):
                ququart_arc.check_arc.__wrapped__()
