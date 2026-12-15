"""Regression and adversarial checks for the additive ququart ceilings."""

from copy import deepcopy
import json
import subprocess
from unittest.mock import patch

import pytest
import yaml

from certbounds import ququart_spectrum as spectrum
from certbounds.lrat import verify_certificate_math
from certbounds.semantics import jcs_sha256, validate_cell_semantics

# (n, k, current lower, certified upper) for the 27 even-redundancy
# Singleton cells that were open at 99cc548a.
CASES = (
    (10, 2, 4, 4), (12, 2, 5, 5), (13, 1, 6, 6), (13, 3, 5, 5),
    (14, 0, 7, 7), (14, 4, 5, 5), (14, 6, 4, 4), (15, 3, 6, 6),
    (15, 5, 5, 5), (16, 2, 7, 7), (16, 4, 6, 6), (17, 1, 7, 8),
    (17, 7, 5, 5), (18, 0, 8, 9), (18, 4, 7, 7), (18, 6, 6, 6),
    (18, 8, 5, 5), (19, 3, 7, 8), (19, 5, 7, 7), (19, 7, 6, 6),
    (20, 2, 8, 9), (20, 6, 6, 7), (21, 1, 9, 10), (21, 5, 7, 8),
    (22, 0, 10, 11), (22, 4, 8, 9), (23, 3, 9, 10),
)


def load(repo_root, n, k):
    path = repo_root / f"cells/q=04/n={n:04d}/k={k:04d}.yaml"
    cell = yaml.safe_load(path.read_bytes())
    entry = cell["certified"]["d_upper"]
    digest = entry["certificate"]["artifact_id"].removeprefix("sha256:")
    cert = repo_root / f"certificates/sha256/{digest[:2]}/{digest}.cert.json"
    return path, cell, json.loads(cert.read_bytes())


def test_spectrum_scope(repo_root):
    assert len(spectrum.TARGETS) == len(CASES) == 27
    assert set(spectrum.TARGETS) == {(n, k, hi+1) for n, k, _, hi in CASES}
    matched = sum(lo == hi for _, _, lo, hi in CASES)
    assert matched == 17
    design = (repo_root / "docs/design/ququart_spectrum.md").read_text(encoding="utf-8")
    assert f"meet {matched} of the ceilings" in design


@pytest.mark.parametrize("n,k,lo,hi", CASES)
def test_spectrum_certificate_and_history(repo_root, n, k, lo, hi):
    _, cell, cert = load(repo_root, n, k)
    bound = cell["certified"]["d_upper"]
    assert cell["certified"]["d_lower"]["value"] == lo
    assert (bound["trust_level"], bound["value"]) == ("L2", hi)
    assert bound["verification_id"] == bound["certificate"]["artifact_id"] == jcs_sha256(cert)
    mode = "pure" if k == 0 else "degenerate"
    assert bound["scope"]["code_family"] == "additive_stabilizer"
    assert bound["scope"]["distance_mode"] == mode
    assert bound["scope"]["assumptions"] == []
    old = [e["bound"] for e in cell["history"] if e["direction"] == "upper"][-1]
    assert (old["value"], old["trust_level"]) == (hi + 1, "L3")
    assert old["certificate"]["bound_formula"] == "quantum_singleton"
    assert cert["lp_farkas"]["encoding_profile"] == spectrum.PROFILE
    assert cert["parameters"] == dict(q=4, n=n, k=k, d_target=hi+1, distance_mode=mode)
    assert not verify_certificate_math(cert)


@pytest.mark.parametrize("n,k,d", [
    (17, 5, 7), (16, 6, 6), (17, 9, 5), (18, 10, 5), (10, 2, 4),
    (10, 2, 6), (10, 2, 5.0), (13, True, 7), (13, 2, 6),
])
def test_spectrum_rejects_other_parameters(n, k, d):
    with pytest.raises(ValueError, match="unsupported"):
        spectrum.build_cases(n, k, d)


@pytest.mark.parametrize("n,k,wrong_mode", [(10, 2, "pure"), (14, 0, "degenerate")])
def test_spectrum_rejects_wrong_scope_and_bad_duals(repo_root, schema_bundle, n, k, wrong_mode):
    path, cell, cert = load(repo_root, n, k)
    for key, val in (("q", 3), ("distance_mode", wrong_mode), ("d_target", 4)):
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


def test_spectrum_checker_failures_are_fatal():
    replay = spectrum.check_spectrum.__wrapped__
    with patch.object(subprocess, "run", side_effect=FileNotFoundError):
        with pytest.raises(ValueError, match="unavailable"):
            replay()
    with patch.object(subprocess, "run"), patch.object(subprocess, "check_output") as output:
        output.side_effect = subprocess.CalledProcessError(1, "spectrum")
        with pytest.raises(ValueError, match="failed"):
            replay()
        output.side_effect = None
        valid = " ".join(map(str, spectrum._CENSUS))
        for reply in ("", valid[:-1], valid.replace("80931", "80930")):
            output.return_value = reply
            with pytest.raises(ValueError, match="unexpected"):
                replay()
        output.return_value = valid
        with patch.object(spectrum, "check_moments", side_effect=ValueError("bad moments")):
            with pytest.raises(ValueError, match="bad moments"):
                replay()
