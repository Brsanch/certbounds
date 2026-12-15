"""Checks for the binary (21,7) singleton exclusion."""

from copy import deepcopy
import json

import pytest
import yaml

from certbounds import binary_phase_five as five, binary_phase_four as four
from certbounds import binary_singleton_phase as phase
from certbounds.lrat import verify_certificate_math
from certbounds.semantics import jcs_sha256, validate_cell_semantics


@pytest.fixture
def certificate(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_binary_singleton_phase import certificate

    return certificate()


def test_artifact_and_scope(repo_root, schema_bundle, certificate):
    path = repo_root / "cells/q=02/n=0021/k=0007.yaml"
    cell = yaml.safe_load(path.read_bytes())
    bound = cell["certified"]["d_upper"]
    digest = jcs_sha256(certificate)
    assert bound["verification_id"] == bound["certificate"]["artifact_id"] == digest
    key = digest.removeprefix("sha256:")
    file = repo_root / f"certificates/sha256/{key[:2]}/{key}.cert.json"
    assert file.read_bytes() == (json.dumps(certificate, indent=2) + "\n").encode()
    assert bound["value"] == cell["certified"]["d_lower"]["value"] == 5
    assert bound["scope"]["code_family"] == "additive_stabilizer"
    assert bound["scope"]["distance_mode"] == "degenerate"
    assert not verify_certificate_math(certificate)
    old = cell["history"][-1]["bound"]
    assert old["value"] == 6 and old["scope"]["code_family"] == "general_quantum"
    bound["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(
        cell,
        str(path),
        schema_bundle,
        [repo_root / "certificates"],
        repo_root=repo_root,
    )
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)


def test_reject_wrong_envelope(certificate):
    for name, value in (
        ("q", 3),
        ("n", 22),
        ("k", 8),
        ("d_target", 5),
        ("d_target", 6.0),
        ("distance_mode", "pure"),
    ):
        mutant = deepcopy(certificate)
        mutant["parameters"][name] = value
        assert verify_certificate_math(mutant)
    certificate["lp_farkas"]["rows_sha256"] = "sha256:" + "0" * 64
    assert any(
        e.code == "lp_rows_hash_mismatch" for e in verify_certificate_math(certificate)
    )


def test_every_dual_required(certificate):
    offset = 0
    for rows in phase.build_cases(21, 7, 6):
        mutant = deepcopy(certificate)
        eq = mutant["lp_farkas"]["y_eq"]
        assert int(eq[offset]) < 0
        eq[offset] = "0"  # No strictly negative RHS in this case.
        assert verify_certificate_math(mutant)
        offset += len(rows.eq_rows)
    for key in ("y_eq", "y_ub"):
        for replacement in ([], ["0", "0"]):
            mutant = deepcopy(certificate)
            mutant["lp_farkas"][key][-1:] = replacement
            assert verify_certificate_math(mutant)
    certificate["lp_farkas"]["y_ub"][0] = "-1"
    assert verify_certificate_math(certificate)


def test_phase_digest_and_replay(certificate, monkeypatch, tmp_path):
    for value in (None, "sha256:" + "0" * 64):
        mutant = deepcopy(certificate)
        proof = mutant["lp_farkas"]
        if value is None:
            del proof["phase_sha256"]
        else:
            proof["phase_sha256"] = value
        assert verify_certificate_math(mutant)
    new_path = tmp_path / "cuts.json"
    payload = phase.CUTS.read_bytes()
    monkeypatch.setattr(phase, "CUTS", new_path)
    assert verify_certificate_math(certificate)
    new_path.write_bytes(payload + b" ")
    assert verify_certificate_math(certificate)


def test_both_lifts_and_odd_threshold():
    cases = phase.build_cases(21, 7, 6)
    assert len(cases) == 5
    for w, rows in enumerate(cases, 1):
        assert ("at_least_three" in rows.ub_names) == (w >= 4)
        assert "C_6_0_0" in rows.ub_names and "B_6_0_0" not in rows.eq_names
        if w >= 4:
            # Within one pair h interchanges I,Z and exchanges X with Y.
            expected = []
            for a in range(22 - w):
                for c in range(0, w + 1, 2):
                    for b in range((w - c) // 2 + 1):
                        weights = (a + c + b, a + c + (w - b - c))
                        expected.append(
                            sum(3 if x == 0 else -int(x < 6) for x in weights)
                        )
            assert rows.ub_rows[-1] == expected


def test_weight_four_branches():
    data = json.loads(phase.CUTS.read_bytes())
    with pytest.raises(ValueError, match="missing internal shadow"):
        four.check_even({})
    with pytest.raises(ValueError, match="identity margin"):
        four.check_even({**data["even"], "00": []})
    with pytest.raises(ValueError, match="negative collision"):
        four.check_even({"00": [(["Rmax"], -1)]})
    with pytest.raises(ValueError, match="invalid mixed"):
        four.check_mixed({**data["mixed"], "M": -1})
    with pytest.raises(ValueError, match="contradiction failed"):
        four.check_mixed({})


def test_derivative_margin(monkeypatch):
    assert phase._score(0, 0) == phase._score(0, 14) == 245760
    monkeypatch.setattr(phase, "_score", lambda a, b: 0)
    with pytest.raises(ValueError, match="margin"):
        phase.check_fourteen()


def test_weight_five_case_cover(monkeypatch):
    cuts = json.loads(phase.CUTS.read_bytes())["five"]
    assert sum(map(len, cuts)) == 391
    assert 8 * len(five.images(128)) + 2 * len(five.images(32)) == 234444
    with pytest.raises(ValueError, match="missing weight-five case"):
        five.verify(cuts[:-1])
    with pytest.raises(ValueError, match="uncovered image"):
        five.verify_case(9, [], five.character_rows())
    monkeypatch.setattr(five, "MISSING", five.MISSING[:-1])
    with pytest.raises(ValueError, match="orbit partition"):
        five.orbits(12)
