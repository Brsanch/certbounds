"""Rank-thirteen finite exclusions and the larger-distance integer dual."""

from copy import deepcopy
import json
import subprocess

import pytest
import yaml

from certbounds import ternary_rank13 as rank13
from certbounds.lrat import verify_certificate_math
from certbounds.schemas import validate_record_schema
from certbounds.semantics import jcs_sha256, validate_cell_semantics


def _cell(root, n):
    path = root / f"cells/q=03/n={n:04d}/k={n-13:04d}.yaml"
    cell = yaml.safe_load(path.read_bytes())
    key = cell["certified"]["d_upper"]["certificate"]["artifact_id"].split(":")[1]
    file = root / f"certificates/sha256/{key[:2]}/{key}.cert.json"
    return cell, file


def test_regenerate_all_nine_proofs(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_binary_cases import certificate

    lengths = (14, 16, *range(18, 25))
    assert rank13.TARGETS == tuple((n, n - 13, 7) for n in lengths)
    hashes = {}
    for n in lengths:
        cell, file = _cell(repo_root, n)
        proof = certificate(n, n - 13, 7, profile=rank13)
        assert file.read_bytes() == (json.dumps(proof, indent=2) + "\n").encode()
        assert not verify_certificate_math(proof)
        hashes[n] = proof["lp_farkas"]["census_sha256"]
        upper = cell["certified"]["d_upper"]
        assert upper["verification_id"] == upper["certificate"]["artifact_id"] == jcs_sha256(proof)
        assert (upper["trust_level"], upper["value"]) == ("L2", 6)
        assert upper["scope"]["distance_mode"] == "degenerate"
        assert upper["scope"]["code_family"] == "additive_stabilizer"
        assert cell["certified"]["d_lower"]["value"] == (6 if n <= 16 else 5)
        prior = [e["bound"] for e in cell["history"] if e["direction"] == "upper"]
        assert (prior[-1]["value"], prior[-1]["trust_level"]) == (7, "L3")
        assert prior[-1]["certificate"]["lean_decl"] == f"CertBounds.Cells.q3_n{n}_k{n-13}_d_upper"
    assert len(set(hashes.values())) == 3
    assert len({hashes[n] for n in lengths if n >= 18}) == 1


def test_reject_wrong_census_dual_or_scope(repo_root, schema_bundle):
    cell, file = _cell(repo_root, 14)
    cert = json.loads(file.read_bytes())
    for key, bad in (("q", 4), ("k", True), ("d_target", 7.0), ("distance_mode", "pure")):
        mutant = deepcopy(cert)
        mutant["parameters"][key] = bad
        assert verify_certificate_math(mutant)
    for key in ("census_sha256", "rows_sha256", "y_eq", "y_ub"):
        mutant = deepcopy(cert)
        data = mutant["lp_farkas"]
        if key.startswith("y_"):
            data[key].pop()
        else:
            data[key] = "sha256:" + "0" * 64
        assert verify_certificate_math(mutant)
    del cert["lp_farkas"]["census_sha256"]
    assert validate_record_schema(cert, "certificate", "rank13", schema_bundle)
    assert verify_certificate_math(cert)
    cell["certified"]["d_upper"]["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(
        cell, "rank13", schema_bundle, [repo_root / "certificates"], repo_root=repo_root
    )
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)


def test_bad_targets_and_missing_replay(monkeypatch):
    for params in ((15, 2, 7), (16, 3, 8), (14, True, 7), (17, 4, 7), (25, 12, 7)):
        with pytest.raises(ValueError, match="unsupported"):
            rank13.build_cases(*params)
    with pytest.raises(ValueError, match="surviving"):
        rank13._check_table("lift", b"edges 1\n", 1, b"edges 0")
    with pytest.raises(ValueError, match="invalid"):
        rank13._check_table("lift", b"edges 0\n", 2, b"edges 0")

    def unavailable(*args, **kwargs):
        raise subprocess.CalledProcessError(1, "c++")

    monkeypatch.setattr(rank13, "_replay", unavailable)
    with pytest.raises(ValueError, match="failed"):
        rank13.build_cases(16, 3, 7)
