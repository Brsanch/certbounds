"""Additive finite exclusions and the larger-distance integer dual."""

from copy import deepcopy
from pathlib import Path
import json

import pytest
import yaml

from certbounds import binary_cubic, binary_lp, lp_bounds, ternary_rank7, ternary_rank11
from certbounds.lrat import verify_certificate_math
from certbounds.schemas import validate_record_schema
from certbounds.semantics import jcs_sha256, validate_cell_semantics


PROFILES = (
    (binary_cubic, 2, (
        (25, 11, 6), (25, 13, 5), (26, 9, 7), (26, 12, 6), (26, 14, 5), (27, 10, 7), (28, 11, 7),
    )),
    (ternary_rank11, 3, ((22, 11, 6), (23, 12, 6))),
    (ternary_rank7, 3, tuple((n, n - 7, 4) for n in range(23, 30))),
)


def _cell(root, q, n, k):
    path = root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"
    cell = yaml.safe_load(path.read_bytes())
    key = cell["certified"]["d_upper"]["certificate"]["artifact_id"].split(":")[1]
    file = root / f"certificates/sha256/{key[:2]}/{key}.cert.json"
    return cell, file


@pytest.mark.parametrize("module,q,targets", PROFILES, ids=[m.PROFILE for m, _, _ in PROFILES])
def test_regenerate_finite_exclusions(repo_root, monkeypatch, module, q, targets):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_binary_cases import certificate

    assert module.TARGETS == targets
    for n, k, d in targets:
        cell, file = _cell(repo_root, q, n, k)
        proof = certificate(n, k, d, profile=module)
        assert file.read_bytes() == (json.dumps(proof, indent=2) + "\n").encode()
        assert not verify_certificate_math(proof)
        assert proof["parameters"] == dict(q=q, n=n, k=k, d_target=d, distance_mode="degenerate")
        data = proof["lp_farkas"]
        assert data["encoding_profile"] == module.PROFILE
        assert data["census_sha256"] == module.census_sha256(n, k, d)
        rows = lp_bounds.build_general_rows(q, n, k, d + 1)
        assert data["rows_sha256"] == binary_lp.cases_sha256([rows], module.PROFILE)
        upper = cell["certified"]["d_upper"]
        assert upper["verification_id"] == upper["certificate"]["artifact_id"] == jcs_sha256(proof)
        assert (upper["trust_level"], upper["value"]) == ("L2", d - 1)
        assert upper["scope"]["distance_mode"] == "degenerate"
        assert upper["scope"]["code_family"] == "additive_stabilizer"
        assert upper["scope"]["assumptions"] == []
        lower = 5 if (q, n, k) in {(2, 26, 9), (2, 27, 10)} else d - 1
        assert cell["certified"]["d_lower"]["value"] == lower
        history = cell["history"][-1]
        assert history["direction"] == "upper" and history["superseded_at"] == upper["verified_at"]
        old = history["bound"]
        assert old["value"] == d
        if module is ternary_rank11:
            assert old["trust_level"] == "L3"
            assert old["certificate"]["lean_decl"] == f"CertBounds.Cells.q3_n{n}_k{k}_d_upper"
        else:
            assert old["trust_level"] == "L2" and old["scope"]["code_family"] == "general_quantum"


@pytest.mark.parametrize("module,q,targets", PROFILES, ids=[m.PROFILE for m, _, _ in PROFILES])
def test_bad_evidence_or_scope(repo_root, schema_bundle, monkeypatch, module, q, targets):
    n, k, d = targets[0]
    cell, file = _cell(repo_root, q, n, k)
    cert = json.loads(file.read_bytes())
    for key, bad in (("q", 4), ("k", True), ("n", float(n)), ("d_target", d + 1), ("distance_mode", "pure")):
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
    wrong = deepcopy(cert)
    wrong["lp_farkas"]["encoding_profile"] = "ternary_rank13_v1"
    assert verify_certificate_math(wrong)
    missing = deepcopy(cert)
    del missing["lp_farkas"]["census_sha256"]
    assert validate_record_schema(missing, "certificate", "finite", schema_bundle)
    assert verify_certificate_math(missing)
    cell["certified"]["d_upper"]["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(
        cell, "finite", schema_bundle, [repo_root / "certificates"], repo_root=repo_root
    )
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)
    # The d+1 dual is never sufficient on its own.
    monkeypatch.setattr(module, "census_sha256", lambda *args: None)
    assert verify_certificate_math(cert)
    assert verify_certificate_math(missing)


@pytest.mark.parametrize("module,q,targets", PROFILES, ids=[m.PROFILE for m, _, _ in PROFILES])
def test_unsupported_parameters_even_after_caching(module, q, targets):
    n, k, d = targets[0]
    module.census_sha256(n, k, d)
    for bad in ((n - 1, k, d), (n, k, d - 1), (float(n), k, d), (n, True, d), (n, k, float(d))):
        with pytest.raises(ValueError):
            module.census_sha256(*bad)


def test_missing_character_case_and_false_coefficients(monkeypatch, tmp_path):
    params = (25, 11, 6)
    binary_cubic.census_sha256(*params)
    source = Path(binary_cubic.__file__).with_name("cubic") / "n25k11.json"
    data = json.loads(source.read_bytes())
    key, weights = data.popitem()
    monkeypatch.setattr(binary_cubic, "__file__", str(tmp_path / "binary_cubic.py"))
    dest = tmp_path / "cubic" / source.name
    dest.parent.mkdir()
    with pytest.raises(ValueError):
        binary_cubic.census_sha256(*params)
    for mutant in (data, {**data, key: dict.fromkeys(weights, 0)}):
        dest.write_text(json.dumps(mutant))
        with pytest.raises(ValueError):
            binary_cubic.census_sha256(*params)


@pytest.mark.parametrize("module", [ternary_rank11, ternary_rank7])
def test_missing_executable_replay(module, monkeypatch):
    def unavailable(*args, **kwargs):
        raise FileNotFoundError("c++")

    monkeypatch.setattr(module, "_replay", unavailable)
    with pytest.raises(ValueError, match="failed"):
        module.census_sha256(*module.TARGETS[0])
