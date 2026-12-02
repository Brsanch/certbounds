"""Exact LP certificates, artifact binding, and universal upper-bound scopes."""

from __future__ import annotations

import copy
from pathlib import Path
from typing import Any

import pytest

from certbounds.lrat import verify_certificate_math
from certbounds.policy import lint_markdown_text, load_venue_hashes
from certbounds.schemas import validate_record_schema
from certbounds.semantics import (
    jcs_sha256,
    validate_certificate_semantics,
    validate_cell_semantics,
    validate_claim_semantics,
)
from certbounds.site.render import _cert_kind_short

from conftest import write_cert_artifact


def _upper(artifact_id: str) -> dict[str, Any]:
    return {
        "value": 4,
        "trust_level": "L2",
        "verification_id": artifact_id,
        "scope": {
            "code_family": "additive_stabilizer",
            "distance_mode": "pure",
            "assumptions": [],
            "proves": "No pure additive stabilizer [[8,0,5]]_3 exists.",
        },
        "certificate": {"certificate_kind": "lp_farkas_exact", "artifact_id": artifact_id},
        "credits": {"verification": [{"name": "Checker", "role": "system"}]},
        "verified_at": "2026-12-02T00:00:00Z",
    }


def _cell(artifact_id: str) -> dict[str, Any]:
    return {
        "schema_version": "1.2",
        "record_type": "cell",
        "cell_id": "q3-n8-k0",
        "parameters": {"q": 3, "n": 8, "k": 0},
        "default_family": "additive_stabilizer",
        "certified": {"d_upper": _upper(artifact_id)},
        "history": [],
        "disputes": [],
    }


def _claim(artifact_id: str, kind: str = "nonexistence_bound") -> dict[str, Any]:
    verification = _upper(artifact_id)
    verification.pop("value")
    verification["outcome"] = "confirmed"
    return {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.99999#lp-upper",
        "source": {"arxiv": "2610.99999", "locator": "Proposition 1", "authors": ["Tester"], "year": 2026},
        "statement": {
            "kind": kind,
            "linked_cells": ["q3-n8-k0"],
            "parameters": {"q": 3, "n": 8, "k": 0, "d_upper": 4},
            "declared_scope": copy.deepcopy(verification["scope"]),
            "summary": "Exact integer LP upper bound for pure qutrit stabilizers.",
        },
        "status": "certified",
        "highest_trust_level": "L2",
        "verifications": [verification],
        "disputes": [],
    }


@pytest.mark.parametrize("n", [8, 9, 10, 12, 13])
def test_real_lp_certificates_are_schema_valid_and_semantics_clean(
    n, lp_farkas_certificates, schema_bundle, repo_root,
) -> None:
    path, cert = lp_farkas_certificates[n]
    assert validate_record_schema(cert, "certificate", str(path), schema_bundle) == []
    assert validate_certificate_semantics(
        cert, str(path), cert_path=path, expected_artifact_id=jcs_sha256(cert),
        cert_roots=[repo_root / "certificates"], repo_root=repo_root, require_certificates=True,
    ) == []
    assert verify_certificate_math(cert, display_path=str(path)) == []
    if n == 13:
        assert any(abs(int(value)) > 2**53 for value in cert["lp_farkas"]["y_eq"])


@pytest.mark.parametrize(
    "keys,value,code,schema_invalid",
    [
        (("lp_farkas", "y_eq", 0), "-1000000000000000000000000000000", "lp_farkas_invalid", False),
        (("lp_farkas", "y_ub", 0), "-1", "lp_farkas_invalid", True),
        (("lp_farkas", "rows_sha256"), "sha256:" + "0" * 64, "lp_rows_hash_mismatch", False),
        (("parameters", "d_target"), 4, "lp_rows_hash_mismatch", False),
        (("parameters", "q"), 2, "lp_profile_unsupported", False),
        (("parameters", "k"), 1, "lp_parameters_invalid", True),
        (("parameters", "distance_mode"), "degenerate", "lp_parameters_invalid", True),
        (("parameters", "n"), 1, "lp_parameters_invalid", False),
        (("parameters", "n"), 65, "lp_parameters_invalid", False),
        (("parameters", "d_target"), 1, "lp_parameters_invalid", True),
        (("parameters", "d_target"), 9, "lp_parameters_invalid", False),
        (("field_spec", "p"), 2, "lp_profile_unsupported", False),
        (("field_spec", "m"), 2, "lp_profile_unsupported", False),
        (("lp_farkas", "encoding_profile"), "unknown_profile", "lp_profile_unsupported", True),
        (("lp_farkas", "y_eq", 0), "1.5", "lp_farkas_invalid", True),
        (("lp_farkas", "y_eq", 0), 1, "lp_farkas_invalid", True),
        (("lp_farkas", "y_eq", 0), True, "lp_farkas_invalid", True),
        (("lp_farkas", "y_eq", 0), "1\n", "lp_farkas_invalid", False),
        (("lp_farkas", "y_ub", 0), "+1", "lp_farkas_invalid", True),
        (("lp_farkas", "y_ub", 0), "-0", "lp_farkas_invalid", True),
    ],
)
def test_lp_mutations_report_specific_diagnostics(
    keys, value, code, schema_invalid, lp_farkas_certificates, schema_bundle, tmp_path,
) -> None:
    cert = copy.deepcopy(lp_farkas_certificates[8][1])
    target = cert
    for key in keys[:-1]:
        target = target[key]
    target[keys[-1]] = value
    cert_root = tmp_path / "certificates"
    artifact_id, path = write_cert_artifact(cert_root, cert)
    schema_diags = validate_record_schema(cert, "certificate", str(path), schema_bundle)
    assert bool(schema_diags) == schema_invalid
    diags = validate_certificate_semantics(
        cert, str(path), cert_path=path, expected_artifact_id=artifact_id,
        cert_roots=[cert_root], repo_root=tmp_path, require_certificates=True,
    )
    assert code in {d.code for d in diags}, [d.format() for d in diags]
    assert not any(d.code in {"jcs_error", "cert_jcs_sha256_mismatch", "cert_shard_mismatch"} for d in diags)
    assert code in {d.code for d in verify_certificate_math(cert)}


@pytest.mark.parametrize("label", ["y_eq", "y_ub"])
@pytest.mark.parametrize("delta", [-1, 1])
def test_lp_dual_lengths_must_match_rows(
    label, delta, lp_farkas_certificates, tmp_path,
) -> None:
    cert = copy.deepcopy(lp_farkas_certificates[8][1])
    vector = cert["lp_farkas"][label]
    if delta == -1:
        vector.pop()
    else:
        vector.append("0")
    artifact_id, path = write_cert_artifact(tmp_path / "certificates", cert)
    diags = validate_certificate_semantics(cert, str(path), cert_path=path, expected_artifact_id=artifact_id)
    assert any(d.code == "lp_farkas_invalid" and "wrong length" in d.message for d in diags)


@pytest.mark.parametrize(
    "keys", [("extra",), ("lp_farkas", "extra"), ("parameters", "d_upper_witness")],
)
def test_lp_extra_properties_are_schema_rejected(
    keys, lp_farkas_certificates, schema_bundle, tmp_path,
) -> None:
    cert = copy.deepcopy(lp_farkas_certificates[8][1])
    target = cert
    for key in keys[:-1]:
        target = target[key]
    target[keys[-1]] = 4
    _, path = write_cert_artifact(tmp_path / "certificates", cert)
    assert any(d.code == "schema" for d in validate_record_schema(cert, "certificate", str(path), schema_bundle))


def test_lp_artifact_identity_is_still_jcs_bound(lp_farkas_certificates, tmp_path) -> None:
    cert = copy.deepcopy(lp_farkas_certificates[8][1])
    artifact_id, path = write_cert_artifact(tmp_path / "certificates", cert)
    cert["lp_farkas"]["y_eq"][0] = "-1000000000000000000000000000000"
    diags = validate_certificate_semantics(cert, str(path), cert_path=path, expected_artifact_id=artifact_id)
    assert any(d.code == "cert_jcs_sha256_mismatch" for d in diags)


@pytest.mark.parametrize("family", ["additive_stabilizer", "graph_state"])
def test_lp_cell_upper_and_scope_binding(
    family, lp_farkas_certificates, schema_bundle, tmp_path,
) -> None:
    cert_root = tmp_path / "certificates"
    artifact_id, _ = write_cert_artifact(cert_root, lp_farkas_certificates[8][1])
    cell = _cell(artifact_id)
    bound = cell["certified"]["d_upper"]
    bound["scope"]["code_family"] = family
    if family == "graph_state":
        cell.pop("certified")
        cell["subfamily_bounds"] = [{"direction": "upper", "bound": bound}]

    def diagnostics():
        return validate_cell_semantics(
            cell, "lp-cell.yaml", schema_bundle, cert_roots=[cert_root],
            repo_root=tmp_path, require_certificates=True,
        )

    assert validate_record_schema(cell, "cell", "lp-cell.yaml", schema_bundle) == []
    assert diagnostics() == []
    bound["value"] = 3
    assert any(d.code == "d_upper_target_mismatch" for d in diagnostics())
    bound["value"] = 4
    bound["verification_id"] = "sha256:" + "0" * 64
    assert any(d.code == "verification_id_mismatch" for d in diagnostics())
    bound["verification_id"] = artifact_id
    bound["scope"]["code_family"] = "general_quantum"
    assert any(d.code == "nonexistence_family_mismatch" for d in diagnostics())
    bound["scope"]["code_family"] = family
    bound["scope"]["distance_mode"] = "degenerate"
    assert any(d.code == "cert_distance_mode_mismatch" for d in diagnostics())
    bound["scope"]["distance_mode"] = "pure"
    cell["parameters"]["n"] = 9
    cell["cell_id"] = "q3-n9-k0"
    assert any(d.code == "cert_param_mismatch" for d in diagnostics())


@pytest.mark.parametrize("kind", ["nonexistence_bound", "code_distance_bound"])
def test_lp_claim_is_a_confirmed_universal_upper(
    kind, lp_farkas_certificates, schema_bundle, tmp_path,
) -> None:
    cert_root = tmp_path / "certificates"
    artifact_id, _ = write_cert_artifact(cert_root, lp_farkas_certificates[8][1])
    claim = _claim(artifact_id, kind)
    assert validate_record_schema(claim, "claim", "lp-claim.yaml", schema_bundle) == []
    assert validate_claim_semantics(
        claim, "lp-claim.yaml", schema_bundle, cert_roots=[cert_root],
        repo_root=tmp_path, require_certificates=True,
    ) == []
    claim["statement"]["parameters"]["d_upper"] = 3
    diags = validate_claim_semantics(claim, "lp-claim.yaml", schema_bundle, cert_roots=[cert_root])
    assert any(d.code == "d_upper_target_mismatch" for d in diags)
    claim["statement"]["parameters"]["d_upper"] = 4
    claim["verifications"][0]["outcome"] = "upper_bound_verified"
    assert validate_record_schema(claim, "claim", "lp-claim.yaml", schema_bundle)
    diags = validate_claim_semantics(claim, "lp-claim.yaml", schema_bundle, cert_roots=[cert_root])
    assert any(d.code == "r3_02_non_cap_upper_outcome" for d in diags)


@pytest.mark.parametrize("kind", ["code_distance_exact", "code_distance_bound"])
def test_lp_can_supply_the_upper_part_of_a_two_sided_claim(
    kind, lp_farkas_certificates, schema_bundle,
) -> None:
    claim = _claim(jcs_sha256(lp_farkas_certificates[8][1]), kind)
    claim["statement"]["parameters"]["d_lower"] = 4
    lower = copy.deepcopy(claim["verifications"][0])
    lower["verification_id"] = "lean:QuantumBounds.example"
    lower["trust_level"] = "L3"
    lower["certificate"] = {
        "certificate_kind": "lean_theorem", "lean_decl": "QuantumBounds.example", "lean_commit": "a" * 40,
    }
    claim["verifications"].append(lower)
    assert validate_record_schema(claim, "claim", "lp-exact.yaml", schema_bundle) == []
    assert validate_claim_semantics(claim, "lp-exact.yaml", schema_bundle) == []


def test_lp_design_policy_and_site_label(repo_root: Path) -> None:
    path = repo_root / "docs" / "design" / "lp_farkas_selfdual_v1.md"
    assert lint_markdown_text(
        path.read_text(encoding="utf-8"), display_path=str(path), venue_hashes=load_venue_hashes(),
    ) == []
    assert _cert_kind_short({"certificate_kind": "lp_farkas_exact"}) == "LP dual"
    assert 'if (kind === "lp_farkas_exact") return "LP dual";' in (
        repo_root / "site" / "assets" / "app.js"
    ).read_text(encoding="utf-8")
