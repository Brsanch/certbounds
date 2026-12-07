"""Exact LP certificates, artifact binding, and universal upper-bound scopes."""

from __future__ import annotations

import copy
from pathlib import Path
from typing import Any

import pytest

from certbounds.lp_bounds import GENERAL_PROFILE, build_general_rows, rows_sha256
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
from certbounds.stabilizer import default_field_spec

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
    for doc_name in ("lp_farkas_selfdual_v1.md", "lp_farkas_general_v1.md"):
        path = repo_root / "docs" / "design" / doc_name
        assert lint_markdown_text(
            path.read_text(encoding="utf-8"), display_path=str(path), venue_hashes=load_venue_hashes(),
        ) == []
    assert _cert_kind_short({"certificate_kind": "lp_farkas_exact"}) == "LP dual"
    assert 'if (kind === "lp_farkas_exact") return "LP dual";' in (
        repo_root / "site" / "assets" / "app.js"
    ).read_text(encoding="utf-8")


def _make_general_cert(
    q: int, n: int, k: int, d_target: int, y_eq: list[int], y_ub: list[int],
) -> dict[str, Any]:
    rows = build_general_rows(q, n, k, d_target)
    return {
        "cert_schema_version": "1.2",
        "certificate_kind": "lp_farkas_exact",
        "field_spec": default_field_spec(q),
        "parameters": {
            "q": q,
            "n": n,
            "k": k,
            "distance_mode": "pure" if k == 0 else "degenerate",
            "d_target": d_target,
        },
        "lp_farkas": {
            "encoding_profile": GENERAL_PROFILE,
            "rows_sha256": rows_sha256(rows),
            "y_eq": [str(v) for v in y_eq],
            "y_ub": [str(v) for v in y_ub],
        },
    }


@pytest.mark.parametrize(
    "q,n,k,d_target,y_eq,y_ub",
    [
        (2, 1, 0, 2, [0, -1, 2, 0, 1], [0, 0]),
        (2, 3, 1, 2, [-8, 1, 1], [0, 0, 2, 0, 0, 0]),
        (
            3, 14, 0, 8,
            [-9699861132, -884, 0, 0, 0, 0, 0, 41452398, 11160261, 0, -1144, -162, -136, 4, 0, 17, 8, 0, 0, 0, 0, 0, 0, 0],
            [0, 0, 729, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ),
        (
            4, 11, 1, 6,
            [-113246208, 27, 33, 10, 6, 3, 1],
            [0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ),
    ],
)
@pytest.mark.parametrize("family", ["general_quantum", "additive_stabilizer"])
def test_general_lp_certificates_roundtrip_and_cell_scope_binding(
    q: int,
    n: int,
    k: int,
    d_target: int,
    y_eq: list[int],
    y_ub: list[int],
    family: str,
    schema_bundle,
    tmp_path: Path,
) -> None:
    cert = _make_general_cert(q, n, k, d_target, y_eq, y_ub)
    cert_root = tmp_path / "certificates"
    artifact_id, path = write_cert_artifact(cert_root, cert)

    assert validate_record_schema(cert, "certificate", str(path), schema_bundle) == []
    assert validate_certificate_semantics(
        cert, str(path), cert_path=path, expected_artifact_id=artifact_id,
        cert_roots=[cert_root], repo_root=tmp_path, require_certificates=True,
    ) == []
    assert verify_certificate_math(cert, display_path=str(path)) == []

    mode = "pure" if k == 0 else "degenerate"
    cell = {
        "schema_version": "1.2",
        "record_type": "cell",
        "cell_id": f"q{q}-n{n}-k{k}",
        "parameters": {"q": q, "n": n, "k": k},
        "default_family": "additive_stabilizer",
        "certified": {
            "d_upper": {
                "value": d_target - 1,
                "trust_level": "L2",
                "verification_id": artifact_id,
                "scope": {
                    "code_family": family,
                    "distance_mode": mode,
                    "assumptions": [],
                    "proves": f"No {mode} {family} ((n={n}, K={q}^{k}, d>={d_target}))_{q} code exists.",
                },
                "certificate": {"certificate_kind": "lp_farkas_exact", "artifact_id": artifact_id},
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-12-06T00:00:00Z",
            }
        },
        "history": [],
        "disputes": [],
    }
    assert validate_record_schema(cell, "cell", "general-lp-cell.yaml", schema_bundle) == []
    assert validate_cell_semantics(
        cell, "general-lp-cell.yaml", schema_bundle, cert_roots=[cert_root],
        repo_root=tmp_path, require_certificates=True,
    ) == []


def test_general_lp_mutations_fail_closed(schema_bundle, tmp_path: Path) -> None:
    base_k1 = _make_general_cert(2, 3, 1, 2, [-8, 1, 1], [0, 0, 2, 0, 0, 0])
    base_k0 = _make_general_cert(2, 1, 0, 2, [0, -1, 2, 0, 1], [0, 0])
    base_q4 = _make_general_cert(
        4, 11, 1, 6, [-113246208, 27, 33, 10, 6, 3, 1],
        [0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    )

    mutations: list[tuple[dict[str, Any], tuple[Any, ...], Any, str, bool]] = [
        # k >= 1 with pure mode rejected by both schema and semantics
        (base_k1, ("parameters", "distance_mode"), "pure", "lp_parameters_invalid", True),
        # k == 0 with degenerate mode rejected by both schema and semantics
        (base_k0, ("parameters", "distance_mode"), "degenerate", "lp_parameters_invalid", True),
        # Non-prime-power q=6
        (base_k1, ("parameters", "q"), 6, "lp_parameters_invalid", False),
        # Out-of-range d_target > n - k + 1 (= 3 for n=3, k=1)
        (base_k1, ("parameters", "d_target"), 4, "lp_parameters_invalid", False),
        # d_target == 1 rejected
        (base_k1, ("parameters", "d_target"), 1, "lp_parameters_invalid", True),
        # k > n rejected
        (base_k1, ("parameters", "k"), 4, "lp_parameters_invalid", False),
        # Reducible modulus polynomial x^2 + 1 over GF(2) passes schema shape but fails FiniteField check
        (base_q4, ("field_spec", "modulus_poly"), [1, 0, 1], "lp_field_spec_invalid", False),
        # Swapping rows_sha256 from k=0 into k=1 fails hash binding
        (base_k1, ("lp_farkas", "rows_sha256"), rows_sha256(build_general_rows(2, 3, 0, 2)), "lp_rows_hash_mismatch", False),
        # Negative y_ub rejected
        (base_k1, ("lp_farkas", "y_ub", 2), "-2", "lp_farkas_invalid", True),
        # Zeroing essential shadow multiplier breaks column separation
        (base_k1, ("lp_farkas", "y_ub", 2), "0", "lp_farkas_invalid", False),
    ]

    for idx, (src, keys, val, expected_code, expect_schema_err) in enumerate(mutations):
        cert = copy.deepcopy(src)
        target: Any = cert
        for key in keys[:-1]:
            target = target[key]
        target[keys[-1]] = val
        cert_root = tmp_path / f"certs_{idx}"
        artifact_id, path = write_cert_artifact(cert_root, cert)
        schema_diags = validate_record_schema(cert, "certificate", str(path), schema_bundle)
        assert bool(schema_diags) == expect_schema_err, (idx, keys, val, [d.format() for d in schema_diags])
        sem_diags = validate_certificate_semantics(
            cert, str(path), cert_path=path, expected_artifact_id=artifact_id,
            cert_roots=[cert_root], repo_root=tmp_path, require_certificates=True,
        )
        assert expected_code in {d.code for d in sem_diags}, (idx, keys, val, [d.format() for d in sem_diags])
        assert expected_code in {d.code for d in verify_certificate_math(cert)}, (idx, keys, val)

    # Scope guard: graph_state subfamily_bounds with k >= 1 general LP certificate must fail closed
    cert_root = tmp_path / "certs_gs"
    art_id, _ = write_cert_artifact(cert_root, base_k1)
    bad_gs_cell = {
        "schema_version": "1.2",
        "record_type": "cell",
        "cell_id": "q2-n3-k1",
        "parameters": {"q": 2, "n": 3, "k": 1},
        "default_family": "additive_stabilizer",
        "subfamily_bounds": [
            {
                "direction": "upper",
                "bound": {
                    "value": 1,
                    "trust_level": "L2",
                    "verification_id": art_id,
                    "scope": {
                        "code_family": "graph_state",
                        "distance_mode": "degenerate",
                        "assumptions": [],
                        "proves": "Invalid graph_state scope at k=1.",
                    },
                    "certificate": {"certificate_kind": "lp_farkas_exact", "artifact_id": art_id},
                    "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                    "verified_at": "2026-12-06T00:00:00Z",
                },
            }
        ],
        "history": [],
        "disputes": [],
    }
    gs_diags = validate_cell_semantics(
        bad_gs_cell, "bad-gs.yaml", schema_bundle, cert_roots=[cert_root],
        repo_root=tmp_path, require_certificates=True,
    )
    assert any(d.code == "graph_state_nonzero_k" for d in gs_diags)
