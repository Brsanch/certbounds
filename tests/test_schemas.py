"""Schema validation, cross-file semantic gate (§4.2), and fail-closed CLI tests."""

from __future__ import annotations

import copy
import json
from pathlib import Path
from typing import Any

from jsonschema import Draft202012Validator
import pytest
import yaml

from certbounds.cli import check_file, main as cli_main
from certbounds.policy import load_venue_hashes
from certbounds.schemas import SchemaBundle, validate_record_schema, validate_structured_file
from certbounds.semantics import validate_record_semantics

from conftest import (
    make_class_nonexistence_cert,
    make_stabilizer_and_logical_cap_cert,
    make_stabilizer_and_lrat_cert,
    write_cert_artifact,
    write_lrat_artifact,
)


def _load_yaml(path: Path) -> dict[str, Any]:
    return yaml.safe_load(path.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 1. Meta-validation & baseline Example A / Example B / paper.yaml validation
# ---------------------------------------------------------------------------


def test_all_five_schemas_are_valid_draft_2020_12(schema_bundle: SchemaBundle) -> None:
    assert set(schema_bundle.schemas.keys()) == {"common", "cell", "claim", "certificate", "paper"}
    for name, schema in schema_bundle.schemas.items():
        Draft202012Validator.check_schema(schema)
        assert schema["$schema"] == "https://json-schema.org/draft/2020-12/schema", name


def test_common_schema_rejects_standalone_document(schema_bundle: SchemaBundle) -> None:
    diags = validate_record_schema({}, "common", "common-test.yaml", schema_bundle)
    assert diags, "common.schema.json must reject standalone root documents via 'not': {}"


def test_example_fixtures_pass_schema_semantics_and_policy(
    repo_root: Path, fixtures_dir: Path, schema_bundle: SchemaBundle
) -> None:
    venue_hashes = load_venue_hashes(repo_root / "checkers" / "venue_hashes.txt")
    paths = [
        fixtures_dir / "example_a_cell.yaml",
        fixtures_dir / "example_b_claim.yaml",
        fixtures_dir / "example_b_paper.yaml",
        repo_root / "examples" / "cells" / "q=04" / "n=0011" / "k=0003.yaml",
        repo_root / "examples" / "claims" / "arxiv" / "2610.36700" / "paper.yaml",
        repo_root / "examples" / "claims" / "arxiv" / "2610.36700" / "table-8-q2-n93-k5.yaml",
    ]
    for p in paths:
        diags = check_file(p, repo_root=repo_root, bundle=schema_bundle, venue_hashes=venue_hashes)
        assert diags == [], f"{p} failed with {[d.format() for d in diags]}"


# ---------------------------------------------------------------------------
# 2. Targeted invalid schema mutants
# ---------------------------------------------------------------------------


def test_schema_mutant_versioned_arxiv_rejected(fixtures_dir: Path, schema_bundle: SchemaBundle) -> None:
    claim = _load_yaml(fixtures_dir / "example_b_claim.yaml")
    claim["source"]["arxiv"] = "2610.36700v1"
    diags = validate_record_schema(claim, "claim", "mutant.yaml", schema_bundle)
    assert any(d.location == "/source/arxiv" for d in diags)


@pytest.mark.parametrize(
    "forbidden_key,value",
    [
        ("venue", "example"),
        ("publisher", "example"),
        ("issn", "1234-5678"),
        ("volume", "44"),
        ("pages", "10-20"),
    ],
)
def test_schema_mutant_forbidden_bibliographic_keys_rejected(
    fixtures_dir: Path, schema_bundle: SchemaBundle, forbidden_key: str, value: str
) -> None:
    paper = _load_yaml(fixtures_dir / "example_b_paper.yaml")
    paper["source"][forbidden_key] = value
    diags = validate_record_schema(paper, "paper", "paper.yaml", schema_bundle)
    assert diags, f"Expected unevaluatedProperties rejection for {forbidden_key}"


def test_schema_mutant_k0_degenerate_rejected(fixtures_dir: Path, schema_bundle: SchemaBundle) -> None:
    cell = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    cell["cell_id"] = "q4-n11-k0"
    cell["parameters"]["k"] = 0
    # Keep certified.d_lower.scope.distance_mode == "degenerate" (illegal at k=0)
    diags = validate_record_schema(cell, "cell", "mutant.yaml", schema_bundle)
    assert diags


def test_schema_mutant_graph_state_nonzero_k_rejected(fixtures_dir: Path, schema_bundle: SchemaBundle) -> None:
    cell = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    cell["certified"]["d_lower"]["scope"]["code_family"] = "graph_state"
    cell["certified"]["d_lower"]["scope"]["distance_mode"] = "pure"
    diags = validate_record_schema(cell, "cell", "mutant.yaml", schema_bundle)
    assert diags


def test_schema_mutant_quantum_hamming_degenerate_rejected(
    fixtures_dir: Path, schema_bundle: SchemaBundle
) -> None:
    cell = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    cell["certified"]["d_upper"]["certificate"]["bound_formula"] = "quantum_hamming"
    # distance_mode is still "degenerate" -> must fail TrustAndFormulaGuards
    diags = validate_record_schema(cell, "cell", "mutant.yaml", schema_bundle)
    assert diags


def test_schema_mutant_logical_cap_in_cell_d_upper_rejected(
    fixtures_dir: Path, schema_bundle: SchemaBundle
) -> None:
    cell = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    cell["certified"]["d_upper"]["trust_level"] = "L2"
    cell["certified"]["d_upper"]["verification_id"] = "sha256:" + "1" * 64
    cell["certified"]["d_upper"]["certificate"] = {
        "certificate_kind": "stabilizer_and_logical_cap",
        "artifact_id": "sha256:" + "1" * 64,
    }
    diags = validate_record_schema(cell, "cell", "mutant.yaml", schema_bundle)
    assert diags


def test_schema_mutant_logical_cap_confirmed_outcome_rejected(
    fixtures_dir: Path, schema_bundle: SchemaBundle
) -> None:
    claim = _load_yaml(fixtures_dir / "example_b_claim.yaml")
    claim["verifications"][0]["outcome"] = "confirmed"
    diags = validate_record_schema(claim, "claim", "mutant.yaml", schema_bundle)
    assert diags


def test_schema_mutant_subfamily_in_cell_d_upper_rejected(
    fixtures_dir: Path, schema_bundle: SchemaBundle
) -> None:
    cell = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    cell["certified"]["d_upper"]["scope"]["subfamily"] = "narrow_only"
    diags = validate_record_schema(cell, "cell", "mutant.yaml", schema_bundle)
    assert diags


def test_schema_mutant_invalid_calendar_date_and_datetime_rejected(
    fixtures_dir: Path, schema_bundle: SchemaBundle
) -> None:
    cell = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    cell["claimed"]["d_lower"]["sources"][0]["accessed"] = "2026-02-30"
    diags_date = validate_record_schema(cell, "cell", "mutant.yaml", schema_bundle)
    assert any("2026-02-30" in d.message for d in diags_date)

    cell2 = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    cell2["certified"]["d_lower"]["verified_at"] = "2026-02-30T20:00:00Z"
    diags_dt = validate_record_schema(cell2, "cell", "mutant.yaml", schema_bundle)
    assert any("2026-02-30T20:00:00Z" in d.message for d in diags_dt)


def test_schema_mutant_duplicate_yaml_keys_rejected(tmp_path: Path, schema_bundle: SchemaBundle) -> None:
    bad_yaml = tmp_path / "dup.yaml"
    bad_yaml.write_text('schema_version: "1.2"\nschema_version: "1.2"\nrecord_type: "paper_metadata"\n', encoding="utf-8")
    _, _, diags = validate_structured_file(bad_yaml, schema_bundle)
    assert any(d.code == "parse_error" and "duplicate" in d.message.lower() for d in diags)


# ---------------------------------------------------------------------------
# 3. Spec §4.2 cross-file semantic gate mutants (no solver needed)
# ---------------------------------------------------------------------------


def test_semantic_non_prime_power_q_rejected(fixtures_dir: Path, schema_bundle: SchemaBundle) -> None:
    cell = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    cell["parameters"]["q"] = 6
    cell["cell_id"] = "q6-n11-k3"
    diags = validate_record_semantics("cell", cell, "cell.yaml", schema_bundle)
    assert any(d.code == "invalid_prime_power" for d in diags)


def test_semantic_k_greater_than_n_and_d_out_of_range_rejected(
    fixtures_dir: Path, schema_bundle: SchemaBundle
) -> None:
    cell = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    cell["parameters"] = {"q": 4, "n": 5, "k": 6}
    cell["cell_id"] = "q4-n5-k6"
    diags = validate_record_semantics("cell", cell, "cell.yaml", schema_bundle)
    assert any(d.code == "invalid_k_range" for d in diags)

    cell2 = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    # n=11, k=3 -> n-k+1 = 9; value 10 must fail
    cell2["claimed"]["d_upper"]["value"] = 10
    diags2 = validate_record_semantics("cell", cell2, "cell.yaml", schema_bundle)
    assert any(d.code == "invalid_distance_range" for d in diags2)


def test_semantic_d_lower_gt_d_upper_cell_claim_and_subfamily_grouped(
    fixtures_dir: Path, schema_bundle: SchemaBundle
) -> None:
    # Cell certified inversion
    cell = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    cell["certified"]["d_lower"]["value"] = 6
    cell["certified"]["d_upper"]["value"] = 5
    diags = validate_record_semantics("cell", cell, "cell.yaml", schema_bundle)
    assert any(d.code == "bound_inversion" for d in diags)

    # Claim statement.parameters inversion
    claim = _load_yaml(fixtures_dir / "example_b_claim.yaml")
    claim["statement"]["kind"] = "code_distance_bound"
    claim["statement"]["parameters"]["d_lower"] = 21
    claim["statement"]["parameters"]["d_upper"] = 20
    diags_c = validate_record_semantics("claim", claim, "claim.yaml", schema_bundle)
    assert any(d.code == "bound_inversion" for d in diags_c)

    # Subfamily grouped inversion on identical (code_family, subfamily, distance_mode)
    cell_sf = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    lower_sub = copy.deepcopy(cell_sf["certified"]["d_lower"])
    lower_sub["value"] = 5
    lower_sub["scope"]["code_family"] = "fq2_hermitian"
    lower_sub["scope"]["subfamily"] = "grs_ququart"
    lower_sub["scope"]["distance_mode"] = "degenerate"
    cell_sf["subfamily_bounds"].append({"direction": "lower", "bound": lower_sub})
    diags_sf = validate_record_semantics("cell", cell_sf, "cell.yaml", schema_bundle)
    assert any(d.code == "subfamily_bound_inversion" for d in diags_sf)


def test_semantic_jcs_cert_hash_and_lrat_raw_hash_and_param_bindings(
    tmp_path: Path, schema_bundle: SchemaBundle
) -> None:
    certs_root = tmp_path / "certificates"
    lrat_id, lrat_path = write_lrat_artifact(certs_root, b"1 0\n2 0\n")
    cert = make_stabilizer_and_lrat_cert(lrat_id, q=2, n=5, k=1, d_target=3, distance_mode="degenerate")
    cert_id, cert_path = write_cert_artifact(certs_root, cert)

    cell = {
        "schema_version": "1.2",
        "record_type": "cell",
        "cell_id": "q2-n5-k1",
        "parameters": {"q": 2, "n": 5, "k": 1},
        "default_family": "additive_stabilizer",
        "certified": {
            "d_lower": {
                "value": 3,
                "trust_level": "L2",
                "verification_id": cert_id,
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Explicit five-qubit stabilizer tableau and cake_lpr UNSAT proof for d >= 3.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_lrat",
                    "artifact_id": cert_id,
                    "lrat_sha256": lrat_id,
                },
                "credits": {"verification": [{"name": "Test Checker", "role": "system"}]},
                "verified_at": "2026-11-30T20:00:00Z",
            }
        },
        "subfamily_bounds": [],
        "history": [],
        "disputes": [],
    }
    assert validate_record_schema(cell, "cell", "cell.yaml", schema_bundle) == []
    assert validate_record_semantics("cell", cell, "cell.yaml", schema_bundle, cert_roots=[certs_root]) == []

    # Mutant 1: distance_mode mismatch between entry.scope and cert.parameters
    bad_mode = copy.deepcopy(cell)
    bad_mode["certified"]["d_lower"]["scope"]["distance_mode"] = "pure"
    diags_mode = validate_record_semantics("cell", bad_mode, "cell.yaml", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "cert_distance_mode_mismatch" for d in diags_mode)

    # Mutant 2: d_lower != cert.parameters.d_target
    bad_d = copy.deepcopy(cell)
    bad_d["certified"]["d_lower"]["value"] = 2
    diags_d = validate_record_semantics("cell", bad_d, "cell.yaml", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "d_lower_target_mismatch" for d in diags_d)

    # Mutant 3: scope.code_family vs stabilizer.linearity mismatch (css vs fp_additive)
    bad_fam = copy.deepcopy(cell)
    bad_fam["certified"]["d_lower"]["scope"]["code_family"] = "css"
    diags_fam = validate_record_semantics("cell", bad_fam, "cell.yaml", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "family_linearity_mismatch" for d in diags_fam)

    # Mutant 4: tamper with .lrat bytes -> raw sha256 mismatch
    lrat_path.write_bytes(b"corrupted lrat bytes\n")
    diags_lrat = validate_record_semantics("cell", cell, "cell.yaml", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "lrat_sha256_mismatch" for d in diags_lrat)
    lrat_path.write_bytes(b"1 0\n2 0\n")  # restore

    # Mutant 5: tamper with .cert.json field without renaming -> RFC 8785 JCS sha256 mismatch
    tampered = copy.deepcopy(cert)
    tampered["distance_unsat"]["expected_num_clauses"] = 61
    cert_path.write_text(json.dumps(tampered, indent=2), encoding="utf-8")
    diags_jcs = validate_record_semantics("cell", cell, "cell.yaml", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "cert_jcs_sha256_mismatch" for d in diags_jcs)


def test_semantic_nonexistence_fixed_entries_and_d_upper_binding(
    tmp_path: Path, schema_bundle: SchemaBundle
) -> None:
    certs_root = tmp_path / "certificates"
    lrat_id, _ = write_lrat_artifact(certs_root, b"1 0\n")

    # Valid fq2_hermitian with part 'h' and val == 15 (< q^2 = 16)
    good_cert = make_class_nonexistence_cert(
        lrat_id, q=4, p=2, m=2, n=11, k=3, d_target=5, code_family="fq2_hermitian",
        fixed_entries=[{"row": 0, "col": 0, "part": "h", "val": 15}],
    )
    good_id, _ = write_cert_artifact(certs_root, good_cert)
    assert validate_record_semantics("certificate", good_cert, "good.cert.json", schema_bundle, cert_roots=[certs_root]) == []

    # Invalid fq2_hermitian with val == 16 (>= q^2)
    bad_h = make_class_nonexistence_cert(
        lrat_id, q=4, p=2, m=2, n=11, k=3, d_target=5, code_family="fq2_hermitian",
        fixed_entries=[{"row": 0, "col": 0, "part": "h", "val": 16}],
    )
    diags_h = validate_record_semantics("certificate", bad_h, "bad_h.cert.json", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "fixed_entry_val_out_of_range" for d in diags_h)

    # Invalid additive_stabilizer with part 'x' and val == 4 (>= q)
    bad_x = make_class_nonexistence_cert(
        lrat_id, q=4, p=2, m=2, n=11, k=3, d_target=5, code_family="additive_stabilizer",
        fixed_entries=[{"row": 0, "col": 0, "part": "x", "val": 4}],
    )
    diags_x = validate_record_semantics("certificate", bad_x, "bad_x.cert.json", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "fixed_entry_val_out_of_range" for d in diags_x)

    # Invalid p^m != q in field_spec
    bad_pm = copy.deepcopy(good_cert)
    bad_pm["field_spec"] = {"p": 2, "m": 1, "modulus_poly": [0, 1], "element_encoding": "base_p_le"}
    diags_pm = validate_record_semantics("certificate", bad_pm, "bad_pm.cert.json", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "field_order_mismatch" for d in diags_pm)

    # Cell d_upper == d_target - 1 binding (5 - 1 == 4 valid; 5 invalid)
    cell = {
        "schema_version": "1.2",
        "record_type": "cell",
        "cell_id": "q4-n11-k3",
        "parameters": {"q": 4, "n": 11, "k": 3},
        "default_family": "additive_stabilizer",
        "subfamily_bounds": [
            {
                "direction": "upper",
                "bound": {
                    "value": 5,  # wrong: d_target is 5, so d_upper must be 4
                    "trust_level": "L2",
                    "verification_id": good_id,
                    "scope": {
                        "code_family": "fq2_hermitian",
                        "subfamily": "grs_ququart",
                        "distance_mode": "degenerate",
                        "assumptions": [],
                        "proves": "Exhaustive nonexistence proof for d_target=5 in fq2_hermitian family.",
                    },
                    "certificate": {
                        "certificate_kind": "class_nonexistence_lrat",
                        "artifact_id": good_id,
                    },
                    "credits": {"verification": [{"name": "Tester"}]},
                    "verified_at": "2026-11-30T20:00:00Z",
                },
            }
        ],
    }
    diags_du = validate_record_semantics("cell", cell, "cell.yaml", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "d_upper_target_mismatch" for d in diags_du)


def test_semantic_d_upper_witness_bindings_for_cap_outcomes(
    tmp_path: Path, schema_bundle: SchemaBundle
) -> None:
    certs_root = tmp_path / "certificates"
    cap_cert = make_stabilizer_and_logical_cap_cert(q=2, n=5, k=1, d_upper_witness=2, distance_mode="degenerate")
    cap_id, _ = write_cert_artifact(certs_root, cap_cert)

    # Case 1: upper_capped with d_upper_witness=2 < d_lower=3 -> PASS
    claim_capped = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.00001#thm-1",
        "source": {"arxiv": "2610.00001", "locator": "Theorem 1", "authors": ["A"], "year": 2026},
        "statement": {
            "kind": "code_construction",
            "linked_cells": ["q2-n5-k1"],
            "parameters": {"q": 2, "n": 5, "k": 1, "d_lower": 3},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "proves": "Constructed [[5, 1, 3]]_2 additive stabilizer code.",
            },
            "summary": "Claimed [[5, 1, 3]]_2 stabilizer code.",
        },
        "status": "could-not-reproduce",
        "highest_trust_level": "L2",
        "verifications": [
            {
                "verification_id": cap_id,
                "outcome": "upper_capped",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Verified logical operator outside S of weight 2 (< claimed d_lower 3).",
                },
                "certificate": {"certificate_kind": "stabilizer_and_logical_cap", "artifact_id": cap_id},
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-11-30T20:00:00Z",
            }
        ],
        "disputes": [
            {
                "opened_at": "2026-11-30T20:01:00Z",
                "opened_by": {"name": "Checker", "role": "system"},
                "linked_verification_id": cap_id,
                "category": "parameter_mismatch",
                "diagnostic_note": "Checker found weight 2 logical operator outside S (sha256:1234abcd).",
                "status": "open",
            }
        ],
    }
    assert validate_record_schema(claim_capped, "claim", "c.yaml", schema_bundle) == []
    assert validate_record_semantics("claim", claim_capped, "c.yaml", schema_bundle, cert_roots=[certs_root]) == []

    # Mutant: d_upper_witness=2 NOT < d_lower=2 -> FAIL
    bad_capped = copy.deepcopy(claim_capped)
    bad_capped["statement"]["parameters"]["d_lower"] = 2
    diags = validate_record_semantics("claim", bad_capped, "c.yaml", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "d_upper_witness_mismatch" for d in diags)


def test_cli_all_clean_and_fail_closed_on_bad_or_unknown_files(repo_root: Path, tmp_path: Path) -> None:
    # Full repo --all exits 0
    assert cli_main(["--all", "--root", str(repo_root)]) == 0

    # No arguments fails closed
    assert cli_main([]) != 0

    # Unknown extension fails closed
    unknown = tmp_path / "weird.txt"
    unknown.write_text("hello", encoding="utf-8")
    assert cli_main([str(unknown), "--root", str(repo_root)]) != 0

    # Missing file fails closed
    assert cli_main([str(tmp_path / "does_not_exist.yaml"), "--root", str(repo_root)]) != 0

    # Deliberately bad fixture fails closed with nonzero exit
    bad_fixture = tmp_path / "bad_claim.yaml"
    bad_fixture.write_text(
        'schema_version: "1.2"\nrecord_type: "paper_claim"\nstatus: "unchecked"\n',
        encoding="utf-8",
    )
    assert cli_main([str(bad_fixture), "--root", str(repo_root)]) != 0

    # --strict-meta catches the two self-referential spec docs
    assert cli_main(["--all", "--strict-meta", "--root", str(repo_root)]) != 0


def test_cell_id_regex_supports_q11_to_q19_and_rejects_leading_zero_k(
    fixtures_dir: Path, schema_bundle: SchemaBundle
) -> None:
    base_cell = _load_yaml(fixtures_dir / "example_a_cell.yaml")
    for q in (11, 13, 16, 17, 19):
        cell = copy.deepcopy(base_cell)
        cell["parameters"] = {"q": q, "n": 20, "k": 2}
        cell["cell_id"] = f"q{q}-n20-k2"
        ct_url = f"https://www.codetables.de/QECC.php?q={q * q}&n=20&k=2"
        cell["claimed"]["d_lower"]["sources"][0]["codetables_url"] = ct_url
        cell["claimed"]["d_upper"]["sources"][0]["codetables_url"] = ct_url
        cell["certified"]["d_upper"]["value"] = 10  # Quantum Singleton (20 - 2)//2 + 1 = 10
        assert validate_record_schema(cell, "cell", "cell.yaml", schema_bundle) == [], q
        assert validate_record_semantics("cell", cell, "cell.yaml", schema_bundle) == [], q

    bad_k = copy.deepcopy(base_cell)
    bad_k["cell_id"] = "q4-n11-k00"
    assert validate_record_schema(bad_k, "cell", "bad_k.yaml", schema_bundle)


def test_ancestor_cells_directory_does_not_misclassify_claim(
    tmp_path: Path, fixtures_dir: Path, schema_bundle: SchemaBundle
) -> None:
    nested = tmp_path / "cells" / "workspace" / "examples" / "claims" / "arxiv" / "2610.36700"
    nested.mkdir(parents=True)
    claim_path = nested / "table-8-q2-n93-k5.yaml"
    claim_path.write_text((fixtures_dir / "example_b_claim.yaml").read_text(encoding="utf-8"), encoding="utf-8")
    schema_name, _, diags = validate_structured_file(claim_path, schema_bundle)
    assert schema_name == "claim"
    assert diags == []


def test_require_certificates_enforces_missing_cert_and_missing_lrat(
    tmp_path: Path, schema_bundle: SchemaBundle
) -> None:
    certs_root = tmp_path / "certificates"
    lrat_id = "sha256:" + "1" * 64
    cert = make_stabilizer_and_lrat_cert(lrat_id, q=2, n=5, k=1, d_target=3, distance_mode="degenerate")
    cert_id, _ = write_cert_artifact(certs_root, cert)

    cell = {
        "schema_version": "1.2",
        "record_type": "cell",
        "cell_id": "q2-n5-k1",
        "parameters": {"q": 2, "n": 5, "k": 1},
        "default_family": "additive_stabilizer",
        "certified": {
            "d_lower": {
                "value": 3,
                "trust_level": "L2",
                "verification_id": cert_id,
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Explicit five-qubit stabilizer tableau and cake_lpr UNSAT proof for d >= 3.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_lrat",
                    "artifact_id": cert_id,
                    "lrat_sha256": lrat_id,
                },
                "credits": {"verification": [{"name": "Test Checker", "role": "system"}]},
                "verified_at": "2026-11-30T20:00:00Z",
            }
        },
    }
    # Cert exists, LRAT is missing -> require_certificates=True must fail with missing_lrat
    diags_lrat = validate_record_semantics(
        "cell", cell, "cell.yaml", schema_bundle, cert_roots=[certs_root], require_certificates=True
    )
    assert any(d.code == "missing_lrat" for d in diags_lrat)

    # Non-hex64 filename under certificates/ fails closed
    bad_lrat = certs_root / "badname.lrat"
    bad_lrat.parent.mkdir(parents=True, exist_ok=True)
    bad_lrat.write_bytes(b"1 0\n")
    assert cli_main([str(bad_lrat), "--root", str(tmp_path)]) != 0


def test_standalone_nonexistence_graph_state_requires_k0_and_pure(
    tmp_path: Path, schema_bundle: SchemaBundle
) -> None:
    certs_root = tmp_path / "certificates"
    lrat_id, _ = write_lrat_artifact(certs_root, b"1 0\n")
    bad_gs = make_class_nonexistence_cert(
        lrat_id, q=2, p=2, m=1, n=5, k=1, d_target=3, distance_mode="degenerate",
        code_family="graph_state", fixed_entries=[{"row": 0, "col": 0, "part": "x", "val": 1}],
    )
    assert validate_record_schema(bad_gs, "certificate", "gs.cert.json", schema_bundle)
    diags = validate_record_semantics("certificate", bad_gs, "gs.cert.json", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "graph_state_nonzero_k" for d in diags)
    assert any(d.code == "graph_state_requires_pure" for d in diags)


def test_verification_scope_compatibility_and_non_cap_outcomes(
    tmp_path: Path, schema_bundle: SchemaBundle
) -> None:
    certs_root = tmp_path / "certificates"
    lrat_id, _ = write_lrat_artifact(certs_root, b"1 0\n")
    lrat_cert_id, _ = write_cert_artifact(certs_root, make_stabilizer_and_lrat_cert(lrat_id))

    # L3 lean_theorem scoped to (css, pure) must NOT certify upper-only (additive_stabilizer, degenerate)
    bad_lean = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.11111#thm-1",
        "source": {"arxiv": "2610.11111", "locator": "Theorem 1", "authors": ["A"], "year": 2026},
        "statement": {
            "kind": "code_distance_bound",
            "linked_cells": ["q2-n5-k1"],
            "parameters": {"q": 2, "n": 5, "k": 1, "d_upper": 3},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "assumptions": [],
                "proves": "Upper bound d <= 3 for degenerate additive stabilizer codes.",
            },
            "summary": "Upper bound d <= 3 on [[5, 1]]_2 codes.",
        },
        "status": "certified",
        "highest_trust_level": "L3",
        "verifications": [
            {
                "verification_id": "lean:QuantumBounds.pure_css_cap",
                "outcome": "confirmed",
                "trust_level": "L3",
                "scope": {
                    "code_family": "css",
                    "distance_mode": "pure",
                    "assumptions": [],
                    "proves": "Pure CSS theorem only; does not cover degenerate additive stabilizers.",
                },
                "certificate": {
                    "certificate_kind": "lean_theorem",
                    "lean_decl": "QuantumBounds.pure_css_cap",
                    "lean_commit": "a" * 40,
                },
                "credits": {"verification": [{"name": "Lean Checker", "role": "system"}]},
                "verified_at": "2026-12-01T12:00:00Z",
            }
        ],
        "disputes": [],
    }
    diags_lean = validate_record_semantics("claim", bad_lean, "lean.yaml", schema_bundle)
    assert any(d.code == "scope_family_incompatible" for d in diags_lean)
    assert any(d.code == "scope_distance_mode_incompatible" for d in diags_lean)

    # stabilizer_and_lrat with outcome == "upper_capped" on could-not-reproduce must FAIL
    bad_outcome = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.22222#thm-2",
        "source": {"arxiv": "2610.22222", "locator": "Theorem 2", "authors": ["A"], "year": 2026},
        "statement": {
            "kind": "code_construction",
            "linked_cells": ["q2-n5-k1"],
            "parameters": {"q": 2, "n": 5, "k": 1, "d_lower": 3},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "proves": "Constructed [[5, 1, 3]]_2 additive stabilizer code.",
            },
            "summary": "Claimed [[5, 1, 3]]_2 code.",
        },
        "status": "could-not-reproduce",
        "highest_trust_level": "L2",
        "verifications": [
            {
                "verification_id": lrat_cert_id,
                "outcome": "upper_capped",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Misused stabilizer_and_lrat with upper_capped outcome.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_lrat",
                    "artifact_id": lrat_cert_id,
                    "lrat_sha256": lrat_id,
                },
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-12-01T12:00:00Z",
            }
        ],
        "disputes": [
            {
                "opened_at": "2026-12-01T12:01:00Z",
                "opened_by": {"name": "Checker", "role": "system"},
                "category": "parameter_mismatch",
                "diagnostic_note": "Checker reported weight 2 witness (sha256:abcdef01).",
                "status": "open",
            }
        ],
    }
    diags_out = validate_record_semantics("claim", bad_outcome, "bad_out.yaml", schema_bundle, cert_roots=[certs_root])
    assert any(d.code == "r3_02_non_cap_upper_outcome" for d in diags_out)


def test_two_sided_code_distance_bound_witness_below_d_lower_rejected(
    tmp_path: Path, schema_bundle: SchemaBundle
) -> None:
    certs_root = tmp_path / "certificates"
    lrat_id, _ = write_lrat_artifact(certs_root, b"1 0\n")
    lrat_cert_id, _ = write_cert_artifact(certs_root, make_stabilizer_and_lrat_cert(lrat_id, d_target=3))
    cap_cert_id, _ = write_cert_artifact(certs_root, make_stabilizer_and_logical_cap_cert(d_upper_witness=2))

    contradictory = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.33333#thm-3",
        "source": {"arxiv": "2610.33333", "locator": "Theorem 3", "authors": ["A"], "year": 2026},
        "statement": {
            "kind": "code_distance_bound",
            "linked_cells": ["q2-n5-k1"],
            "parameters": {"q": 2, "n": 5, "k": 1, "d_lower": 3, "d_upper": 4},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "assumptions": [],
                "proves": "Two-sided distance bound 3 <= d <= 4 on [[5, 1]]_2 code.",
            },
            "summary": "Claimed 3 <= d <= 4 for [[5, 1]]_2 stabilizer code.",
        },
        "status": "certified",
        "highest_trust_level": "L2",
        "verifications": [
            {
                "verification_id": lrat_cert_id,
                "outcome": "confirmed",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Verified d >= 3 via stabilizer_and_lrat.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_lrat",
                    "artifact_id": lrat_cert_id,
                    "lrat_sha256": lrat_id,
                },
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-12-01T12:00:00Z",
            },
            {
                "verification_id": cap_cert_id,
                "outcome": "upper_bound_verified",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Witness of weight 2 contradicts d_lower=3.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_logical_cap",
                    "artifact_id": cap_cert_id,
                },
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-12-01T12:00:00Z",
            },
        ],
        "disputes": [],
    }
    diags = validate_record_semantics(
        "claim", contradictory, "contra.yaml", schema_bundle, cert_roots=[certs_root]
    )
    assert any(d.code == "d_upper_witness_contradicts_d_lower" for d in diags)
