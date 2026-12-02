"""Dedicated unit tests for Round 3 audit residuals (R3-01..R3-04a) and status rename."""

from __future__ import annotations

import copy
from pathlib import Path
from typing import Any

import pytest

from certbounds.policy import lint_text
from certbounds.schemas import SchemaBundle, validate_record_schema
from certbounds.semantics import validate_record_semantics

from conftest import (
    make_5qubit_stabilizer,
    make_class_nonexistence_cert,
    make_stabilizer_and_logical_cap_cert,
    make_stabilizer_and_lrat_cert,
    write_cert_artifact,
    write_lrat_artifact,
)


def _base_claim(
    *,
    kind: str,
    parameters: dict[str, Any],
    status: str = "certified",
    highest_trust_level: str = "L2",
    verifications: list[dict[str, Any]] | None = None,
    distance_mode: str = "degenerate",
    code_family: str = "additive_stabilizer",
    subfamily: str | None = None,
) -> dict[str, Any]:
    q, n, k = parameters["q"], parameters["n"], parameters["k"]
    declared_scope: dict[str, Any] = {
        "code_family": code_family,
        "distance_mode": distance_mode,
        "assumptions": [],
        "proves": f"Test statement for [[{n}, {k}]]_{q} stabilizer code.",
    }
    if subfamily is not None:
        declared_scope["subfamily"] = subfamily
    return {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.99999#thm-test",
        "source": {
            "arxiv": "2610.99999",
            "version": "v1",
            "locator": "Theorem 1",
            "authors": ["Tester"],
            "year": 2026,
        },
        "statement": {
            "kind": kind,
            "linked_cells": [f"q{q}-n{n}-k{k}"],
            "parameters": parameters,
            "declared_scope": declared_scope,
            "summary": f"Test claim for [[{n}, {k}]]_{q} code.",
        },
        "status": status,
        "highest_trust_level": highest_trust_level,
        "verifications": verifications if verifications is not None else [],
        "disputes": [],
    }


def _verification(
    *,
    verification_id: str,
    outcome: str,
    trust_level: str,
    certificate: dict[str, Any],
    distance_mode: str = "degenerate",
    code_family: str = "additive_stabilizer",
    subfamily: str | None = None,
) -> dict[str, Any]:
    scope: dict[str, Any] = {
        "code_family": code_family,
        "distance_mode": distance_mode,
        "assumptions": [],
        "proves": "Deterministic machine-checked verification record for test suite.",
    }
    if subfamily is not None:
        scope["subfamily"] = subfamily
    return {
        "verification_id": verification_id,
        "outcome": outcome,
        "trust_level": trust_level,
        "scope": scope,
        "certificate": certificate,
        "credits": {"verification": [{"name": "Test Checker", "role": "system"}]},
        "verified_at": "2026-12-01T12:00:00Z",
    }


# ---------------------------------------------------------------------------
# R3-01: Fixed-code code_distance_exact paired form & drop single-artifact logical_witness
# ---------------------------------------------------------------------------


class TestR301PairedExactDistance:
    def test_paired_identical_stabilizer_passes(
        self, tmp_path: Path, schema_bundle: SchemaBundle
    ) -> None:
        certs_root = tmp_path / "certificates"
        lrat_id, _ = write_lrat_artifact(certs_root, b"1 0\n")
        stab = make_5qubit_stabilizer()

        lrat_cert = make_stabilizer_and_lrat_cert(lrat_id, stabilizer=stab)
        lrat_cert_id, _ = write_cert_artifact(certs_root, lrat_cert)

        cap_cert = make_stabilizer_and_logical_cap_cert(stabilizer=stab)
        cap_cert_id, _ = write_cert_artifact(certs_root, cap_cert)

        claim = _base_claim(
            kind="code_distance_exact",
            parameters={"q": 2, "n": 5, "k": 1, "d_lower": 3, "d_upper": 3},
            verifications=[
                _verification(
                    verification_id=lrat_cert_id,
                    outcome="confirmed",
                    trust_level="L2",
                    certificate={
                        "certificate_kind": "stabilizer_and_lrat",
                        "artifact_id": lrat_cert_id,
                        "lrat_sha256": lrat_id,
                    },
                ),
                _verification(
                    verification_id=cap_cert_id,
                    outcome="upper_bound_verified",
                    trust_level="L2",
                    certificate={
                        "certificate_kind": "stabilizer_and_logical_cap",
                        "artifact_id": cap_cert_id,
                    },
                ),
            ],
        )
        assert validate_record_schema(claim, "claim", "r301.yaml", schema_bundle) == []
        assert (
            validate_record_semantics("claim", claim, "r301.yaml", schema_bundle, cert_roots=[certs_root])
            == []
        )

    def test_paired_different_stabilizer_fails(
        self, tmp_path: Path, schema_bundle: SchemaBundle
    ) -> None:
        certs_root = tmp_path / "certificates"
        lrat_id, _ = write_lrat_artifact(certs_root, b"1 0\n")
        stab_a = make_5qubit_stabilizer()
        stab_b = copy.deepcopy(stab_a)
        # Swap generator row order so JCS bytes differ
        stab_b["generators"][0], stab_b["generators"][1] = stab_b["generators"][1], stab_b["generators"][0]

        lrat_cert_id, _ = write_cert_artifact(
            certs_root, make_stabilizer_and_lrat_cert(lrat_id, stabilizer=stab_a)
        )
        cap_cert_id, _ = write_cert_artifact(
            certs_root, make_stabilizer_and_logical_cap_cert(stabilizer=stab_b)
        )

        claim = _base_claim(
            kind="code_distance_exact",
            parameters={"q": 2, "n": 5, "k": 1, "d_lower": 3, "d_upper": 3},
            verifications=[
                _verification(
                    verification_id=lrat_cert_id,
                    outcome="confirmed",
                    trust_level="L2",
                    certificate={
                        "certificate_kind": "stabilizer_and_lrat",
                        "artifact_id": lrat_cert_id,
                        "lrat_sha256": lrat_id,
                    },
                ),
                _verification(
                    verification_id=cap_cert_id,
                    outcome="upper_bound_verified",
                    trust_level="L2",
                    certificate={
                        "certificate_kind": "stabilizer_and_logical_cap",
                        "artifact_id": cap_cert_id,
                    },
                ),
            ],
        )
        diags = validate_record_semantics("claim", claim, "r301_bad.yaml", schema_bundle, cert_roots=[certs_root])
        assert any(d.code == "r3_01_stabilizer_mismatch" for d in diags)

    def test_single_artifact_logical_witness_on_stabilizer_and_lrat_rejected_by_schema(
        self, schema_bundle: SchemaBundle
    ) -> None:
        lrat_cert = make_stabilizer_and_lrat_cert("sha256:" + "c" * 64)
        lrat_cert["logical_witness"] = {
            "vector": {"x": [1, 1, 1, 0, 0], "z": [0, 0, 0, 0, 0]},
            "expected_weight": 3,
        }
        diags = validate_record_schema(lrat_cert, "certificate", "legacy.cert.json", schema_bundle)
        assert diags, "R3-01 drops logical_witness from stabilizer_and_lrat"

    def test_single_stabilizer_and_lrat_alone_cannot_certify_code_distance_exact(
        self, schema_bundle: SchemaBundle
    ) -> None:
        cid = "sha256:" + "d" * 64
        lid = "sha256:" + "e" * 64
        claim = _base_claim(
            kind="code_distance_exact",
            parameters={"q": 2, "n": 5, "k": 1, "d_lower": 3, "d_upper": 3},
            verifications=[
                _verification(
                    verification_id=cid,
                    outcome="confirmed",
                    trust_level="L2",
                    certificate={
                        "certificate_kind": "stabilizer_and_lrat",
                        "artifact_id": cid,
                        "lrat_sha256": lid,
                    },
                )
            ],
        )
        assert validate_record_schema(claim, "claim", "single.yaml", schema_bundle)
        sem_diags = validate_record_semantics("claim", claim, "single.yaml", schema_bundle)
        assert any(d.code == "r3_01_paired_artifacts_required" for d in sem_diags)

    def test_conditional_lrat_cannot_bypass_r301_stabilizer_match(
        self, tmp_path: Path, schema_bundle: SchemaBundle
    ) -> None:
        certs_root = tmp_path / "certificates"
        lrat_id, _ = write_lrat_artifact(certs_root, b"1 0\n")
        stab_a = make_5qubit_stabilizer()
        stab_b = copy.deepcopy(stab_a)
        stab_b["generators"][0], stab_b["generators"][1] = stab_b["generators"][1], stab_b["generators"][0]

        lrat_a_id, _ = write_cert_artifact(certs_root, make_stabilizer_and_lrat_cert(lrat_id, stabilizer=stab_a))
        lrat_b_id, _ = write_cert_artifact(certs_root, make_stabilizer_and_lrat_cert(lrat_id, stabilizer=stab_b))
        cap_b_id, _ = write_cert_artifact(certs_root, make_stabilizer_and_logical_cap_cert(stabilizer=stab_b))

        cond_lrat_b = _verification(
            verification_id=lrat_b_id,
            outcome="confirmed",
            trust_level="L2",
            certificate={
                "certificate_kind": "stabilizer_and_lrat",
                "artifact_id": lrat_b_id,
                "lrat_sha256": lrat_id,
            },
        )
        cond_lrat_b["scope"]["assumptions"] = ["unverified conjecture"]

        claim = _base_claim(
            kind="code_distance_exact",
            parameters={"q": 2, "n": 5, "k": 1, "d_lower": 3, "d_upper": 3},
            verifications=[
                _verification(
                    verification_id=lrat_a_id,
                    outcome="confirmed",
                    trust_level="L2",
                    certificate={
                        "certificate_kind": "stabilizer_and_lrat",
                        "artifact_id": lrat_a_id,
                        "lrat_sha256": lrat_id,
                    },
                ),
                cond_lrat_b,
                _verification(
                    verification_id=cap_b_id,
                    outcome="upper_bound_verified",
                    trust_level="L2",
                    certificate={
                        "certificate_kind": "stabilizer_and_logical_cap",
                        "artifact_id": cap_b_id,
                    },
                ),
            ],
        )
        diags = validate_record_semantics("claim", claim, "bypass.yaml", schema_bundle, cert_roots=[certs_root])
        assert any(d.code == "r3_01_stabilizer_mismatch" for d in diags)

    def test_propagation_lower_plus_logical_cap_rejected_by_schema_for_code_distance_exact(
        self, schema_bundle: SchemaBundle
    ) -> None:
        cap_id = "sha256:" + "9" * 64
        claim = _base_claim(
            kind="code_distance_exact",
            parameters={"q": 2, "n": 5, "k": 1, "d_lower": 3, "d_upper": 3},
            verifications=[
                _verification(
                    verification_id="prop:lengthening-q2-n4-k1",
                    outcome="confirmed",
                    trust_level="L2",
                    certificate={
                        "certificate_kind": "propagation_step",
                        "propagation": {
                            "rule": "lengthening",
                            "direction": "lower",
                            "parent_cell_id": "q2-n4-k1",
                        },
                    },
                ),
                _verification(
                    verification_id=cap_id,
                    outcome="upper_bound_verified",
                    trust_level="L2",
                    certificate={"certificate_kind": "stabilizer_and_logical_cap", "artifact_id": cap_id},
                ),
            ],
        )
        assert validate_record_schema(claim, "claim", "prop_cap.yaml", schema_bundle)
        sem = validate_record_semantics("claim", claim, "prop_cap.yaml", schema_bundle)
        assert any(d.code == "r3_01_paired_artifacts_required" for d in sem)


# ---------------------------------------------------------------------------
# R3-02: upper_bound_verified gating on status: "certified"
# ---------------------------------------------------------------------------


class TestR302UpperBoundVerifiedCertifiedGate:
    def test_upper_only_code_distance_bound_with_upper_bound_verified_passes(
        self, tmp_path: Path, schema_bundle: SchemaBundle
    ) -> None:
        certs_root = tmp_path / "certificates"
        cap_id, _ = write_cert_artifact(certs_root, make_stabilizer_and_logical_cap_cert(d_upper_witness=3))
        claim = _base_claim(
            kind="code_distance_bound",
            parameters={"q": 2, "n": 5, "k": 1, "d_upper": 3},
            subfamily="five_qubit_candidate",
            verifications=[
                _verification(
                    verification_id=cap_id,
                    outcome="upper_bound_verified",
                    trust_level="L2",
                    subfamily="five_qubit_candidate",
                    certificate={"certificate_kind": "stabilizer_and_logical_cap", "artifact_id": cap_id},
                )
            ],
        )
        assert validate_record_schema(claim, "claim", "r302_ok.yaml", schema_bundle) == []
        assert (
            validate_record_semantics("claim", claim, "r302_ok.yaml", schema_bundle, cert_roots=[certs_root])
            == []
        )

    def test_upper_only_code_distance_bound_universal_overclaim_or_mismatched_subfamily_fails(
        self, tmp_path: Path, schema_bundle: SchemaBundle
    ) -> None:
        certs_root = tmp_path / "certificates"
        cap_id, _ = write_cert_artifact(certs_root, make_stabilizer_and_logical_cap_cert(d_upper_witness=3))
        # Missing declared_scope.subfamily (universal-family overclaim via single-code cap) MUST FAIL
        universal_overclaim = _base_claim(
            kind="code_distance_bound",
            parameters={"q": 2, "n": 5, "k": 1, "d_upper": 3},
            verifications=[
                _verification(
                    verification_id=cap_id,
                    outcome="upper_bound_verified",
                    trust_level="L2",
                    certificate={"certificate_kind": "stabilizer_and_logical_cap", "artifact_id": cap_id},
                )
            ],
        )
        assert validate_record_schema(universal_overclaim, "claim", "r302_univ.yaml", schema_bundle)
        sem_univ = validate_record_semantics(
            "claim", universal_overclaim, "r302_univ.yaml", schema_bundle, cert_roots=[certs_root]
        )
        assert any(d.code == "r3_02_fixed_code_subfamily_required" for d in sem_univ)

        # Mismatched subfamily between declared_scope and verification.scope MUST FAIL
        mismatch_sub = _base_claim(
            kind="code_distance_bound",
            parameters={"q": 2, "n": 5, "k": 1, "d_upper": 3},
            subfamily="candidate_a",
            verifications=[
                _verification(
                    verification_id=cap_id,
                    outcome="upper_bound_verified",
                    trust_level="L2",
                    subfamily="candidate_b",
                    certificate={"certificate_kind": "stabilizer_and_logical_cap", "artifact_id": cap_id},
                )
            ],
        )
        sem_sub = validate_record_semantics(
            "claim", mismatch_sub, "r302_sub.yaml", schema_bundle, cert_roots=[certs_root]
        )
        assert any(d.code == "r3_02_cap_scope_mismatch" for d in sem_sub)

    def test_two_sided_code_distance_bound_with_only_upper_bound_verified_fails(
        self, schema_bundle: SchemaBundle
    ) -> None:
        cap_id = "sha256:" + "1" * 64
        claim = _base_claim(
            kind="code_distance_bound",
            parameters={"q": 2, "n": 5, "k": 1, "d_lower": 2, "d_upper": 3},
            verifications=[
                _verification(
                    verification_id=cap_id,
                    outcome="upper_bound_verified",
                    trust_level="L2",
                    certificate={"certificate_kind": "stabilizer_and_logical_cap", "artifact_id": cap_id},
                )
            ],
        )
        assert validate_record_schema(claim, "claim", "r302_2side.yaml", schema_bundle)
        sem = validate_record_semantics("claim", claim, "r302_2side.yaml", schema_bundle)
        assert any(d.code == "r3_02_certified_requires_confirmed" for d in sem)

    def test_code_distance_exact_with_only_upper_bound_verified_fails(
        self, schema_bundle: SchemaBundle
    ) -> None:
        cap_id = "sha256:" + "2" * 64
        claim = _base_claim(
            kind="code_distance_exact",
            parameters={"q": 2, "n": 5, "k": 1, "d_lower": 3, "d_upper": 3},
            verifications=[
                _verification(
                    verification_id=cap_id,
                    outcome="upper_bound_verified",
                    trust_level="L2",
                    certificate={"certificate_kind": "stabilizer_and_logical_cap", "artifact_id": cap_id},
                )
            ],
        )
        assert validate_record_schema(claim, "claim", "r302_exact.yaml", schema_bundle)
        sem = validate_record_semantics("claim", claim, "r302_exact.yaml", schema_bundle)
        assert any(d.code == "r3_02_certified_requires_confirmed" for d in sem)

    def test_code_construction_with_upper_bound_verified_fails(
        self, schema_bundle: SchemaBundle
    ) -> None:
        cap_id = "sha256:" + "3" * 64
        claim = _base_claim(
            kind="code_construction",
            parameters={"q": 2, "n": 5, "k": 1, "d_lower": 3},
            verifications=[
                _verification(
                    verification_id=cap_id,
                    outcome="upper_bound_verified",
                    trust_level="L2",
                    certificate={"certificate_kind": "stabilizer_and_logical_cap", "artifact_id": cap_id},
                )
            ],
        )
        assert validate_record_schema(claim, "claim", "r302_constr.yaml", schema_bundle)
        sem = validate_record_semantics("claim", claim, "r302_constr.yaml", schema_bundle)
        assert any(d.code == "r3_02_certified_requires_confirmed" for d in sem)

    def test_non_cap_upper_cert_cannot_use_upper_bound_verified(
        self, tmp_path: Path, schema_bundle: SchemaBundle
    ) -> None:
        certs_root = tmp_path / "certificates"
        lrat_id, _ = write_lrat_artifact(certs_root, b"1 0\n")
        nonex_id, _ = write_cert_artifact(
            certs_root,
            make_class_nonexistence_cert(
                lrat_id, q=2, p=2, m=1, n=5, k=1, d_target=4, code_family="additive_stabilizer",
                fixed_entries=[{"row": 0, "col": 0, "part": "x", "val": 1}],
            ),
        )
        # Upper-only code_distance_bound with class_nonexistence_lrat + upper_bound_verified must FAIL
        claim = _base_claim(
            kind="code_distance_bound",
            parameters={"q": 2, "n": 5, "k": 1, "d_upper": 3},
            verifications=[
                _verification(
                    verification_id=nonex_id,
                    outcome="upper_bound_verified",
                    trust_level="L2",
                    certificate={"certificate_kind": "class_nonexistence_lrat", "artifact_id": nonex_id},
                )
            ],
        )
        assert validate_record_schema(claim, "claim", "r302_noncap.yaml", schema_bundle)
        sem = validate_record_semantics("claim", claim, "r302_noncap.yaml", schema_bundle, cert_roots=[certs_root])
        assert any(d.code == "r3_02_non_cap_upper_outcome" for d in sem)


# ---------------------------------------------------------------------------
# R3-03: Scoped case-insensitivity & Table|Section|Appendix|Figure exemptions
# ---------------------------------------------------------------------------


class TestR303VenueLeadInScopedCaseSensitivity:
    @pytest.mark.parametrize(
        "clean_text",
        [
            "appeared in the table",
            "published in the repository notes",
            "submitted to the local runner",
            "appeared in Table 2",
            "Appeared in Section 3.1",
            "PUBLISHED IN Appendix A",
            "appeared in Figure 4",
            "appeared in CodeTables.de",
            "Appeared in codetables.de",
            "submitted to CertBounds",
            "submitted to certbounds",
            "published in GitHub",
            "appeared in Zenodo",
            "submitted to Palomar",
            "appeared in arXiv:2610.36700",
            "proceedings of the widgets",
            "transactions on widgets",
            "journal of widgets",
        ],
    )
    def test_r303_allowed_phrases_pass(self, clean_text: str) -> None:
        diags = lint_text(clean_text, display_path="r303.md", location="1")
        assert diags == [], f"Unexpected violation for {clean_text!r}: {[d.format() for d in diags]}"

    @pytest.mark.parametrize(
        "blocked_text,expected_code",
        [
            ("Appeared in Foo", "policy_venue_leadin"),
            ("published in Quarterly Review", "policy_venue_leadin"),
            ("ACCEPTED AT Example Workshop", "policy_venue_leadin"),
            ("Forthcoming in Example Digest", "policy_venue_leadin"),
            ("SUBMITTED TO Example Venue", "policy_venue_leadin"),
            ("Proceedings of the Example Symposium", "policy_proc_leadin"),
            ("proc. of Widgets", "policy_proc_leadin"),
            ("Transactions on Widgets", "policy_trans_leadin"),
            ("trans. on Widgets", "policy_trans_leadin"),
            ("Journal of Widgets", "policy_journal_leadin"),
            ("journal of Widgets", "policy_journal_leadin"),
        ],
    )
    def test_r303_blocked_phrases_fail(self, blocked_text: str, expected_code: str) -> None:
        diags = lint_text(blocked_text, display_path="r303.md", location="1")
        assert any(d.code == expected_code for d in diags), (
            f"Expected {expected_code!r} for {blocked_text!r}, got {[d.format() for d in diags]}"
        )


# ---------------------------------------------------------------------------
# R3-04 part (a): propagation_step -> scope.distance_mode == "degenerate" in CertifiedUpperBound
# ---------------------------------------------------------------------------


class TestR304UpperPropagationDegenerate:
    def _cell_with_upper_prop(self, *, k: int, distance_mode: str) -> dict[str, Any]:
        return {
            "schema_version": "1.2",
            "record_type": "cell",
            "cell_id": f"q2-n8-k{k}",
            "parameters": {"q": 2, "n": 8, "k": k},
            "default_family": "additive_stabilizer",
            "certified": {
                "d_upper": {
                    "value": 3,
                    "trust_level": "L2",
                    "verification_id": "prop:lengthening-q2-n9-k1",
                    "scope": {
                        "code_family": "additive_stabilizer",
                        "distance_mode": distance_mode,
                        "assumptions": [],
                        "proves": "Contrapositive upper bound propagated from certified premise cell.",
                    },
                    "certificate": {
                        "certificate_kind": "propagation_step",
                        "propagation": {
                            "rule": "lengthening",
                            "direction": "upper",
                            "parent_cell_id": f"q2-n9-k{k}",
                        },
                    },
                    "credits": {"verification": [{"name": "Prop Checker", "role": "system"}]},
                    "verified_at": "2026-12-01T12:00:00Z",
                }
            },
            "subfamily_bounds": [],
            "history": [],
            "disputes": [],
        }

    def test_cell_certified_d_upper_propagation_step_pure_rejected(
        self, schema_bundle: SchemaBundle
    ) -> None:
        # At k=0 cell.schema requires pure, while R3-04 CertifiedUpperBound requires degenerate -> conflict rejects it
        cell_k0 = self._cell_with_upper_prop(k=0, distance_mode="pure")
        diags = validate_record_schema(cell_k0, "cell", "r304_k0.yaml", schema_bundle)
        assert diags, "propagation_step upper bound with distance_mode='pure' must be rejected"
        sem = validate_record_semantics("cell", cell_k0, "r304_k0.yaml", schema_bundle)
        assert any(d.code == "r3_04_upper_propagation_not_degenerate" for d in sem)

        # Direct validation against CertifiedUpperBound with pure must fail independently of k
        sub_schema = {
            "$schema": "https://json-schema.org/draft/2020-12/schema",
            "$ref": "cell.schema.json#/$defs/CertifiedUpperBound",
        }
        from jsonschema import Draft202012Validator

        v = Draft202012Validator(
            sub_schema, registry=schema_bundle.registry, format_checker=schema_bundle.format_checker
        )
        errs = list(v.iter_errors(cell_k0["certified"]["d_upper"]))
        assert errs, "CertifiedUpperBound must reject propagation_step with distance_mode='pure'"

    def test_cell_certified_d_upper_propagation_step_degenerate_passes(
        self, schema_bundle: SchemaBundle
    ) -> None:
        cell_k1 = self._cell_with_upper_prop(k=1, distance_mode="degenerate")
        assert validate_record_schema(cell_k1, "cell", "r304_k1.yaml", schema_bundle) == []
        assert validate_record_semantics("cell", cell_k1, "r304_k1.yaml", schema_bundle) == []

    def test_cell_certified_d_lower_propagation_step_pure_at_k0_still_passes(
        self, schema_bundle: SchemaBundle
    ) -> None:
        cell_lower_k0 = {
            "schema_version": "1.2",
            "record_type": "cell",
            "cell_id": "q2-n9-k0",
            "parameters": {"q": 2, "n": 9, "k": 0},
            "default_family": "additive_stabilizer",
            "certified": {
                "d_lower": {
                    "value": 3,
                    "trust_level": "L2",
                    "verification_id": "prop:subcode-q2-n9-k1",
                    "scope": {
                        "code_family": "additive_stabilizer",
                        "distance_mode": "pure",
                        "assumptions": [],
                        "proves": "Subcode propagation from pure [[9, 1, 3]]_2 premise to pure [[9, 0, 3]]_2 state.",
                    },
                    "certificate": {
                        "certificate_kind": "propagation_step",
                        "propagation": {
                            "rule": "subcode",
                            "direction": "lower",
                            "parent_cell_id": "q2-n9-k1",
                        },
                    },
                    "credits": {"verification": [{"name": "Prop Checker", "role": "system"}]},
                    "verified_at": "2026-12-01T12:00:00Z",
                }
            },
        }
        assert validate_record_schema(cell_lower_k0, "cell", "r304_lower.yaml", schema_bundle) == []
        assert validate_record_semantics("cell", cell_lower_k0, "r304_lower.yaml", schema_bundle) == []

    def test_claim_upper_propagation_step_pure_rejected(self, schema_bundle: SchemaBundle) -> None:
        claim = _base_claim(
            kind="nonexistence_bound",
            parameters={"q": 2, "n": 8, "k": 1, "d_upper": 3},
            distance_mode="pure",
            verifications=[
                _verification(
                    verification_id="prop:lengthening-q2-n9-k1",
                    outcome="confirmed",
                    trust_level="L2",
                    distance_mode="pure",
                    certificate={
                        "certificate_kind": "propagation_step",
                        "propagation": {
                            "rule": "lengthening",
                            "direction": "upper",
                            "parent_cell_id": "q2-n9-k1",
                        },
                    },
                )
            ],
        )
        assert validate_record_schema(claim, "claim", "r304_claim.yaml", schema_bundle)
        sem = validate_record_semantics("claim", claim, "r304_claim.yaml", schema_bundle)
        assert any(d.code == "r3_04_upper_propagation_not_degenerate" for d in sem)

    def test_subfamily_and_history_upper_propagation_step_pure_rejected(
        self, schema_bundle: SchemaBundle
    ) -> None:
        base_prop_bound = self._cell_with_upper_prop(k=1, distance_mode="pure")["certified"]["d_upper"]
        cell_sf = {
            "schema_version": "1.2",
            "record_type": "cell",
            "cell_id": "q2-n8-k1",
            "parameters": {"q": 2, "n": 8, "k": 1},
            "default_family": "additive_stabilizer",
            "subfamily_bounds": [{"direction": "upper", "bound": base_prop_bound}],
        }
        assert validate_record_schema(cell_sf, "cell", "r304_sf.yaml", schema_bundle)
        assert any(
            d.code == "r3_04_upper_propagation_not_degenerate"
            for d in validate_record_semantics("cell", cell_sf, "r304_sf.yaml", schema_bundle)
        )

        cell_hist = {
            "schema_version": "1.2",
            "record_type": "cell",
            "cell_id": "q2-n8-k1",
            "parameters": {"q": 2, "n": 8, "k": 1},
            "default_family": "additive_stabilizer",
            "claimed": {
                "d_upper": {
                    "value": 3,
                    "trust_level": "L0",
                    "source_type": "codetables_import",
                    "sources": [{"codetables_url": "https://www.codetables.de/QECC.php?q=4&n=8&k=1"}],
                }
            },
            "history": [
                {
                    "direction": "upper",
                    "superseded_at": "2026-12-01T12:00:00Z",
                    "bound": base_prop_bound,
                }
            ],
        }
        assert validate_record_schema(cell_hist, "cell", "r304_hist.yaml", schema_bundle)
        assert any(
            d.code == "r3_04_upper_propagation_not_degenerate"
            for d in validate_record_semantics("cell", cell_hist, "r304_hist.yaml", schema_bundle)
        )


# ---------------------------------------------------------------------------
# 2026-12-01 Addendum: Claim status rename ("literature-cited")
# ---------------------------------------------------------------------------


class TestStatusRenameLiteratureCited:
    def test_literature_cited_status_passes(self, schema_bundle: SchemaBundle) -> None:
        claim = _base_claim(
            kind="code_construction",
            parameters={"q": 2, "n": 5, "k": 1, "d_lower": 3},
            status="literature-cited",
            highest_trust_level="L0",
            verifications=[],
        )
        assert validate_record_schema(claim, "claim", "lit.yaml", schema_bundle) == []
        assert validate_record_semantics("claim", claim, "lit.yaml", schema_bundle) == []

    def test_legacy_unchecked_status_rejected(self, schema_bundle: SchemaBundle) -> None:
        claim = _base_claim(
            kind="code_construction",
            parameters={"q": 2, "n": 5, "k": 1, "d_lower": 3},
            status="unchecked",
            highest_trust_level="L0",
            verifications=[],
        )
        diags = validate_record_schema(claim, "claim", "legacy.yaml", schema_bundle)
        assert any(d.location == "/status" for d in diags)
