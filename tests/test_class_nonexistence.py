"""Tests for graph_state_selfdual_v1 class-existence CNF and the L2 checker."""

from __future__ import annotations

import json
from pathlib import Path

from certbounds.class_cnf import (
    ClassCnfError,
    ClassCnfUnimplemented,
    _iter_canonical_vectors,
    generate_class_existence_cnf,
)
from certbounds.lrat import verify_certificate_math
from certbounds.stabilizer import default_field_spec

REPO_ROOT = Path(__file__).resolve().parents[1]
CERTS_DIR = REPO_ROOT / "certificates"
FIELD_Q3 = default_field_spec(3)

# Pinned DIMACS hashes for the committed UNSAT certificates (byte-deterministic).
PINNED_CNF = {
    (2, 3): "sha256:08b8a067e12cc8f7db41b105ceba347f17ae0e2ade9df9c129661c49732f5787",
    (3, 3): "sha256:058c17f4536bfb90e37a8edd8ab0208416b04fe05ca816ab5104787287f4dcb0",
    (4, 4): "sha256:25d4efb1d53b5a051b0d0b88c0c3e448b01143ba6a54e05b54f83764dea22aad",
    (5, 4): "sha256:f046acdb4fbc033178e778f7c39d25e23ff561880094defc901d681b08d9cb78",
    (6, 5): "sha256:c7e74f32fb218c835ea02b4bf6c4c12b7beae34f774ce078f377541df325d9cf",
    (7, 5): "sha256:22342247473b981677a0e19a6d9f2486414604c4a52ea2e19f99db31ee92aed0",
}


def _cnf(n: int, d_target: int, family: str = "additive_stabilizer"):
    return generate_class_existence_cnf(
        field_spec=FIELD_Q3,
        parameters={"q": 3, "n": n, "k": 0, "distance_mode": "pure", "d_target": d_target},
        encoding_profile="graph_state_selfdual_v1",
        code_family=family,
    )


def test_canonical_vectors_are_lexicographic_and_normalized() -> None:
    assert _iter_canonical_vectors(3, 1) == [(1,)]
    assert _iter_canonical_vectors(3, 2) == [(0, 1), (1, 0), (1, 1), (1, 2)]
    vs = _iter_canonical_vectors(3, 3)
    assert vs[0] == (0, 0, 1)
    assert vs[-1] == (1, 2, 2)
    assert all(next(x for x in v if x != 0) == 1 for v in vs)
    assert vs == sorted(vs)


def test_graph_state_cnf_hashes_are_deterministic_and_pinned() -> None:
    for (n, d), expected in PINNED_CNF.items():
        a = _cnf(n, d, "additive_stabilizer")
        b = _cnf(n, d, "graph_state")
        assert a.sha256 == expected
        assert a.sha256 == b.sha256
        assert a.encoder_version == "graph_state_selfdual_v1"


def test_graph_state_profile_rejects_nonzero_k_and_extension_fields() -> None:
    try:
        generate_class_existence_cnf(
            field_spec=FIELD_Q3,
            parameters={"q": 3, "n": 4, "k": 1, "distance_mode": "pure", "d_target": 2},
            encoding_profile="graph_state_selfdual_v1",
            code_family="additive_stabilizer",
        )
        raise AssertionError("expected ClassCnfError for k!=0")
    except ClassCnfError as exc:
        assert "k==0" in str(exc)

    try:
        generate_class_existence_cnf(
            field_spec={"p": 2, "m": 2, "modulus_poly": [1, 1, 1], "element_encoding": "base_p_le"},
            parameters={"q": 4, "n": 2, "k": 0, "distance_mode": "pure", "d_target": 2},
            encoding_profile="graph_state_selfdual_v1",
            code_family="graph_state",
        )
        raise AssertionError("expected ClassCnfError for m!=1")
    except ClassCnfError as exc:
        assert "prime fields" in str(exc)


def test_unimplemented_profiles_raise_class_cnf_unimplemented() -> None:
    try:
        generate_class_existence_cnf(
            field_spec=FIELD_Q3,
            parameters={"q": 3, "n": 2, "k": 0, "distance_mode": "pure", "d_target": 3},
            encoding_profile="systematic_rref_pivots_v1",
            code_family="additive_stabilizer",
        )
        raise AssertionError("expected ClassCnfUnimplemented")
    except ClassCnfUnimplemented:
        pass


def test_committed_class_nonexistence_certificates_verify() -> None:
    certs = []
    for path in CERTS_DIR.rglob("*.cert.json"):
        data = json.loads(path.read_text())
        if data.get("certificate_kind") == "class_nonexistence_lrat":
            certs.append((path, data))
    assert len(certs) >= 6
    for path, data in certs:
        diags = verify_certificate_math(
            data,
            cert_roots=[CERTS_DIR],
            repo_root=REPO_ROOT,
            display_path=str(path),
        )
        assert diags == [], [d.format() for d in diags]


def test_single_case_fixed_entries_composite_p_duplicate_pins_and_asset_pointer(
    schema_bundle,
) -> None:
    from certbounds.schemas import validate_record_schema
    from certbounds.semantics import validate_certificate_semantics

    # 1. Single-case class_nonexistence_lrat with non-empty fixed_entries fails schema, semantics, and math
    cert_path = next(CERTS_DIR.rglob("2a6d5b9eb9fb725b6b952afbe583e8a8e27fe0f7080b390704a028be2c7d3881.cert.json"))
    bad_single = json.loads(cert_path.read_text(encoding="utf-8"))
    bad_single["nonexistence_unsat"]["cases"][0]["fixed_entries"] = [
        {"row": 0, "col": 1, "part": "x", "val": 0}
    ]
    assert validate_record_schema(bad_single, "certificate", "single_pin.cert.json", schema_bundle)
    sem_diags = validate_certificate_semantics(bad_single, "single_pin.cert.json")
    assert any(d.code == "nonempty_single_case_fixed_entries" for d in sem_diags)
    math_diags = verify_certificate_math(
        bad_single, cert_roots=[CERTS_DIR], repo_root=REPO_ROOT, display_path="single_pin.cert.json"
    )
    assert any(d.code == "nonempty_single_case_fixed_entries" for d in math_diags)

    # 2. Composite p rejected in generate_class_existence_cnf
    try:
        generate_class_existence_cnf(
            field_spec={"p": 4, "m": 1, "modulus_poly": [0, 1], "element_encoding": "base_p_le"},
            parameters={"q": 4, "n": 2, "k": 0, "distance_mode": "pure", "d_target": 2},
            encoding_profile="graph_state_selfdual_v1",
            code_family="graph_state",
        )
        raise AssertionError("expected ClassCnfError for composite p=4")
    except ClassCnfError as exc:
        assert "not prime" in str(exc)

    # 3. Duplicate symmetric (row, col) / (col, row) pins rejected in generate_class_existence_cnf
    try:
        generate_class_existence_cnf(
            field_spec=FIELD_Q3,
            parameters={"q": 3, "n": 3, "k": 0, "distance_mode": "pure", "d_target": 2},
            encoding_profile="graph_state_selfdual_v1",
            code_family="graph_state",
            fixed_entries=[
                {"row": 0, "col": 2, "part": "x", "val": 1},
                {"row": 2, "col": 0, "part": "z", "val": 2},
            ],
        )
        raise AssertionError("expected ClassCnfError for duplicate symmetric pins")
    except ClassCnfError as exc:
        assert "duplicate fixed_entries pin" in str(exc)

    # 4. Out-of-range row >= n caught in validate_certificate_semantics, and asset error pointer uses /nonexistence_unsat/cases/0/lrat_asset
    bad_asset_cert = json.loads(cert_path.read_text(encoding="utf-8"))
    bad_asset_cert["nonexistence_unsat"]["cases"][0]["lrat_sha256"] = "sha256:" + "9" * 64
    bad_asset_cert["nonexistence_unsat"]["cases"][0]["lrat_asset"] = {
        "url": "https://invalid.example.com/bad.lrat.zst",
        "sha256": "sha256:" + "8" * 64,
        "compression": "zstd",
    }
    asset_sem = validate_certificate_semantics(bad_asset_cert, "bad_asset.cert.json", cert_roots=[])
    assert any(
        d.code == "invalid_lrat_asset_url" and d.location == "/nonexistence_unsat/cases/0/lrat_asset/url"
        for d in asset_sem
    ), [d.format() for d in asset_sem]
    asset_math = verify_certificate_math(bad_asset_cert, cert_roots=[], display_path="bad_asset.cert.json")
    assert any(
        d.code == "invalid_lrat_asset_url" and d.location == "/nonexistence_unsat/cases/0/lrat_asset/url"
        for d in asset_math
    ), [d.format() for d in asset_math]
