"""Pytest configuration and shared helpers for CertBounds tests."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Any

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = str(REPO_ROOT / "src")
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)

from certbounds.schemas import SchemaBundle, load_schema_bundle  # noqa: E402
from certbounds.semantics import jcs_bytes, jcs_sha256  # noqa: E402
from certbounds.site.builder import SiteBuildResult, build_site  # noqa: E402
from certbounds.site.data import SiteDataset, load_site_dataset  # noqa: E402


@pytest.fixture(scope="session")
def site_dataset() -> SiteDataset:
    return load_site_dataset(REPO_ROOT)


@pytest.fixture(scope="session")
def built_repo_site_bundle(
    tmp_path_factory: pytest.TempPathFactory, site_dataset: SiteDataset
) -> tuple[Path, SiteBuildResult]:
    out_dir = tmp_path_factory.mktemp("repo_site")
    result = build_site(REPO_ROOT, out_dir=out_dir, dataset=site_dataset)
    return out_dir, result


@pytest.fixture(scope="session")
def built_repo_site(built_repo_site_bundle: tuple[Path, SiteBuildResult]) -> Path:
    return built_repo_site_bundle[0]


@pytest.fixture(scope="session")
def repo_root() -> Path:
    return REPO_ROOT


@pytest.fixture(scope="session")
def fixtures_dir() -> Path:
    return Path(__file__).resolve().parent / "fixtures"


@pytest.fixture(scope="session")
def schema_bundle() -> SchemaBundle:
    return load_schema_bundle(REPO_ROOT / "schemas")


@pytest.fixture(scope="session")
def lp_farkas_certificates() -> dict[int, tuple[Path, dict[str, Any]]]:
    certs = {}
    for path in sorted((REPO_ROOT / "certificates" / "sha256").rglob("*.cert.json")):
        cert = json.loads(path.read_text(encoding="utf-8"))
        if (
            cert.get("certificate_kind") == "lp_farkas_exact"
            and (cert.get("lp_farkas") or {}).get("encoding_profile") == "macwilliams_rains_shadow_selfdual_v1"
        ):
            certs[cert["parameters"]["n"]] = (path, cert)
    assert {8, 13} <= certs.keys()
    return certs


def write_lrat_artifact(certs_root: Path, content: bytes = b"1 0\n") -> tuple[str, Path]:
    """Write a raw content-addressed .lrat file and return (sha256:<hex>, path)."""
    digest = hashlib.sha256(content).hexdigest()
    target = certs_root / "sha256" / digest[:2] / f"{digest}.lrat"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(content)
    return f"sha256:{digest}", target


def write_cert_artifact(certs_root: Path, cert_obj: dict[str, Any]) -> tuple[str, Path]:
    """Write a content-addressed RFC 8785 JCS .cert.json artifact and return (artifact_id, path)."""
    artifact_id = jcs_sha256(cert_obj)
    hex_part = artifact_id.split(":", 1)[1]
    target = certs_root / "sha256" / hex_part[:2] / f"{hex_part}.cert.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    # Write standard JSON (with whitespace) to prove JCS canonicalization is independent of formatting
    target.write_text(json.dumps(cert_obj, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    assert jcs_bytes(json.loads(target.read_text(encoding="utf-8"))) == jcs_bytes(cert_obj)
    return artifact_id, target


def make_5qubit_stabilizer() -> dict[str, Any]:
    """Return the standard [[5, 1, 3]]_2 five-qubit stabilizer tableau."""
    return {
        "linearity": "fp_additive",
        "generators": [
            {"x": [1, 0, 0, 1, 0], "z": [0, 1, 1, 0, 0]},
            {"x": [0, 1, 0, 0, 1], "z": [0, 0, 1, 1, 0]},
            {"x": [1, 0, 1, 0, 0], "z": [0, 0, 0, 1, 1]},
            {"x": [0, 1, 0, 1, 0], "z": [1, 0, 0, 0, 1]},
        ],
    }


def make_stabilizer_and_lrat_cert(
    lrat_sha256: str,
    *,
    q: int = 2,
    n: int = 5,
    k: int = 1,
    d_target: int = 3,
    distance_mode: str = "degenerate",
    stabilizer: dict[str, Any] | None = None,
) -> dict[str, Any]:
    return {
        "cert_schema_version": "1.2",
        "certificate_kind": "stabilizer_and_lrat",
        "field_spec": {"p": 2, "m": 1, "modulus_poly": [0, 1], "element_encoding": "base_p_le"},
        "parameters": {"q": q, "n": n, "k": k, "distance_mode": distance_mode, "d_target": d_target},
        "stabilizer": stabilizer if stabilizer is not None else make_5qubit_stabilizer(),
        "distance_unsat": {
            "encoder_version": "qecc-dist-cnf-v1.2",
            "proof_format": "lrat_text",
            "expected_cnf_sha256": "sha256:" + "a" * 64,
            "expected_num_vars": 20,
            "expected_num_clauses": 60,
            "lrat_sha256": lrat_sha256,
        },
    }


def make_stabilizer_and_logical_cap_cert(
    *,
    q: int = 2,
    n: int = 5,
    k: int = 1,
    d_upper_witness: int = 3,
    distance_mode: str = "degenerate",
    stabilizer: dict[str, Any] | None = None,
) -> dict[str, Any]:
    # Weight d_upper_witness vector (pad with zeros to n)
    x_vec = [1] * d_upper_witness + [0] * (n - d_upper_witness)
    z_vec = [0] * n
    return {
        "cert_schema_version": "1.2",
        "certificate_kind": "stabilizer_and_logical_cap",
        "field_spec": {"p": 2, "m": 1, "modulus_poly": [0, 1], "element_encoding": "base_p_le"},
        "parameters": {
            "q": q,
            "n": n,
            "k": k,
            "distance_mode": distance_mode,
            "d_upper_witness": d_upper_witness,
        },
        "stabilizer": stabilizer if stabilizer is not None else make_5qubit_stabilizer(),
        "logical_witness": {
            "vector": {"x": x_vec, "z": z_vec},
            "expected_weight": d_upper_witness,
        },
    }


def make_class_nonexistence_cert(
    lrat_sha256: str,
    *,
    q: int = 4,
    p: int = 2,
    m: int = 2,
    modulus_poly: list[int] | None = None,
    n: int = 11,
    k: int = 3,
    d_target: int = 5,
    distance_mode: str = "degenerate",
    code_family: str = "fq2_hermitian",
    fixed_entries: list[dict[str, Any]] | None = None,
    single_case: bool = False,
) -> dict[str, Any]:
    if modulus_poly is None:
        modulus_poly = [0, 1] if m == 1 else [1, 1, 1]
    pins = fixed_entries if fixed_entries is not None else []
    cases: list[dict[str, Any]] = [
        {
            "case_id": "case_0",
            "fixed_entries": pins,
            "expected_cnf_sha256": "sha256:" + "b" * 64,
            "lrat_sha256": lrat_sha256,
        }
    ]
    nonex: dict[str, Any] = {
        "encoding_profile": "systematic_rref_pivots_v1",
        "code_family": code_family,
        "proof_format": "lrat_text",
        "cases": cases,
    }
    if pins and not single_case:
        alt_val = 0 if pins[0].get("val", 0) != 0 else 1
        alt_pin = dict(pins[0], val=alt_val)
        cases.append(
            {
                "case_id": "case_1",
                "fixed_entries": [alt_pin],
                "expected_cnf_sha256": "sha256:" + "c" * 64,
                "lrat_sha256": lrat_sha256,
            }
        )
        nonex["cover_tautology_lrat_sha256"] = lrat_sha256
    return {
        "cert_schema_version": "1.2",
        "certificate_kind": "class_nonexistence_lrat",
        "field_spec": {"p": p, "m": m, "modulus_poly": modulus_poly, "element_encoding": "base_p_le"},
        "parameters": {"q": q, "n": n, "k": k, "distance_mode": distance_mode, "d_target": d_target},
        "nonexistence_unsat": nonex,
    }
