#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Rebuild the binary (21,7) upper certificate, optionally installing the bound."""

import argparse
import json
from pathlib import Path
import sys

import yaml

# Import the local checkout when invoked as a standalone script.
# ruff: noqa: E402
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds import binary_lp, binary_singleton_phase as phase
from certbounds.propagation_backfill import cell_path
from certbounds.schemas import (
    default_schemas_dir,
    load_schema_bundle,
    validate_record_schema,
)
from certbounds.semantics import _validate_lp_farkas, jcs_sha256
from certbounds.stabilizer import default_field_spec
from scripts.certify_closed_literature import _supersede_upper_entry
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-15T21:49:00Z"


def certificate() -> dict:
    n, k, d = phase.PARAMETERS
    cases = phase.build_cases(n, k, d)
    evidence = json.loads((ROOT / "evidence/binary_singleton_phase.json").read_bytes())
    if set(evidence) != set(map(str, range(1, d))):
        raise ValueError("need five short-word duals")
    eq, ub = [], []
    for w, rows in enumerate(cases, 1):
        sparse = evidence[str(w)]
        if set(sparse) - set(rows.eq_names[1:] + rows.ub_names) or any(
            type(v) is not int for v in sparse.values()
        ):
            raise ValueError(f"invalid multiplier for weight {w}")
        # Cancel the identity coefficient with its normalization row.
        identity = sum(
            sparse.get(tag, 0) * row[0]
            for tag, row in zip(
                rows.eq_names + rows.ub_names, rows.eq_rows + rows.ub_rows, strict=True
            )
        )
        eq.append(str(-identity))
        eq.extend(str(sparse.get(tag, 0)) for tag in rows.eq_names[1:])
        ub.extend(str(sparse.get(tag, 0)) for tag in rows.ub_names)
    cert = {
        "cert_schema_version": "1.2",
        "certificate_kind": "lp_farkas_exact",
        "field_spec": default_field_spec(2),
        "parameters": dict(q=2, n=n, k=k, d_target=d, distance_mode="degenerate"),
        "lp_farkas": dict(
            encoding_profile=phase.PROFILE,
            rows_sha256=binary_lp.cases_sha256(cases, phase.PROFILE),
            phase_sha256=phase.CUTS_SHA256,
            y_eq=eq,
            y_ub=ub,
        ),
    }
    bundle = load_schema_bundle(default_schemas_dir())
    errors = validate_record_schema(
        cert, "certificate", "phase", bundle
    ) or _validate_lp_farkas(cert, "phase")
    if errors:
        raise ValueError([e.format() for e in errors])
    return cert


def install(artifact_id: str) -> None:
    cell = cell_path(ROOT, 2, 21, 7)
    entries = yaml.safe_load(cell.read_bytes())["certified"]
    if entries["d_upper"]["verification_id"] == artifact_id:
        return
    if (entries["d_lower"]["value"], entries["d_upper"]["value"]) != (5, 6):
        raise ValueError("expected the binary (21,7) interval [5,6]")
    entry = {
        "value": 5,
        "trust_level": "L2",
        "verification_id": artifact_id,
        "scope": {
            "code_family": "additive_stabilizer",
            "distance_mode": "degenerate",
            "assumptions": [],
            "proves": (
                "A binary [[21, 7]] stabilizer at distance at least six would have a single "
                "nonzero check below six. Its weight must be four or five. Signed weight sums "
                "and exact character inequalities exclude both cases, including degeneracy."
            ),
        },
        "certificate": {
            "certificate_kind": "lp_farkas_exact",
            "artifact_id": artifact_id,
        },
        "credits": {"verification": [{"name": "Codex", "role": "agent"}]},
        "verified_at": STAMP,
    }
    _supersede_upper_entry(cell, entry, STAMP)
    sync_literature_claims(ROOT)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--install", action="store_true", help="update the registry and linked claims"
    )
    args = parser.parse_args()
    cert = certificate()
    artifact_id = jcs_sha256(cert)
    key = artifact_id.removeprefix("sha256:")
    path = ROOT / f"certificates/sha256/{key[:2]}/{key}.cert.json"
    payload = (json.dumps(cert, indent=2) + "\n").encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != payload:
            raise ValueError(f"Unexpected existing artifact at {path}")
    else:
        with path.open("xb") as stream:
            stream.write(payload)
    if args.install:
        install(artifact_id)
    print(f"Verified binary [[21,7]] d <= 5  {artifact_id}")
