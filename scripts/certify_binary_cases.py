#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Construct integer duals for the pinned binary stabilizer cases."""

from __future__ import annotations

import json
from pathlib import Path
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds import binary_lp
from certbounds.schemas import default_schemas_dir, load_schema_bundle, validate_record_schema
from certbounds.semantics import jcs_sha256, _validate_lp_farkas
from certbounds.stabilizer import default_field_spec
from scripts.backfill_lp_farkas import cell_path, cert_artifact_path, solve_farkas_fraction_simplex
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-11T21:17:00Z"
TARGETS = ((13, 0, 6), (17, 6, 5), (18, 12, 3), (19, 8, 5), (19, 13, 3), (22, 14, 4), (25, 0, 10))


def certificate(n: int, k: int, d: int) -> dict:
    cases = binary_lp.build_cases(n, k, d)
    eq, ub = [], []
    for rows in cases:
        dual = solve_farkas_fraction_simplex(rows)
        if dual is None:
            raise ValueError(f"Missing contradiction for {(n, k, d)}")
        eq.extend(map(str, dual[0]))
        ub.extend(map(str, dual[1]))
    return {
        "cert_schema_version": "1.2",
        "certificate_kind": "lp_farkas_exact",
        "field_spec": default_field_spec(2),
        "parameters": dict(q=2, n=n, k=k, d_target=d, distance_mode="pure" if k == 0 else "degenerate"),
        "lp_farkas": dict(encoding_profile=binary_lp.PROFILE, rows_sha256=binary_lp.cases_sha256(cases),
                          y_eq=eq, y_ub=ub),
    }


def main() -> None:
    bundle = load_schema_bundle(default_schemas_dir())
    for n, k, d in TARGETS:
        cert = certificate(n, k, d)
        errors = (validate_record_schema(cert, "certificate", "binary", bundle)
                  or _validate_lp_farkas(cert, "binary"))
        if errors:
            raise ValueError([e.format() for e in errors])
        digest = jcs_sha256(cert)
        print(f"Checked [[{n},{k}]]_2 d <= {d-1}  {digest}")
        path = cell_path(ROOT, 2, n, k)
        cell = yaml.safe_load(path.read_bytes())
        old = cell["certified"]["d_upper"]
        if old["value"] <= d - 1:
            continue
        if cell["default_family"] != "additive_stabilizer" or cell["certified"]["d_lower"]["value"] >= d:
            raise ValueError(f"Conflicting cell {path}")
        cell.setdefault("history", []).append({"direction": "upper", "superseded_at": STAMP, "bound": old})
        cell["certified"]["d_upper"] = {
            "value": d-1, "trust_level": "L2", "verification_id": digest,
            "scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": cert["parameters"]["distance_mode"], "assumptions": [],
                "proves": (f"Exact Farkas contradictions in every binary stabilizer case exclude "
                           f"[[{n}, {k}, d]]_2 with d >= {d}."),
            },
            "certificate": {"certificate_kind": "lp_farkas_exact", "artifact_id": digest},
            "credits": {"verification": [{"name": "Codex", "role": "agent"}]},
            "verified_at": STAMP,
        }
        dest = cert_artifact_path(ROOT, digest)
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists():
            dest.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        elif json.loads(dest.read_bytes()) != cert:
            raise ValueError(f"Unexpected existing artifact at {dest}")
        path.write_text(yaml.safe_dump(cell, sort_keys=False, width=100, allow_unicode=True), encoding="utf-8")
    print(sync_literature_claims(ROOT)["changed_files"])


if __name__ == "__main__":
    main()
