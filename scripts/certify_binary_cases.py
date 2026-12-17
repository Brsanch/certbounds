#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Construct integer duals for the pinned stabilizer cases."""

from __future__ import annotations

import json
from pathlib import Path
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds import (
    binary_lp, projection_lp, ququart_arc, ququart_short, ququart_spectrum, refined_lp, residue, sections, shadow_pairs,
    ternary_planes, ternary_rank13, ternary_shortening, ternary_spread,
    binary_cubic, ternary_rank7, ternary_rank11,
)
from certbounds.schemas import default_schemas_dir, load_schema_bundle, validate_record_schema
from certbounds.semantics import (
    FINITE_PROFILES, _validate_lp_farkas, jcs_sha256, stabilizer_case_evidence, stabilizer_case_q,
)
from certbounds.stabilizer import default_field_spec
from scripts.backfill_lp_farkas import cell_path, cert_artifact_path, solve_farkas_fraction_simplex
from scripts.certify_closed_literature import _supersede_upper_entry
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-11T21:17:00Z"
TARGETS = ((13, 0, 6), (17, 6, 5), (18, 12, 3), (19, 8, 5), (19, 13, 3), (22, 14, 4), (25, 0, 10))


def certificate(n: int, k: int, d: int, *, profile=binary_lp) -> dict:
    q = stabilizer_case_q(profile.PROFILE)
    cases, census = stabilizer_case_evidence(profile.PROFILE, n, k, d)
    eq, ub = [], []
    for rows in cases:
        dual = solve_farkas_fraction_simplex(rows)
        if dual is None:
            raise ValueError(f"Missing contradiction for {(n, k, d)}")
        eq.extend(map(str, dual[0]))
        ub.extend(map(str, dual[1]))
    extra = {"census_sha256": census} if census is not None else {}
    return {
        "cert_schema_version": "1.2",
        "certificate_kind": "lp_farkas_exact",
        "field_spec": default_field_spec(q),
        "parameters": dict(q=q, n=n, k=k, d_target=d, distance_mode="pure" if k == 0 else "degenerate"),
        "lp_farkas": dict(encoding_profile=profile.PROFILE, rows_sha256=binary_lp.cases_sha256(cases, profile.PROFILE),
                          y_eq=eq, y_ub=ub, **extra),
    }


def install(targets, stamp: str, *, profile=binary_lp) -> None:
    bundle = load_schema_bundle(default_schemas_dir())
    for n, k, d in targets:
        cert = certificate(n, k, d, profile=profile)
        q = cert["parameters"]["q"]
        errors = (validate_record_schema(cert, "certificate", "stabilizer_cases", bundle)
                  or _validate_lp_farkas(cert, "stabilizer_cases"))
        if errors:
            raise ValueError([e.format() for e in errors])
        digest = jcs_sha256(cert)
        print(f"Checked [[{n},{k}]]_{q} d <= {d-1}  {digest}")
        path = cell_path(ROOT, q, n, k)
        cell = yaml.safe_load(path.read_bytes())
        old = cell["certified"]["d_upper"]
        if old["value"] <= d - 1:
            continue
        if cell["default_family"] != "additive_stabilizer" or cell["certified"]["d_lower"]["value"] >= d:
            raise ValueError(f"Conflicting cell {path}")
        cell.setdefault("history", []).append({"direction": "upper", "superseded_at": stamp, "bound": old})
        description = {
            binary_lp: "Exact Farkas contradictions in every binary stabilizer case",
            binary_cubic: "Signed weight sums for binary stabilizers and an exact larger-distance dual",
            ternary_rank7: "A ternary seven-check length bound and an exact larger-distance dual",
            ternary_rank11: "Ternary eleven-check projection exclusions and an exact larger-distance dual",
            sections: "Binary hyperplane sections and exact Farkas cases",
            shadow_pairs: "Self-dual shadow pair packing and exact Farkas inequalities",
            residue: "Uniform four-site projections and exact residue-class Farkas cases",
            refined_lp: "Refined integral shadow and exact Farkas cases",
            ququart_short: "Binary subspace projection and an exact larger-distance Farkas dual",
            ququart_spectrum: "Binary subspace and alternating-form exclusions and an exact larger-distance Farkas dual",
            ququart_arc: "Binary subspace arc exclusion and an exact larger-distance Farkas dual",
            ternary_spread: "Ternary partial spread incidence and disjoint-support Farkas cases",
            ternary_rank13: "Short-check and completion exclusions for ternary rank thirteen and an exact larger-distance dual",
            ternary_shortening: "Three-site shortening and an exact general Farkas dual",
            ternary_planes: "Coupled ternary planes and an exact self-dual Farkas dual",
            projection_lp: "Ternary projection constraints and exact Farkas duals",
        }[profile]
        cell["certified"]["d_upper"] = {
            "value": d-1, "trust_level": "L2", "verification_id": digest,
            "scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": cert["parameters"]["distance_mode"], "assumptions": [],
                "proves": (f"{description} exclude "
                           f"[[{n}, {k}, d]]_{q} with d >= {d}."),
            },
            "certificate": {"certificate_kind": "lp_farkas_exact", "artifact_id": digest},
            "credits": {"verification": [{"name": "Codex", "role": "agent"}]},
            "verified_at": stamp,
        }
        dest = cert_artifact_path(ROOT, digest)
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists():
            dest.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        elif json.loads(dest.read_bytes()) != cert:
            raise ValueError(f"Unexpected existing artifact at {dest}")
        if profile in FINITE_PROFILES:
            _supersede_upper_entry(path, cell["certified"]["d_upper"], stamp)
        else:
            path.write_text(yaml.safe_dump(cell, sort_keys=False, width=100, allow_unicode=True), encoding="utf-8")


def main() -> None:
    install(TARGETS, STAMP)
    print(sync_literature_claims(ROOT)["changed_files"])


if __name__ == "__main__":
    main()
