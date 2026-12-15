#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Reconstruct the binary (23, 9) upper certificate from sparse integer duals."""

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from certbounds import binary_lp, binary_projection_split as split
from certbounds.schemas import default_schemas_dir, load_schema_bundle, validate_record_schema
from certbounds.semantics import _validate_lp_farkas, jcs_sha256
from certbounds.stabilizer import default_field_spec


def certificate() -> dict:
    n, k, d = split.PARAMETERS
    cases = split.build_cases(n, k, d)
    weights = split.forced_weights(n, k, d)
    data = json.loads((ROOT / "evidence/binary_projection_split.json").read_bytes())
    if set(data) != set(map(str, weights)):
        raise ValueError("expected sparse multipliers for every forced weight")
    eq, ub = [], []
    for w, case in zip(weights, cases, strict=True):
        sparse = data[str(w)]
        if (set(sparse) - set(case.eq_names[1:] + case.ub_names)
                or any(type(value) is not int for value in sparse.values())):
            raise ValueError(f"invalid sparse multipliers for weight {w}")
        # Cancel the coefficient on the identity pair by its normalization.
        origin = sum(sparse.get(name, 0) * row[0] for name, row in zip(
            case.eq_names + case.ub_names, case.eq_rows + case.ub_rows, strict=True))
        eq.append(str(-origin))
        eq.extend(str(sparse.get(name, 0)) for name in case.eq_names[1:])
        ub.extend(str(sparse.get(name, 0)) for name in case.ub_names)
    cert = {
        "cert_schema_version": "1.2",
        "certificate_kind": "lp_farkas_exact",
        "field_spec": default_field_spec(2),
        "parameters": dict(q=2, n=n, k=k, d_target=d, distance_mode="degenerate"),
        "lp_farkas": dict(encoding_profile=split.PROFILE,
                          rows_sha256=binary_lp.cases_sha256(cases, split.PROFILE),
                          y_eq=eq, y_ub=ub),
    }
    bundle = load_schema_bundle(default_schemas_dir())
    errors = (validate_record_schema(cert, "certificate", "split", bundle)
              or _validate_lp_farkas(cert, "split"))
    if errors:
        raise ValueError([e.format() for e in errors])
    return cert


if __name__ == "__main__":
    cert = certificate()
    digest = jcs_sha256(cert).removeprefix("sha256:")
    path = ROOT / f"certificates/sha256/{digest[:2]}/{digest}.cert.json"
    payload = (json.dumps(cert, indent=2) + "\n").encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != payload:
            raise ValueError(f"Unexpected existing artifact at {path}")
    else:
        with path.open("xb") as stream:
            stream.write(payload)
    print(f"Verified [[23, 9]]_2 d <= 5  sha256:{digest}")
