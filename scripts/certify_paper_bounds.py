#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Rebuild the two finite classification slices and link their scoped atomic proofs.

This migration is specific to the existing claims. It never changes a top-level
grid bound or overwrites a certificate. Run the full verification gate afterwards.
"""
from pathlib import Path
import json
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from certbounds import binary_lp, ququart_linear
from certbounds.semantics import _validate_lp_farkas, find_discharging_cell_bound, jcs_sha256
from certbounds.stabilizer import default_field_spec

CLAIMS = ROOT / "claims"
Q3 = CLAIMS / "doi/10.5281/zenodo.24603361"
Q4 = CLAIMS / "doi/10.5281/zenodo.24613225"
STAMP = "2026-12-13T23:18:00Z"


def cell(q, n, k):
    return ROOT / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"


def dump(data):
    return yaml.safe_dump(data, sort_keys=False, width=100, allow_unicode=True)


def install_linear_bound(n, k, d):
    path = cell(4, n, k)
    data = yaml.safe_load(path.read_bytes())
    if data["certified"]["d_upper"]["value"] < d:
        return  # already excluded in the broader family
    profile = ququart_linear.PROFILE
    cases = ququart_linear.build_cases(n, k, d)
    mode = "degenerate" if k else "pure"
    artifact = {
        "cert_schema_version": "1.2", "certificate_kind": "lp_farkas_exact",
        "field_spec": default_field_spec(4),
        "parameters": dict(q=4, n=n, k=k, d_target=d, distance_mode=mode),
        "lp_farkas": dict(encoding_profile=profile, rows_sha256=binary_lp.cases_sha256(cases, profile),
                          y_eq=["-1", "-1", "1", "1"] if k else ["-1", "0", "0", "0"],
                          y_ub=["1", "1"]),
    }
    errors = _validate_lp_farkas(artifact, str(path))
    if errors:
        raise ValueError([e.format() for e in errors])
    vid = jcs_sha256(artifact)
    digest = vid.split(":")[1]
    dest = ROOT / f"certificates/sha256/{digest[:2]}/{digest}.cert.json"
    dest.parent.mkdir(exist_ok=True)
    if dest.exists():
        if json.loads(dest.read_bytes()) != artifact:
            raise ValueError(f"artifact mismatch at {dest}")
    else:
        dest.write_text(json.dumps(artifact, indent=2) + "\n")
    entry = {
        "direction": "upper",
        "bound": {
            "value": d-1, "trust_level": "L2", "verification_id": vid,
            "scope": dict(code_family="fq_linear_stabilizer", distance_mode=mode, assumptions=[],
                          proves=f"Projection ranks and exhaustive line arcs exclude F_4-linear "
                                 f"[[{n}, {k}, d]]_4 stabilizers with d >= {d}."),
            "certificate": dict(certificate_kind="lp_farkas_exact", artifact_id=vid),
            "credits": {"verification": [{"name": "Codex", "role": "agent"}]},
            "verified_at": STAMP,
        },
    }
    if entry in data.get("subfamily_bounds", []):
        return
    if "subfamily_bounds" in data:
        raise ValueError(f"inspect preexisting subfamily at {path}")
    path.write_text(path.read_text().rstrip() + "\n" + dump({"subfamily_bounds": [entry]}))


def lookup(row, *, exact_scope=False):
    data = yaml.safe_load(cell(row["q"], row["n"], row["k"]).read_bytes())
    bound = find_discharging_cell_bound(
        data, direction=row["direction"], claimed_value=row["value"],
        code_family=row["code_family"], distance_mode=row["distance_mode"], exact_scope=exact_scope,
    )
    if not bound:
        raise ValueError(f"missing proof for {row}")
    return bound


def atomic(path):
    claim = yaml.safe_load(path.read_bytes())
    stmt = claim["statement"]
    params, scope = stmt["parameters"], stmt["declared_scope"]
    row = dict(params, direction="upper", value=params["d_upper"],
               code_family=scope["code_family"], distance_mode=scope["distance_mode"])
    bound = lookup(row, exact_scope=True)
    if (bound["certificate"]["certificate_kind"] != "lp_farkas_exact"
            or bound["value"] != row["value"] or bound["trust_level"] != "L2"
            or scope["assumptions"] or scope.get("subfamily")):
        raise ValueError(f"expected exact matching L2 upper certificate for {path}")
    verification = {key: value for key, value in bound.items() if key != "value"}
    expected = [dict(outcome="confirmed", **verification)]
    if claim["verifications"] and claim["verifications"] != expected:
        raise ValueError(f"inspect preexisting verification at {path}")
    claim.update(status="certified", highest_trust_level="L2", verifications=expected)
    if path.parent == Q4:
        scope["proves"] = (
            f"No F_4-linear or F_16-linear [[{params['n']}, {params['k']}, {params['d_upper']+1}]]_4 "
            "QMDS code exists. The independent certificate covers the linear ceiling only."
        )
        if (params["n"], params["k"]) == (10, 2):
            scope["proves"] += (
                " The paper also excludes GammaL(2, F_4)-block systematic codes."
                " That broader statement is literature-only."
            )
    else:
        scope["proves"] = scope["proves"].removesuffix(
            " This literature claim has no independent certificate in the registry."
        )
    path.write_text(dump(claim))


def finite_slice(path, triples, positive, note):
    claim = yaml.safe_load(path.read_bytes())
    stmt = claim["statement"]
    if claim["status"] != "literature-cited" or stmt["kind"] != "family_classification":
        raise ValueError(f"inspect classification at {path}")
    claim["source"]["locator"] = (
        "Section 4, Corollary 1 and Table 2" if path.parent == Q3 else "Theorem 3(1) and Table 5"
    )
    rows = []
    for q, n, k in triples:
        exists = (n, k) in positive
        row = dict(cell_id=f"q{q}-n{n}-k{k}", q=q, n=n, k=k,
                   direction="lower" if exists else "upper", value=(n-k)//2 + int(exists),
                   code_family=("fq2_hermitian" if q == 4 and exists else
                                stmt["declared_scope"]["code_family"]),
                   distance_mode="degenerate" if k else "pure")
        lookup(row)
        rows.append(row)
    stmt["cell_bounds"] = rows
    stmt["linked_cells"] = [row["cell_id"] for row in rows]
    stmt["declared_scope"]["proves"] = note
    path.write_text(dump(claim))


def main():
    for target in sorted(ququart_linear.TARGETS):
        install_linear_bound(*target)
    for path in (
        CLAIMS / "arxiv/0908.1348/nonexistence-q2-n13-k5-d4.yaml",
        CLAIMS / "arxiv/2610.37894/nonexistence-q2-n14-k3-d5.yaml",
        CLAIMS / "arxiv/2610.37894/nonexistence-q3-n11-k3-d5.yaml",
        CLAIMS / "arxiv/2610.37894/nonexistence-q3-n11-k5-d4.yaml",
        Q3 / "thm-1-nonexistence-11-2-5.yaml",
        Q3 / "thm-2-nonexistence-ame-15-3.yaml",
        Q4 / "thm-2-nonexistence-10-2-5.yaml",
        Q4 / "thm-3-nonexistence-12-4-5.yaml",
        Q4 / "thm-3-nonexistence-ame-14-4.yaml",
    ):
        atomic(path)
    for n in (9, 10):
        path = Q3 / f"thm-2-ame-{n}-3-existence.yaml"
        text = path.read_text()
        old = next(line for line in text.splitlines() if line.startswith("  locator:"))
        path.write_text(text.replace(old, f"  locator: Section 4, Corollary 1 and Table 2 (n = {n})"))
    finite_slice(
        Q3 / "thm-2-ame-classification-q3.yaml",
        [(3, n, 0) for n in range(2, 24)], {(n, 0) for n in (2, 3, 4, 5, 6, 7, 9, 10)},
        "A stabilizer AME(n, 3) state exists for n >= 2 iff n is in {2, 3, 4, 5, 6, 7, 9, 10}. "
        "The rows cover lengths 2 through 23. The all-length classification remains L0.",
    )
    finite_slice(
        Q4 / "thm-3-qmds-classification-q4.yaml",
        [(4, n, n-2*r) for n in range(9, 18) for r in range(4, n//2+1)],
        {(9, 1), (10, 0), (11, 3), (17, 9)},
        "Among the 29 Singleton parameters for 5 <= d <= 9 and 9 <= n <= 17, both F_4-linear and "
        "F_16-linear QMDS codes exist precisely when (n, k, d) is in {(9, 1, 5), (10, 0, 6), (11, 3, 5), "
        "(17, 9, 5)}. Individual rows have certificates. The aggregate classification remains L0.",
    )


if __name__ == "__main__":
    main()
