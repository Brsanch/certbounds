#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Deterministic, offline installer for q = 5 (n <= 30) certified bounds.

Installs:
- L2 trivial d = 1 stabilizer_and_lrat seeds for all 60 boundary slots with
  k in {n - 1, n} (1 <= n <= 30, reusing the pinned empty-clause binary LRAT
  proof),
- L2 stabilizer_cut_rank seeds from ``evidence/ququint/seeds.json`` (CSS GRS,
  Hermitian GRS, single-generator Hermitian self-orthogonal codes, constacyclic
  Hermitian codes, graph states, PG(3, 25) ovoid caps, and a Hermitian curve
  evaluation code),
- L2 lp_farkas_exact upper bounds (``macwilliams_rains_shadow_general_v1``) on
  the 12 cells where exact rational MacWilliams/Rains shadow LP strictly beats
  Quantum Singleton,
- L3 closed_form_bound (``quantum_singleton``) upper bounds on the remaining
  483 cells (matched by ``scripts/lean_l3_comparator.py --write-cells``), and
- L2 propagation_step lower bounds computed to full fixpoint via
  ``certbounds.propagation_backfill``.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds.cnf import generate_distance_cnf
from certbounds.cut_rank import KIND as CUT_RANK_KIND, verify_cut_rank
from certbounds.lp_bounds import GENERAL_PROFILE, build_general_rows, rows_sha256, verify_farkas
from certbounds.lrat import verify_certificate_math
from certbounds.propagation_backfill import (
    apply_derived_lower_bounds,
    cell_path,
    compute_derived_lower_bounds,
)
from certbounds.schemas import default_schemas_dir, load_schema_bundle, validate_record_schema
from certbounds.semantics import jcs_sha256
from certbounds.stabilizer import default_field_spec, validate_stabilizer_tableau
from scripts.lean_replay_sync import _singleton_upper_entry

STAMP = "2026-12-16T00:00:00Z"
TRIVIAL_LRAT_SHA256 = "sha256:8cd7608dabe9d3657bb3270cd5a679a5b006f753f4eaf378ab90e9f7dc279370"
SEEDS_PATH = ROOT / "evidence" / "ququint" / "seeds.json"
LP_DUALS_PATH = ROOT / "evidence" / "ququint" / "lp_duals.json"

_LINEARITY_TO_FAMILY = {
    "fq2_hermitian": "fq2_hermitian",
    "css_fq_linear": "css",
    "graph_state_fq": "graph_state",
    "fq_linear": "fq_linear_stabilizer",
    "fp_additive": "additive_stabilizer",
}


def _cert_path(artifact_id: str) -> Path:
    hex64 = artifact_id.split(":", 1)[1]
    return ROOT / "certificates" / "sha256" / hex64[:2] / f"{hex64}.cert.json"


def _write_cert(cert: dict[str, Any], bundle) -> str:
    errs = validate_record_schema(cert, "certificate", "ququint-cert", bundle)
    if errs:
        raise ValueError("Schema error on cert: " + "; ".join(e.format() for e in errs))
    digest = jcs_sha256(cert)
    dest = _cert_path(digest)
    dest.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(cert, indent=2) + "\n"
    if dest.exists():
        if json.loads(dest.read_bytes()) != cert:
            raise ValueError(f"Digest collision / mismatch at {dest}")
    else:
        dest.write_text(raw, encoding="utf-8")
    return digest


def _write_cell(q: int, n: int, k: int, d_lower: dict[str, Any] | None, d_upper: dict[str, Any]) -> None:
    path = cell_path(ROOT, q, n, k)
    path.parent.mkdir(parents=True, exist_ok=True)
    certified: dict[str, Any] = {}
    if d_lower is not None:
        certified["d_lower"] = d_lower
    certified["d_upper"] = d_upper
    record = {
        "schema_version": "1.2",
        "record_type": "cell",
        "cell_id": f"q{q}-n{n}-k{k}",
        "parameters": {"q": q, "n": n, "k": k},
        "default_family": "additive_stabilizer",
        "certified": certified,
        "history": [],
        "disputes": [],
    }
    path.write_text(
        yaml.safe_dump(record, sort_keys=False, allow_unicode=True, width=100),
        encoding="utf-8",
    )


def _trivial_lrat_entry(n: int, k: int, bundle) -> dict[str, Any]:
    mode = "pure" if k == 0 else "degenerate"
    if k == n:
        gens = []
    elif k == n - 1:
        gens = [{"x": [0] * n, "z": [1] + [0] * (n - 1)}]
    else:
        raise ValueError(f"Expected k in {{n-1, n}}, got n={n}, k={k}")
    params = {"q": 5, "n": n, "k": k, "distance_mode": mode, "d_target": 1}
    fspec = default_field_spec(5)
    stab = {"linearity": "fq_linear", "generators": gens}
    validated, errs = validate_stabilizer_tableau(fspec, params, stab)
    if errs or validated is None:
        raise ValueError(f"Trivial tableau failed for [[{n},{k}]]_5: {errs}")
    cnf = generate_distance_cnf(validated, d_target=1, distance_mode=mode)
    cert = {
        "cert_schema_version": "1.2",
        "certificate_kind": "stabilizer_and_lrat",
        "field_spec": fspec,
        "parameters": params,
        "stabilizer": stab,
        "distance_unsat": {
            "encoder_version": "qecc-dist-cnf-v1.2",
            "proof_format": "lrat_binary",
            "expected_cnf_sha256": cnf.sha256,
            "expected_num_vars": cnf.num_vars,
            "expected_num_clauses": cnf.num_clauses,
            "lrat_sha256": TRIVIAL_LRAT_SHA256,
        },
    }
    merrs = verify_certificate_math(cert, cert_roots=[ROOT / "certificates"])
    if merrs:
        raise ValueError(f"cake_lpr failed on [[{n},{k},1]]_5: {merrs}")
    digest = _write_cert(cert, bundle)
    if k == 0:
        proves = (
            "Trivial [[1, 0, 1]]_5 stabilizer state generated by a single weight-1 Pauli Z on qudit 1, "
            "which is F_5-linear and pure. Checked by stabilizer validation and a cake_lpr-verified "
            "binary LRAT proof that no nonzero normalizer element has weight <= 0, so pure d >= 1."
        )
    elif k == n:
        proves = (
            f"Trivial [[{n}, {n}, 1]]_5 code with empty stabilizer (full space encoded), which is F_5-linear. "
            "Every nonzero Pauli operator has qudit weight at least 1, checked by stabilizer validation "
            "and a cake_lpr-verified binary LRAT proof for d_target = 1."
        )
    else:
        proves = (
            f"Trivial [[{n}, {k}, 1]]_5 code generated by a single weight-1 Pauli Z on qudit 1 (F_5-linear). "
            "Every operator in N(S) \\ S has weight at least 1, checked by stabilizer validation "
            "and a cake_lpr-verified binary LRAT proof for d_target = 1."
        )
    return {
        "value": 1,
        "trust_level": "L2",
        "verification_id": digest,
        "scope": {
            "code_family": "fq_linear_stabilizer",
            "distance_mode": mode,
            "assumptions": [],
            "proves": proves,
        },
        "certificate": {
            "certificate_kind": "stabilizer_and_lrat",
            "artifact_id": digest,
            "lrat_sha256": TRIVIAL_LRAT_SHA256,
        },
        "credits": {"verification": [{"name": "CertBounds Agent", "role": "agent"}]},
        "verified_at": STAMP,
    }


def _lp_upper_entry(n: int, k: int, d_upper: int, d_target: int, y_eq: list[int], y_ub: list[int], bundle) -> dict[str, Any]:
    rows = build_general_rows(5, n, k, d_target)
    ok, msg = verify_farkas(rows, y_eq, y_ub)
    if not ok:
        raise ValueError(f"Invalid Farkas dual for q5-n{n}-k{k} d_target={d_target}: {msg}")
    mode = "pure" if k == 0 else "degenerate"
    cert = {
        "cert_schema_version": "1.2",
        "certificate_kind": "lp_farkas_exact",
        "field_spec": default_field_spec(5),
        "parameters": {
            "q": 5,
            "n": n,
            "k": k,
            "distance_mode": mode,
            "d_target": d_target,
        },
        "lp_farkas": {
            "encoding_profile": GENERAL_PROFILE,
            "rows_sha256": rows_sha256(rows),
            "y_eq": [str(v) for v in y_eq],
            "y_ub": [str(v) for v in y_ub],
        },
    }
    digest = _write_cert(cert, bundle)
    if k == 0:
        code_desc = f"pure ((n={n}, K=1, d>={d_target}))_5 quantum codes"
    else:
        code_desc = f"general ((n={n}, K=5^{k}, d>={d_target}))_5 quantum codes"
    return {
        "value": d_upper,
        "trust_level": "L2",
        "verification_id": digest,
        "scope": {
            "code_family": "general_quantum",
            "distance_mode": mode,
            "assumptions": [],
            "proves": (
                "Exact-integer Farkas dual for the quantum MacWilliams and generalized shadow linear program "
                f"(arXiv:quant-ph/9703048; arXiv:1708.06298 Theorem 4) of {code_desc} "
                f"(profile {GENERAL_PROFILE}). The program is infeasible, certifying d_upper = {d_upper}."
            ),
        },
        "certificate": {
            "certificate_kind": "lp_farkas_exact",
            "artifact_id": digest,
        },
        "credits": {"verification": [{"name": "CertBounds lp_farkas_exact checker", "role": "system"}]},
        "verified_at": STAMP,
    }


def _cut_rank_entry(seed: dict[str, Any], bundle) -> dict[str, Any]:
    n, k, d = seed["n"], seed["k"], seed["d"]
    tab = seed["stabilizer"]
    label = seed["label"]
    cert = {
        "cert_schema_version": "1.2",
        "certificate_kind": CUT_RANK_KIND,
        "field_spec": default_field_spec(5),
        "parameters": {"q": 5, "n": n, "k": k, "d_target": d, "distance_mode": "pure"},
        "stabilizer": tab,
    }
    verrs = verify_cut_rank(cert, f"q5-n{n}-k{k}")
    if verrs:
        raise ValueError(f"Cut-rank verification failed for [[{n},{k},{d}]]_5: {verrs}")
    digest = _write_cert(cert, bundle)
    family = _LINEARITY_TO_FAMILY[tab["linearity"]]
    return {
        "value": d,
        "trust_level": "L2",
        "verification_id": digest,
        "scope": {
            "code_family": family,
            "distance_mode": "pure",
            "assumptions": [],
            "proves": (
                f"{label}. Full rank on every support of size {d - 1} excludes all nonzero "
                f"normalizer words of weight below {d} for [[{n}, {k}]]_5."
            ),
        },
        "certificate": {
            "certificate_kind": CUT_RANK_KIND,
            "artifact_id": digest,
        },
        "credits": {"verification": [{"name": "CertBounds Agent", "role": "agent"}]},
        "verified_at": STAMP,
    }


def main() -> int:
    bundle = load_schema_bundle(default_schemas_dir())
    seeds = json.loads(SEEDS_PATH.read_text(encoding="utf-8"))

    # Load pre-solved exact Farkas duals for the 12 cells where LP strictly beats Singleton.
    lp_map: dict[tuple[int, int], dict[str, Any]] = {}
    if LP_DUALS_PATH.is_file():
        raw_lp = json.loads(LP_DUALS_PATH.read_text(encoding="utf-8"))
        for v in raw_lp.values():
            lp_map[(v["n"], v["k"])] = v
    else:
        raise FileNotFoundError(f"Missing LP duals file: {LP_DUALS_PATH}")

    # 1. Build direct lower entries (trivial d=1 for k in {n-1, n}, plus 41 cut-rank seeds)
    lower_by_nk: dict[tuple[int, int], dict[str, Any]] = {}
    for n in range(1, 31):
        lower_by_nk[(n, n)] = _trivial_lrat_entry(n, n, bundle)
        lower_by_nk[(n, n - 1)] = _trivial_lrat_entry(n, n - 1, bundle)
    for seed in seeds:
        nk = (seed["n"], seed["k"])
        lower_by_nk[nk] = _cut_rank_entry(seed, bundle)

    # 2. Build upper entries (12 L2 LP Farkas + 483 L3 Lean Quantum Singleton) and write all 495 cells
    lp_count = 0
    l3_count = 0
    for n in range(1, 31):
        for k in range(0, n + 1):
            if (n, k) in lp_map:
                v = lp_map[(n, k)]
                d_upper = _lp_upper_entry(n, k, v["d_upper"], v["d_target"], v["y_eq"], v["y_ub"], bundle)
                lp_count += 1
            else:
                d_upper = _singleton_upper_entry(5, n, k)
                d_upper["verified_at"] = STAMP
                l3_count += 1
            d_lower = lower_by_nk.get((n, k))
            if d_lower is not None and d_lower["value"] > d_upper["value"]:
                raise ValueError(f"SOUNDNESS ERROR on q5-n{n}-k{k}: lower {d_lower['value']} > upper {d_upper['value']}")
            _write_cell(5, n, k, d_lower, d_upper)

    print(f"Wrote 495 q=5 cells ({len(lower_by_nk)} direct lower seeds, {lp_count} L2 LP uppers, {l3_count} L3 Singleton uppers)")

    # 3. Propagate lower bounds in two fast stages (single-premise first, then direct_sum + full fixpoint)
    total_prop = 0
    for stage_name, rules in (
        ("single-premise", ("lengthening", "puncturing", "subcode", "shortening")),
        ("all-rules", None),
    ):
        for rnd in range(1, 32):
            proposals = compute_derived_lower_bounds(ROOT, rules=rules, q_values=(5,))
            if not proposals:
                break
            apply_derived_lower_bounds(ROOT, proposals, verified_at=STAMP)
            total_prop += len(proposals)
            print(
                f"  Propagation [{stage_name}] round {rnd}: applied {len(proposals)} q=5 derived lower bounds",
                flush=True,
            )

    # 4. Verify all 495 cells now have both certified.d_lower and certified.d_upper
    missing_lower = []
    exact = 0
    for n in range(1, 31):
        for k in range(0, n + 1):
            rec = yaml.safe_load(cell_path(ROOT, 5, n, k).read_text(encoding="utf-8"))
            cert = rec.get("certified") or {}
            if "d_lower" not in cert:
                missing_lower.append((n, k))
            elif cert["d_lower"]["value"] == cert["d_upper"]["value"]:
                exact += 1
    print(f"Propagation total={total_prop}, missing_lower={len(missing_lower)}, exact={exact}/495")
    if missing_lower:
        print("  MISSING LOWER:", missing_lower[:20])
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
