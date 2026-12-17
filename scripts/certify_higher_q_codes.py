#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Deterministic, offline installer for q in {7, 8, 9} (n <= 30) certified bounds.

Installs:
- L2 trivial d = 1 stabilizer_and_lrat seeds for all 180 boundary slots with
  k in {n - 1, n} (q in {7, 8, 9}, 1 <= n <= 30, reusing the pinned empty-clause
  binary LRAT proof),
- L2 stabilizer_cut_rank seeds from ``evidence/higher-q/seeds.json`` (CSS GRS,
  Hermitian GRS, constacyclic Hermitian codes, block-unitary Hermitian codes,
  and circulant GF(q) graph states),
- L3 closed_form_bound (``quantum_singleton``) upper bounds on all 1,485 cells
  (exact rational primal feasibility confirms no MacWilliams/Rains shadow LP
  dual beats Quantum Singleton for q in {7, 8, 9}, n <= 30; matched by
  ``scripts/lean_l3_comparator.py --write-cells``), and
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

HIGHER_Q_VALUES: tuple[int, ...] = (7, 8, 9)
STAMP = "2026-12-16T00:00:00Z"
TRIVIAL_LRAT_SHA256 = "sha256:8cd7608dabe9d3657bb3270cd5a679a5b006f753f4eaf378ab90e9f7dc279370"
SEEDS_PATH = ROOT / "evidence" / "higher-q" / "seeds.json"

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
    errs = validate_record_schema(cert, "certificate", "higher-q-cert", bundle)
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


def _trivial_lrat_entry(q: int, n: int, k: int, bundle) -> dict[str, Any]:
    mode = "pure" if k == 0 else "degenerate"
    if k == n:
        gens = []
    elif k == n - 1:
        gens = [{"x": [0] * n, "z": [1] + [0] * (n - 1)}]
    else:
        raise ValueError(f"Expected k in {{n-1, n}}, got q={q}, n={n}, k={k}")
    params = {"q": q, "n": n, "k": k, "distance_mode": mode, "d_target": 1}
    fspec = default_field_spec(q)
    stab = {"linearity": "fq_linear", "generators": gens}
    validated, errs = validate_stabilizer_tableau(fspec, params, stab)
    if errs or validated is None:
        raise ValueError(f"Trivial tableau failed for [[{n},{k}]]_{q}: {errs}")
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
        raise ValueError(f"cake_lpr failed on [[{n},{k},1]]_{q}: {merrs}")
    digest = _write_cert(cert, bundle)
    if k == 0:
        proves = (
            f"Trivial [[1, 0, 1]]_{q} stabilizer state generated by a single weight-1 Pauli Z on qudit 1, "
            f"which is F_{q}-linear and pure. Checked by stabilizer validation and a cake_lpr-verified "
            "binary LRAT proof that no nonzero normalizer element has weight <= 0, so pure d >= 1."
        )
    elif k == n:
        proves = (
            f"Trivial [[{n}, {n}, 1]]_{q} code with empty stabilizer (full space encoded), which is F_{q}-linear. "
            "Every nonzero Pauli operator has qudit weight at least 1, checked by stabilizer validation "
            "and a cake_lpr-verified binary LRAT proof for d_target = 1."
        )
    else:
        proves = (
            f"Trivial [[{n}, {k}, 1]]_{q} code generated by a single weight-1 Pauli Z on qudit 1 (F_{q}-linear). "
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


def _cut_rank_entry(seed: dict[str, Any], bundle) -> dict[str, Any]:
    q, n, k, d = seed["q"], seed["n"], seed["k"], seed["d"]
    tab = seed["stabilizer"]
    label = seed["label"]
    cert = {
        "cert_schema_version": "1.2",
        "certificate_kind": CUT_RANK_KIND,
        "field_spec": default_field_spec(q),
        "parameters": {"q": q, "n": n, "k": k, "d_target": d, "distance_mode": "pure"},
        "stabilizer": tab,
    }
    verrs = verify_cut_rank(cert, f"q{q}-n{n}-k{k}")
    if verrs:
        raise ValueError(f"Cut-rank verification failed for [[{n},{k},{d}]]_{q}: {verrs}")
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
                f"normalizer words of weight below {d} for [[{n}, {k}]]_{q}."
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

    # 1. Build direct lower entries (180 boundary d=1 LRAT + 111 cut-rank seeds)
    lower_by_qnk: dict[tuple[int, int, int], dict[str, Any]] = {}
    for q in HIGHER_Q_VALUES:
        for n in range(1, 31):
            lower_by_qnk[(q, n, n)] = _trivial_lrat_entry(q, n, n, bundle)
            lower_by_qnk[(q, n, n - 1)] = _trivial_lrat_entry(q, n, n - 1, bundle)
    for seed in seeds:
        qnk = (seed["q"], seed["n"], seed["k"])
        lower_by_qnk[qnk] = _cut_rank_entry(seed, bundle)

    # 2. Build L3 Lean Quantum Singleton upper entries and write all 1,485 cells
    for q in HIGHER_Q_VALUES:
        for n in range(1, 31):
            for k in range(n + 1):
                d_upper = _singleton_upper_entry(q, n, k)
                d_upper["verified_at"] = STAMP
                d_lower = lower_by_qnk.get((q, n, k))
                if d_lower is not None and d_lower["value"] > d_upper["value"]:
                    raise ValueError(
                        f"SOUNDNESS ERROR on q{q}-n{n}-k{k}: lower {d_lower['value']} > upper {d_upper['value']}"
                    )
                _write_cell(q, n, k, d_lower, d_upper)

    print(
        f"Wrote 1485 q in {{7,8,9}} cells ({len(seeds)} cut-rank seeds, 180 boundary LRAT seeds, "
        "1485 L3 Singleton uppers).",
        flush=True,
    )

    # 3. Propagate lower bounds in two fast stages (single-premise first, then all-rules fixpoint)
    total_applied = 0
    for stage_name, rules in (
        ("single-premise", ("lengthening", "puncturing", "subcode", "shortening")),
        ("all-rules", None),
    ):
        for rnd in range(1, 32):
            proposals = compute_derived_lower_bounds(
                ROOT,
                q_values=HIGHER_Q_VALUES,
                rules=rules,
            )
            if not proposals:
                break
            apply_derived_lower_bounds(ROOT, proposals, verified_at=STAMP)
            total_applied += len(proposals)
            print(f"  Propagation [{stage_name}] round {rnd}: applied {len(proposals)} derived steps", flush=True)

    # 4. Summary per q
    for q in HIGHER_Q_VALUES:
        exact = 0
        missing_lower = 0
        for n in range(1, 31):
            for k in range(n + 1):
                rec = yaml.safe_load(cell_path(ROOT, q, n, k).read_text(encoding="utf-8"))
                lo = (rec.get("certified") or {}).get("d_lower")
                up = (rec.get("certified") or {}).get("d_upper")
                if lo is None:
                    missing_lower += 1
                elif up is not None and lo["value"] == up["value"]:
                    exact += 1
        print(f"q={q} summary: 495 cells, missing_lower={missing_lower}, exact={exact}/495")
        assert missing_lower == 0, f"q={q} still has {missing_lower} cells without d_lower"
    print(f"Total propagation steps applied: {total_applied}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
