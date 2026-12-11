#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Closed-literature cell certification, propagation backfill, and literature claim sync.

Certifies seven direct L2 certificates (each with raw binary LRAT < 5,000,000 bytes,
verified end-to-end by cake_lpr):
1. q2-n7-k0 (d_upper = 3): class_nonexistence_lrat via graph_state_selfdual_v1 for [[7, 0, 4]]_2,
   superseding the d_upper = 4 quantum Singleton bound into history;
2. q4-n9-k3 (d_lower = 4): explicit GF(16) Hermitian self-orthogonal [[9, 3, 4]]_4 QMDS code
   (arXiv:1502.05267 Section VI-C), superseding the L3 d_lower = 3 replay bound into history;
3. q4-n11-k5 (d_lower = 4): explicit GF(16) Hermitian self-orthogonal [[11, 5, 4]]_4 QMDS code
   (arXiv:1502.05267 Section VI-C);
4. q2-n22-k0 (d_lower = 8): symmetric 22-circulant binary graph state [[22, 0, 8]]_2
   (arXiv:0801.3773 Section 7; arXiv:quant-ph/9608006 Table III);
5. q2-n21-k0 (d_lower = 8): cyclic F_2-additive self-dual [[21, 0, 8]]_2 code over GF(4)
   (arXiv:quant-ph/9608006 Table III Note c);
6. q2-n24-k6 (d_lower = 6): pure s = 6 shortening [[24, 6, 6]]_2 of the [30, 15, 12]_4 extended
   QR(29) Hermitian self-dual code (arXiv:quant-ph/9608006 Section 6 and Table III);
7. q3-n15-k3 (d_lower = 5): pure s = 3 shortening [[15, 3, 5]]_3 of the [[18, 0, 8]]_3 Paley-17
   bordered-circulant graph state over GF(3) (arXiv:0801.3773 Table 6).

Then runs propagation_backfill (compute_derived_lower_bounds + apply_derived_lower_bounds) to
fixpoint and synchronizes claims/arxiv/** via scripts/sync_literature_claims.py.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any

import yaml

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from certbounds.class_cnf import GRAPH_STATE_SELFDUAL_V1, generate_class_existence_cnf  # noqa: E402
from certbounds.cnf import ENCODER_VERSION, generate_distance_cnf  # noqa: E402
from certbounds.lrat import (  # noqa: E402
    find_cadical,
    solve_cnf_with_cadical,
    verify_unsat_with_cake_lpr,
)
from certbounds.policy import (  # noqa: E402
    default_venue_hashes_path,
    lint_record_policy,
    load_venue_hashes,
)
from certbounds.propagation_backfill import (  # noqa: E402
    apply_derived_lower_bounds,
    cell_path,
    compute_derived_lower_bounds,
    supersede_lower_entry,
)
from certbounds.schemas import (  # noqa: E402
    default_schemas_dir,
    load_schema_bundle,
    validate_record_schema,
)
from certbounds.semantics import (  # noqa: E402
    jcs_sha256,
    validate_cell_semantics,
    validate_certificate_semantics,
)
from certbounds.stabilizer import (  # noqa: E402
    FiniteField,
    canonical_modulus_poly,
    default_field_spec,
    rref_fp,
    validate_stabilizer_tableau,
)

VERIFIED_AT = "2026-12-07T00:00:00Z"
MAX_DIRECT_GIT_LRAT_BYTES = 5_000_000  # strictly < 5,000,000 B (and < 5 MiB = 5,242,880 B)

LINEARITY_TO_CODE_FAMILY: dict[str, str] = {
    "fq2_hermitian": "fq2_hermitian",
    "graph_state_fq": "graph_state",
    "css_fq_linear": "css",
    "fq_linear": "fq_linear_stabilizer",
    "fp_additive": "additive_stabilizer",
}


@dataclass(frozen=True)
class LowerAnchorSpec:
    q: int
    n: int
    k: int
    d_target: int
    distance_mode: str
    stabilizer: dict[str, Any]
    source_cite: str
    cadical_extra_flags: tuple[str, ...] = ()
    timeout_seconds: int = 25


# ---------------------------------------------------------------------------
# Deterministic algebraic constructors
# ---------------------------------------------------------------------------


def make_circulant_graph_state(first_row: list[int]) -> dict[str, Any]:
    """Build a loopless symmetric circulant graph-state tableau [I_n | circulant(first_row)]."""
    n = len(first_row)
    gens = [
        {
            "x": [1 if j == i else 0 for j in range(n)],
            "z": [first_row[(j - i) % n] for j in range(n)],
        }
        for i in range(n)
    ]
    return {"linearity": "graph_state_fq", "generators": gens}


def build_q4_qmds_9_3_4() -> dict[str, Any]:
    """Explicit 3x9 GF(16) Hermitian self-orthogonal MDS generator matrix for [[9, 3, 4]]_4."""
    return {
        "linearity": "fq2_hermitian",
        "hermitian_fq2_generators": [
            [2, 0, 0, 1, 1, 4, 2, 2, 1],
            [0, 1, 0, 1, 6, 14, 1, 6, 13],
            [0, 0, 2, 1, 13, 15, 12, 7, 4],
        ],
    }


def build_q4_qmds_11_5_4() -> dict[str, Any]:
    """Explicit 3x11 GF(16) Hermitian self-orthogonal MDS generator matrix for [[11, 5, 4]]_4."""
    return {
        "linearity": "fq2_hermitian",
        "hermitian_fq2_generators": [
            [1, 0, 0, 2, 1, 2, 1, 1, 4, 2, 1],
            [0, 4, 0, 2, 14, 3, 12, 7, 11, 6, 13],
            [0, 0, 4, 2, 2, 11, 11, 5, 2, 14, 15],
        ],
    }


def build_q2_crss_cyclic_21_0_8() -> dict[str, Any]:
    """Construct the cyclic F_2-additive self-dual [[21, 0, 8]]_2 code (arXiv:quant-ph/9608006 Note c).

    In F_2[x]/(x^21 + 1), g1(x) = x^3 + x + 1 (0xb), g2(x) = rev((x^21 + 1) / g1(x)) (0x74e9d),
    and b(x) = 0x36bc7 generate a 21-dimensional symplectic self-dual cyclic F_2[x]-submodule of
    minimum symplectic weight 8.
    """
    n = 21
    mask21 = (1 << n) - 1
    g1 = 0xB
    g2 = 0x74E9D
    b_poly = 0x36BC7
    deg_g1 = 3
    deg_g2 = 18

    gens: list[dict[str, list[int]]] = []
    for sh in range(deg_g2):
        gx = ((g1 << sh) | (g1 >> (n - sh))) & mask21 if sh else g1
        gz = ((b_poly << sh) | (b_poly >> (n - sh))) & mask21 if sh else b_poly
        gens.append(
            {
                "x": [(gx >> c) & 1 for c in range(n)],
                "z": [(gz >> c) & 1 for c in range(n)],
            }
        )
    for sh in range(deg_g1):
        gz = ((g2 << sh) | (g2 >> (n - sh))) & mask21 if sh else g2
        gens.append(
            {
                "x": [0] * n,
                "z": [(gz >> c) & 1 for c in range(n)],
            }
        )
    return {"linearity": "fp_additive", "generators": gens}


def build_q2_qr29_shortened_24_6_6() -> dict[str, Any]:
    """Pure s = 6 shortening [[24, 6, 6]]_2 of the [30, 15, 12]_4 extended QR(29) code over GF(4)."""
    fq4 = FiniteField(p=2, m=2, modulus_poly=canonical_modulus_poly(2, 2))
    qr29 = {(x * x) % 29 for x in range(1, 29)}
    e15 = [1] + [2 if i in qr29 else 3 for i in range(1, 29)]
    shifts15 = [[e15[(j - i) % 29] for j in range(29)] for i in range(29)]
    ext30: list[list[int]] = []
    for row in shifts15:
        parity = 0
        for val in row:
            parity = fq4.add(parity, val)
        ext30.append(row + [parity])

    perm = [
        20, 0, 26, 28, 19, 4, 27, 11, 25, 5, 9, 1, 17, 12, 13,
        7, 16, 23, 3, 10, 21, 29, 2, 8, 6, 18, 15, 14, 24, 22,
    ]
    mat = [[r[j] for j in perm] for r in ext30]
    r_idx = 0
    pivs: list[int] = []
    for col in range(30):
        piv = next((i for i in range(r_idx, len(mat)) if mat[i][col] != 0), None)
        if piv is None:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        inv_p = fq4.inv(mat[r_idx][col])
        mat[r_idx] = [fq4.mul(v, inv_p) for v in mat[r_idx]]
        for i in range(len(mat)):
            if i != r_idx and mat[i][col] != 0:
                fac = mat[i][col]
                mat[i] = [fq4.sub(a, fq4.mul(fac, b)) for a, b in zip(mat[i], mat[r_idx])]
        pivs.append(col)
        r_idx += 1

    s = 6
    if pivs[:s] != list(range(s)):
        raise RuntimeError(f"Expected leading {s} pivot columns on permuted QR(29), got {pivs[:s]}")
    basis15 = mat[:15]
    sub_gf4 = [row[s:] for row in basis15[s:]]
    gf4_xz = {0: (0, 0), 1: (1, 1), 2: (1, 0), 3: (0, 1)}
    gens: list[dict[str, list[int]]] = []
    for row in sub_gf4:
        for mult in (1, 2):
            scaled = [fq4.mul(mult, v) for v in row]
            gens.append(
                {
                    "x": [gf4_xz[v][0] for v in scaled],
                    "z": [gf4_xz[v][1] for v in scaled],
                }
            )
    return {"linearity": "fq_linear", "generators": gens}


def build_q3_paley17_shortened_15_3_5() -> dict[str, Any]:
    """Pure s = 3 shortening [[15, 3, 5]]_3 of the [[18, 0, 8]]_3 Paley-17 bordered-circulant state."""
    qr17 = {(x * x) % 17 for x in range(1, 17)}
    gamma18 = [[0] * 18 for _ in range(18)]
    for i in range(1, 18):
        gamma18[0][i] = 1
        gamma18[i][0] = 1
    for i in range(17):
        for j in range(17):
            if i != j:
                gamma18[1 + i][1 + j] = 1 if ((j - i) % 17) in qr17 else 2

    drop = {1, 3, 5}
    keep = [i for i in range(18) if i not in drop]
    m_rem = len(keep)
    eqs = [[gamma18[keep[r]][c] for r in range(m_rem)] for c in sorted(drop)]
    rref_e, pivs = rref_fp(eqs, 3, num_cols=m_rem)
    if len(pivs) != 3:
        raise RuntimeError(f"Expected rank-3 shortening system on Paley-17, got {len(pivs)}")
    free_cols = [c for c in range(m_rem) if c not in set(pivs)]
    gens: list[dict[str, list[int]]] = []
    for fc in free_cols:
        cv = [0] * m_rem
        cv[fc] = 1
        for ri, pc in enumerate(pivs):
            if rref_e[ri][fc]:
                cv[pc] = (-rref_e[ri][fc]) % 3
        zr = [
            sum(cv[r] * gamma18[keep[r]][keep[j]] for r in range(m_rem)) % 3
            for j in range(m_rem)
        ]
        gens.append({"x": cv, "z": zr})
    return {"linearity": "fq_linear", "generators": gens}


def build_lower_anchor_specs() -> list[LowerAnchorSpec]:
    """Return the six closed-literature lower-bound anchor specifications."""
    return [
        LowerAnchorSpec(
            q=4,
            n=9,
            k=3,
            d_target=4,
            distance_mode="pure",
            stabilizer=build_q4_qmds_9_3_4(),
            source_cite="arXiv:1502.05267 Section VI-C",
        ),
        LowerAnchorSpec(
            q=4,
            n=11,
            k=5,
            d_target=4,
            distance_mode="pure",
            stabilizer=build_q4_qmds_11_5_4(),
            source_cite="arXiv:1502.05267 Section VI-C",
        ),
        LowerAnchorSpec(
            q=2,
            n=22,
            k=0,
            d_target=8,
            distance_mode="pure",
            stabilizer=make_circulant_graph_state(
                [0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0]
            ),
            source_cite="arXiv:0801.3773 Section 7; arXiv:quant-ph/9608006 Table III",
        ),
        LowerAnchorSpec(
            q=2,
            n=21,
            k=0,
            d_target=8,
            distance_mode="pure",
            stabilizer=build_q2_crss_cyclic_21_0_8(),
            source_cite="arXiv:quant-ph/9608006 Table III Note c",
            cadical_extra_flags=("--seed=7", "--chrono=0"),
        ),
        LowerAnchorSpec(
            q=2,
            n=24,
            k=6,
            d_target=6,
            distance_mode="pure",
            stabilizer=build_q2_qr29_shortened_24_6_6(),
            source_cite="arXiv:quant-ph/9608006 Section 6 and Table III (shortened extended QR(29))",
            cadical_extra_flags=("--phase=0", "--chrono=0"),
        ),
        LowerAnchorSpec(
            q=3,
            n=15,
            k=3,
            d_target=5,
            distance_mode="pure",
            stabilizer=build_q3_paley17_shortened_15_3_5(),
            source_cite="arXiv:0801.3773 Table 6 (shortened Paley-17 bordered circulant)",
        ),
    ]


# ---------------------------------------------------------------------------
# Artifact solving, verification, and cell YAML textual editing
# ---------------------------------------------------------------------------


def _dump_yaml(data: Any) -> str:
    return yaml.safe_dump(data, sort_keys=False, allow_unicode=True, width=100)


def _write_content_addressed_artifact(
    cert_root: Path,
    sha256_prefixed: str,
    suffix: str,
    content: bytes,
) -> Path:
    if len(content) >= MAX_DIRECT_GIT_LRAT_BYTES:
        raise RuntimeError(
            f"Refusing to write artifact {sha256_prefixed}{suffix} of size {len(content)} B "
            f">= {MAX_DIRECT_GIT_LRAT_BYTES} B"
        )
    hex_part = sha256_prefixed.split(":", 1)[1]
    target = cert_root / "sha256" / hex_part[:2] / f"{hex_part}{suffix}"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(content)
    return target


def _solve_lrat_bytes(
    cnf_bytes: bytes,
    extra_flags: tuple[str, ...],
    repo_root: Path,
    *,
    timeout_seconds: int = 25,
) -> tuple[bytes, str]:
    if not extra_flags:
        res = solve_cnf_with_cadical(
            cnf_bytes,
            proof_format="lrat_binary",
            repo_root=repo_root,
            timeout_seconds=timeout_seconds,
        )
        if res.status != "unsat" or res.lrat_bytes is None or res.lrat_sha256 is None:
            raise RuntimeError(f"cadical failed ({res.status}): {res.error}")
        return res.lrat_bytes, res.lrat_sha256

    cadical_bin = find_cadical()
    if cadical_bin is None:
        raise RuntimeError("cadical binary not found on PATH")
    with tempfile.TemporaryDirectory(prefix="certbounds-closed-lit-") as td:
        td_p = Path(td)
        cf = td_p / "formula.cnf"
        lf = td_p / "proof.lrat"
        cf.write_bytes(cnf_bytes)
        proc = subprocess.run(
            [str(cadical_bin), "-q", "--lrat", "--binary", *extra_flags, str(cf), str(lf)],
            capture_output=True,
            text=True,
            check=False,
            timeout=timeout_seconds,
        )
        if proc.returncode != 20 or not lf.is_file():
            raise RuntimeError(f"cadical {extra_flags} failed rc={proc.returncode}")
        lrat_bytes = lf.read_bytes()
        lrat_sha = "sha256:" + hashlib.sha256(lrat_bytes).hexdigest()
        return lrat_bytes, lrat_sha


def _supersede_upper_entry(path: Path, new_upper: dict[str, Any], superseded_at: str) -> None:
    """Replace certified.d_upper with new_upper and preserve old d_upper in history."""
    text = path.read_text(encoding="utf-8")
    data = yaml.safe_load(text)
    old_upper = (data.get("certified") or {}).get("d_upper")
    if old_upper is None:
        raise RuntimeError(f"{path}: expected existing certified.d_upper to supersede")
    if int(old_upper["value"]) <= int(new_upper["value"]):
        raise RuntimeError(
            f"{path}: refusing to overwrite certified.d_upper={old_upper['value']} with {new_upper['value']}"
        )

    new_block_txt = _dump_yaml({"d_upper": new_upper})
    indented_new = [
        ("  " + line if line.strip() else line)
        for line in new_block_txt.splitlines(keepends=True)
    ]
    lines = text.splitlines(keepends=True)
    if lines and not lines[-1].endswith("\n"):
        lines[-1] += "\n"

    cidx = next((i for i, l in enumerate(lines) if l.rstrip("\n") == "certified:"), None)
    if cidx is None:
        raise RuntimeError(f"{path}: certified key not found")

    start = next(i for i in range(cidx + 1, len(lines)) if lines[i].rstrip("\n") == "  d_upper:")
    end = start + 1
    while end < len(lines):
        l = lines[end]
        if l.strip() == "":
            nxt = next((lines[m] for m in range(end + 1, len(lines)) if lines[m].strip() != ""), "")
            if not nxt.startswith("    "):
                break
            end += 1
            continue
        if len(l) - len(l.lstrip(" ")) <= 2 and not l.startswith("   "):
            break
        end += 1
    old_parsed = yaml.safe_load("".join(lines[start:end]))["d_upper"]
    lines[start:end] = indented_new

    hist_txt = _dump_yaml(
        [{"direction": "upper", "superseded_at": superseded_at, "bound": old_parsed}]
    )
    hist_lines = [
        ("  " + l if l.strip() else l) for l in hist_txt.splitlines(keepends=True)
    ]
    hidx_inline = next((i for i, l in enumerate(lines) if l.rstrip("\n") == "history: []"), None)
    if hidx_inline is not None:
        lines[hidx_inline : hidx_inline + 1] = ["history:\n"] + hist_lines
    else:
        hidx = next((i for i, l in enumerate(lines) if l.rstrip("\n") == "history:"), None)
        if hidx is None:
            pos = next((i for i, l in enumerate(lines) if l.startswith("disputes:")), len(lines))
            lines[pos:pos] = ["history:\n"] + hist_lines
        else:
            flush = hidx + 1 < len(lines) and lines[hidx + 1].startswith("- ")
            if flush:
                hist_lines = [l[2:] if l.startswith("  ") else l for l in hist_lines]
            j = hidx + 1
            while j < len(lines) and (
                lines[j].startswith("  ") or (flush and lines[j].startswith("- "))
            ):
                j += 1
            lines[j:j] = hist_lines

    rendered = "".join(lines)
    parsed = yaml.safe_load(rendered)
    if (parsed.get("certified") or {}).get("d_lower") != (data.get("certified") or {}).get("d_lower"):
        raise RuntimeError(f"{path}: textual supersede unexpectedly altered certified.d_lower")
    if (parsed.get("certified") or {}).get("d_upper") != new_upper:
        raise RuntimeError(f"{path}: textual supersede failed round-trip check on certified.d_upper")
    path.write_text(rendered, encoding="utf-8")


def certify_q2_n7_k0_upper(
    repo_root: Path,
    bundle: Any,
    venue_hashes: frozenset[str],
) -> dict[str, Any] | None:
    """Certify q2-n7-k0 d_upper = 3 via graph_state_selfdual_v1 class_nonexistence_lrat."""
    path = cell_path(repo_root, 2, 7, 0)
    cell_data = yaml.safe_load(path.read_text(encoding="utf-8"))
    old_upper = (cell_data.get("certified") or {}).get("d_upper")
    if isinstance(old_upper, dict) and int(old_upper["value"]) <= 3:
        print("  [skip] q2-n7-k0 certified.d_upper <= 3 already present.")
        return None

    fspec = default_field_spec(2)
    params = {"q": 2, "n": 7, "k": 0, "distance_mode": "pure", "d_target": 4}
    cnf = generate_class_existence_cnf(
        field_spec=fspec,
        parameters=params,
        encoding_profile=GRAPH_STATE_SELFDUAL_V1,
        code_family="additive_stabilizer",
    )
    lrat_bytes, lrat_sha256 = _solve_lrat_bytes(cnf.cnf_bytes, (), repo_root)
    if len(lrat_bytes) >= MAX_DIRECT_GIT_LRAT_BYTES:
        raise RuntimeError(f"q2-n7-k0 LRAT size {len(lrat_bytes)} B exceeds cap")
    cake_res = verify_unsat_with_cake_lpr(cnf.cnf_bytes, lrat_bytes=lrat_bytes, repo_root=repo_root)
    if not cake_res.verified:
        raise RuntimeError(f"q2-n7-k0: cake_lpr failed: {cake_res.error}")

    cert_obj: dict[str, Any] = {
        "cert_schema_version": "1.2",
        "certificate_kind": "class_nonexistence_lrat",
        "field_spec": {
            "p": 2,
            "m": 1,
            "modulus_poly": [0, 1],
            "element_encoding": "base_p_le",
        },
        "parameters": params,
        "nonexistence_unsat": {
            "encoding_profile": GRAPH_STATE_SELFDUAL_V1,
            "code_family": "additive_stabilizer",
            "proof_format": "lrat_binary",
            "cases": [
                {
                    "case_id": "full",
                    "fixed_entries": [],
                    "expected_cnf_sha256": cnf.sha256,
                    "lrat_sha256": lrat_sha256,
                }
            ],
        },
    }
    schema_diags = validate_record_schema(cert_obj, "certificate", "q2-n7-k0.cert.json", bundle)
    if schema_diags:
        raise RuntimeError(f"q2-n7-k0: cert schema failed: {[d.format() for d in schema_diags]}")

    cert_root = repo_root / "certificates"
    artifact_id = jcs_sha256(cert_obj)
    cert_bytes = (json.dumps(cert_obj, indent=2, sort_keys=False) + "\n").encode("utf-8")
    lrat_path = _write_content_addressed_artifact(cert_root, lrat_sha256, ".lrat", lrat_bytes)
    cert_path = _write_content_addressed_artifact(cert_root, artifact_id, ".cert.json", cert_bytes)

    sem_diags = validate_certificate_semantics(
        cert_obj,
        display_path=str(cert_path),
        cert_path=cert_path,
        expected_artifact_id=artifact_id,
        cert_roots=[cert_root],
        repo_root=repo_root,
        require_certificates=True,
    )
    if sem_diags:
        raise RuntimeError(f"q2-n7-k0: cert semantics failed: {[d.format() for d in sem_diags]}")

    old_ts = old_upper.get("verified_at") if isinstance(old_upper, dict) else None
    sup_ts = max(VERIFIED_AT, old_ts) if isinstance(old_ts, str) and old_ts else VERIFIED_AT
    new_upper: dict[str, Any] = {
        "value": 3,
        "trust_level": "L2",
        "verification_id": artifact_id,
        "scope": {
            "code_family": "additive_stabilizer",
            "distance_mode": "pure",
            "assumptions": [],
            "proves": (
                "CI-regenerated graph_state_selfdual_v1 class-existence CNF for [[7, 0, 4]]_2 plus a "
                "cake_lpr-verified UNSAT LRAT proof, so no additive stabilizer (equivalently, no "
                "graph-state) code of pure distance >= 4 exists, certifying d_upper = 3."
            ),
        },
        "certificate": {
            "certificate_kind": "class_nonexistence_lrat",
            "artifact_id": artifact_id,
        },
        "credits": {
            "verification": [
                {"name": "CertBounds class_nonexistence_lrat checker", "role": "system"},
            ]
        },
        "verified_at": sup_ts,
    }
    pol_diags = lint_record_policy(new_upper, display_path="q2-n7-k0", venue_hashes=venue_hashes)
    if pol_diags:
        raise RuntimeError(f"q2-n7-k0: policy lint failed: {[d.format() for d in pol_diags]}")

    _supersede_upper_entry(path, new_upper, sup_ts)
    updated_cell = yaml.safe_load(path.read_text(encoding="utf-8"))
    cell_diags = validate_cell_semantics(
        updated_cell,
        display_path=str(path.relative_to(repo_root)),
        bundle=bundle,
        cert_roots=[cert_root],
        file_path=path,
        repo_root=repo_root,
        require_certificates=True,
    )
    if cell_diags:
        raise RuntimeError(f"q2-n7-k0: cell semantics failed: {[d.format() for d in cell_diags]}")

    print(
        f"  [upper] certified q2-n7-k0 d_upper=3 (cert={cert_path.name}, {len(cert_bytes)} B; "
        f"lrat={lrat_path.name}, {len(lrat_bytes)} B)"
    )
    return {
        "cell_id": "q2-n7-k0",
        "direction": "upper",
        "value": 3,
        "artifact_id": artifact_id,
        "cert_bytes": len(cert_bytes),
        "lrat_sha256": lrat_sha256,
        "lrat_bytes": len(lrat_bytes),
    }


def _build_cell_lower_entry(
    spec: LowerAnchorSpec,
    artifact_id: str,
    lrat_sha256: str,
    verified_at: str,
) -> dict[str, Any]:
    code_family = LINEARITY_TO_CODE_FAMILY[spec.stabilizer["linearity"]]
    wt_clause = (
        f"no nonzero operator in N(S) has weight <= {spec.d_target - 1}"
        if spec.distance_mode == "pure"
        else f"no operator in N(S) \\ S has weight <= {spec.d_target - 1}"
    )
    proves = (
        f"Explicit {spec.distance_mode} {code_family} [[{spec.n}, {spec.k}, >={spec.d_target}]]_{spec.q} "
        f"stabilizer witness ({spec.source_cite}) checked by stabilizer tableau validation and "
        f"a cake_lpr-verified binary LRAT UNSAT refutation ({ENCODER_VERSION}) proving {wt_clause}."
    )
    return {
        "value": spec.d_target,
        "trust_level": "L2",
        "verification_id": artifact_id,
        "scope": {
            "code_family": code_family,
            "distance_mode": spec.distance_mode,
            "assumptions": [],
            "proves": proves,
        },
        "certificate": {
            "certificate_kind": "stabilizer_and_lrat",
            "artifact_id": artifact_id,
            "lrat_sha256": lrat_sha256,
        },
        "credits": {
            "verification": [
                {"name": "CertBounds M3 Checker", "role": "system"},
            ]
        },
        "verified_at": verified_at,
    }


def certify_lower_anchor(
    repo_root: Path,
    spec: LowerAnchorSpec,
    bundle: Any,
    venue_hashes: frozenset[str],
) -> dict[str, Any] | None:
    """Certify a single stabilizer_and_lrat lower-bound anchor and supersede existing d_lower."""
    cid = f"q{spec.q}-n{spec.n}-k{spec.k}"
    path = cell_path(repo_root, spec.q, spec.n, spec.k)
    cell_data = yaml.safe_load(path.read_text(encoding="utf-8")) if path.exists() else None
    old_lower = ((cell_data or {}).get("certified") or {}).get("d_lower")
    if isinstance(old_lower, dict) and int(old_lower["value"]) >= spec.d_target:
        print(f"  [skip] {cid} certified.d_lower >= {spec.d_target} already present.")
        return None

    fspec = default_field_spec(spec.q)
    params = {
        "q": spec.q,
        "n": spec.n,
        "k": spec.k,
        "distance_mode": spec.distance_mode,
        "d_target": spec.d_target,
    }
    validated, diags = validate_stabilizer_tableau(fspec, params, spec.stabilizer, display_path=cid)
    if diags or validated is None:
        raise RuntimeError(f"{cid}: stabilizer validation failed: {[d.format() for d in diags]}")

    cnf = generate_distance_cnf(validated, spec.distance_mode, spec.d_target)
    lrat_bytes, lrat_sha256 = _solve_lrat_bytes(
        cnf.cnf_bytes,
        spec.cadical_extra_flags,
        repo_root,
        timeout_seconds=spec.timeout_seconds,
    )
    if len(lrat_bytes) >= MAX_DIRECT_GIT_LRAT_BYTES:
        raise RuntimeError(
            f"{cid}: raw binary LRAT {len(lrat_bytes)} B >= {MAX_DIRECT_GIT_LRAT_BYTES} B"
        )
    cake_res = verify_unsat_with_cake_lpr(cnf.cnf_bytes, lrat_bytes=lrat_bytes, repo_root=repo_root)
    if not cake_res.verified:
        raise RuntimeError(f"{cid}: cake_lpr failed: {cake_res.error}")

    cert_obj: dict[str, Any] = {
        "cert_schema_version": "1.2",
        "certificate_kind": "stabilizer_and_lrat",
        "field_spec": {
            "p": validated.field.p,
            "m": validated.field.m,
            "modulus_poly": list(validated.field.modulus_poly),
            "element_encoding": "base_p_le",
        },
        "parameters": params,
        "stabilizer": spec.stabilizer,
        "distance_unsat": {
            "encoder_version": ENCODER_VERSION,
            "proof_format": "lrat_binary",
            "expected_cnf_sha256": cnf.sha256,
            "expected_num_vars": cnf.num_vars,
            "expected_num_clauses": cnf.num_clauses,
            "lrat_sha256": lrat_sha256,
        },
    }
    schema_diags = validate_record_schema(cert_obj, "certificate", f"{cid}.cert.json", bundle)
    if schema_diags:
        raise RuntimeError(f"{cid}: cert schema failed: {[d.format() for d in schema_diags]}")

    cert_root = repo_root / "certificates"
    artifact_id = jcs_sha256(cert_obj)
    cert_bytes = (json.dumps(cert_obj, indent=2, sort_keys=False) + "\n").encode("utf-8")
    lrat_path = _write_content_addressed_artifact(cert_root, lrat_sha256, ".lrat", lrat_bytes)
    cert_path = _write_content_addressed_artifact(cert_root, artifact_id, ".cert.json", cert_bytes)

    sem_diags = validate_certificate_semantics(
        cert_obj,
        display_path=str(cert_path),
        cert_path=cert_path,
        expected_artifact_id=artifact_id,
        cert_roots=[cert_root],
        repo_root=repo_root,
        require_certificates=True,
    )
    if sem_diags:
        raise RuntimeError(f"{cid}: cert semantics failed: {[d.format() for d in sem_diags]}")

    old_ts = old_lower.get("verified_at") if isinstance(old_lower, dict) else None
    sup_ts = max(VERIFIED_AT, old_ts) if isinstance(old_ts, str) and old_ts else VERIFIED_AT
    entry = _build_cell_lower_entry(spec, artifact_id, lrat_sha256, sup_ts)
    pol_diags = lint_record_policy(entry, display_path=cid, venue_hashes=venue_hashes)
    if pol_diags:
        raise RuntimeError(f"{cid}: policy lint failed: {[d.format() for d in pol_diags]}")

    if old_lower is not None:
        supersede_lower_entry(path, entry, sup_ts)
    else:
        raise RuntimeError(f"{cid}: expected existing cell file with certified.d_lower")

    updated_cell = yaml.safe_load(path.read_text(encoding="utf-8"))
    cell_diags = validate_cell_semantics(
        updated_cell,
        display_path=str(path.relative_to(repo_root)),
        bundle=bundle,
        cert_roots=[cert_root],
        file_path=path,
        repo_root=repo_root,
        require_certificates=True,
    )
    if cell_diags:
        raise RuntimeError(f"{cid}: cell semantics failed: {[d.format() for d in cell_diags]}")

    print(
        f"  [lower] certified {cid} d_lower={spec.d_target} (cert={cert_path.name}, "
        f"{len(cert_bytes)} B; lrat={lrat_path.name}, {len(lrat_bytes)} B)"
    )
    return {
        "cell_id": cid,
        "direction": "lower",
        "value": spec.d_target,
        "artifact_id": artifact_id,
        "cert_bytes": len(cert_bytes),
        "lrat_sha256": lrat_sha256,
        "lrat_bytes": len(lrat_bytes),
    }


def run_certification(repo_root: Path) -> int:
    schemas_dir = repo_root / "schemas" if (repo_root / "schemas").is_dir() else default_schemas_dir()
    bundle = load_schema_bundle(schemas_dir)
    venue_hashes = load_venue_hashes(default_venue_hashes_path())

    print("1. Certifying q2-n7-k0 class_nonexistence_lrat upper bound...")
    certify_q2_n7_k0_upper(repo_root, bundle, venue_hashes)

    specs = build_lower_anchor_specs()
    print(f"2. Certifying {len(specs)} closed-literature stabilizer_and_lrat lower bounds...")
    for spec in specs:
        certify_lower_anchor(repo_root, spec, bundle, venue_hashes)

    print("3. Running propagation_backfill to fixpoint...")
    derived = compute_derived_lower_bounds(repo_root, n_max=30)
    written = apply_derived_lower_bounds(repo_root, derived, verified_at=VERIFIED_AT)
    print(f"   Applied {len(written)} derived propagation_step lower bounds.")
    second_pass = compute_derived_lower_bounds(repo_root, n_max=30)
    if second_pass:
        raise RuntimeError(
            f"Fixpoint check failed: {len(second_pass)} proposals remaining on second pass"
        )
    print("   Propagation backfill fixpoint verified (0 remaining proposals).")

    if (repo_root / "evidence" / "literature" / "papers.yaml").is_file():
        print("4. Synchronizing claims/arxiv/** against cells/**...")
        sync_spec = importlib.util.spec_from_file_location(
            "sync_literature_claims", REPO_ROOT / "scripts" / "sync_literature_claims.py"
        )
        if sync_spec is not None and sync_spec.loader is not None:
            sync_mod = importlib.util.module_from_spec(sync_spec)
            sync_spec.loader.exec_module(sync_mod)
            sync_res = sync_mod.sync_literature_claims(repo_root, write=True)
            print(
                f"   Synced literature claims: {len(sync_res['certified_claims'])} certified, "
                f"{sync_res['bounds_certified']}/{sync_res['bounds_total']} bounds discharged, "
                f"{len(sync_res['changed_files'])} claim file(s) updated."
            )
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="Repository root path")
    args = parser.parse_args(argv)
    return run_certification(args.root.resolve())


if __name__ == "__main__":
    raise SystemExit(main())
