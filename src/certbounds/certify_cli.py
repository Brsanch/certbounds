"""One-command ./certify CLI for CertBounds M2 certification and offline gate replay."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any, Sequence

from certbounds.cli import (
    _discover_cert_roots,
    _is_forbidden_cert_location,
    check_commit_range,
    check_file,
    check_pr_metadata,
    collect_repo_files,
    default_repo_root,
)
from certbounds.cnf import ENCODER_VERSION, generate_distance_cnf
from certbounds import lean_l3
from certbounds.diagnostics import Diagnostic
from certbounds.lrat import (
    solve_cnf_with_cadical,
    verify_certificate_math,
    verify_unsat_with_cake_lpr,
)
from certbounds.policy import default_venue_hashes_path, load_venue_hashes
from certbounds.propagation import load_cells_from_directories, validate_propagation_graph
from certbounds.schemas import (
    SchemaBundle,
    default_schemas_dir,
    load_schema_bundle,
    load_structured_file,
    validate_record_schema,
)
from certbounds.semantics import (
    _discover_claim_cells_dirs,
    is_prime,
    jcs_sha256,
    resolve_artifact_path,
    validate_certificate_semantics,
)
from certbounds.site import build_site, serve_site
from certbounds.stabilizer import load_tableau_document, validate_stabilizer_tableau



def _ensure_l3_report(repo_root: Path) -> None:
    """Populate $CERTBOUNDS_L3_REPORT by running the Lean comparator if possible (never weakens the gate)."""
    if os.environ.get(lean_l3.REPORT_ENV):
        return
    obligations, _errors = lean_l3.collect_cell_obligations(repo_root)
    if not obligations:
        return
    if lean_l3._find_lake(None) is None or not (repo_root / "lean" / ".lake" / "packages").is_dir():
        print(
            "note: lake or lean/.lake not available; L3 bounds will fail closed "
            f"(set {lean_l3.REPORT_ENV} or run scripts/lean_l3_comparator.py --report)",
            file=sys.stderr,
        )
        return
    report = lean_l3.run_comparator(repo_root, obligations=obligations)
    out = repo_root / "scratch" / "l3-report.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.environ[lean_l3.REPORT_ENV] = str(out)

def _compute_legal_lower_propagation_targets(
    *, q: int, n: int, k: int, d_lower: int, distance_mode: str, linearity: str
) -> list[dict[str, Any]]:
    """List single-step v1 lower-bound propagation targets permitted by spec §4.1.2."""
    targets: list[dict[str, Any]] = []
    prime_q = is_prime(q)
    fq_linear_ok = linearity in {"fq_linear", "css_fq_linear", "graph_state_fq", "fq2_hermitian"}

    # Lengthening (lower): k >= 1 -> [[n+1, k, d]]_q (degenerate)
    if k >= 1:
        targets.append(
            {
                "rule": "lengthening",
                "direction": "lower",
                "target_cell_id": f"q{q}-n{n + 1}-k{k}",
                "d_lower": d_lower,
                "distance_mode": "degenerate",
                "code_family": "additive_stabilizer",
            }
        )

    # Puncturing (lower): n >= 2, d >= 2, prime q or fq_linear_stabilizer; k = 0 stays pure
    if n >= 2 and k <= n - 1 and d_lower >= 2 and (prime_q or fq_linear_ok):
        targets.append(
            {
                "rule": "puncturing",
                "direction": "lower",
                "target_cell_id": f"q{q}-n{n - 1}-k{k}",
                "d_lower": d_lower - 1,
                "distance_mode": "pure" if k == 0 else "degenerate",
                "code_family": "fq_linear_stabilizer" if (not prime_q and fq_linear_ok) else "additive_stabilizer",
            }
        )

    # Shortening (lower): pure premise, n >= 2, k + 1 <= n - 1, d >= 2 -> [[n-1, k+1, d-1]]
    if (n >= 2 and k + 1 <= n - 1 and d_lower >= 2 and (k == 0 or distance_mode == "pure")
            and (prime_q or fq_linear_ok)):
        targets.append(
            {
                "rule": "shortening",
                "direction": "lower",
                "target_cell_id": f"q{q}-n{n - 1}-k{k + 1}",
                "d_lower": d_lower - 1,
                "distance_mode": "degenerate",
                "code_family": "fq_linear_stabilizer" if (not prime_q and fq_linear_ok) else "additive_stabilizer",
            }
        )

    # Subcode (lower): prime q or fq_linear_stabilizer; k >= 2 (degenerate) or (k == 1 and pure)
    if prime_q or fq_linear_ok:
        if k >= 2:
            targets.append(
                {
                    "rule": "subcode",
                    "direction": "lower",
                    "target_cell_id": f"q{q}-n{n}-k{k - 1}",
                    "d_lower": d_lower,
                    "distance_mode": "degenerate",
                    "code_family": "fq_linear_stabilizer" if (not prime_q and fq_linear_ok) else "additive_stabilizer",
                }
            )
        elif k == 1 and distance_mode == "pure":
            targets.append(
                {
                    "rule": "subcode",
                    "direction": "lower",
                    "target_cell_id": f"q{q}-n{n}-k0",
                    "d_lower": d_lower,
                    "distance_mode": "pure",
                    "code_family": "fq_linear_stabilizer" if (not prime_q and fq_linear_ok) else "additive_stabilizer",
                }
            )

    return targets


def _write_content_addressed(out_root: Path, sha256_prefixed: str, suffix: str, content: bytes) -> Path:
    hex_part = sha256_prefixed.split(":", 1)[1]
    target = out_root / "sha256" / hex_part[:2] / f"{hex_part}{suffix}"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(content)
    return target


def _cmd_code(args: argparse.Namespace, repo_root: Path) -> int:
    label = str(args.generators)
    try:
        field_spec, params, stabilizer, _ = load_tableau_document(
            args.generators,
            q_override=args.q,
            n_override=args.n,
            k_override=args.k,
            linearity_override=args.linearity,
            distance_mode_override=args.distance_mode,
            d_target_override=args.d_target,
        )
    except Exception as exc:
        print(f"{label}:1 [load_error] {exc}", file=sys.stderr)
        return 1

    validated, diags = validate_stabilizer_tableau(field_spec, params, stabilizer, display_path=label)
    if diags or validated is None:
        for d in diags:
            print(d.format(), file=sys.stderr)
        return 1

    d_target = params.get("d_target")
    if d_target is None:
        print(
            f"{label}:/parameters/d_target [missing_d_target] Specify --d-target or include d_target in generators file",
            file=sys.stderr,
        )
        return 2

    if args.solve_lrat and args.lrat is not None:
        print(
            "certify code: --solve-lrat and --lrat are mutually exclusive; choose one",
            file=sys.stderr,
        )
        return 2

    if not args.solve_lrat and args.lrat is None:
        print(
            "certify code: specify --solve-lrat (to solve with cadical and verify with cake_lpr) "
            "or --lrat <path> (to verify an existing LRAT proof)",
            file=sys.stderr,
        )
        return 2

    distance_mode = str(params["distance_mode"])
    try:
        cnf = generate_distance_cnf(validated, distance_mode, d_target)
    except ValueError as exc:
        print(f"{label}:/parameters [cnf_error] {exc}", file=sys.stderr)
        return 1

    if args.solve_lrat:
        if args.proof_format not in {"lrat_text", "lrat_binary"}:
            print(
                f"certify code: --solve-lrat requires --proof-format lrat_text or lrat_binary (got {args.proof_format!r})",
                file=sys.stderr,
            )
            return 2
        solve_res = solve_cnf_with_cadical(
            cnf.cnf_bytes,
            proof_format=args.proof_format,
            cadical_bin=args.cadical,
            repo_root=repo_root,
        )
        if solve_res.status != "unsat" or solve_res.lrat_bytes is None or solve_res.lrat_sha256 is None:
            print(f"{label}:1 [solve_{solve_res.status}] {solve_res.error}", file=sys.stderr)
            return 1
        lrat_bytes = solve_res.lrat_bytes
        lrat_sha256 = solve_res.lrat_sha256
    else:
        assert args.lrat is not None
        if not args.lrat.is_file():
            print(f"{args.lrat}:1 [io_error] LRAT file does not exist", file=sys.stderr)
            return 1
        lrat_bytes = args.lrat.read_bytes()
        lrat_sha256 = "sha256:" + hashlib.sha256(lrat_bytes).hexdigest()

    cake_res = verify_unsat_with_cake_lpr(
        cnf.cnf_bytes,
        lrat_bytes=lrat_bytes,
        cake_lpr_bin=args.cake_lpr,
        repo_root=repo_root,
    )
    if not cake_res.verified:
        print(f"{label}:1 [cake_lpr_failed] {cake_res.error}", file=sys.stderr)
        return 1

    cert_obj: dict[str, Any] = {
        "cert_schema_version": "1.2",
        "certificate_kind": "stabilizer_and_lrat",
        "field_spec": {
            "p": validated.field.p,
            "m": validated.field.m,
            "modulus_poly": list(validated.field.modulus_poly),
            "element_encoding": "base_p_le",
        },
        "parameters": {
            "q": validated.field.q,
            "n": validated.n,
            "k": validated.k,
            "distance_mode": distance_mode,
            "d_target": d_target,
        },
        "stabilizer": stabilizer,
        "distance_unsat": {
            "encoder_version": ENCODER_VERSION,
            "proof_format": args.proof_format,
            "expected_cnf_sha256": cnf.sha256,
            "expected_num_vars": cnf.num_vars,
            "expected_num_clauses": cnf.num_clauses,
            "lrat_sha256": lrat_sha256,
        },
    }

    schemas_dir = repo_root / "schemas" if (repo_root / "schemas").is_dir() else default_schemas_dir()
    bundle = load_schema_bundle(schemas_dir)
    schema_diags = validate_record_schema(cert_obj, "certificate", "<generated.cert.json>", bundle)
    if schema_diags:
        for d in schema_diags:
            print(d.format(), file=sys.stderr)
        return 1

    artifact_id = jcs_sha256(cert_obj)
    out_root = args.out_dir if args.out_dir is not None else (repo_root / "scratch" / "certify" / "certificates")
    lrat_path = _write_content_addressed(out_root, lrat_sha256, ".lrat", lrat_bytes)
    cnf_path = _write_content_addressed(out_root, cnf.sha256, ".cnf", cnf.cnf_bytes)
    cert_bytes = (json.dumps(cert_obj, indent=2, sort_keys=False) + "\n").encode("utf-8")
    cert_path = _write_content_addressed(out_root, artifact_id, ".cert.json", cert_bytes)

    sem_diags = validate_certificate_semantics(
        cert_obj,
        display_path=str(cert_path),
        cert_path=cert_path,
        expected_artifact_id=artifact_id,
        cert_roots=[out_root],
        repo_root=repo_root,
        require_certificates=True,
    )
    if sem_diags:
        for d in sem_diags:
            print(d.format(), file=sys.stderr)
        return 1

    summary: dict[str, Any] = {
        "status": "VERIFIED UNSAT",
        "cell_id": f"q{validated.field.q}-n{validated.n}-k{validated.k}",
        "d_target": d_target,
        "distance_mode": distance_mode,
        "artifact_id": artifact_id,
        "lrat_sha256": lrat_sha256,
        "cnf_sha256": cnf.sha256,
        "num_vars": cnf.num_vars,
        "num_clauses": cnf.num_clauses,
        "cert_path": str(cert_path),
        "lrat_path": str(lrat_path),
        "cnf_path": str(cnf_path),
        "cake_lpr": cake_res.binary,
    }
    if args.propagate:
        summary["propagation_targets"] = _compute_legal_lower_propagation_targets(
            q=validated.field.q,
            n=validated.n,
            k=validated.k,
            d_lower=d_target,
            distance_mode=distance_mode,
            linearity=validated.linearity,
        )

    print(json.dumps(summary, indent=2))
    return 0


def _collect_cert_json_files(dirs: Sequence[Path]) -> list[Path]:
    found: list[Path] = []
    seen: set[Path] = set()
    for base in dirs:
        if not base.exists():
            continue
        items = [base] if base.is_file() else sorted(base.rglob("*.cert.json"))
        for p in items:
            rp = p.resolve()
            if p.is_file() and p.name.endswith(".cert.json") and rp not in seen:
                seen.add(rp)
                found.append(p)
    return found


def _extract_referenced_artifact_ids(data: dict[str, Any]) -> list[str]:
    """Extract all certificate.artifact_id strings from a cell or paper_claim record."""
    out: list[str] = []
    rec_type = data.get("record_type")
    if rec_type == "cell":
        certified = data.get("certified")
        if isinstance(certified, dict):
            for side in ("d_lower", "d_upper"):
                entry = certified.get(side)
                if isinstance(entry, dict) and isinstance(entry.get("certificate"), dict):
                    aid = entry["certificate"].get("artifact_id")
                    if isinstance(aid, str):
                        out.append(aid)
        for bucket in ("subfamily_bounds", "history"):
            for item in data.get(bucket, []):
                if isinstance(item, dict) and isinstance(item.get("bound"), dict):
                    cert = item["bound"].get("certificate")
                    if isinstance(cert, dict) and isinstance(cert.get("artifact_id"), str):
                        out.append(cert["artifact_id"])
    elif rec_type == "paper_claim":
        for ver in data.get("verifications", []):
            if isinstance(ver, dict) and isinstance(ver.get("certificate"), dict):
                cert = ver["certificate"]
                if cert.get("certificate_kind") != "reproducible_run" and isinstance(
                    cert.get("artifact_id"), str
                ):
                    out.append(cert["artifact_id"])
    return out


def _extract_referenced_parent_cell_ids(data: dict[str, Any]) -> list[str]:
    """Extract all propagation_step parent_cell_id strings from a cell or paper_claim record."""
    out: list[str] = []
    rec_type = data.get("record_type")
    if rec_type == "cell":
        certified = data.get("certified")
        if isinstance(certified, dict):
            for side in ("d_lower", "d_upper"):
                entry = certified.get(side)
                if isinstance(entry, dict) and isinstance(entry.get("certificate"), dict):
                    cert = entry["certificate"]
                    if cert.get("certificate_kind") == "propagation_step":
                        out.extend(_premise_ids(cert))
        for bucket in ("subfamily_bounds", "history"):
            for item in data.get(bucket, []):
                if isinstance(item, dict) and isinstance(item.get("bound"), dict):
                    cert = item["bound"].get("certificate")
                    if isinstance(cert, dict) and cert.get("certificate_kind") == "propagation_step":
                        out.extend(_premise_ids(cert))
    elif rec_type == "paper_claim":
        for ver in data.get("verifications", []):
            if isinstance(ver, dict) and isinstance(ver.get("certificate"), dict):
                cert = ver["certificate"]
                if cert.get("certificate_kind") == "propagation_step":
                    out.extend(_premise_ids(cert))
                elif cert.get("certificate_kind") == "cell_registry_discharge":
                    for dc in cert.get("discharged_cells") or []:
                        if isinstance(dc, dict) and isinstance(dc.get("cell_id"), str):
                            out.append(dc["cell_id"])
    return out


def _premise_ids(cert: dict[str, Any]) -> list[str]:
    """Premise cell ids of a propagation_step pointer (two for a direct sum)."""
    prop = cert.get("propagation") or {}
    return [
        pid for pid in (prop.get("parent_cell_id"), prop.get("second_parent_cell_id"))
        if isinstance(pid, str)
    ]


def _resolve_referenced_cert_files(
    record_path: Path,
    *,
    repo_root: Path,
    extra_cert_dir: Path | None,
) -> list[Path]:
    if not record_path.name.endswith((".yaml", ".yml")):
        return []
    data, load_diags = load_structured_file(record_path, display_path=str(record_path))
    if load_diags or data is None:
        return []
    artifact_ids = _extract_referenced_artifact_ids(data)
    if not artifact_ids:
        return []
    cert_roots = _discover_cert_roots(record_path, repo_root, extra_cert_dir)
    resolved_paths: list[Path] = []
    for aid in artifact_ids:
        cp = resolve_artifact_path(aid, ".cert.json", cert_roots)
        if cp is not None:
            resolved_paths.append(cp)
    return resolved_paths


def _expand_cell_propagation_sources(sources: Sequence[Path], repo_root: Path) -> list[Path]:
    """Expand standalone cell YAML targets inside a canonical cells/ tree to include parent cells."""
    expanded: list[Path] = []
    seen: set[Path] = set()

    def _add(p: Path) -> None:
        rp = p.resolve()
        if rp not in seen:
            seen.add(rp)
            expanded.append(p)

    root_cells = (repo_root / "cells").resolve()
    for src in sources:
        rs = src.resolve()
        if src.is_file():
            try:
                rs.relative_to(root_cells)
                _add(repo_root / "cells")
                continue
            except ValueError:
                pass
            if len(rs.parents) >= 4 and rs.parents[2].name.startswith("q=") and rs.parents[3].name == "cells":
                _add(rs.parents[3])
                continue
        _add(src)
    return expanded


def _verify_cert_file_math(
    cert_path: Path,
    *,
    repo_root: Path,
    extra_cert_dir: Path | None,
    cake_lpr_bin: Path | None,
    lrat_paths: set[Path],
) -> list[Diagnostic]:
    try:
        label = cert_path.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        label = str(cert_path)
    cert_data, load_diags = load_structured_file(cert_path, display_path=label)
    if load_diags or cert_data is None:
        return load_diags
    cert_roots = _discover_cert_roots(cert_path, repo_root, extra_cert_dir)
    if cert_data.get("certificate_kind") in {"stabilizer_and_lrat", "class_nonexistence_lrat"}:
        lrat_paths.add(cert_path.resolve())
    return verify_certificate_math(
        cert_data,
        cert_roots=cert_roots,
        cake_lpr_bin=cake_lpr_bin,
        repo_root=repo_root,
        display_path=label,
    )


def _cmd_verify(args: argparse.Namespace, repo_root: Path) -> int:
    # L3 Lean comparator: reuse $CERTBOUNDS_L3_REPORT (CI) or run it locally when lake is
    # available. Without a valid report every L3 bound fails closed.
    _ensure_l3_report(repo_root)
    schemas_dir = repo_root / "schemas" if (repo_root / "schemas").is_dir() else default_schemas_dir()
    venue_hashes_path = (
        repo_root / "checkers" / "venue_hashes.txt"
        if (repo_root / "checkers" / "venue_hashes.txt").is_file()
        else default_venue_hashes_path()
    )

    try:
        bundle: SchemaBundle = load_schema_bundle(schemas_dir)
        venue_hashes = load_venue_hashes(venue_hashes_path)
    except Exception as exc:
        print(f"verify:1 [init_error] {exc}", file=sys.stderr)
        return 2

    diagnostics: list[Diagnostic] = []
    verified_cert_paths: set[Path] = set()
    lrat_paths: set[Path] = set()
    cells_cache: dict[Path, tuple[dict[str, tuple[str, dict[str, Any]]], list[Diagnostic]]] = {}
    cert_cache: dict[tuple[Path, str, bool], tuple[dict[str, Any] | None, tuple[Diagnostic, ...]]] = {}

    def _run_math_once(cp: Path, extra_cert_dir: Path | None) -> None:
        if _is_forbidden_cert_location(cp, repo_root):
            return
        rcp = cp.resolve()
        if rcp in verified_cert_paths:
            return
        verified_cert_paths.add(rcp)
        diagnostics.extend(
            _verify_cert_file_math(
                cp,
                repo_root=repo_root,
                extra_cert_dir=extra_cert_dir,
                cake_lpr_bin=args.cake_lpr,
                lrat_paths=lrat_paths,
            )
        )

    if args.paths:
        # Targeted verification mode (used on explicit files/dirs or mutated workspaces)
        target_files: list[Path] = []
        cell_sources: list[Path] = []
        for target in args.paths:
            if not target.exists():
                diagnostics.append(Diagnostic(str(target), "1", "io_error", "Target path does not exist"))
                continue
            if target.is_dir():
                cell_sources.append(target)
                dir_files = [
                    p
                    for p in sorted(target.rglob("*"))
                    if p.is_file()
                    and p.name.endswith((".yaml", ".yml", ".cert.json", ".lrat", ".md"))
                    and not p.name.endswith((".generators.yaml", ".generators.yml"))
                ]
                if not dir_files:
                    diagnostics.append(
                        Diagnostic(
                            str(target),
                            "1",
                            "empty_directory",
                            "Target directory contains no verifiable CertBounds records or artifacts",
                        )
                    )
                target_files.extend(dir_files)
            else:
                target_files.append(target)
                if target.name.endswith((".yaml", ".yml")):
                    cell_sources.append(target)

        pending_parent_cell_ids: list[str] = []
        last_inferred_cert_dir: Path | None = args.certificates_dir
        checked_target_paths: set[Path] = set()

        for p in target_files:
            inferred_cert_dir = args.certificates_dir
            if inferred_cert_dir is None:
                if (
                    len(p.resolve().parents) >= 3
                    and p.resolve().parent.parent.name == "sha256"
                    and not _is_forbidden_cert_location(p, repo_root)
                ):
                    inferred_cert_dir = p.resolve().parent.parent.parent
                else:
                    for t in args.paths:
                        if t.is_dir() and (t / "sha256").is_dir() and not _is_forbidden_cert_location(t / "x.cert.json", repo_root):
                            inferred_cert_dir = t
                            break
            if inferred_cert_dir is not None:
                last_inferred_cert_dir = inferred_cert_dir
            checked_target_paths.add(p.resolve())
            diagnostics.extend(
                check_file(
                    p,
                    repo_root=repo_root,
                    bundle=bundle,
                    venue_hashes=venue_hashes,
                    cert_dir=inferred_cert_dir,
                    require_certificates=True,
                    allow_meta_exempt=False,
                    cells_cache=cells_cache,
                )
            )
            if p.name.endswith(".cert.json"):
                _run_math_once(p, inferred_cert_dir)
            elif p.name.endswith((".yaml", ".yml")):
                for ref_cert in _resolve_referenced_cert_files(
                    p, repo_root=repo_root, extra_cert_dir=inferred_cert_dir
                ):
                    _run_math_once(ref_cert, inferred_cert_dir)
                rec_data, rec_diags = load_structured_file(p, display_path=str(p))
                if not rec_diags and isinstance(rec_data, dict):
                    pids = _extract_referenced_parent_cell_ids(rec_data)
                    if pids:
                        pending_parent_cell_ids.extend(pids)
                        if rec_data.get("record_type") == "paper_claim":
                            for cdir in _discover_claim_cells_dirs(p, repo_root):
                                cell_sources.append(cdir)

        if cell_sources:
            prop_sources = _expand_cell_propagation_sources(cell_sources, repo_root)
            if len(prop_sources) == 1 and prop_sources[0].is_dir():
                ckey = prop_sources[0].resolve()
                if ckey in cells_cache:
                    cells, load_diags = cells_cache[ckey]
                else:
                    cells, load_diags = load_cells_from_directories(prop_sources, repo_root=repo_root)
                    cells_cache[ckey] = (cells, load_diags)
            else:
                cells, load_diags = load_cells_from_directories(prop_sources, repo_root=repo_root)
            diagnostics.extend(load_diags)
            if cells:
                diagnostics.extend(validate_propagation_graph(cells))
                visited_parents: set[str] = set()
                while pending_parent_cell_ids:
                    pid = pending_parent_cell_ids.pop(0)
                    if pid in visited_parents or pid not in cells:
                        continue
                    visited_parents.add(pid)
                    parent_label, parent_cell = cells[pid]
                    cand_path = repo_root / parent_label
                    anchor_path = cand_path if cand_path.exists() else Path(parent_label)
                    if anchor_path.is_file() and anchor_path.resolve() not in checked_target_paths:
                        checked_target_paths.add(anchor_path.resolve())
                        diagnostics.extend(
                            check_file(
                                anchor_path,
                                repo_root=repo_root,
                                bundle=bundle,
                                venue_hashes=venue_hashes,
                                cert_dir=last_inferred_cert_dir,
                                require_certificates=True,
                                allow_meta_exempt=False,
                                cells_cache=cells_cache,
                            )
                        )
                    parent_cert_roots = _discover_cert_roots(
                        anchor_path, repo_root, last_inferred_cert_dir
                    )
                    for aid in _extract_referenced_artifact_ids(parent_cell):
                        cp = resolve_artifact_path(aid, ".cert.json", parent_cert_roots)
                        if cp is not None:
                            _run_math_once(cp, last_inferred_cert_dir)
                    pending_parent_cell_ids.extend(_extract_referenced_parent_cell_ids(parent_cell))

        if diagnostics:
            for d in diagnostics:
                print(d.format(), file=sys.stderr)
            return 1
        print(
            f"OK: verified {len(target_files)} file(s), {len(verified_cert_paths)} certificate(s), "
            f"{len(lrat_paths)} certificate(s) with cake_lpr"
        )
        return 0

    # Full offline M2 gate replay on repo_root
    # 1. Schema + cross-file semantics + policy linter on all repo files
    #    Require certificates on disk for all real cells/claims/certificates (allow synthetic digests only under examples/)
    repo_files = collect_repo_files(repo_root)
    referenced_certs: list[Path] = []
    for fp in repo_files:
        try:
            rel_parts = fp.resolve().relative_to(repo_root.resolve()).parts
        except ValueError:
            rel_parts = fp.parts
        is_example = bool(rel_parts and rel_parts[0] == "examples")
        diagnostics.extend(
            check_file(
                fp,
                repo_root=repo_root,
                bundle=bundle,
                venue_hashes=venue_hashes,
                cert_dir=args.certificates_dir,
                require_certificates=not is_example,
                allow_meta_exempt=True,
                cells_cache=cells_cache,
                cert_cache=cert_cache,
            )
        )
        if not is_example and fp.name.endswith((".yaml", ".yml")):
            referenced_certs.extend(
                _resolve_referenced_cert_files(fp, repo_root=repo_root, extra_cert_dir=args.certificates_dir)
            )

    # Also validate committed M2 fixtures (strict: require_certificates=True)
    m2_fixture_root = repo_root / "tests" / "fixtures" / "m2"
    m2_fixture_files: list[Path] = []
    if m2_fixture_root.is_dir():
        for p in sorted(m2_fixture_root.rglob("*")):
            if p.is_file() and p.name.endswith((".yaml", ".yml", ".cert.json", ".lrat")):
                if p.name.endswith(".generators.yaml") or p.name.endswith(".generators.yml"):
                    continue
                m2_fixture_files.append(p)
                diagnostics.extend(
                    check_file(
                        p,
                        repo_root=repo_root,
                        bundle=bundle,
                        venue_hashes=venue_hashes,
                        cert_dir=args.certificates_dir,
                        require_certificates=True,
                        allow_meta_exempt=False,
                        cells_cache=cells_cache,
                        cert_cache=cert_cache,
                    )
                )
                if p.name.endswith((".yaml", ".yml")):
                    referenced_certs.extend(
                        _resolve_referenced_cert_files(
                            p, repo_root=repo_root, extra_cert_dir=args.certificates_dir
                        )
                    )

    # 2. Full M2 mathematical + CNF + cake_lpr verification on all *.cert.json artifacts
    #    (both scanned under certificates/ and referenced by any cell or claim)
    cert_dirs = [
        repo_root / "certificates",
        repo_root / "examples",
        m2_fixture_root / "certificates",
    ]
    if args.certificates_dir is not None:
        cert_dirs.append(args.certificates_dir)

    for cert_path in _collect_cert_json_files(cert_dirs) + referenced_certs:
        _run_math_once(cert_path, args.certificates_dir)

    # 3. Propagation checks on active cell directories (each namespace independently)
    for cell_dir in (
        repo_root / "cells",
        repo_root / "examples" / "cells",
        m2_fixture_root / "cells",
    ):
        if cell_dir.is_dir():
            ckey = cell_dir.resolve()
            if ckey in cells_cache:
                cells, load_diags = cells_cache[ckey]
            else:
                cells, load_diags = load_cells_from_directories([cell_dir], repo_root=repo_root)
            diagnostics.extend(load_diags)
            diagnostics.extend(validate_propagation_graph(cells))
            if cell_dir == repo_root / "cells":
                from certbounds.lean_replay import replay_diagnostics

                diagnostics.extend(replay_diagnostics(repo_root, cells))

    # 3b. Literature claims sync drift check against cells/
    sync_script = repo_root / "scripts" / "sync_literature_claims.py"
    if sync_script.is_file() and (repo_root / "evidence" / "literature" / "papers.yaml").is_file():
        import importlib.util

        sync_spec = importlib.util.spec_from_file_location("sync_literature_claims", sync_script)
        if sync_spec is not None and sync_spec.loader is not None:
            sync_mod = importlib.util.module_from_spec(sync_spec)
            sync_spec.loader.exec_module(sync_mod)
            sync_res = sync_mod.sync_literature_claims(repo_root, write=False)
            for stale_rel in sync_res.get("changed_files", []):
                diagnostics.append(
                    Diagnostic(
                        stale_rel,
                        "/",
                        "literature_claims_out_of_sync",
                        "Claim file is out of sync with cells/; run scripts/sync_literature_claims.py",
                    )
                )

    # Optional commit range / PR metadata policy checks
    if args.commit_range:
        diagnostics.extend(
            check_commit_range(args.commit_range, repo_root=repo_root, venue_hashes=venue_hashes)
        )
    if args.check_pr_env:
        pr_title = os.environ.get("CERTBOUNDS_PR_TITLE") or os.environ.get("PR_TITLE")
        pr_body = os.environ.get("CERTBOUNDS_PR_BODY") or os.environ.get("PR_BODY")
        diagnostics.extend(
            check_pr_metadata(pr_title=pr_title, pr_body=pr_body, venue_hashes=venue_hashes)
        )

    if diagnostics:
        for d in diagnostics:
            print(d.format(), file=sys.stderr)
        return 1

    # 4. Run mutant suite (never recurses into verify-diff)
    mutants_file = repo_root / "tests" / "test_mutants.py"
    if mutants_file.is_file():
        env = dict(os.environ)
        if args.cake_lpr is not None:
            env["CERTBOUNDS_CAKE_LPR"] = str(args.cake_lpr)
        proc = subprocess.run(
            [sys.executable, "-m", "pytest", "-q", str(mutants_file)],
            cwd=str(repo_root),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            if proc.stdout:
                print(proc.stdout, file=sys.stderr, end="")
            if proc.stderr:
                print(proc.stderr, file=sys.stderr, end="")
            return 1
        mutant_summary = proc.stdout.strip().splitlines()[-1] if proc.stdout.strip() else "mutants passed"
    else:
        print(
            f"{mutants_file}:1 [missing_mutants] Required mutant suite tests/test_mutants.py not found",
            file=sys.stderr,
        )
        return 1

    print(
        f"OK: schema+policy ({len(repo_files) + len(m2_fixture_files)} files), "
        f"{len(verified_cert_paths)} certificates ({len(lrat_paths)} with cake_lpr), "
        f"propagation, and mutants ({mutant_summary})"
    )
    return 0


def _cmd_propagate(args: argparse.Namespace, repo_root: Path) -> int:
    target_paths = list(args.paths) if args.paths else [repo_root / "cells"]
    cells, load_diags = load_cells_from_directories(target_paths, repo_root=repo_root)
    diags = list(load_diags)
    diags.extend(validate_propagation_graph(cells))
    if not args.paths:
        from certbounds.lean_replay import replay_diagnostics

        diags.extend(replay_diagnostics(repo_root, cells))
    if diags and not getattr(args, "write_derived", False):
        for d in diags:
            print(d.format(), file=sys.stderr)
        return 1
    if not diags:
        print(f"OK: checked {len(cells)} cell(s), propagation graph acyclic and sound")
    if getattr(args, "write_derived", False):
        from certbounds.propagation_backfill import apply_derived_lower_bounds, check_graph, compute_derived_lower_bounds

        derived = compute_derived_lower_bounds(repo_root)
        new_files = sum(1 for d in derived if not d.cell_exists)
        for d in derived:
            chain = " <- ".join(f"{rule} {parent}" for rule, parent in reversed(d.chain))
            print(f"{'would write' if args.dry_run else 'write'}: {d.cell_id} d_lower>={d.value} "
                  f"({d.family}, {d.mode}) via {chain}"
                  f"{'' if d.cell_exists else ' [new cell file]'}")
        print(f"Derived lower bounds: {len(derived)} ({new_files} new cell files, "
              f"{len(derived) - new_files} existing cell files)")
        if not args.dry_run and derived:
            apply_derived_lower_bounds(repo_root, derived)
            errors = check_graph(repo_root)
            if errors:
                for e in errors:
                    print(e, file=sys.stderr)
                return 1
            print("OK: propagation graph re-checked after backfill")
            sync_script = repo_root / "scripts" / "sync_literature_claims.py"
            if sync_script.is_file() and (repo_root / "evidence" / "literature" / "papers.yaml").is_file():
                import importlib.util

                sync_spec = importlib.util.spec_from_file_location("sync_literature_claims", sync_script)
                if sync_spec is not None and sync_spec.loader is not None:
                    sync_mod = importlib.util.module_from_spec(sync_spec)
                    sync_spec.loader.exec_module(sync_mod)
                    sync_mod.sync_literature_claims(repo_root, write=True)
    return 0


def _cmd_site(args: argparse.Namespace, repo_root: Path) -> int:
    out_dir = args.out if args.out is not None else (repo_root / "site" / "_build")
    if not (args.serve and args.no_build and (out_dir / "index.html").is_file()):
        try:
            result = build_site(repo_root, out_dir=out_dir, base_url=args.base_url)
        except Exception as exc:
            print(f"site:1 [site_build_error] {exc}", file=sys.stderr)
            return 1
        print(json.dumps(result.to_dict(), indent=2, sort_keys=True))
    if args.serve:
        return serve_site(out_dir, host=args.host, port=args.port)
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="certify",
        description="CertBounds one-command certificate generator and offline M2 verification gate.",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=None,
        help="Repository root directory (defaults to CertBounds repo root).",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    # ./certify code ...
    p_code = sub.add_parser(
        "code",
        help="Validate stabilizer generators, emit pinned CNF, solve/verify LRAT with cake_lpr, and write certificate.",
    )
    p_code.add_argument("--q", type=int, default=None, help="Local qudit dimension q = p^m.")
    p_code.add_argument("--generators", type=Path, required=True, help="Path to generator JSON/YAML or *.cert.json.")
    p_code.add_argument("--d-target", type=int, default=None, help="Target distance lower bound d_target >= 1.")
    p_code.add_argument("--n", type=int, default=None, help="Number of physical qudits n.")
    p_code.add_argument("--k", type=int, default=None, help="Number of logical qudits k.")
    p_code.add_argument(
        "--distance-mode",
        type=str,
        choices=["pure", "degenerate"],
        default=None,
        help="Distance mode ('pure' or 'degenerate'; k==0 forces 'pure').",
    )
    p_code.add_argument("--linearity", type=str, default=None, help="Stabilizer linearity kind.")
    p_code.add_argument(
        "--proof-format",
        type=str,
        choices=["lrat_text", "lrat_binary", "lpr_text", "lpr_binary"],
        default="lrat_text",
        help="Proof format recorded in certificate (default: lrat_text; --solve-lrat accepts lrat_text or lrat_binary).",
    )
    p_code.add_argument(
        "--solve-lrat",
        action="store_true",
        help="Solve emitted CNF with cadical to LRAT and verify UNSAT with cake_lpr.",
    )
    p_code.add_argument(
        "--lrat",
        type=Path,
        default=None,
        help="Verify an existing LRAT proof file against the emitted CNF with cake_lpr.",
    )
    p_code.add_argument(
        "--out-dir",
        type=Path,
        default=None,
        help="Output certificates directory (writes sha256/<first2>/...; defaults to scratch/certify/certificates).",
    )
    p_code.add_argument(
        "--propagate",
        action="store_true",
        help="Include legal §4.1.2 single-step lower-bound propagation targets in JSON output.",
    )
    p_code.add_argument("--cake-lpr", type=Path, default=None, help="Explicit path to cake_lpr binary.")
    p_code.add_argument("--cadical", type=Path, default=None, help="Explicit path to cadical binary.")

    # ./certify verify-diff / ./certify verify
    for alias in ("verify-diff", "verify"):
        p_ver = sub.add_parser(
            alias,
            help="Replay the offline M2 gate (schema/policy, stabilizer+CNF+cake_lpr, propagation, mutants).",
        )
        p_ver.add_argument(
            "paths",
            nargs="*",
            type=Path,
            help="Optional explicit files/directories to verify instead of full repository gate.",
        )
        p_ver.add_argument(
            "--certificates-dir",
            type=Path,
            default=None,
            help="Additional certificates/ directory for artifact lookup.",
        )
        p_ver.add_argument("--cake-lpr", type=Path, default=None, help="Explicit path to cake_lpr binary.")
        p_ver.add_argument("--commit-range", type=str, default=None, help="Git commit range to policy-lint.")
        p_ver.add_argument(
            "--check-pr-env",
            action="store_true",
            help="Policy-lint PR title/body from environment variables.",
        )

    # ./certify propagate
    p_prop = sub.add_parser(
        "propagate",
        help="Check v1 propagation rules, contrapositives, trust monotonicity, and global DAG acyclicity.",
    )
    p_prop.add_argument(
        "paths",
        nargs="*",
        type=Path,
        help="Cell directories or cell YAML files (defaults to cells/).",
    )
    p_prop.add_argument(
        "--write-derived",
        action="store_true",
        help="Seed-first backfill: write propagation_step certified lower bounds for cells "
             "derivable from directly certified seed bounds (lower direction only).",
    )
    p_prop.add_argument(
        "--dry-run",
        action="store_true",
        help="With --write-derived, list the derived bounds without writing cell YAML.",
    )

    # ./certify site
    p_site = sub.add_parser(
        "site",
        help="Build the deterministic static site (views, JSON feeds, llms.txt) and optionally preview on localhost.",
    )
    p_site.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Output directory for generated static files (default: site/_build).",
    )
    p_site.add_argument(
        "--base-url",
        type=str,
        default=None,
        help="Public base URL for canonical, Open Graph, JSON-LD, sitemap, and robots links (defaults to https://brsanch.github.io/certbounds/).",
    )
    p_site.add_argument(
        "--serve",
        action="store_true",
        help="Serve the generated static site on localhost after building.",
    )
    p_site.add_argument(
        "--host",
        type=str,
        default="127.0.0.1",
        help="Local preview bind host (default: 127.0.0.1).",
    )
    p_site.add_argument(
        "--port",
        type=int,
        default=8000,
        help="Local preview TCP port (default: 8000).",
    )
    p_site.add_argument(
        "--no-build",
        action="store_true",
        help="With --serve, skip rebuilding if <out>/index.html already exists.",
    )

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    repo_root = args.root.resolve() if args.root is not None else default_repo_root()

    if args.command == "code":
        return _cmd_code(args, repo_root)
    if args.command in {"verify-diff", "verify"}:
        return _cmd_verify(args, repo_root)
    if args.command == "propagate":
        return _cmd_propagate(args, repo_root)
    if args.command == "site":
        return _cmd_site(args, repo_root)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
