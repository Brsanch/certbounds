"""LRAT/LPR solving (cadical) and verified UNSAT proof checking (cake_lpr)."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from typing import Any, Sequence

from certbounds.cnf import ENCODER_VERSION, generate_distance_cnf
from certbounds.class_cnf import (
    ClassCnfError,
    ClassCnfUnimplemented,
    generate_class_existence_cnf,
)
from certbounds.diagnostics import Diagnostic
from certbounds.semantics import _is_int, _validate_lp_farkas, raw_file_sha256, resolve_artifact_path
from certbounds.stabilizer import (
    validate_logical_witness,
    validate_stabilizer_tableau,
)

# Pinned upstream cake_lpr source (tag cake_lpr/v1.0.0)
CAKE_LPR_REPO = "https://github.com/tanyongkiam/cake_lpr.git"
CAKE_LPR_COMMIT = "033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2"
CAKE_LPR_SOURCE_SHA256: dict[str, str] = {
    "Makefile": "5e001c7eafc88afc562f05aea80cbc86bad45a3335a0b57024dbe7c53beb5342",
    "basis_ffi.c": "bd498883fdc0577d734a771fe8197c5ff571f2abdd769b8dc95d46818db5cbbc",
    "cake_lpr.S": "d20ceae0d8fe973a03a1ba8db623b2594161721ab9091305ae60cd581dcc78f7",
    "cake_lpr_arm8.S": "50b63e18facbf1e6a814ab4bd5c9c9175d59ba3eb271286ffaabff5499c4852b",
}


def _default_repo_root() -> Path:
    return Path(__file__).resolve().parents[2]


def _is_executable(path: Path) -> bool:
    return path.is_file() and os.access(path, os.X_OK)


def find_cake_lpr(explicit: Path | None = None, repo_root: Path | None = None) -> Path | None:
    """Locate an executable cake_lpr binary without modifying system paths."""
    candidates: list[Path] = []
    if explicit is not None:
        return explicit if _is_executable(explicit) else None

    env_val = os.environ.get("CERTBOUNDS_CAKE_LPR")
    if env_val:
        p = Path(env_val)
        return p if _is_executable(p) else None

    root = repo_root if repo_root is not None else _default_repo_root()
    candidates.append(root / "third_party" / "cake_lpr" / "cake_lpr")
    candidates.append(root / ".venv" / "bin" / "cake_lpr")

    which_hit = shutil.which("cake_lpr")
    if which_hit:
        candidates.append(Path(which_hit))

    candidates.append(Path.home() / ".local" / "bin" / "cake_lpr")

    for cand in candidates:
        if _is_executable(cand):
            return cand
    return None


def find_cadical(explicit: Path | None = None) -> Path | None:
    """Locate an executable cadical binary."""
    if explicit is not None:
        return explicit if _is_executable(explicit) else None

    env_val = os.environ.get("CERTBOUNDS_CADICAL")
    if env_val:
        p = Path(env_val)
        return p if _is_executable(p) else None

    which_hit = shutil.which("cadical")
    if which_hit:
        p = Path(which_hit)
        if _is_executable(p):
            return p

    local_cand = Path.home() / ".local" / "bin" / "cadical"
    if _is_executable(local_cand):
        return local_cand
    return None


def _scratch_parent(work_dir: Path | None, repo_root: Path | None) -> Path | None:
    if work_dir is not None:
        work_dir.mkdir(parents=True, exist_ok=True)
        return work_dir
    root = repo_root if repo_root is not None else _default_repo_root()
    scratch = root / "scratch"
    try:
        scratch.mkdir(parents=True, exist_ok=True)
        return scratch
    except OSError:
        return None


@dataclass(frozen=True)
class CakeLprResult:
    """Fail-closed outcome of running cake_lpr on a CNF and LRAT/LPR proof."""

    verified: bool
    returncode: int
    stdout: str
    stderr: str
    binary: str | None
    error: str | None = None


def verify_unsat_with_cake_lpr(
    cnf_bytes: bytes,
    lrat_path: Path | None = None,
    *,
    lrat_bytes: bytes | None = None,
    cake_lpr_bin: Path | None = None,
    repo_root: Path | None = None,
    work_dir: Path | None = None,
    timeout_seconds: int = 300,
) -> CakeLprResult:
    """Run cake_lpr <cnf> <proof>; accept ONLY rc==0, stdout=='s VERIFIED UNSAT', stderr==''."""
    binary = find_cake_lpr(explicit=cake_lpr_bin, repo_root=repo_root)
    if binary is None:
        return CakeLprResult(
            verified=False,
            returncode=-1,
            stdout="",
            stderr="",
            binary=None,
            error="cake_lpr binary not found; run scripts/install_cake_lpr.sh or install cake_lpr on PATH",
        )

    if lrat_path is None and lrat_bytes is None:
        return CakeLprResult(
            verified=False,
            returncode=-1,
            stdout="",
            stderr="",
            binary=str(binary),
            error="No LRAT proof path or bytes provided",
        )

    if lrat_path is not None:
        if not lrat_path.is_file():
            return CakeLprResult(
                verified=False,
                returncode=-1,
                stdout="",
                stderr="",
                binary=str(binary),
                error=f"LRAT proof file does not exist: {lrat_path}",
            )
        if lrat_path.stat().st_size == 0:
            return CakeLprResult(
                verified=False,
                returncode=-1,
                stdout="",
                stderr="",
                binary=str(binary),
                error=f"LRAT proof file is empty: {lrat_path}",
            )
    elif lrat_bytes is not None and len(lrat_bytes) == 0:
        return CakeLprResult(
            verified=False,
            returncode=-1,
            stdout="",
            stderr="",
            binary=str(binary),
            error="LRAT proof bytes are empty",
        )

    parent = _scratch_parent(work_dir, repo_root)
    with tempfile.TemporaryDirectory(prefix="certbounds-cakelpr-", dir=parent) as td:
        td_path = Path(td)
        cnf_file = td_path / "formula.cnf"
        cnf_file.write_bytes(cnf_bytes)
        if lrat_path is not None:
            proof_arg = lrat_path.resolve()
        else:
            assert lrat_bytes is not None
            proof_arg = td_path / "proof.lrat"
            proof_arg.write_bytes(lrat_bytes)

        try:
            proc = subprocess.run(
                [str(binary), str(cnf_file), str(proof_arg)],
                capture_output=True,
                text=True,
                check=False,
                timeout=timeout_seconds,
            )
        except subprocess.TimeoutExpired:
            return CakeLprResult(
                verified=False,
                returncode=-1,
                stdout="",
                stderr="",
                binary=str(binary),
                error=f"cake_lpr timed out after {timeout_seconds}s",
            )
        except OSError as exc:
            return CakeLprResult(
                verified=False,
                returncode=-1,
                stdout="",
                stderr="",
                binary=str(binary),
                error=f"Failed to execute cake_lpr: {exc}",
            )

    # Note: cake_lpr exits 0 even on proof failure (reporting errors to stderr without
    # emitting 's VERIFIED UNSAT'), so stdout + stderr + rc MUST all be checked strictly.
    out_clean = proc.stdout.strip()
    err_clean = proc.stderr.strip()
    verified = proc.returncode == 0 and out_clean == "s VERIFIED UNSAT" and err_clean == ""
    error = None
    if not verified:
        detail = err_clean or out_clean or f"exit code {proc.returncode}"
        error = f"cake_lpr did not verify UNSAT ({detail})"
    return CakeLprResult(
        verified=verified,
        returncode=proc.returncode,
        stdout=proc.stdout,
        stderr=proc.stderr,
        binary=str(binary),
        error=error,
    )


@dataclass(frozen=True)
class SolveLratResult:
    """Result of solving a DIMACS CNF with cadical in LRAT mode."""

    status: str  # "unsat" | "sat" | "error"
    lrat_bytes: bytes | None
    lrat_sha256: str | None
    returncode: int
    stdout: str
    stderr: str
    error: str | None = None


def solve_cnf_with_cadical(
    cnf_bytes: bytes,
    *,
    proof_format: str = "lrat_text",
    cadical_bin: Path | None = None,
    repo_root: Path | None = None,
    work_dir: Path | None = None,
    timeout_seconds: int = 300,
) -> SolveLratResult:
    """Solve a DIMACS CNF using cadical and capture an LRAT proof when UNSAT."""
    if proof_format not in {"lrat_text", "lrat_binary"}:
        return SolveLratResult(
            status="error",
            lrat_bytes=None,
            lrat_sha256=None,
            returncode=-1,
            stdout="",
            stderr="",
            error=f"Unsupported proof_format for cadical: {proof_format!r}",
        )

    binary = find_cadical(explicit=cadical_bin)
    if binary is None:
        return SolveLratResult(
            status="error",
            lrat_bytes=None,
            lrat_sha256=None,
            returncode=-1,
            stdout="",
            stderr="",
            error="cadical binary not found on PATH",
        )

    binary_flag = "--no-binary" if proof_format == "lrat_text" else "--binary"
    parent = _scratch_parent(work_dir, repo_root)
    with tempfile.TemporaryDirectory(prefix="certbounds-cadical-", dir=parent) as td:
        td_path = Path(td)
        cnf_file = td_path / "formula.cnf"
        lrat_file = td_path / "proof.lrat"
        cnf_file.write_bytes(cnf_bytes)

        try:
            proc = subprocess.run(
                [str(binary), "--lrat", binary_flag, str(cnf_file), str(lrat_file)],
                capture_output=True,
                text=True,
                check=False,
                timeout=timeout_seconds,
            )
        except subprocess.TimeoutExpired:
            return SolveLratResult(
                status="error",
                lrat_bytes=None,
                lrat_sha256=None,
                returncode=-1,
                stdout="",
                stderr="",
                error=f"cadical timed out after {timeout_seconds}s",
            )
        except OSError as exc:
            return SolveLratResult(
                status="error",
                lrat_bytes=None,
                lrat_sha256=None,
                returncode=-1,
                stdout="",
                stderr="",
                error=f"Failed to execute cadical: {exc}",
            )

        if proc.returncode == 20:
            if not lrat_file.is_file() or lrat_file.stat().st_size == 0:
                return SolveLratResult(
                    status="error",
                    lrat_bytes=None,
                    lrat_sha256=None,
                    returncode=proc.returncode,
                    stdout=proc.stdout,
                    stderr=proc.stderr,
                    error="cadical returned UNSAT (20) but did not emit a non-empty LRAT proof",
                )
            proof_bytes = lrat_file.read_bytes()
            digest = "sha256:" + hashlib.sha256(proof_bytes).hexdigest()
            return SolveLratResult(
                status="unsat",
                lrat_bytes=proof_bytes,
                lrat_sha256=digest,
                returncode=proc.returncode,
                stdout=proc.stdout,
                stderr=proc.stderr,
            )

        if proc.returncode == 10:
            return SolveLratResult(
                status="sat",
                lrat_bytes=None,
                lrat_sha256=None,
                returncode=proc.returncode,
                stdout=proc.stdout,
                stderr=proc.stderr,
                error="Formula is SAT: a nontrivial operator of weight <= d_target - 1 exists",
            )

        detail = (proc.stderr or proc.stdout).strip() or f"exit code {proc.returncode}"
        return SolveLratResult(
            status="error",
            lrat_bytes=None,
            lrat_sha256=None,
            returncode=proc.returncode,
            stdout=proc.stdout,
            stderr=proc.stderr,
            error=f"cadical exited unexpectedly ({detail})",
        )


def verify_certificate_math(
    cert: dict[str, Any],
    *,
    cert_roots: Sequence[Path] = (),
    cake_lpr_bin: Path | None = None,
    repo_root: Path | None = None,
    display_path: str = "<certificate>",
    work_dir: Path | None = None,
) -> list[Diagnostic]:
    """Run full M2 mathematical + CNF + cake_lpr verification on a *.cert.json dict."""
    kind = cert.get("certificate_kind")
    params = cert.get("parameters", {})
    field_spec = cert.get("field_spec", {})

    if kind == "stabilizer_cut_rank":
        from certbounds.cut_rank import verify_cut_rank

        return verify_cut_rank(cert, display_path)

    if kind == "lp_farkas_exact":
        return _validate_lp_farkas(cert, display_path)

    if kind == "stabilizer_and_lrat":
        validated, diags = validate_stabilizer_tableau(
            field_spec, params, cert.get("stabilizer", {}), display_path=display_path
        )
        if diags or validated is None:
            return diags

        dist = cert.get("distance_unsat")
        if not isinstance(dist, dict):
            return [
                Diagnostic(display_path, "/distance_unsat", "missing_distance_unsat", "distance_unsat must be an object")
            ]
        enc_ver = dist.get("encoder_version")
        if enc_ver != ENCODER_VERSION:
            return [
                Diagnostic(
                    display_path,
                    "/distance_unsat/encoder_version",
                    "unsupported_encoder_version",
                    f"Expected encoder_version={ENCODER_VERSION!r}, got {enc_ver!r}",
                )
            ]

        distance_mode = params.get("distance_mode")
        d_target = params.get("d_target")
        try:
            cnf = generate_distance_cnf(validated, str(distance_mode), d_target)
        except ValueError as exc:
            return [Diagnostic(display_path, "/parameters", "cnf_generation_error", str(exc))]

        if cnf.sha256 != dist.get("expected_cnf_sha256"):
            diags.append(
                Diagnostic(
                    display_path,
                    "/distance_unsat/expected_cnf_sha256",
                    "cnf_sha256_mismatch",
                    f"Generated CNF SHA-256 {cnf.sha256} != expected_cnf_sha256 {dist.get('expected_cnf_sha256')}",
                )
            )
        exp_vars = dist.get("expected_num_vars")
        if not _is_int(exp_vars) or cnf.num_vars != exp_vars:
            diags.append(
                Diagnostic(
                    display_path,
                    "/distance_unsat/expected_num_vars",
                    "cnf_num_vars_mismatch",
                    f"Generated CNF num_vars {cnf.num_vars} != expected_num_vars {exp_vars!r}",
                )
            )
        exp_clauses = dist.get("expected_num_clauses")
        if not _is_int(exp_clauses) or cnf.num_clauses != exp_clauses:
            diags.append(
                Diagnostic(
                    display_path,
                    "/distance_unsat/expected_num_clauses",
                    "cnf_num_clauses_mismatch",
                    f"Generated CNF num_clauses {cnf.num_clauses} != expected_num_clauses {exp_clauses!r}",
                )
            )
        if diags:
            return diags

        lrat_id = dist.get("lrat_sha256")
        if not isinstance(lrat_id, str):
            return [
                Diagnostic(display_path, "/distance_unsat/lrat_sha256", "missing_lrat_sha256", "Missing lrat_sha256")
            ]
        from certbounds.assets import resolve_lrat_proof

        lrat_bytes, lrat_path, asset_diags = resolve_lrat_proof(
            lrat_id,
            dist.get("lrat_asset"),
            cert_roots=cert_roots,
            repo_root=repo_root,
            display_path=display_path,
        )
        if asset_diags or lrat_bytes is None:
            return asset_diags

        cake_res = verify_unsat_with_cake_lpr(
            cnf.cnf_bytes,
            lrat_path=lrat_path,
            lrat_bytes=None if lrat_path is not None else lrat_bytes,
            cake_lpr_bin=cake_lpr_bin,
            repo_root=repo_root,
            work_dir=work_dir,
        )
        if not cake_res.verified:
            return [
                Diagnostic(
                    display_path,
                    "/distance_unsat/lrat_sha256",
                    "cake_lpr_failed",
                    cake_res.error or "cake_lpr verification failed",
                )
            ]
        return []

    if kind == "stabilizer_and_logical_cap":
        validated, diags = validate_stabilizer_tableau(
            field_spec, params, cert.get("stabilizer", {}), display_path=display_path
        )
        if diags or validated is None:
            return diags
        logical_witness = cert.get("logical_witness", {})
        wit_diags = validate_logical_witness(
            validated,
            logical_witness,
            str(params.get("distance_mode", "")),
            display_path=display_path,
        )
        d_upper_w = params.get("d_upper_witness")
        max_d = validated.n - validated.k + 1
        if not _is_int(d_upper_w) or not (1 <= d_upper_w <= max_d):
            wit_diags.append(
                Diagnostic(
                    display_path,
                    "/parameters/d_upper_witness",
                    "invalid_distance_range",
                    f"d_upper_witness={d_upper_w!r} must be an integer in [1, n - k + 1 = {max_d}]",
                )
            )
        elif isinstance(logical_witness, dict) and logical_witness.get("expected_weight") != d_upper_w:
            wit_diags.append(
                Diagnostic(
                    display_path,
                    "/parameters/d_upper_witness",
                    "witness_weight_mismatch",
                    f"parameters.d_upper_witness={d_upper_w} != logical_witness.expected_weight={logical_witness.get('expected_weight')!r}",
                )
            )
        return wit_diags

    if kind == "class_nonexistence_lrat":
        nonex = cert.get("nonexistence_unsat")
        if not isinstance(nonex, dict):
            return [
                Diagnostic(
                    display_path,
                    "/nonexistence_unsat",
                    "missing_nonexistence_unsat",
                    "nonexistence_unsat must be an object",
                )
            ]
        cases = nonex.get("cases")
        if not isinstance(cases, list) or not cases:
            return [
                Diagnostic(
                    display_path,
                    "/nonexistence_unsat/cases",
                    "missing_nonexistence_cases",
                    "nonexistence_unsat.cases must be a non-empty array",
                )
            ]
        if len(cases) >= 2:
            return [
                Diagnostic(
                    display_path,
                    "/nonexistence_unsat/cover_tautology_lrat_sha256",
                    "class_nonexistence_cover_unimplemented",
                    "Multi-case class_nonexistence_lrat requires a CI-regenerated cover-tautology "
                    "CNF plus cake_lpr on every case; the cover DIMACS format is not pinned, so "
                    "len(cases) >= 2 fails closed",
                )
            ]
        case = cases[0]
        if not isinstance(case, dict):
            return [
                Diagnostic(
                    display_path,
                    "/nonexistence_unsat/cases/0",
                    "invalid_nonexistence_case",
                    "nonexistence_unsat.cases[0] must be an object",
                )
            ]
        if case.get("fixed_entries"):
            return [
                Diagnostic(
                    display_path,
                    "/nonexistence_unsat/cases/0/fixed_entries",
                    "nonempty_single_case_fixed_entries",
                    "Single-case class_nonexistence_lrat must have empty fixed_entries",
                )
            ]
        try:
            cnf = generate_class_existence_cnf(
                field_spec=field_spec if isinstance(field_spec, dict) else {},
                parameters=params if isinstance(params, dict) else {},
                encoding_profile=str(nonex.get("encoding_profile")),
                code_family=str(nonex.get("code_family")),
                fixed_entries=case.get("fixed_entries") or (),
            )
        except ClassCnfUnimplemented as exc:
            return [
                Diagnostic(
                    display_path,
                    "/nonexistence_unsat/encoding_profile",
                    "class_nonexistence_unimplemented",
                    str(exc),
                )
            ]
        except ClassCnfError as exc:
            return [
                Diagnostic(
                    display_path,
                    "/nonexistence_unsat",
                    "class_cnf_generation_error",
                    str(exc),
                )
            ]

        if cnf.sha256 != case.get("expected_cnf_sha256"):
            return [
                Diagnostic(
                    display_path,
                    "/nonexistence_unsat/cases/0/expected_cnf_sha256",
                    "cnf_sha256_mismatch",
                    f"Generated class-existence CNF SHA-256 {cnf.sha256} != expected_cnf_sha256 {case.get('expected_cnf_sha256')}",
                )
            ]

        lrat_id = case.get("lrat_sha256")
        if not isinstance(lrat_id, str):
            return [
                Diagnostic(
                    display_path,
                    "/nonexistence_unsat/cases/0/lrat_sha256",
                    "missing_lrat_sha256",
                    "Missing cases[0].lrat_sha256",
                )
            ]
        from certbounds.assets import resolve_lrat_proof

        lrat_bytes, lrat_path, asset_diags = resolve_lrat_proof(
            lrat_id,
            case.get("lrat_asset"),
            cert_roots=cert_roots,
            repo_root=repo_root,
            display_path=display_path,
            lrat_pointer="/nonexistence_unsat/cases/0/lrat_sha256",
            asset_pointer="/nonexistence_unsat/cases/0/lrat_asset",
        )
        if asset_diags or lrat_bytes is None:
            return asset_diags

        cake_res = verify_unsat_with_cake_lpr(
            cnf.cnf_bytes,
            lrat_path=lrat_path,
            lrat_bytes=None if lrat_path is not None else lrat_bytes,
            cake_lpr_bin=cake_lpr_bin,
            repo_root=repo_root,
            work_dir=work_dir,
        )
        if not cake_res.verified:
            return [
                Diagnostic(
                    display_path,
                    "/nonexistence_unsat/cases/0/lrat_sha256",
                    "cake_lpr_failed",
                    cake_res.error or "cake_lpr verification failed",
                )
            ]
        return []

    return [
        Diagnostic(
            display_path,
            "/certificate_kind",
            "unsupported_certificate_kind",
            f"Unsupported certificate_kind={kind!r}",
        )
    ]
