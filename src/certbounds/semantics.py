"""Cross-file semantic gate checks (spec §4.2, R3-01, R3-02, R3-04) without a solver."""

from __future__ import annotations

import hashlib
import math
from pathlib import Path
import re
from typing import Any, Mapping, Sequence, TypeGuard
from urllib.parse import parse_qs, urlsplit

import rfc8785

from certbounds import (
    ququart_arc, ququart_linear, ququart_short, ququart_spectrum,
    binary_lp, binary_projection_split, binary_singleton_phase, lean_l3, lp_bounds, projection_lp, refined_lp, residue, sections, shadow_pairs,
    ternary_planes, ternary_rank13, ternary_shortening, ternary_spread,
    binary_cubic, ternary_rank7, ternary_rank11,
)
from certbounds.diagnostics import Diagnostic, json_pointer
from certbounds.schemas import SchemaBundle, validate_structured_file

_STABILIZER_CASES = {
    builder.PROFILE: builder for builder in (
        ququart_arc, ququart_linear, ququart_short, ququart_spectrum,
        binary_lp, binary_projection_split, binary_singleton_phase, refined_lp, projection_lp, residue, sections, shadow_pairs,
        ternary_planes, ternary_rank13, ternary_shortening, ternary_spread,
        binary_cubic, ternary_rank7, ternary_rank11,
    )
}


def stabilizer_case_q(profile: str) -> int:
    """Local dimension of a registered stabilizer exclusion profile."""
    builder = _STABILIZER_CASES[profile]
    if builder in (ququart_arc, ququart_linear, ququart_short, ququart_spectrum):
        return 4
    if builder in (
        projection_lp, ternary_planes, ternary_rank7, ternary_rank11, ternary_rank13,
        ternary_shortening, ternary_spread,
    ):
        return 3
    return 2


FINITE_PROFILES = (binary_cubic, ternary_rank7, ternary_rank11, ternary_rank13)


def stabilizer_case_evidence(
    profile: str, n: int, k: int, d: int
) -> tuple[list[lp_bounds.LpRows], str | None]:
    """Replay the distance-d exclusion before constructing any larger-distance rows."""
    builder = _STABILIZER_CASES[profile]
    if builder in FINITE_PROFILES:
        digest = builder.census_sha256(n, k, d)
        if not isinstance(digest, str) or not re.fullmatch(r"sha256:[0-9a-f]{64}", digest):
            raise ValueError("invalid finite replay result")
        return [lp_bounds.build_general_rows(stabilizer_case_q(profile), n, k, d + 1)], digest
    return builder.build_cases(n, k, d), None


_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_SHA256_PREFIX = "sha256:"

TRUST_LEVEL_RANK: dict[str, int] = {"L0": 0, "L1": 1, "L2": 2, "L3": 3}

# Spec §4.2 scope.code_family vs stabilizer.linearity table
ALLOWED_LINEARITIES_FOR_FAMILY: dict[str, frozenset[str]] = {
    "graph_state": frozenset({"graph_state_fq"}),
    "css": frozenset({"css_fq_linear"}),
    "fq2_hermitian": frozenset({"fq2_hermitian"}),
    "fq_linear_stabilizer": frozenset(
        {"fq_linear", "css_fq_linear", "graph_state_fq", "fq2_hermitian"}
    ),
    "additive_stabilizer": frozenset(
        {"fp_additive", "fq_linear", "css_fq_linear", "graph_state_fq", "fq2_hermitian"}
    ),
    "general_quantum": frozenset(
        {"fp_additive", "fq_linear", "css_fq_linear", "graph_state_fq", "fq2_hermitian"}
    ),
}

# Family subset relation: FAMILY_ANCESTORS[narrow] = set of families containing narrow
FAMILY_ANCESTORS: dict[str, frozenset[str]] = {
    "general_quantum": frozenset({"general_quantum"}),
    "additive_stabilizer": frozenset({"additive_stabilizer", "general_quantum"}),
    "fq_linear_stabilizer": frozenset(
        {"fq_linear_stabilizer", "additive_stabilizer", "general_quantum"}
    ),
    "fq2_hermitian": frozenset(
        {"fq2_hermitian", "fq_linear_stabilizer", "additive_stabilizer", "general_quantum"}
    ),
    "css": frozenset({"css", "fq_linear_stabilizer", "additive_stabilizer", "general_quantum"}),
    "graph_state": frozenset(
        {"graph_state", "fq_linear_stabilizer", "additive_stabilizer", "general_quantum"}
    ),
}

UNIVERSAL_UPPER_CERT_KINDS = frozenset(
    {"class_nonexistence_lrat", "lp_farkas_exact", "closed_form_bound", "lean_theorem", "propagation_step"}
)
NON_CAP_CERT_KINDS = frozenset(
    {
        "stabilizer_and_lrat",
        "class_nonexistence_lrat",
        "lp_farkas_exact",
        "closed_form_bound",
        "lean_theorem",
        "propagation_step",
        "cell_registry_discharge",
    }
)


def _is_int(value: Any) -> TypeGuard[int]:
    """Return True iff value is an int and not a bool."""
    return isinstance(value, int) and not isinstance(value, bool)


def is_prime(n: int) -> bool:
    """Return True iff n is a prime integer >= 2."""
    if not _is_int(n) or n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def is_prime_power(q: int) -> bool:
    """Return True iff q == p^m for some prime p and integer m >= 1."""
    if not _is_int(q) or q < 2:
        return False
    d = 2
    temp = q
    while d * d <= temp:
        if temp % d == 0:
            while temp % d == 0:
                temp //= d
            return temp == 1
        d += 1 if d == 2 else 2
    return True


def is_subfamily_of(narrow: str, broad: str) -> bool:
    """Return True iff every code in `narrow` belongs to `broad`."""
    return broad in FAMILY_ANCESTORS.get(narrow, frozenset())


def compute_closed_form_upper_bound(formula: str, q: int, n: int, k: int) -> int | None:
    """Compute exact closed-form upper ceiling on d for (q, n, k)."""
    if formula == "quantum_singleton":
        return (n - k) // 2 + 1
    if formula == "quantum_hamming":
        rhs = q ** (n - k)
        return max(
            d
            for d in range(1, n - k + 2)
            if sum(math.comb(n, j) * ((q * q - 1) ** j) for j in range((d - 1) // 2 + 1)) <= rhs
        )
    return None


def jcs_bytes(obj: Any) -> bytes:
    """Return canonical RFC 8785 JCS UTF-8 bytes for a JSON-compatible object."""
    return rfc8785.dumps(obj)


def jcs_sha256(obj: Any) -> str:
    """Return 'sha256:<hex>' digest of RFC 8785 JCS canonical bytes."""
    return f"{_SHA256_PREFIX}{hashlib.sha256(jcs_bytes(obj)).hexdigest()}"


def cell_discharge_verification_id(discharged_cells: Sequence[Mapping[str, Any]]) -> str:
    """Return 'cells:<hex64>' RFC 8785 JCS digest over a discharged_cells manifest."""
    return f"cells:{hashlib.sha256(jcs_bytes(list(discharged_cells))).hexdigest()}"


def find_discharging_cell_bound(
    cell: Mapping[str, Any] | None,
    *,
    direction: str,
    claimed_value: int,
    code_family: str,
    distance_mode: str,
    subfamily: str | None = None,
    exact_scope: bool = False,
) -> dict[str, Any] | None:
    """Find an active assumption-free L2/L3 discharge, or return None.

    An atomic proof link can require its original family, distance mode and
    subfamily even when the default grid bound now covers a wider class.
    """
    if not isinstance(cell, Mapping) or direction not in {"lower", "upper"} or not _is_int(claimed_value):
        return None
    # Keep a matching default-side binding stable when a narrower proof is added.
    certified = cell.get("certified")
    candidates = [certified.get(f"d_{direction}")] if isinstance(certified, Mapping) else []
    candidates.extend(entry.get("bound") for entry in cell.get("subfamily_bounds", []) or []
                      if isinstance(entry, Mapping) and entry.get("direction") == direction)
    for bound in candidates:
        if isinstance(bound, Mapping) and _matches_obligation(
            bound, direction, claimed_value, code_family, distance_mode, subfamily
        ):
            if exact_scope:
                scope = bound["scope"]
                if (scope["code_family"], scope["distance_mode"], scope.get("subfamily")) != (
                    code_family, distance_mode, subfamily
                ):
                    continue
            return dict(bound)
    return None


def _matches_obligation(
    bound: Mapping[str, Any], direction: str, claimed_value: int,
    code_family: str, distance_mode: str, subfamily: str | None,
) -> bool:
    tl = bound.get("trust_level")
    c_val = bound.get("value")
    vid = bound.get("verification_id")
    c_scope = bound.get("scope")
    if (
        tl not in {"L2", "L3"}
        or not _is_int(c_val)
        or not isinstance(vid, str)
        or not isinstance(c_scope, Mapping)
    ):
        return False
    if c_scope.get("assumptions"):
        return False
    c_fam = c_scope.get("code_family")
    c_mode = c_scope.get("distance_mode")
    c_sub = c_scope.get("subfamily")
    if not isinstance(c_fam, str) or not isinstance(c_mode, str):
        return False
    if direction == "lower":
        if c_val < claimed_value:
            return False
        if not is_subfamily_of(c_fam, code_family):
            return False
        if subfamily is not None and c_sub != subfamily:
            return False
        if distance_mode == "pure" and c_mode != "pure":
            return False
    else:
        if c_val > claimed_value:
            return False
        if not is_subfamily_of(code_family, c_fam):
            return False
        if c_sub is not None and c_sub != subfamily:
            return False
        if distance_mode == "degenerate" and c_mode != "degenerate":
            return False
    return True


def raw_file_sha256(path: Path) -> str:
    """Return 'sha256:<hex>' digest of raw file bytes."""
    return f"{_SHA256_PREFIX}{hashlib.sha256(path.read_bytes()).hexdigest()}"


def _strip_sha256(prefixed: str) -> str | None:
    if isinstance(prefixed, str) and prefixed.startswith(_SHA256_PREFIX):
        hex_part = prefixed[len(_SHA256_PREFIX) :]
        if _HEX64_RE.fullmatch(hex_part):
            return hex_part
    return None


def _rel_parts(path: Path, repo_root: Path | None) -> tuple[str, ...]:
    if repo_root is not None:
        try:
            return path.resolve().relative_to(repo_root.resolve()).parts
        except ValueError:
            pass
    return path.parts


def resolve_artifact_path(
    sha256_id: str, suffix: str, cert_roots: Sequence[Path]
) -> Path | None:
    """Resolve certificates/sha256/<first2>/<hex64><suffix> across search roots."""
    hex_part = _strip_sha256(sha256_id)
    if hex_part is None:
        return None
    rel = Path("sha256") / hex_part[:2] / f"{hex_part}{suffix}"
    for root in cert_roots:
        candidate = root / rel
        if candidate.is_file():
            return candidate
    return None


def verify_lrat_file(
    lrat_path: Path,
    expected_sha256: str | None = None,
    display_path: str | None = None,
    pointer: str = "/",
    repo_root: Path | None = None,
) -> list[Diagnostic]:
    """Verify raw SHA-256 identity of a *.lrat file against its filename and expected digest."""
    label = display_path if display_path is not None else str(lrat_path)
    diagnostics: list[Diagnostic] = []
    try:
        actual = raw_file_sha256(lrat_path)
    except OSError as exc:
        return [Diagnostic(label, pointer, "io_error", f"Unable to read LRAT file: {exc}")]

    actual_hex = actual[len(_SHA256_PREFIX) :]
    if lrat_path.name.endswith(".lrat"):
        stem = lrat_path.name[: -len(".lrat")]
        rparts = _rel_parts(lrat_path, repo_root)
        under_certs = "certificates" in rparts
        if _HEX64_RE.fullmatch(stem) or under_certs:
            if stem != actual_hex:
                diagnostics.append(
                    Diagnostic(
                        label,
                        pointer,
                        "lrat_sha256_mismatch",
                        f"LRAT filename {stem!r} does not match raw SHA-256 {actual_hex}",
                    )
                )
            if len(lrat_path.parts) >= 3 and lrat_path.parent.parent.name == "sha256":
                if lrat_path.parent.name != actual_hex[:2]:
                    diagnostics.append(
                        Diagnostic(
                            label,
                            pointer,
                            "lrat_shard_mismatch",
                            f"LRAT shard directory {lrat_path.parent.name!r} does not match digest prefix {actual_hex[:2]!r}",
                        )
                    )
            elif under_certs:
                diagnostics.append(
                    Diagnostic(
                        label,
                        pointer,
                        "lrat_shard_mismatch",
                        f"LRAT under certificates/ must reside at sha256/{actual_hex[:2]}/{actual_hex}.lrat",
                    )
                )

    if expected_sha256 is not None and actual != expected_sha256:
        diagnostics.append(
            Diagnostic(
                label,
                pointer,
                "lrat_sha256_mismatch",
                f"LRAT raw SHA-256 {actual} does not match declared {expected_sha256}",
            )
        )
    return diagnostics


def _check_referenced_lrat(
    lrat_id: Any,
    cert_roots: Sequence[Path],
    display_path: str,
    pointer: str,
    *,
    repo_root: Path | None = None,
    require_certificates: bool = False,
    lrat_asset: Any = None,
    asset_pointer: str | None = None,
) -> list[Diagnostic]:
    if not isinstance(lrat_id, str):
        return []
    lrat_path = resolve_artifact_path(lrat_id, ".lrat", cert_roots)
    if lrat_path is not None:
        return verify_lrat_file(
            lrat_path,
            expected_sha256=lrat_id,
            display_path=display_path,
            pointer=pointer,
            repo_root=repo_root,
        )
    if lrat_asset is not None:
        from certbounds.assets import validate_lrat_asset

        resolved_asset_ptr = (
            asset_pointer
            if asset_pointer is not None
            else (
                pointer.rsplit("/", 1)[0] + "/lrat_asset"
                if pointer.endswith("/lrat_sha256")
                else "/distance_unsat/lrat_asset"
            )
        )
        parsed = validate_lrat_asset(lrat_asset, display_path, pointer=resolved_asset_ptr)
        if isinstance(parsed, list):
            return parsed
        return []
    if require_certificates:
        return [
            Diagnostic(
                display_path,
                pointer,
                "missing_lrat",
                f"Referenced LRAT artifact {lrat_id} not found under certificates/ and no lrat_asset is declared",
            )
        ]
    return []


def _validate_lp_farkas(cert: dict[str, Any], display_path: str) -> list[Diagnostic]:
    """Regenerate the pinned LP rows and check the archived integer dual exactly."""
    params = cert.get("parameters", {})
    field_spec = cert.get("field_spec", {})
    proof = cert.get("lp_farkas")
    if not isinstance(proof, dict):
        return [Diagnostic(display_path, "/lp_farkas", "lp_farkas_invalid", "lp_farkas must be an object")]
    if not isinstance(params, dict):
        return [Diagnostic(display_path, "/parameters", "lp_parameters_invalid", "parameters must be an object")]

    profile = proof.get("encoding_profile")
    n, k, d_target = params.get("n"), params.get("k"), params.get("d_target")

    cases = None
    if profile == lp_bounds.PROFILE:
        if (
            not isinstance(field_spec, dict)
            or not _is_int(field_spec.get("p")) or field_spec.get("p") != 3
            or not _is_int(field_spec.get("m")) or field_spec.get("m") != 1
            or field_spec.get("modulus_poly") != [0, 1]
            or field_spec.get("element_encoding") != "base_p_le"
            or not _is_int(params.get("q")) or params.get("q") != 3
        ):
            return [Diagnostic(
                display_path, "/lp_farkas/encoding_profile", "lp_profile_unsupported",
                f"{lp_bounds.PROFILE} requires canonical GF(3) field_spec (p=3, m=1) and parameters.q=3",
            )]
        if (
            not _is_int(n) or not 2 <= n <= 64
            or not _is_int(k) or k != 0 or params.get("distance_mode") != "pure"
            or not _is_int(d_target) or not 2 <= d_target <= n
        ):
            return [Diagnostic(
                display_path, "/parameters", "lp_parameters_invalid",
                "lp_farkas_exact requires 2 <= n <= 64, k=0, distance_mode='pure' and 2 <= d_target <= n",
            )]
        rows = lp_bounds.build_rows(3, n, d_target - 1)
    elif isinstance(profile, str) and profile in _STABILIZER_CASES:
        from certbounds.stabilizer import FiniteField

        q = stabilizer_case_q(profile)
        if (not _is_int(params.get("q")) or params["q"] != q
                or params.get("distance_mode") != ("pure" if k == 0 else "degenerate")):
            return [Diagnostic(display_path, "/parameters", "lp_parameters_invalid",
                               f"These stabilizer cases require q={q} and the universal distance mode")]
        try:
            FiniteField.from_field_spec(field_spec if isinstance(field_spec, dict) else {}, expected_q=q)
            builder = _STABILIZER_CASES[profile]
            if builder is binary_singleton_phase and proof.get("phase_sha256") != builder.CUTS_SHA256:
                raise ValueError("missing or incorrect phase certificate digest")
            cases, census = stabilizer_case_evidence(profile, n, k, d_target)
            if census is not None and proof.get("census_sha256") != census:
                raise ValueError("missing or incorrect finite census digest")
            if census is None and "census_sha256" in proof:
                raise ValueError("unexpected finite census digest")
        except ValueError as exc:
            return [Diagnostic(display_path, "/parameters", "lp_parameters_invalid", str(exc))]
    elif profile == lp_bounds.GENERAL_PROFILE:
        from certbounds.stabilizer import FiniteField

        q = params.get("q")
        if not _is_int(q) or not 2 <= q <= 64 or not is_prime_power(q):
            return [Diagnostic(
                display_path, "/parameters/q", "lp_parameters_invalid",
                f"{lp_bounds.GENERAL_PROFILE} requires prime-power integer 2 <= q <= 64, got {q!r}",
            )]
        try:
            FiniteField.from_field_spec(field_spec if isinstance(field_spec, dict) else {}, expected_q=q)
        except ValueError as exc:
            return [Diagnostic(
                display_path, "/field_spec", "lp_field_spec_invalid",
                f"{lp_bounds.GENERAL_PROFILE} requires valid canonical field_spec for q={q}: {exc}",
            )]
        if not _is_int(n) or not 1 <= n <= 64 or not _is_int(k) or not 0 <= k <= n:
            return [Diagnostic(
                display_path, "/parameters", "lp_parameters_invalid",
                f"{lp_bounds.GENERAL_PROFILE} requires integers 1 <= n <= 64 and 0 <= k <= n",
            )]
        expected_mode = "pure" if k == 0 else "degenerate"
        if params.get("distance_mode") != expected_mode:
            return [Diagnostic(
                display_path, "/parameters/distance_mode", "lp_parameters_invalid",
                f"{lp_bounds.GENERAL_PROFILE} with k={k} requires distance_mode={expected_mode!r}, "
                f"got {params.get('distance_mode')!r}",
            )]
        max_d_target = n - k + 1
        if not _is_int(d_target) or not 2 <= d_target <= max_d_target:
            return [Diagnostic(
                display_path, "/parameters/d_target", "lp_parameters_invalid",
                f"{lp_bounds.GENERAL_PROFILE} requires integer 2 <= d_target <= n - k + 1 = {max_d_target}, "
                f"got {d_target!r}",
            )]
        rows = lp_bounds.build_general_rows(q, n, k, d_target)
    else:
        return [Diagnostic(
            display_path, "/lp_farkas/encoding_profile", "lp_profile_unsupported",
            f"Unsupported lp_farkas encoding_profile={profile!r}",
        )]

    diagnostics: list[Diagnostic] = []
    expected_hash = binary_lp.cases_sha256(cases, profile) if cases is not None else lp_bounds.rows_sha256(rows)
    if proof.get("rows_sha256") != expected_hash:
        diagnostics.append(Diagnostic(
            display_path, "/lp_farkas/rows_sha256", "lp_rows_hash_mismatch",
            f"Regenerated rows SHA-256 {expected_hash} != rows_sha256 {proof.get('rows_sha256')!r}",
        ))
    vectors: list[list[int]] = []
    for label, pattern in (("y_eq", r"-?[0-9]+"), ("y_ub", r"[0-9]+")):
        vector = proof.get(label)
        if not isinstance(vector, list) or any(
            not isinstance(value, str) or re.fullmatch(pattern, value) is None
            for value in vector
        ):
            qualifier = "nonnegative " if label == "y_ub" else ""
            diagnostics.append(Diagnostic(
                display_path, f"/lp_farkas/{label}", "lp_farkas_invalid",
                f"{label} must be an array of {qualifier}decimal integer strings",
            ))
            return diagnostics
        try:
            vectors.append([int(value) for value in vector])
        except ValueError as exc:
            diagnostics.append(Diagnostic(
                display_path, f"/lp_farkas/{label}", "lp_farkas_invalid",
                f"Unable to parse {label} integer strings: {exc}",
            ))
            return diagnostics
    if cases is not None:
        valid, reason = binary_lp.verify_cases(cases, *vectors)
    else:
        valid, reason = lp_bounds.verify_farkas(rows, *vectors)
    if not valid:
        diagnostics.append(Diagnostic(display_path, "/lp_farkas", "lp_farkas_invalid", reason))
    return diagnostics


def validate_certificate_semantics(
    cert: dict[str, Any],
    display_path: str,
    cert_path: Path | None = None,
    expected_artifact_id: str | None = None,
    cert_roots: Sequence[Path] = (),
    repo_root: Path | None = None,
    require_certificates: bool = False,
) -> list[Diagnostic]:
    """Validate standalone semantic invariants of a *.cert.json artifact (spec §4.2)."""
    diagnostics: list[Diagnostic] = []

    try:
        actual_id = jcs_sha256(cert)
    except Exception as exc:  # pragma: no cover - rfc8785 errors on NaN/Inf
        diagnostics.append(
            Diagnostic(display_path, "/", "jcs_error", f"RFC 8785 JCS canonicalization failed: {exc}")
        )
        actual_id = None

    if actual_id is not None:
        actual_hex = actual_id[len(_SHA256_PREFIX) :]
        if expected_artifact_id is not None and actual_id != expected_artifact_id:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/",
                    "cert_jcs_sha256_mismatch",
                    f"RFC 8785 JCS SHA-256 {actual_id} does not match artifact_id {expected_artifact_id}",
                )
            )
        if cert_path is not None and cert_path.name.endswith(".cert.json"):
            stem = cert_path.name[: -len(".cert.json")]
            rparts = _rel_parts(cert_path, repo_root)
            under_certs = "certificates" in rparts
            if _HEX64_RE.fullmatch(stem) or under_certs:
                if stem != actual_hex:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            "/",
                            "cert_jcs_sha256_mismatch",
                            f"Certificate filename {stem!r} does not match RFC 8785 JCS SHA-256 {actual_hex}",
                        )
                    )
                if len(cert_path.parts) >= 3 and cert_path.parent.parent.name == "sha256":
                    if cert_path.parent.name != actual_hex[:2]:
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                "/",
                                "cert_shard_mismatch",
                                f"Certificate shard dir {cert_path.parent.name!r} does not match {actual_hex[:2]!r}",
                            )
                        )
                elif under_certs:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            "/",
                            "cert_shard_mismatch",
                            f"Certificate under certificates/ must reside at sha256/{actual_hex[:2]}/{actual_hex}.cert.json",
                        )
                    )

    params = cert.get("parameters", {})
    field_spec = cert.get("field_spec", {})
    q = params.get("q")
    n = params.get("n")
    k = params.get("k")
    distance_mode = params.get("distance_mode")
    p = field_spec.get("p")
    m = field_spec.get("m")
    modulus_poly = field_spec.get("modulus_poly")

    if _is_int(q) and not is_prime_power(q):
        diagnostics.append(
            Diagnostic(display_path, "/parameters/q", "invalid_prime_power", f"q={q} is not a prime power")
        )

    if _is_int(p) and _is_int(m) and _is_int(q):
        if not is_prime(p):
            diagnostics.append(
                Diagnostic(display_path, "/field_spec/p", "invalid_prime", f"p={p} is not prime")
            )
        elif p**m != q:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/field_spec",
                    "field_order_mismatch",
                    f"field_spec p^m = {p}^{m} = {p**m} does not equal parameters.q = {q}",
                )
            )
        if isinstance(modulus_poly, list):
            if len(modulus_poly) != m + 1:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/field_spec/modulus_poly",
                        "invalid_modulus_poly",
                        f"modulus_poly length {len(modulus_poly)} must equal m + 1 = {m + 1}",
                    )
                )
            elif modulus_poly[-1] != 1:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/field_spec/modulus_poly",
                        "invalid_modulus_poly",
                        "modulus_poly must be monic (leading coefficient 1)",
                    )
                )
            if any(not _is_int(c) or c < 0 or c >= p for c in modulus_poly):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/field_spec/modulus_poly",
                        "invalid_modulus_poly",
                        f"All modulus_poly coefficients must be integers in [0, {p - 1}]",
                    )
                )

    if _is_int(n) and _is_int(k):
        if not (0 <= k <= n):
            diagnostics.append(
                Diagnostic(display_path, "/parameters/k", "invalid_k_range", f"k={k} must satisfy 0 <= k <= n={n}")
            )
        else:
            max_d = n - k + 1
            for key in ("d_target", "d_upper_witness"):
                val = params.get(key)
                if _is_int(val) and not (1 <= val <= max_d):
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            json_pointer(["parameters", key]),
                            "invalid_distance_range",
                            f"{key}={val} must satisfy 1 <= d <= n - k + 1 = {max_d}",
                        )
                    )

    if cert.get("certificate_kind") == "lp_farkas_exact":
        diagnostics.extend(_validate_lp_farkas(cert, display_path))

    stabilizer = cert.get("stabilizer")
    if isinstance(stabilizer, dict) and _is_int(n) and _is_int(q):
        if "generators" in stabilizer and isinstance(stabilizer["generators"], list):
            for idx, row in enumerate(stabilizer["generators"]):
                if not isinstance(row, dict):
                    continue
                for part in ("x", "z"):
                    vec = row.get(part)
                    if isinstance(vec, list):
                        if len(vec) != n:
                            diagnostics.append(
                                Diagnostic(
                                    display_path,
                                    json_pointer(["stabilizer", "generators", idx, part]),
                                    "stabilizer_length_mismatch",
                                    f"Generator row {idx}.{part} length {len(vec)} != n={n}",
                                )
                            )
                        if any(not _is_int(v) or v < 0 or v >= q for v in vec):
                            diagnostics.append(
                                Diagnostic(
                                    display_path,
                                    json_pointer(["stabilizer", "generators", idx, part]),
                                    "stabilizer_entry_out_of_range",
                                    f"Generator row {idx}.{part} has value outside [0, q-1={q - 1}]",
                                )
                            )
        elif "hermitian_fq2_generators" in stabilizer and isinstance(
            stabilizer["hermitian_fq2_generators"], list
        ):
            q2 = q * q
            for idx, row in enumerate(stabilizer["hermitian_fq2_generators"]):
                if not isinstance(row, list):
                    continue
                if len(row) != n:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            json_pointer(["stabilizer", "hermitian_fq2_generators", idx]),
                            "stabilizer_length_mismatch",
                            f"Hermitian generator row {idx} length {len(row)} != n={n}",
                        )
                    )
                if any(not _is_int(v) or v < 0 or v >= q2 for v in row):
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            json_pointer(["stabilizer", "hermitian_fq2_generators", idx]),
                            "stabilizer_entry_out_of_range",
                            f"Hermitian generator row {idx} has value outside [0, q^2-1={q2 - 1}]",
                        )
                    )

    logical_witness = cert.get("logical_witness")
    if isinstance(logical_witness, dict) and _is_int(n) and _is_int(q):
        expected_w = logical_witness.get("expected_weight")
        d_upper_w = params.get("d_upper_witness")
        if _is_int(expected_w) and _is_int(d_upper_w) and expected_w != d_upper_w:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/logical_witness/expected_weight",
                    "witness_weight_mismatch",
                    f"logical_witness.expected_weight={expected_w} != parameters.d_upper_witness={d_upper_w}",
                )
            )
        vec = logical_witness.get("vector", {})
        x_vec = vec.get("x")
        z_vec = vec.get("z")
        if isinstance(x_vec, list) and isinstance(z_vec, list):
            if len(x_vec) != n or len(z_vec) != n:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/logical_witness/vector",
                        "witness_length_mismatch",
                        f"logical_witness vector lengths ({len(x_vec)}, {len(z_vec)}) must equal n={n}",
                    )
                )
            else:
                if any(not _is_int(v) or v < 0 or v >= q for v in x_vec + z_vec):
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            "/logical_witness/vector",
                            "witness_entry_out_of_range",
                            f"logical_witness entries must be in [0, q-1={q - 1}]",
                        )
                    )
                actual_w = sum(1 for xi, zi in zip(x_vec, z_vec) if xi != 0 or zi != 0)
                if _is_int(expected_w) and actual_w != expected_w:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            "/logical_witness/expected_weight",
                            "witness_weight_mismatch",
                            f"logical_witness actual weight {actual_w} != expected_weight {expected_w}",
                        )
                    )

    distance_unsat = cert.get("distance_unsat")
    if isinstance(distance_unsat, dict):
        diagnostics.extend(
            _check_referenced_lrat(
                distance_unsat.get("lrat_sha256"),
                cert_roots,
                display_path,
                "/distance_unsat/lrat_sha256",
                repo_root=repo_root,
                require_certificates=require_certificates,
                lrat_asset=distance_unsat.get("lrat_asset"),
                asset_pointer="/distance_unsat/lrat_asset",
            )
        )

    nonex = cert.get("nonexistence_unsat")
    if isinstance(nonex, dict) and _is_int(q) and _is_int(n):
        cf = nonex.get("code_family")
        if cf == "graph_state":
            if k != 0:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/nonexistence_unsat/code_family",
                        "graph_state_nonzero_k",
                        "nonexistence_unsat.code_family == 'graph_state' requires parameters.k == 0",
                    )
                )
            if distance_mode != "pure":
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/parameters/distance_mode",
                        "graph_state_requires_pure",
                        "nonexistence_unsat.code_family == 'graph_state' requires parameters.distance_mode == 'pure'",
                    )
                )
        diagnostics.extend(
            _check_referenced_lrat(
                nonex.get("cover_tautology_lrat_sha256"),
                cert_roots,
                display_path,
                "/nonexistence_unsat/cover_tautology_lrat_sha256",
                repo_root=repo_root,
                require_certificates=require_certificates,
            )
        )
        cases = nonex.get("cases", [])
        if isinstance(cases, list) and len(cases) == 1 and isinstance(cases[0], dict):
            if cases[0].get("fixed_entries"):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/nonexistence_unsat/cases/0/fixed_entries",
                        "nonempty_single_case_fixed_entries",
                        "Single-case class_nonexistence_lrat must have empty fixed_entries",
                    )
                )
        for c_idx, case in enumerate(cases if isinstance(cases, list) else []):
            if not isinstance(case, dict):
                continue
            diagnostics.extend(
                _check_referenced_lrat(
                    case.get("lrat_sha256"),
                    cert_roots,
                    display_path,
                    json_pointer(["nonexistence_unsat", "cases", c_idx, "lrat_sha256"]),
                    repo_root=repo_root,
                    require_certificates=require_certificates,
                    lrat_asset=case.get("lrat_asset"),
                    asset_pointer=json_pointer(["nonexistence_unsat", "cases", c_idx, "lrat_asset"]),
                )
            )
            for f_idx, fe in enumerate(case.get("fixed_entries", [])):
                if not isinstance(fe, dict):
                    continue
                ptr = json_pointer(["nonexistence_unsat", "cases", c_idx, "fixed_entries", f_idx])
                row = fe.get("row")
                col = fe.get("col")
                part = fe.get("part")
                val = fe.get("val")
                if _is_int(row) and row >= n:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            ptr + "/row",
                            "fixed_entry_row_out_of_range",
                            f"fixed_entries.row={row} must satisfy row < n={n}",
                        )
                    )
                if _is_int(col) and col >= n:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            ptr + "/col",
                            "fixed_entry_col_out_of_range",
                            f"fixed_entries.col={col} must satisfy col < n={n}",
                        )
                    )
                if cf == "fq2_hermitian" and part == "h":
                    if _is_int(val) and val >= q * q:
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                ptr + "/val",
                                "fixed_entry_val_out_of_range",
                                f"fixed_entries.val={val} must satisfy val < q^2={q * q} for fq2_hermitian part 'h'",
                            )
                        )
                else:
                    if part == "h":
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                ptr + "/part",
                                "fixed_entry_part_invalid",
                                f"fixed_entries.part='h' is only valid when code_family=='fq2_hermitian' (got {cf!r})",
                            )
                        )
                    if _is_int(val) and val >= q:
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                ptr + "/val",
                                "fixed_entry_val_out_of_range",
                                f"fixed_entries.val={val} must satisfy val < q={q} for part {part!r}",
                            )
                        )

    return diagnostics


CertValidationCache = dict[
    tuple[Path, str, bool], tuple[dict[str, Any] | None, tuple[Diagnostic, ...]]
]


def _load_and_validate_referenced_cert(
    artifact_id: str,
    bundle: SchemaBundle,
    cert_roots: Sequence[Path],
    display_path: str,
    pointer: str,
    *,
    repo_root: Path | None = None,
    require_certificates: bool = False,
    cert_cache: CertValidationCache | None = None,
) -> tuple[dict[str, Any] | None, list[Diagnostic]]:
    cert_path = resolve_artifact_path(artifact_id, ".cert.json", cert_roots)
    if cert_path is None:
        if require_certificates:
            return None, [
                Diagnostic(
                    display_path,
                    pointer,
                    "missing_certificate",
                    f"Referenced certificate artifact {artifact_id} not found under certificates/",
                )
            ]
        return None, []

    cache_key = (
        cert_path.resolve(),
        artifact_id,
        require_certificates,
        tuple(p.resolve() for p in cert_roots),
    )
    if cert_cache is not None and cache_key in cert_cache:
        cached_data, cached_diags = cert_cache[cache_key]
        return cached_data, list(cached_diags)

    schema_name, cert_data, diags = validate_structured_file(
        cert_path, bundle, display_path=str(cert_path), repo_root=repo_root
    )
    if schema_name != "certificate" or cert_data is None:
        if cert_cache is not None:
            cert_cache[cache_key] = (None, tuple(diags))
        return None, diags

    sem_diags = validate_certificate_semantics(
        cert_data,
        display_path=str(cert_path),
        cert_path=cert_path,
        expected_artifact_id=artifact_id,
        cert_roots=cert_roots,
        repo_root=repo_root,
        require_certificates=require_certificates,
    )
    all_diags = diags + sem_diags
    if cert_cache is not None:
        cert_cache[cache_key] = (cert_data, tuple(all_diags))
    return cert_data, all_diags


def _check_verification_id_binding(
    verification_id: Any,
    cert_ptr: Mapping[str, Any],
    display_path: str,
    entry_ptr: str,
) -> list[Diagnostic]:
    cert_kind = cert_ptr.get("certificate_kind")
    if cert_kind in {"stabilizer_and_lrat", "stabilizer_cut_rank", "stabilizer_and_logical_cap", "class_nonexistence_lrat", "lp_farkas_exact"} or (
        cert_kind == "reproducible_run" and isinstance(cert_ptr.get("artifact_id"), str)
    ):
        art_id = cert_ptr.get("artifact_id")
        if isinstance(art_id, str) and verification_id != art_id:
            return [
                Diagnostic(
                    display_path,
                    entry_ptr + "/verification_id",
                    "verification_id_mismatch",
                    f"verification_id={verification_id!r} must equal certificate.artifact_id={art_id!r}",
                )
            ]
    elif cert_kind in {"lean_theorem", "closed_form_bound"}:
        lean_decl = cert_ptr.get("lean_decl")
        expected_vid = f"lean:{lean_decl}" if isinstance(lean_decl, str) else None
        if expected_vid is not None and verification_id != expected_vid:
            return [
                Diagnostic(
                    display_path,
                    entry_ptr + "/verification_id",
                    "verification_id_mismatch",
                    f"verification_id={verification_id!r} must equal {expected_vid!r}",
                )
            ]
    elif cert_kind == "cell_registry_discharge":
        discharged = cert_ptr.get("discharged_cells")
        if isinstance(discharged, list):
            expected_vid = cell_discharge_verification_id(discharged)
            if verification_id != expected_vid:
                return [
                    Diagnostic(
                        display_path,
                        entry_ptr + "/verification_id",
                        "verification_id_mismatch",
                        f"verification_id={verification_id!r} must equal {expected_vid!r}",
                    )
                ]
    return []


def _check_closed_form_and_l3_gate(
    *,
    cert_ptr: Mapping[str, Any],
    scope: Mapping[str, Any],
    bound_value: Any,
    direction: str | None,
    q: Any,
    n: Any,
    k: Any,
    display_path: str,
    entry_ptr: str,
    value_ptr: str,
    require_certificates: bool,
    active_lower_value: Any = None,
) -> list[Diagnostic]:
    diagnostics: list[Diagnostic] = []
    cert_kind = cert_ptr.get("certificate_kind")

    if cert_kind == "closed_form_bound":
        if direction != "upper":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    entry_ptr + "/certificate/certificate_kind",
                    "closed_form_direction_mismatch",
                    "closed_form_bound can only certify an upper bound (d_upper)",
                )
            )
        formula = cert_ptr.get("bound_formula")
        if formula == "quantum_hamming" and scope.get("distance_mode") != "pure":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    entry_ptr + "/scope/distance_mode",
                    "quantum_hamming_requires_pure",
                    "closed_form_bound with bound_formula='quantum_hamming' requires scope.distance_mode == 'pure'",
                )
            )
        if (
            isinstance(formula, str)
            and _is_int(q)
            and _is_int(n)
            and _is_int(k)
            and q >= 2
            and n >= 1
            and 0 <= k <= n
            and _is_int(bound_value)
        ):
            expected = compute_closed_form_upper_bound(formula, q, n, k)
            if expected is not None and bound_value != expected:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        value_ptr,
                        "closed_form_bound_mismatch",
                        f"{formula} ceiling for (q={q}, n={n}, k={k}) is {expected}, got {bound_value}",
                    )
                )

    if require_certificates and cert_kind in {"lean_theorem", "closed_form_bound"}:
        # L3 passes only through the Lean declaration comparator (lean_l3); anything it
        # does not cover, or any obligation missing from a valid comparator report, fails closed.
        try:
            obligation = lean_l3.l3_obligation(
                cert_ptr=cert_ptr,
                scope=scope,
                bound_value=bound_value,
                direction=direction,
                q=q,
                n=n,
                k=k,
                superseded=entry_ptr.startswith("/history/"),
                active_lower_value=active_lower_value if direction == "lower" else None,
            )
        except lean_l3.L3Unsupported as exc:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    entry_ptr + "/certificate/certificate_kind",
                    "l3_lean_verifier_unimplemented",
                    f"L3 certificate_kind={cert_kind!r} fails closed under --require-certificates: {exc}",
                )
            )
        else:
            report, problems = lean_l3.load_report_from_env()
            if report is None:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        entry_ptr + "/certificate/lean_decl",
                        "l3_comparator_report_missing",
                        "L3 bound fails closed without a valid Lean comparator report: " + "; ".join(problems),
                    )
                )
            elif not lean_l3.report_accepts(report, obligation):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        entry_ptr + "/certificate/lean_decl",
                        "l3_comparator_not_passed",
                        f"Lean comparator report has no passing entry for {obligation['lean_decl']} : {obligation['statement']}",
                    )
                )

    return diagnostics


def _check_codetables_url_for_cell(
    ct_url: Any,
    *,
    q: int,
    n: int,
    k: int,
    display_path: str,
    ptr: str,
) -> list[Diagnostic]:
    if not isinstance(ct_url, str):
        return []
    parsed = urlsplit(ct_url)
    if "qecc.php" not in parsed.path.lower():
        return []
    qs = parse_qs(parsed.query, keep_blank_values=True)
    expected_q = str(q * q)
    expected_n = str(n)
    expected_k = str(k)
    if (
        parsed.path != "/QECC.php"
        or qs.get("q") != [expected_q]
        or qs.get("n") != [expected_n]
        or qs.get("k") != [expected_k]
    ):
        return [
            Diagnostic(
                display_path,
                ptr,
                "codetables_url_param_mismatch",
                f"codetables_url {ct_url!r} for [[{n}, {k}]]_{q} must target "
                f"https://www.codetables.de/QECC.php?q={expected_q}&n={expected_n}&k={expected_k}",
            )
        ]
    return []


def _check_scope_vs_cert(
    entry_scope: dict[str, Any],
    cert: dict[str, Any],
    record_params: dict[str, Any] | None,
    expected_kind: str,
    display_path: str,
    entry_ptr: str,
) -> list[Diagnostic]:
    diagnostics: list[Diagnostic] = []
    cert_kind = cert.get("certificate_kind")
    if cert_kind != expected_kind:
        diagnostics.append(
            Diagnostic(
                display_path,
                entry_ptr + "/certificate/certificate_kind",
                "cert_kind_mismatch",
                f"Entry certificate_kind {expected_kind!r} does not match certificate file {cert_kind!r}",
            )
        )

    cert_params = cert.get("parameters", {})
    if record_params is not None:
        for key in ("q", "n", "k"):
            if cert_params.get(key) != record_params.get(key):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        entry_ptr + "/certificate/artifact_id",
                        "cert_param_mismatch",
                        f"Certificate parameters.{key}={cert_params.get(key)!r} != record parameters.{key}={record_params.get(key)!r}",
                    )
                )

    if cert_params.get("distance_mode") != entry_scope.get("distance_mode"):
        diagnostics.append(
            Diagnostic(
                display_path,
                entry_ptr + "/scope/distance_mode",
                "cert_distance_mode_mismatch",
                f"Certificate distance_mode={cert_params.get('distance_mode')!r} != entry scope.distance_mode={entry_scope.get('distance_mode')!r}",
            )
        )

    code_family = entry_scope.get("code_family")
    stabilizer = cert.get("stabilizer")
    if isinstance(stabilizer, dict) and isinstance(code_family, str):
        linearity = stabilizer.get("linearity")
        allowed = ALLOWED_LINEARITIES_FOR_FAMILY.get(code_family, frozenset())
        if linearity not in allowed:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    entry_ptr + "/scope/code_family",
                    "family_linearity_mismatch",
                    f"scope.code_family={code_family!r} is incompatible with stabilizer.linearity={linearity!r}",
                )
            )
        if code_family == "graph_state" and cert_params.get("k") != 0:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    entry_ptr + "/scope/code_family",
                    "graph_state_nonzero_k",
                    "scope.code_family='graph_state' requires k == 0",
                )
            )

    if cert_kind == "lp_farkas_exact":
        lp_profile = (cert.get("lp_farkas") or {}).get("encoding_profile")
        if isinstance(lp_profile, str) and lp_profile in _STABILIZER_CASES:
            required = "fq_linear_stabilizer" if lp_profile == ququart_linear.PROFILE else "additive_stabilizer"
            if code_family != required or entry_scope.get("subfamily") is not None:
                diagnostics.append(Diagnostic(
                    display_path, entry_ptr + "/scope/code_family", "nonexistence_family_mismatch",
                    f"These cases certify only {required}",
                ))
        elif lp_profile == lp_bounds.GENERAL_PROFILE:
            if code_family not in FAMILY_ANCESTORS:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        entry_ptr + "/scope/code_family",
                        "nonexistence_family_mismatch",
                        f"{lp_bounds.GENERAL_PROFILE} requires a valid scope.code_family, got {code_family!r}",
                    )
                )
            elif code_family == "graph_state" and cert_params.get("k") != 0:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        entry_ptr + "/scope/code_family",
                        "graph_state_nonzero_k",
                        "scope.code_family='graph_state' requires k == 0",
                    )
                )
        elif code_family not in {"additive_stabilizer", "graph_state"}:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    entry_ptr + "/scope/code_family",
                    "nonexistence_family_mismatch",
                    "lp_farkas_exact selfdual profile requires scope.code_family in {'additive_stabilizer', 'graph_state'}",
                )
            )

    nonex = cert.get("nonexistence_unsat")
    if isinstance(nonex, dict) and isinstance(code_family, str):
        if nonex.get("code_family") != code_family:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    entry_ptr + "/scope/code_family",
                    "nonexistence_family_mismatch",
                    f"Certificate nonexistence_unsat.code_family={nonex.get('code_family')!r} != entry scope.code_family={code_family!r}",
                )
            )

    return diagnostics


def _check_propagation_upper_degenerate(
    entry: dict[str, Any], display_path: str, entry_ptr: str
) -> list[Diagnostic]:
    cert_ptr = entry.get("certificate", {})
    if cert_ptr.get("certificate_kind") == "propagation_step":
        prop = cert_ptr.get("propagation", {})
        if prop.get("direction") == "upper":
            mode = entry.get("scope", {}).get("distance_mode")
            if mode != "degenerate":
                return [
                    Diagnostic(
                        display_path,
                        entry_ptr + "/scope/distance_mode",
                        "r3_04_upper_propagation_not_degenerate",
                        f"Upper-direction propagation_step requires scope.distance_mode == 'degenerate', got {mode!r}",
                    )
                ]
    return []


def validate_cell_semantics(
    cell: dict[str, Any],
    display_path: str,
    bundle: SchemaBundle,
    cert_roots: Sequence[Path] = (),
    file_path: Path | None = None,
    repo_root: Path | None = None,
    require_certificates: bool = False,
    cert_cache: CertValidationCache | None = None,
) -> list[Diagnostic]:
    """Validate spec §4.2 cross-file semantics on a cell record."""
    diagnostics: list[Diagnostic] = []
    params = cell.get("parameters", {})
    q = params.get("q")
    n = params.get("n")
    k = params.get("k")
    default_family = cell.get("default_family")

    if _is_int(q) and not is_prime_power(q):
        diagnostics.append(
            Diagnostic(display_path, "/parameters/q", "invalid_prime_power", f"q={q} is not a prime power")
        )

    max_d: int | None = None
    if _is_int(n) and _is_int(k):
        if not (0 <= k <= n):
            diagnostics.append(
                Diagnostic(display_path, "/parameters/k", "invalid_k_range", f"k={k} must satisfy 0 <= k <= n={n}")
            )
        else:
            max_d = n - k + 1
        if _is_int(q):
            expected_id = f"q{q}-n{n}-k{k}"
            if cell.get("cell_id") != expected_id:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/cell_id",
                        "cell_id_mismatch",
                        f"cell_id={cell.get('cell_id')!r} does not match parameters ({expected_id!r})",
                    )
                )
            if file_path is not None:
                rparts = _rel_parts(file_path, repo_root)
                is_canonical_cells_dir = (
                    (len(rparts) >= 4 and rparts[0] == "cells")
                    or (len(rparts) >= 5 and rparts[0] == "examples" and rparts[1] == "cells")
                )
                if is_canonical_cells_dir:
                    expected_suffix = (f"q={q:02d}", f"n={n:04d}", f"k={k:04d}.yaml")
                    if rparts[-3:] != expected_suffix:
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                "/",
                                "cell_path_mismatch",
                                f"Cell path suffix {'/'.join(rparts[-3:])} does not match {'/'.join(expected_suffix)}",
                            )
                        )

    def _check_d_range(val: Any, ptr: str) -> None:
        if max_d is not None and _is_int(val):
            if not (1 <= val <= max_d):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr,
                        "invalid_distance_range",
                        f"Distance value {val} must satisfy 1 <= d <= n - k + 1 = {max_d}",
                    )
                )

    claimed = cell.get("claimed") or {}
    for side in ("d_lower", "d_upper"):
        if side in claimed and isinstance(claimed[side], dict):
            side_entry = claimed[side]
            _check_d_range(side_entry.get("value"), f"/claimed/{side}/value")
            if _is_int(q) and _is_int(n) and _is_int(k):
                for s_idx, src in enumerate(side_entry.get("sources", [])):
                    if isinstance(src, dict) and "codetables_url" in src:
                        diagnostics.extend(
                            _check_codetables_url_for_cell(
                                src.get("codetables_url"),
                                q=q,
                                n=n,
                                k=k,
                                display_path=display_path,
                                ptr=json_pointer(["claimed", side, "sources", s_idx, "codetables_url"]),
                            )
                        )

    if isinstance(claimed.get("d_upper"), dict) and isinstance(claimed["d_upper"].get("scope"), dict):
        cl_up_fam = claimed["d_upper"]["scope"].get("code_family")
        if default_family == "additive_stabilizer" and cl_up_fam not in {"general_quantum", "additive_stabilizer"}:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/claimed/d_upper/scope/code_family",
                    "claimed_upper_scope_mismatch",
                    f"claimed.d_upper.scope.code_family={cl_up_fam!r} does not cover default_family='additive_stabilizer'",
                )
            )
        elif default_family == "general_quantum" and cl_up_fam != "general_quantum":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/claimed/d_upper/scope/code_family",
                    "claimed_upper_scope_mismatch",
                    f"claimed.d_upper.scope.code_family={cl_up_fam!r} does not cover default_family='general_quantum'",
                )
            )

    certified_blk = cell.get("certified")
    if isinstance(certified_blk, dict) and isinstance(certified_blk.get("d_upper"), dict) \
            and isinstance(certified_blk["d_upper"].get("scope"), dict):
        ce_up_fam = certified_blk["d_upper"]["scope"].get("code_family")
        if default_family == "additive_stabilizer" and ce_up_fam not in {"general_quantum", "additive_stabilizer"}:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/certified/d_upper/scope/code_family",
                    "certified_upper_scope_mismatch",
                    f"certified.d_upper.scope.code_family={ce_up_fam!r} does not cover "
                    "default_family='additive_stabilizer'; narrow-family (e.g. F_q-linear or Hermitian) "
                    "upper bounds belong in subfamily_bounds",
                )
            )
        elif default_family == "general_quantum" and ce_up_fam != "general_quantum":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/certified/d_upper/scope/code_family",
                    "certified_upper_scope_mismatch",
                    f"certified.d_upper.scope.code_family={ce_up_fam!r} does not cover default_family='general_quantum'",
                )
            )

    if _is_int(q) and _is_int(n) and _is_int(k):
        for d_idx, disp in enumerate(cell.get("disputes", [])):
            if isinstance(disp, dict) and isinstance(disp.get("author_response"), dict):
                err_src = disp["author_response"].get("erratum_source")
                if isinstance(err_src, dict) and "codetables_url" in err_src:
                    diagnostics.extend(
                        _check_codetables_url_for_cell(
                            err_src.get("codetables_url"),
                            q=q,
                            n=n,
                            k=k,
                            display_path=display_path,
                            ptr=json_pointer(["disputes", d_idx, "author_response", "erratum_source", "codetables_url"]),
                        )
                    )

    certified = cell.get("certified") or {}
    for side in ("d_lower", "d_upper"):
        if side in certified and isinstance(certified[side], dict):
            _check_d_range(certified[side].get("value"), f"/certified/{side}/value")
    if "d_lower" in certified and "d_upper" in certified:
        dl = certified["d_lower"].get("value")
        du = certified["d_upper"].get("value")
        if _is_int(dl) and _is_int(du) and dl > du:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/certified",
                    "bound_inversion",
                    f"certified.d_lower ({dl}) > certified.d_upper ({du})",
                )
            )

    # Active bounds across certified and subfamily_bounds for comparable cross-scope inversion check
    active_lowers: list[tuple[int, str, str | None, str | None, str, bool]] = []
    active_uppers: list[tuple[int, str, str | None, str | None, str, bool]] = []
    if isinstance(certified.get("d_lower"), dict):
        b = certified["d_lower"]
        sc = b.get("scope", {})
        if _is_int(b.get("value")) and isinstance(sc.get("code_family"), str):
            active_lowers.append(
                (b["value"], sc["code_family"], sc.get("subfamily"), sc.get("distance_mode"), "/certified/d_lower", True)
            )
    if isinstance(certified.get("d_upper"), dict):
        b = certified["d_upper"]
        sc = b.get("scope", {})
        if _is_int(b.get("value")) and isinstance(sc.get("code_family"), str):
            active_uppers.append(
                (b["value"], sc["code_family"], sc.get("subfamily"), sc.get("distance_mode"), "/certified/d_upper", True)
            )

    for idx, entry in enumerate(cell.get("subfamily_bounds", [])):
        if not isinstance(entry, dict):
            continue
        bound = entry.get("bound", {})
        val = bound.get("value")
        ptr = json_pointer(["subfamily_bounds", idx, "bound"])
        _check_d_range(val, ptr + "/value")
        sc = bound.get("scope", {})
        if _is_int(val) and isinstance(sc.get("code_family"), str):
            if entry.get("direction") == "lower":
                active_lowers.append(
                    (val, sc["code_family"], sc.get("subfamily"), sc.get("distance_mode"), ptr, False)
                )
            elif entry.get("direction") == "upper":
                active_uppers.append(
                    (val, sc["code_family"], sc.get("subfamily"), sc.get("distance_mode"), ptr, False)
                )

    reported_inversions: set[tuple[str, str]] = set()
    for val_lo, fam_lo, sub_lo, mode_lo, ptr_lo, is_top_lo in active_lowers:
        for val_hi, fam_hi, sub_hi, mode_hi, ptr_hi, is_top_hi in active_uppers:
            if is_top_lo and is_top_hi:
                continue  # Already checked as /certified bound_inversion
            if not is_subfamily_of(fam_lo, fam_hi):
                continue
            if sub_hi is not None and sub_lo != sub_hi:
                continue
            if mode_hi != "degenerate" and mode_lo != "pure":
                continue
            if val_lo > val_hi and (ptr_lo, ptr_hi) not in reported_inversions:
                reported_inversions.add((ptr_lo, ptr_hi))
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/subfamily_bounds",
                        "subfamily_bound_inversion",
                        f"Cross-scope bound inversion: lower {ptr_lo} ({val_lo}, {fam_lo}/{sub_lo}/{mode_lo}) "
                        f"> upper {ptr_hi} ({val_hi}, {fam_hi}/{sub_hi}/{mode_hi})",
                    )
                )

    for idx, entry in enumerate(cell.get("history", [])):
        if isinstance(entry, dict) and isinstance(entry.get("bound"), dict):
            _check_d_range(
                entry["bound"].get("value"),
                json_pointer(["history", idx, "bound", "value"]),
            )

    # Check all certified bound entries (certificate cross-file checks + R3-04 + S1-03)
    bound_entries: list[tuple[str, str, dict[str, Any]]] = []
    if isinstance(certified.get("d_lower"), dict):
        bound_entries.append(("lower", "/certified/d_lower", certified["d_lower"]))
    if isinstance(certified.get("d_upper"), dict):
        bound_entries.append(("upper", "/certified/d_upper", certified["d_upper"]))
    for idx, entry in enumerate(cell.get("subfamily_bounds", [])):
        if isinstance(entry, dict) and isinstance(entry.get("bound"), dict):
            bound_entries.append(
                (str(entry.get("direction", "")), json_pointer(["subfamily_bounds", idx, "bound"]), entry["bound"])
            )
    for idx, entry in enumerate(cell.get("history", [])):
        if isinstance(entry, dict) and isinstance(entry.get("bound"), dict):
            bound_entries.append(
                (str(entry.get("direction", "")), json_pointer(["history", idx, "bound"]), entry["bound"])
            )

    active_replay_lower = lean_l3.regenerated_replay_lower_value(cell)
    for direction, entry_ptr, bound in bound_entries:
        diagnostics.extend(_check_propagation_upper_degenerate(bound, display_path, entry_ptr))
        cert_ptr = bound.get("certificate", {})
        if isinstance(cert_ptr, Mapping):
            diagnostics.extend(
                _check_verification_id_binding(
                    bound.get("verification_id"), cert_ptr, display_path, entry_ptr
                )
            )
            diagnostics.extend(
                _check_closed_form_and_l3_gate(
                    cert_ptr=cert_ptr,
                    scope=bound.get("scope", {}) if isinstance(bound.get("scope"), Mapping) else {},
                    bound_value=bound.get("value"),
                    direction=direction,
                    q=q,
                    n=n,
                    k=k,
                    display_path=display_path,
                    entry_ptr=entry_ptr,
                    value_ptr=entry_ptr + "/value",
                    require_certificates=require_certificates,
                    active_lower_value=active_replay_lower,
                )
            )
        cert_kind = cert_ptr.get("certificate_kind")
        if bound.get("trust_level") == "L3" and cert_kind == "propagation_step":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    entry_ptr + "/certificate/certificate_kind",
                    "l3_propagation_step_not_allowed",
                    "L3 cell bounds cannot use propagation_step certificates. Use a Lean-backed certificate.",
                )
            )
        if cert_kind == "stabilizer_cut_rank" and (
            direction != "lower" or bound.get("trust_level") != "L2"
            or (bound.get("scope", {}).get("distance_mode") != "pure" and not (
                params.get("q") == 2 and _is_int(params.get("k")) and params["k"] > 0
                and bound.get("scope", {}).get("distance_mode") == "degenerate"
            ))
            or bound.get("scope", {}).get("subfamily") is not None
        ):
            diagnostics.append(Diagnostic(
                display_path, entry_ptr + "/certificate/certificate_kind", "cut_rank_scope",
                "Cut rank requires an L2 cell lower bound without a named subfamily. Only binary positive-k checks support degenerate distance.",
            ))
        if cert_kind == "lp_farkas_exact" and direction != "upper":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    entry_ptr + "/certificate/certificate_kind",
                    "lp_bound_direction_mismatch",
                    "lp_farkas_exact can only certify an upper bound (d_upper)",
                )
            )
        lrat_id = cert_ptr.get("lrat_sha256")
        artifact_id = cert_ptr.get("artifact_id")
        cert_data = None
        if isinstance(artifact_id, str) and isinstance(cert_kind, str):
            cert_data, cert_diags = _load_and_validate_referenced_cert(
                artifact_id,
                bundle,
                cert_roots,
                display_path,
                entry_ptr + "/certificate/artifact_id",
                repo_root=repo_root,
                require_certificates=require_certificates,
                cert_cache=cert_cache,
            )
            diagnostics.extend(cert_diags)
            if cert_data is not None:
                diagnostics.extend(
                    _check_scope_vs_cert(
                        bound.get("scope", {}),
                        cert_data,
                        params,
                        cert_kind,
                        display_path,
                        entry_ptr,
                    )
                )
                cert_params = cert_data.get("parameters", {})
                val = bound.get("value")
                if cert_kind in {"stabilizer_and_lrat", "stabilizer_cut_rank"}:
                    if val != cert_params.get("d_target"):
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                entry_ptr + "/value",
                                "d_lower_target_mismatch",
                                f"Cell d_lower={val} != certificate d_target={cert_params.get('d_target')}",
                            )
                        )
                    cert_lrat = cert_data.get("distance_unsat", {}).get("lrat_sha256")
                    if cert_kind == "stabilizer_and_lrat" and lrat_id != cert_lrat:
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                entry_ptr + "/certificate/lrat_sha256",
                                "lrat_pointer_mismatch",
                                f"Pointer lrat_sha256={lrat_id!r} != certificate distance_unsat.lrat_sha256={cert_lrat!r}",
                            )
                        )
                elif cert_kind in {"class_nonexistence_lrat", "lp_farkas_exact"}:
                    d_target = cert_params.get("d_target")
                    if _is_int(d_target) and val != d_target - 1:
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                entry_ptr + "/value",
                                "d_upper_target_mismatch",
                                f"Cell d_upper={val} != certificate d_target - 1 = {d_target - 1}",
                            )
                        )

        diagnostics.extend(
            _check_referenced_lrat(
                lrat_id,
                cert_roots,
                display_path,
                entry_ptr + "/certificate/lrat_sha256",
                repo_root=repo_root,
                require_certificates=require_certificates,
                lrat_asset=(
                    (cert_data or {}).get("distance_unsat", {}).get("lrat_asset")
                    if isinstance(cert_data, dict)
                    else None
                ),
                asset_pointer="/distance_unsat/lrat_asset",
            )
        )

    return diagnostics


def _check_verification_scope_compatibility(
    declared_scope: dict[str, Any],
    ver_scope: dict[str, Any],
    cert_kind: str,
    cert_ptr: dict[str, Any],
    claim_kind: str,
    params: dict[str, Any] | None,
    display_path: str,
    ver_ptr: str,
) -> list[Diagnostic]:
    """Check that a verification entry's scope is sound for claim.statement.declared_scope."""
    diagnostics: list[Diagnostic] = []
    d_fam = declared_scope.get("code_family")
    v_fam = ver_scope.get("code_family")
    d_mode = declared_scope.get("distance_mode")
    v_mode = ver_scope.get("distance_mode")
    d_sub = declared_scope.get("subfamily")
    v_sub = ver_scope.get("subfamily")

    if not isinstance(d_fam, str) or not isinstance(v_fam, str):
        return diagnostics

    prop_dir = cert_ptr.get("propagation", {}).get("direction") if cert_kind == "propagation_step" else None
    has_d_lower = isinstance(params, dict) and "d_lower" in params
    has_d_upper = isinstance(params, dict) and "d_upper" in params

    def _require_covariant(label_prefix: str) -> None:
        if not is_subfamily_of(v_fam, d_fam):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ver_ptr + "/scope/code_family",
                    "scope_family_incompatible",
                    f"{label_prefix} family {v_fam!r} is not contained in declared_scope {d_fam!r}",
                )
            )
        if d_mode == "pure" and v_mode != "pure":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ver_ptr + "/scope/distance_mode",
                    "scope_distance_mode_incompatible",
                    f"{label_prefix} with distance_mode='degenerate' cannot satisfy declared_scope distance_mode='pure'",
                )
            )

    def _require_contravariant(label_prefix: str) -> None:
        if not is_subfamily_of(d_fam, v_fam):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ver_ptr + "/scope/code_family",
                    "scope_family_incompatible",
                    f"{label_prefix} family {v_fam!r} does not cover declared_scope {d_fam!r}",
                )
            )
        if d_mode == "degenerate" and v_mode != "degenerate":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ver_ptr + "/scope/distance_mode",
                    "scope_distance_mode_incompatible",
                    f"{label_prefix} with distance_mode='pure' cannot cap declared_scope distance_mode='degenerate'",
                )
            )
        if v_sub is not None and v_sub != d_sub:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ver_ptr + "/scope/subfamily",
                    "scope_subfamily_incompatible",
                    f"{label_prefix} restricted to subfamily {v_sub!r} does not cover declared_scope subfamily {d_sub!r}",
                )
            )

    is_lower_cert = cert_kind == "stabilizer_and_lrat" or (
        cert_kind == "propagation_step" and prop_dir == "lower"
    )
    is_upper_universal = cert_kind in {"class_nonexistence_lrat", "lp_farkas_exact", "closed_form_bound"} or (
        cert_kind == "propagation_step" and prop_dir == "upper"
    )

    if is_lower_cert:
        _require_covariant("Constructive verification")
    elif is_upper_universal:
        _require_contravariant("Nonexistence/upper verification")
    elif cert_kind == "stabilizer_and_logical_cap":
        if not is_subfamily_of(v_fam, d_fam):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ver_ptr + "/scope/code_family",
                    "scope_family_incompatible",
                    f"Logical cap verification family {v_fam!r} is not contained in declared_scope {d_fam!r}",
                )
            )
        if d_mode == "degenerate" and v_mode != "degenerate":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ver_ptr + "/scope/distance_mode",
                    "scope_distance_mode_incompatible",
                    "Logical cap with distance_mode='pure' cannot bound declared_scope distance_mode='degenerate'",
                )
            )
    elif cert_kind in {"lean_theorem", "reproducible_run"}:
        prefix = "Theorem verification" if cert_kind == "lean_theorem" else "Reproducible-run verification"
        if claim_kind == "code_construction" or (
            claim_kind in {"code_distance_bound", "family_classification"} and has_d_lower and not has_d_upper
        ):
            _require_covariant(prefix)
        elif (
            claim_kind in {"nonexistence_bound", "general_bound_theorem"}
            or (claim_kind == "family_classification" and not (has_d_lower and has_d_upper))
            or (claim_kind == "code_distance_bound" and has_d_upper and not has_d_lower)
        ):
            _require_contravariant(prefix)
        else:
            if v_mode != d_mode:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ver_ptr + "/scope/distance_mode",
                        "scope_distance_mode_incompatible",
                        f"{prefix} distance_mode={v_mode!r} must match declared_scope distance_mode={d_mode!r} on two-sided {claim_kind!r}",
                    )
                )
            if cert_kind == "reproducible_run":
                if not is_subfamily_of(v_fam, d_fam):
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            ver_ptr + "/scope/code_family",
                            "scope_family_incompatible",
                            f"{prefix} family {v_fam!r} is not contained in declared_scope {d_fam!r}",
                        )
                    )
            else:
                if not (is_subfamily_of(v_fam, d_fam) or is_subfamily_of(d_fam, v_fam)):
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            ver_ptr + "/scope/code_family",
                            "scope_family_incompatible",
                            f"{prefix} family {v_fam!r} is incomparable with declared_scope {d_fam!r}",
                        )
                    )
    elif cert_kind == "cell_registry_discharge":
        if v_fam != d_fam:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ver_ptr + "/scope/code_family",
                    "scope_family_incompatible",
                    f"cell_registry_discharge scope.code_family={v_fam!r} must equal declared_scope {d_fam!r}",
                )
            )
        if v_mode != d_mode:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ver_ptr + "/scope/distance_mode",
                    "scope_distance_mode_incompatible",
                    f"cell_registry_discharge scope.distance_mode={v_mode!r} must equal declared_scope {d_mode!r}",
                )
            )
        if v_sub != d_sub:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ver_ptr + "/scope/subfamily",
                    "scope_subfamily_incompatible",
                    f"cell_registry_discharge scope.subfamily={v_sub!r} must equal declared_scope {d_sub!r}",
                )
            )

    return diagnostics


def _discover_claim_cells_dirs(file_path: Path | None, repo_root: Path | None) -> list[Path]:
    """Locate sibling or repository cells/ directory for validating claim propagation_step entries."""
    candidates: list[Path] = []
    if file_path is not None:
        resolved = file_path.resolve()
        for parent in resolved.parents:
            if parent.name == "claims":
                sibling = parent.parent / "cells"
                if sibling.is_dir() and sibling not in candidates:
                    candidates.append(sibling)
                break
            if repo_root is not None and parent == repo_root.resolve():
                break
    if repo_root is not None:
        root_cells = repo_root / "cells"
        if root_cells.is_dir() and root_cells not in candidates:
            candidates.append(root_cells)
    return candidates


def _validate_claim_propagation_entry(
    ver: Mapping[str, Any],
    *,
    ver_ptr: str,
    params: dict[str, Any] | None,
    cells: Mapping[str, tuple[str, dict[str, Any]]] | None,
    enforce_parent_lookup: bool,
    display_path: str,
) -> list[Diagnostic]:
    from certbounds.propagation import (
        _iter_active_certified_bounds,
        validate_single_propagation_step,
    )

    diagnostics: list[Diagnostic] = []
    cert = ver.get("certificate", {})
    prop = cert.get("propagation") if isinstance(cert, Mapping) else None
    if not isinstance(prop, Mapping):
        return [
            Diagnostic(
                display_path,
                ver_ptr + "/certificate/propagation",
                "missing_propagation_spec",
                "propagation_step is missing propagation specification object",
            )
        ]

    rule = prop.get("rule")
    direction = prop.get("direction")
    parent_id = prop.get("parent_cell_id")
    if direction not in {"lower", "upper"}:
        return [
            Diagnostic(
                display_path,
                ver_ptr + "/certificate/propagation/direction",
                "propagation_direction_mismatch",
                f"Unsupported propagation direction {direction!r}",
            )
        ]
    if not isinstance(params, dict):
        return [
            Diagnostic(
                display_path,
                ver_ptr + "/certificate/propagation",
                "invalid_propagation_step",
                "propagation_step on a claim requires statement.parameters (q, n, k, d_lower/d_upper)",
            )
        ]

    q, n, k = params.get("q"), params.get("n"), params.get("k")
    val_key = "d_lower" if direction == "lower" else "d_upper"
    d_val = params.get(val_key)
    if not _is_int(d_val):
        return [
            Diagnostic(
                display_path,
                ver_ptr + "/certificate/propagation/direction",
                "propagation_direction_mismatch",
                f"propagation_step direction={direction!r} requires statement.parameters.{val_key}",
            )
        ]

    if _is_int(q) and _is_int(n) and _is_int(k) and parent_id == f"q{q}-n{n}-k{k}":
        diagnostics.append(
            Diagnostic(
                display_path,
                ver_ptr + "/certificate/propagation/parent_cell_id",
                "propagation_cycle",
                f"Claim propagation_step cannot self-reference cell {parent_id!r}",
            )
        )
        return diagnostics

    if not enforce_parent_lookup and not cells:
        return diagnostics

    if cells is None or not isinstance(parent_id, str) or parent_id not in cells:
        diagnostics.append(
            Diagnostic(
                display_path,
                ver_ptr + "/certificate/propagation/parent_cell_id",
                "missing_parent_cell",
                f"Premise cell {parent_id!r} not found in cell registry",
            )
        )
        return diagnostics

    _, parent_cell = cells[parent_id]
    parent_params = parent_cell.get("parameters", {})
    candidates = [
        (p_ptr, p_bound)
        for p_dir, p_ptr, p_bound in _iter_active_certified_bounds(parent_cell)
        if p_dir == direction
    ]
    if not candidates:
        diagnostics.append(
            Diagnostic(
                display_path,
                ver_ptr + "/certificate/propagation",
                "missing_premise_bound",
                f"Premise cell {parent_id!r} has no active certified {direction} bound",
            )
        )
        return diagnostics

    derived_bound = {
        "value": d_val,
        "trust_level": ver.get("trust_level"),
        "scope": ver.get("scope", {}),
    }
    derived_params = {"q": q, "n": n, "k": k}
    failure_details: list[str] = []
    for p_ptr, p_bound in candidates:
        res = validate_single_propagation_step(
            rule=str(rule),
            direction=direction,
            parent_params=parent_params,
            premise_bound=p_bound,
            derived_params=derived_params,
            derived_bound=derived_bound,
        )
        if res.ok:
            return diagnostics
        failure_details.append(f"{parent_id}{p_ptr}: {'; '.join(res.reasons)}")

    diagnostics.append(
        Diagnostic(
            display_path,
            ver_ptr + "/certificate/propagation",
            "invalid_propagation_step",
            f"Invalid {rule} ({direction}) from {parent_id} for claim: " + " | ".join(failure_details),
        )
    )
    return diagnostics


def _validate_bound_table_statement(
    statement: Mapping[str, Any],
    declared_scope: Mapping[str, Any],
    display_path: str,
) -> list[Diagnostic]:
    """Validate statement.cell_bounds and linked_cells consistency on a bound_table claim."""
    diagnostics: list[Diagnostic] = []
    cell_bounds = statement.get("cell_bounds")
    if not isinstance(cell_bounds, list) or not cell_bounds:
        return [
            Diagnostic(
                display_path,
                "/statement/cell_bounds",
                "missing_cell_bounds",
                "bound_table requires a non-empty statement.cell_bounds array",
            )
        ]

    d_fam = declared_scope.get("code_family")
    d_mode = declared_scope.get("distance_mode")
    if declared_scope.get("subfamily") is not None:
        diagnostics.append(
            Diagnostic(
                display_path,
                "/statement/declared_scope/subfamily",
                "bound_table_subfamily_forbidden",
                "bound_table declared_scope cannot specify a subfamily",
            )
        )
    if (
        all(isinstance(e, Mapping) and _is_int(e.get("k")) and e.get("k") == 0 for e in cell_bounds)
        and d_mode != "pure"
    ):
        diagnostics.append(
            Diagnostic(
                display_path,
                "/statement/declared_scope/distance_mode",
                "k_zero_requires_pure",
                "bound_table where every entry has k == 0 requires declared_scope.distance_mode == 'pure'",
            )
        )
    seen_pairs: set[tuple[str, str]] = set()
    ordered_unique_cells: list[str] = []
    seen_cells: set[str] = set()

    for idx, entry in enumerate(cell_bounds):
        ptr = json_pointer(["statement", "cell_bounds", idx])
        if not isinstance(entry, Mapping):
            continue
        cid = entry.get("cell_id")
        q = entry.get("q")
        n = entry.get("n")
        k = entry.get("k")
        direction = entry.get("direction")
        val = entry.get("value")
        cb_fam = entry.get("code_family")
        cb_mode = entry.get("distance_mode")

        if _is_int(q) and not is_prime_power(q):
            diagnostics.append(
                Diagnostic(display_path, ptr + "/q", "invalid_prime_power", f"q={q} is not a prime power")
            )
        if _is_int(n) and _is_int(k):
            if not (0 <= k <= n):
                diagnostics.append(
                    Diagnostic(display_path, ptr + "/k", "invalid_k_range", f"k={k} must satisfy 0 <= k <= n={n}")
                )
            elif _is_int(val):
                max_d = n - k + 1
                if not (1 <= val <= max_d):
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            ptr + "/value",
                            "invalid_distance_range",
                            f"value={val} must satisfy 1 <= d <= n - k + 1 = {max_d}",
                        )
                    )
            if k == 0 and cb_mode != "pure":
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr + "/distance_mode",
                        "k_zero_requires_pure",
                        "k == 0 requires cell_bounds distance_mode == 'pure'",
                    )
                )
            if k >= 1 and cb_fam == "graph_state":
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr + "/code_family",
                        "graph_state_nonzero_k",
                        "cell_bounds code_family == 'graph_state' is valid only when k == 0",
                    )
                )
            if _is_int(q):
                expected_cid = f"q{q}-n{n}-k{k}"
                if cid != expected_cid:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            ptr + "/cell_id",
                            "cell_bound_id_mismatch",
                            f"cell_id={cid!r} does not match parameters {expected_cid!r}",
                        )
                    )

        if isinstance(cid, str) and isinstance(direction, str):
            pair = (cid, direction)
            if pair in seen_pairs:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr,
                        "duplicate_cell_bound",
                        f"Duplicate cell_bounds entry for ({cid!r}, {direction!r})",
                    )
                )
            seen_pairs.add(pair)
            if cid not in seen_cells:
                seen_cells.add(cid)
                ordered_unique_cells.append(cid)

        if isinstance(d_fam, str) and isinstance(cb_fam, str):
            if direction == "lower" and not is_subfamily_of(cb_fam, d_fam):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr + "/code_family",
                        "scope_family_incompatible",
                        f"cell_bounds family {cb_fam!r} is not contained in declared_scope {d_fam!r}",
                    )
                )
            elif direction == "upper" and not is_subfamily_of(d_fam, cb_fam):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ptr + "/code_family",
                        "scope_family_incompatible",
                        f"cell_bounds family {cb_fam!r} does not cover declared_scope {d_fam!r}",
                    )
                )
        if d_mode == "pure" and cb_mode != "pure":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ptr + "/distance_mode",
                    "scope_distance_mode_incompatible",
                    "declared_scope distance_mode='pure' requires every cell_bounds entry to use 'pure'",
                )
            )
        elif direction == "upper" and _is_int(k) and k >= 1 and d_mode == "degenerate" and cb_mode != "degenerate":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ptr + "/distance_mode",
                    "scope_distance_mode_incompatible",
                    "upper cell_bounds entry with k >= 1 and distance_mode='pure' cannot cap declared_scope distance_mode='degenerate'",
                )
            )

    linked = statement.get("linked_cells")
    if isinstance(linked, list) and linked != ordered_unique_cells:
        diagnostics.append(
            Diagnostic(
                display_path,
                "/statement/linked_cells",
                "linked_cells_mismatch",
                "statement.linked_cells on bound_table must equal the unique cell_ids of statement.cell_bounds in order",
            )
        )
    return diagnostics


def _validate_claim_cell_registry_discharge(
    ver: Mapping[str, Any],
    *,
    ver_ptr: str,
    claim_kind: Any,
    statement: Mapping[str, Any],
    cells: Mapping[str, tuple[str, dict[str, Any]]] | None,
    enforce_cell_lookup: bool,
    display_path: str,
) -> list[Diagnostic]:
    """Fail-closed validation of a cell_registry_discharge verification against statement.cell_bounds and cells/."""
    diagnostics: list[Diagnostic] = []
    if claim_kind != "bound_table":
        return [
            Diagnostic(
                display_path,
                ver_ptr + "/certificate/certificate_kind",
                "invalid_cell_registry_discharge_kind",
                f"cell_registry_discharge is valid only on statement.kind='bound_table', got {claim_kind!r}",
            )
        ]
    if ver.get("outcome") != "confirmed":
        diagnostics.append(
            Diagnostic(
                display_path,
                ver_ptr + "/outcome",
                "invalid_cell_registry_discharge_outcome",
                f"cell_registry_discharge requires outcome=='confirmed', got {ver.get('outcome')!r}",
            )
        )

    cert = ver.get("certificate", {})
    discharged = cert.get("discharged_cells") if isinstance(cert, Mapping) else None
    if not isinstance(discharged, list) or not discharged:
        return [
            Diagnostic(
                display_path,
                ver_ptr + "/certificate/discharged_cells",
                "missing_discharged_cells",
                "cell_registry_discharge requires a non-empty discharged_cells array",
            )
        ]

    cell_bounds = statement.get("cell_bounds")
    if not isinstance(cell_bounds, list) or len(discharged) != len(cell_bounds):
        return [
            Diagnostic(
                display_path,
                ver_ptr + "/certificate/discharged_cells",
                "cell_discharge_manifest_mismatch",
                f"discharged_cells count ({len(discharged)}) must equal statement.cell_bounds count "
                f"({len(cell_bounds) if isinstance(cell_bounds, list) else 0})",
            )
        ]

    expected_trust = (
        "L3"
        if all(isinstance(dc, Mapping) and dc.get("trust_level") == "L3" for dc in discharged)
        else "L2"
    )
    if ver.get("trust_level") != expected_trust:
        diagnostics.append(
            Diagnostic(
                display_path,
                ver_ptr + "/trust_level",
                "cell_discharge_trust_mismatch",
                f"cell_registry_discharge trust_level={ver.get('trust_level')!r} must equal weakest discharged cell trust {expected_trust!r}",
            )
        )

    for idx, (cb, dc) in enumerate(zip(cell_bounds, discharged, strict=True)):
        dc_ptr = json_pointer(["verifications"]) if not ver_ptr else f"{ver_ptr}/certificate/discharged_cells/{idx}"
        if not isinstance(cb, Mapping) or not isinstance(dc, Mapping):
            continue
        if (
            dc.get("cell_id") != cb.get("cell_id")
            or dc.get("direction") != cb.get("direction")
            or dc.get("claimed_value") != cb.get("value")
        ):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    dc_ptr,
                    "cell_discharge_manifest_mismatch",
                    f"discharged_cells[{idx}] ({dc.get('cell_id')}, {dc.get('direction')}, {dc.get('claimed_value')}) "
                    f"does not match cell_bounds[{idx}] ({cb.get('cell_id')}, {cb.get('direction')}, {cb.get('value')})",
                )
            )
            continue

        dc_dir = dc.get("direction")
        cl_val = dc.get("claimed_value")
        ce_val = dc.get("certified_value")
        if _is_int(cl_val) and _is_int(ce_val):
            if (dc_dir == "lower" and ce_val < cl_val) or (dc_dir == "upper" and ce_val > cl_val):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        dc_ptr + "/certified_value",
                        "undischarged_cell_bound",
                        f"certified_value={ce_val} does not discharge {dc_dir} claimed_value={cl_val} on {dc.get('cell_id')}",
                    )
                )

        if not enforce_cell_lookup and cells is None:
            continue
        if cells is None:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    dc_ptr,
                    "missing_cell_registry",
                    "Cannot verify cell_registry_discharge without a cells/ registry",
                )
            )
            continue
        cid = str(cb.get("cell_id", ""))
        if cid not in cells:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    dc_ptr + "/cell_id",
                    "missing_discharged_cell",
                    f"Discharged cell {cid!r} not found in cells/",
                )
            )
            continue
        _, cell_rec = cells[cid]
        discharger = find_discharging_cell_bound(
            cell_rec,
            direction=str(cb.get("direction", "")),
            claimed_value=int(cb["value"]),
            code_family=str(cb.get("code_family", "")),
            distance_mode=str(cb.get("distance_mode", "")),
        )
        if discharger is None:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    dc_ptr,
                    "undischarged_cell_bound",
                    f"Cell {cid!r} has no active assumption-free L2/L3 certified {cb.get('direction')} bound "
                    f"soundly discharging value={cb.get('value')} ({cb.get('code_family')}, {cb.get('distance_mode')})",
                )
            )
            continue
        if (
            dc.get("certified_value") != discharger.get("value")
            or dc.get("trust_level") != discharger.get("trust_level")
            or dc.get("cell_verification_id") != discharger.get("verification_id")
        ):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    dc_ptr,
                    "cell_discharge_binding_mismatch",
                    f"discharged_cells[{idx}] on {cid!r} does not match active cell certified bound "
                    f"(expected value={discharger.get('value')}, trust={discharger.get('trust_level')}, "
                    f"vid={discharger.get('verification_id')})",
                )
            )

    return diagnostics


def validate_claim_semantics(
    claim: dict[str, Any],
    display_path: str,
    bundle: SchemaBundle,
    cert_roots: Sequence[Path] = (),
    file_path: Path | None = None,
    repo_root: Path | None = None,
    require_certificates: bool = False,
    cells: Mapping[str, tuple[str, dict[str, Any]]] | None = None,
    cells_cache: dict[Path, tuple[dict[str, tuple[str, dict[str, Any]]], list[Diagnostic]]] | None = None,
    cert_cache: CertValidationCache | None = None,
) -> list[Diagnostic]:
    """Validate spec §4.2, R3-01, R3-02, R3-04, S1-03, and S1-04 semantics on a paper_claim record."""
    diagnostics: list[Diagnostic] = []
    statement = claim.get("statement", {})
    kind = statement.get("kind")
    params = statement.get("parameters")
    declared_scope = statement.get("declared_scope", {})
    status = claim.get("status")
    highest_trust = claim.get("highest_trust_level")
    verifications = claim.get("verifications", [])

    q_val = params.get("q") if isinstance(params, dict) else None
    n_val = params.get("n") if isinstance(params, dict) else None
    k_val = params.get("k") if isinstance(params, dict) else None

    if isinstance(params, dict):
        d_lower = params.get("d_lower")
        d_upper = params.get("d_upper")

        if kind == "code_construction" and "d_upper" in params:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/statement/parameters/d_upper",
                    "unexpected_d_upper_for_construction",
                    "code_construction cannot declare statement.parameters.d_upper; use code_distance_exact or code_distance_bound",
                )
            )
        if kind == "nonexistence_bound" and "d_lower" in params:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/statement/parameters/d_lower",
                    "unexpected_d_lower_for_nonexistence",
                    "nonexistence_bound cannot declare statement.parameters.d_lower; use code_distance_exact or code_distance_bound",
                )
            )

        if _is_int(q_val) and not is_prime_power(q_val):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/statement/parameters/q",
                    "invalid_prime_power",
                    f"q={q_val} is not a prime power",
                )
            )
        if _is_int(n_val) and _is_int(k_val):
            if not (0 <= k_val <= n_val):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/statement/parameters/k",
                        "invalid_k_range",
                        f"k={k_val} must satisfy 0 <= k <= n={n_val}",
                    )
                )
            else:
                max_d = n_val - k_val + 1
                if _is_int(d_lower) and not (1 <= d_lower <= max_d):
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            "/statement/parameters/d_lower",
                            "invalid_distance_range",
                            f"d_lower={d_lower} must satisfy 1 <= d <= n - k + 1 = {max_d}",
                        )
                    )
                if _is_int(d_upper) and not (1 <= d_upper <= max_d):
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            "/statement/parameters/d_upper",
                            "invalid_distance_range",
                            f"d_upper={d_upper} must satisfy 1 <= d <= n - k + 1 = {max_d}",
                        )
                    )
            if k_val == 0 and declared_scope.get("distance_mode") != "pure":
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/statement/declared_scope/distance_mode",
                        "k_zero_requires_pure",
                        "k == 0 requires declared_scope.distance_mode == 'pure'",
                    )
                )
            if k_val >= 1 and declared_scope.get("code_family") == "graph_state":
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/statement/declared_scope/code_family",
                        "graph_state_nonzero_k",
                        "declared_scope.code_family == 'graph_state' is valid only when k == 0",
                    )
                )
            if _is_int(q_val):
                expected_cell = f"q{q_val}-n{n_val}-k{k_val}"
                linked = statement.get("linked_cells", [])
                if isinstance(linked, list):
                    if expected_cell not in linked:
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                "/statement/linked_cells",
                                "linked_cell_missing",
                                f"statement.linked_cells must include {expected_cell!r} matching statement.parameters",
                            )
                        )
                    elif linked != [expected_cell]:
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                "/statement/linked_cells",
                                "linked_cells_extra",
                                f"statement.linked_cells must equal [{expected_cell!r}] when statement.parameters is present",
                            )
                        )
                src_obj = claim.get("source")
                if isinstance(src_obj, dict) and "codetables_url" in src_obj:
                    diagnostics.extend(
                        _check_codetables_url_for_cell(
                            src_obj.get("codetables_url"),
                            q=q_val,
                            n=n_val,
                            k=k_val,
                            display_path=display_path,
                            ptr="/source/codetables_url",
                        )
                    )
                for d_idx, disp in enumerate(claim.get("disputes", [])):
                    if isinstance(disp, dict) and isinstance(disp.get("author_response"), dict):
                        err_src = disp["author_response"].get("erratum_source")
                        if isinstance(err_src, dict) and "codetables_url" in err_src:
                            diagnostics.extend(
                                _check_codetables_url_for_cell(
                                    err_src.get("codetables_url"),
                                    q=q_val,
                                    n=n_val,
                                    k=k_val,
                                    display_path=display_path,
                                    ptr=json_pointer(["disputes", d_idx, "author_response", "erratum_source", "codetables_url"]),
                                )
                            )

        if _is_int(d_lower) and _is_int(d_upper):
            if d_lower > d_upper:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/statement/parameters",
                        "bound_inversion",
                        f"statement.parameters.d_lower ({d_lower}) > d_upper ({d_upper})",
                    )
                )
            if kind == "code_distance_exact" and d_lower != d_upper:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/statement/parameters",
                        "exact_distance_mismatch",
                        f"code_distance_exact requires d_lower == d_upper (got {d_lower} != {d_upper})",
                    )
                )

    if kind == "bound_table" or (kind == "family_classification" and "cell_bounds" in statement):
        diagnostics.extend(_validate_bound_table_statement(statement, declared_scope, display_path))

    has_cell_lookup_ver = any(
        isinstance(v, dict)
        and v.get("certificate", {}).get("certificate_kind") in {"propagation_step", "cell_registry_discharge"}
        for v in verifications
    )
    claim_rparts = _rel_parts(file_path, repo_root) if file_path is not None else ()
    is_example_claim = bool(claim_rparts and claim_rparts[0] == "examples")
    resolved_cells = cells
    if has_cell_lookup_ver and resolved_cells is None and (require_certificates or not is_example_claim):
        cell_dirs = _discover_claim_cells_dirs(file_path, repo_root)
        if cell_dirs:
            cache_key = cell_dirs[0].resolve()
            if cells_cache is not None and cache_key in cells_cache:
                loaded_map, cell_load_diags = cells_cache[cache_key]
            else:
                from certbounds.propagation import load_cells_from_directories

                loaded_map, cell_load_diags = load_cells_from_directories(
                    [cell_dirs[0]], repo_root=repo_root, require_existing=False
                )
                if cells_cache is not None:
                    cells_cache[cache_key] = (loaded_map, cell_load_diags)
            diagnostics.extend(cell_load_diags)
            resolved_cells = loaded_map

    loaded_lrat_certs: list[tuple[str, dict[str, Any]]] = []
    loaded_cap_verified_certs: list[tuple[str, dict[str, Any]]] = []
    has_lrat_entry = False
    has_cap_verified_entry = False
    has_lower_certified = False
    has_universal_upper_certified = False

    has_d_lower_param = isinstance(params, dict) and "d_lower" in params
    has_d_upper_param = isinstance(params, dict) and "d_upper" in params
    is_lower_only_claim = kind == "code_construction" or (
        kind == "code_distance_bound" and has_d_lower_param and not has_d_upper_param
    )
    is_upper_only_bound = kind == "code_distance_bound" and has_d_upper_param and not has_d_lower_param
    is_two_sided_claim = (
        kind == "code_distance_exact"
        or (kind == "code_distance_bound" and has_d_lower_param and has_d_upper_param)
    )

    for idx, ver in enumerate(verifications):
        if not isinstance(ver, dict):
            continue
        ver_ptr = json_pointer(["verifications", idx])
        ver_scope = ver.get("scope", {})
        cert_ptr = ver.get("certificate", {})
        cert_kind = cert_ptr.get("certificate_kind")
        outcome = ver.get("outcome")
        trust_level = ver.get("trust_level")
        has_assumptions = bool(ver_scope.get("assumptions"))

        diagnostics.extend(_check_propagation_upper_degenerate(ver, display_path, ver_ptr))
        if isinstance(cert_ptr, Mapping):
            diagnostics.extend(
                _check_verification_id_binding(
                    ver.get("verification_id"), cert_ptr, display_path, ver_ptr
                )
            )
            cf_dir = "upper" if (has_d_upper_param and not is_lower_only_claim) else "lower"
            cf_key = "d_upper" if cf_dir == "upper" else "d_lower"
            diagnostics.extend(
                _check_closed_form_and_l3_gate(
                    cert_ptr=cert_ptr,
                    scope=ver_scope if isinstance(ver_scope, Mapping) else {},
                    bound_value=params.get(cf_key) if isinstance(params, dict) else None,
                    direction=cf_dir,
                    q=q_val,
                    n=n_val,
                    k=k_val,
                    display_path=display_path,
                    entry_ptr=ver_ptr,
                    value_ptr=f"/statement/parameters/{cf_key}",
                    require_certificates=require_certificates,
                )
            )

        if cert_kind == "propagation_step":
            diagnostics.extend(
                _validate_claim_propagation_entry(
                    ver,
                    ver_ptr=ver_ptr,
                    params=params if isinstance(params, dict) else None,
                    cells=resolved_cells,
                    enforce_parent_lookup=require_certificates or (cells is not None),
                    display_path=display_path,
                )
            )
        elif cert_kind == "cell_registry_discharge":
            diagnostics.extend(
                _validate_claim_cell_registry_discharge(
                    ver,
                    ver_ptr=ver_ptr,
                    claim_kind=kind,
                    statement=statement if isinstance(statement, Mapping) else {},
                    cells=resolved_cells,
                    enforce_cell_lookup=require_certificates or (cells is not None),
                    display_path=display_path,
                )
            )

        if cert_kind == "stabilizer_and_lrat" and outcome == "confirmed":
            if not isinstance(params, dict) or "d_lower" not in params:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ver_ptr + "/certificate/certificate_kind",
                        "missing_d_lower_for_stabilizer_lrat",
                        "stabilizer_and_lrat (outcome='confirmed') requires statement.parameters.d_lower",
                    )
                )
        if cert_kind in {"class_nonexistence_lrat", "lp_farkas_exact"} and outcome == "confirmed":
            if isinstance(params, dict) and "d_upper" not in params:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ver_ptr + "/certificate/certificate_kind",
                        "missing_d_upper_for_class_nonexistence",
                        f"{cert_kind} (outcome='confirmed') on a parameterized claim requires statement.parameters.d_upper",
                    )
                )

        # Non-cap certificate kinds cannot declare upper_bound_verified or upper_capped
        if cert_kind in NON_CAP_CERT_KINDS and outcome in {"upper_bound_verified", "upper_capped"}:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    ver_ptr + "/outcome",
                    "r3_02_non_cap_upper_outcome",
                    f"Certificate kind {cert_kind!r} cannot use outcome={outcome!r} (reserved for stabilizer_and_logical_cap / reproducible_run)",
                )
            )

        if isinstance(params, dict):
            if k_val == 0 and ver_scope.get("distance_mode") != "pure":
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ver_ptr + "/scope/distance_mode",
                        "k_zero_requires_pure",
                        "k == 0 requires verification scope.distance_mode == 'pure'",
                    )
                )
            if _is_int(k_val) and k_val >= 1 and ver_scope.get("code_family") == "graph_state":
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        ver_ptr + "/scope/code_family",
                        "graph_state_nonzero_k",
                        "verification scope.code_family == 'graph_state' is valid only when k == 0",
                    )
                )

        if isinstance(cert_kind, str) and isinstance(kind, str):
            diagnostics.extend(
                _check_verification_scope_compatibility(
                    declared_scope,
                    ver_scope,
                    cert_kind,
                    cert_ptr,
                    kind,
                    params if isinstance(params, dict) else None,
                    display_path,
                    ver_ptr,
                )
            )

        if (
            cert_kind == "stabilizer_and_lrat"
            and outcome == "confirmed"
            and trust_level == "L2"
            and not has_assumptions
        ):
            has_lrat_entry = True
        if (
            outcome == "confirmed"
            and trust_level in {"L2", "L3"}
            and not has_assumptions
            and (
                cert_kind in {"stabilizer_and_lrat", "lean_theorem"}
                or (
                    cert_kind == "propagation_step"
                    and cert_ptr.get("propagation", {}).get("direction") == "lower"
                )
            )
        ):
            has_lower_certified = True
        if (
            cert_kind == "stabilizer_and_logical_cap"
            and outcome == "upper_bound_verified"
            and trust_level == "L2"
            and not has_assumptions
        ):
            has_cap_verified_entry = True
        if (
            outcome == "confirmed"
            and trust_level in {"L2", "L3"}
            and not has_assumptions
            and (
                cert_kind in {"class_nonexistence_lrat", "lp_farkas_exact", "closed_form_bound", "lean_theorem"}
                or (
                    cert_kind == "propagation_step"
                    and cert_ptr.get("propagation", {}).get("direction") == "upper"
                )
            )
        ):
            has_universal_upper_certified = True

        lrat_id = cert_ptr.get("lrat_sha256")
        artifact_id = cert_ptr.get("artifact_id")
        cert_data = None
        if isinstance(artifact_id, str) and isinstance(cert_kind, str) and cert_kind != "reproducible_run":
            cert_data, cert_diags = _load_and_validate_referenced_cert(
                artifact_id,
                bundle,
                cert_roots,
                display_path,
                ver_ptr + "/certificate/artifact_id",
                repo_root=repo_root,
                require_certificates=require_certificates,
                cert_cache=cert_cache,
            )
            diagnostics.extend(cert_diags)
            if cert_data is not None:
                diagnostics.extend(
                    _check_scope_vs_cert(
                        ver_scope,
                        cert_data,
                        params if isinstance(params, dict) else None,
                        cert_kind,
                        display_path,
                        ver_ptr,
                    )
                )
                cert_params = cert_data.get("parameters", {})
                if cert_kind == "stabilizer_and_lrat":
                    cert_lrat = cert_data.get("distance_unsat", {}).get("lrat_sha256")
                    if lrat_id != cert_lrat:
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                ver_ptr + "/certificate/lrat_sha256",
                                "lrat_pointer_mismatch",
                                f"Pointer lrat_sha256={lrat_id!r} != certificate distance_unsat.lrat_sha256={cert_lrat!r}",
                            )
                        )
                    if isinstance(params, dict) and "d_lower" in params:
                        if params["d_lower"] != cert_params.get("d_target"):
                            diagnostics.append(
                                Diagnostic(
                                    display_path,
                                    ver_ptr + "/certificate/artifact_id",
                                    "d_lower_target_mismatch",
                                    f"Claim d_lower={params['d_lower']} != certificate d_target={cert_params.get('d_target')}",
                                )
                            )
                    if outcome == "confirmed" and trust_level == "L2" and not has_assumptions:
                        loaded_lrat_certs.append((ver_ptr, cert_data))
                elif cert_kind in {"class_nonexistence_lrat", "lp_farkas_exact"}:
                    d_target = cert_params.get("d_target")
                    if isinstance(params, dict) and "d_upper" in params and _is_int(d_target):
                        if params["d_upper"] != d_target - 1:
                            diagnostics.append(
                                Diagnostic(
                                    display_path,
                                    ver_ptr + "/certificate/artifact_id",
                                    "d_upper_target_mismatch",
                                    f"Claim d_upper={params['d_upper']} != certificate d_target - 1 = {d_target - 1}",
                                )
                            )
                elif cert_kind == "stabilizer_and_logical_cap":
                    d_wit = cert_params.get("d_upper_witness")
                    if isinstance(params, dict) and _is_int(d_wit):
                        if outcome == "upper_capped":
                            d_lo = params.get("d_lower")
                            if not _is_int(d_lo) or not (d_wit < d_lo):
                                diagnostics.append(
                                    Diagnostic(
                                        display_path,
                                        ver_ptr + "/certificate/artifact_id",
                                        "d_upper_witness_mismatch",
                                        f"outcome='upper_capped' requires d_upper_witness ({d_wit}) < claim d_lower ({d_lo})",
                                    )
                                )
                        elif outcome == "upper_bound_verified":
                            d_hi = params.get("d_upper")
                            d_lo = params.get("d_lower")
                            if kind == "code_distance_exact":
                                if not _is_int(d_hi) or d_wit != d_hi:
                                    diagnostics.append(
                                        Diagnostic(
                                            display_path,
                                            ver_ptr + "/certificate/artifact_id",
                                            "d_upper_witness_mismatch",
                                            f"code_distance_exact requires d_upper_witness ({d_wit}) == claim d_upper ({d_hi})",
                                        )
                                    )
                            else:
                                if not _is_int(d_hi) or not (d_wit <= d_hi):
                                    diagnostics.append(
                                        Diagnostic(
                                            display_path,
                                            ver_ptr + "/certificate/artifact_id",
                                            "d_upper_witness_mismatch",
                                            f"outcome='upper_bound_verified' requires d_upper_witness ({d_wit}) <= claim d_upper ({d_hi})",
                                        )
                                    )
                                if _is_int(d_lo) and d_wit < d_lo:
                                    diagnostics.append(
                                        Diagnostic(
                                            display_path,
                                            ver_ptr + "/certificate/artifact_id",
                                            "d_upper_witness_contradicts_d_lower",
                                            f"outcome='upper_bound_verified' has d_upper_witness ({d_wit}) < claim d_lower ({d_lo}); use outcome='upper_capped'",
                                        )
                                    )
                    if outcome == "upper_bound_verified" and trust_level == "L2" and not has_assumptions:
                        loaded_cap_verified_certs.append((ver_ptr, cert_data))

        diagnostics.extend(
            _check_referenced_lrat(
                lrat_id,
                cert_roots,
                display_path,
                ver_ptr + "/certificate/lrat_sha256",
                repo_root=repo_root,
                require_certificates=require_certificates,
                lrat_asset=(
                    (cert_data or {}).get("distance_unsat", {}).get("lrat_asset")
                    if isinstance(cert_data, dict)
                    else None
                ),
                asset_pointer="/distance_unsat/lrat_asset",
            )
        )

    # S1-04: family_classification certified via L2 class_nonexistence_lrat requires single-cell parameters
    if kind == "family_classification" and status == "certified":
        linked_list = statement.get("linked_cells", [])
        has_lean_l3 = any(
            isinstance(v, dict)
            and v.get("outcome") == "confirmed"
            and v.get("trust_level") == "L3"
            and not v.get("scope", {}).get("assumptions")
            and v.get("certificate", {}).get("certificate_kind") == "lean_theorem"
            for v in verifications
        )
        has_class_l2 = any(
            isinstance(v, dict)
            and v.get("certificate", {}).get("certificate_kind") == "class_nonexistence_lrat"
            for v in verifications
        )
        if (not isinstance(params, dict) or not isinstance(linked_list, list) or len(linked_list) != 1) and (
            has_class_l2 or not has_lean_l3
        ):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/verifications",
                    "multi_cell_classification_requires_l3_or_atomic_claims",
                    "Multi-cell or unparameterized family_classification cannot be certified via L2 class_nonexistence_lrat; use L3 lean_theorem or atomic per-cell claims",
                )
            )
        elif isinstance(params, dict):
            if has_d_lower_param and not has_lower_certified:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/verifications",
                        "missing_lower_verification",
                        "Certified family_classification declaring statement.parameters.d_lower requires an assumption-free L2/L3 lower-bound verification",
                    )
                )
            if has_d_upper_param and not has_universal_upper_certified:
                is_exact_paired_ok = (
                    has_d_lower_param
                    and params.get("d_lower") == params.get("d_upper")
                    and has_lrat_entry
                    and has_cap_verified_entry
                )
                if not is_exact_paired_ok:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            "/verifications",
                            "missing_upper_verification",
                            "Certified family_classification declaring statement.parameters.d_upper requires an assumption-free L2/L3 universal upper verification (or paired exact tableau)",
                        )
                    )

    # R3-01 & S1-04: Fixed-code code_distance_exact AND two-sided fixed-code code_distance_bound / family_classification paired check
    if is_two_sided_claim or (kind == "family_classification" and has_d_lower_param and has_d_upper_param):
        if is_two_sided_claim and status == "certified" and not has_universal_upper_certified:
            if not (has_lrat_entry and has_cap_verified_entry):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/verifications",
                        "r3_01_paired_artifacts_required",
                        f"Certified fixed-code {kind} without a universal upper certificate requires assumption-free L2 paired stabilizer_and_lrat (confirmed) and stabilizer_and_logical_cap (upper_bound_verified) entries",
                    )
                )
        if loaded_lrat_certs and loaded_cap_verified_certs and not has_universal_upper_certified:
            lrat_stabs = {jcs_bytes(c["stabilizer"]) for _, c in loaded_lrat_certs if "stabilizer" in c}
            cap_stabs = {jcs_bytes(c["stabilizer"]) for _, c in loaded_cap_verified_certs if "stabilizer" in c}
            if not (lrat_stabs & cap_stabs):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/verifications",
                        "r3_01_stabilizer_mismatch",
                        f"Paired stabilizer_and_lrat and stabilizer_and_logical_cap artifacts on {kind} must share a byte-identical stabilizer tableau",
                    )
                )

    # R3-02 & S1-04: Gate defense-in-depth for upper_bound_verified on status == "certified"
    if status == "certified":
        has_confirmed_l23 = any(
            isinstance(v, dict)
            and v.get("outcome") == "confirmed"
            and v.get("trust_level") in {"L2", "L3"}
            and not v.get("scope", {}).get("assumptions")
            for v in verifications
        )
        valid_upper_caps_l2 = [
            v
            for v in verifications
            if isinstance(v, dict)
            and v.get("outcome") == "upper_bound_verified"
            and v.get("trust_level") == "L2"
            and not v.get("scope", {}).get("assumptions")
            and v.get("certificate", {}).get("certificate_kind") == "stabilizer_and_logical_cap"
        ]
        if is_upper_only_bound:
            if not (has_universal_upper_certified or valid_upper_caps_l2):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/verifications",
                        "r3_02_certified_outcome_invalid",
                        "Certified upper-only code_distance_bound requires an L2/L3 confirmed universal upper verification or L2 stabilizer_and_logical_cap with outcome='upper_bound_verified'",
                    )
                )
            elif not has_universal_upper_certified:
                decl_sub = declared_scope.get("subfamily")
                decl_fam = declared_scope.get("code_family")
                if not isinstance(decl_sub, str) or not decl_sub.strip():
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            "/statement/declared_scope/subfamily",
                            "r3_02_fixed_code_subfamily_required",
                            "Upper-only code_distance_bound certified via stabilizer_and_logical_cap must declare non-empty statement.declared_scope.subfamily naming the specific code",
                        )
                    )
                else:
                    matching_caps = [
                        v
                        for v in valid_upper_caps_l2
                        if v.get("scope", {}).get("subfamily") == decl_sub
                        and v.get("scope", {}).get("code_family") == decl_fam
                    ]
                    if not matching_caps:
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                "/verifications",
                                "r3_02_cap_scope_mismatch",
                                "Upper-only code_distance_bound certified via stabilizer_and_logical_cap requires verification scope.code_family and scope.subfamily to equal declared_scope",
                            )
                        )
        else:
            if not has_confirmed_l23:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/verifications",
                        "r3_02_certified_requires_confirmed",
                        f"Certified {kind!r} claim requires at least one L2/L3 verification with outcome='confirmed' (upper_bound_verified alone is permitted only for upper-only code_distance_bound)",
                    )
                )

    # S1-03 & S3-04: highest_trust_level bounding & reproduced unconditional L1 check
    ht_rank = TRUST_LEVEL_RANK.get(str(highest_trust), -1)
    if status == "literature-cited":
        if highest_trust != "L0":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/highest_trust_level",
                    "invalid_highest_trust_level",
                    f"status='literature-cited' requires highest_trust_level=='L0', got {highest_trust!r}",
                )
            )
    elif status == "reproduced":
        has_uncond_l1 = any(
            isinstance(v, dict)
            and v.get("outcome") == "confirmed"
            and v.get("trust_level") == "L1"
            and not v.get("scope", {}).get("assumptions")
            for v in verifications
        )
        if not has_uncond_l1:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/verifications",
                    "reproduced_requires_unconditional_l1",
                    "status='reproduced' requires at least one assumption-free L1 verification with outcome='confirmed'",
                )
            )
        if highest_trust != "L1":
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/highest_trust_level",
                    "invalid_highest_trust_level",
                    f"status='reproduced' requires highest_trust_level=='L1', got {highest_trust!r}",
                )
            )
    elif status == "could-not-reproduce":
        mismatch_ranks = [
            TRUST_LEVEL_RANK[str(v.get("trust_level"))]
            for v in verifications
            if isinstance(v, dict)
            and v.get("outcome") in {"upper_capped", "reproduction_mismatch"}
            and not v.get("scope", {}).get("assumptions")
            and str(v.get("trust_level")) in {"L1", "L2", "L3"}
        ]
        max_mm = max(mismatch_ranks, default=0)
        if ht_rank < 1 or ht_rank > max_mm:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/highest_trust_level",
                    "invalid_highest_trust_level",
                    f"highest_trust_level={highest_trust!r} exceeds maximum assumption-free mismatch/cap verification trust rank ({max_mm})",
                )
            )
    elif status == "certified":
        lower_ranks: list[int] = []
        upper_ranks: list[int] = []
        class_ranks: list[int] = []
        thm_ranks: list[int] = []
        table_ranks: list[int] = []
        for v in verifications:
            if not isinstance(v, dict) or v.get("scope", {}).get("assumptions"):
                continue
            tl = str(v.get("trust_level"))
            if tl not in {"L2", "L3"}:
                continue
            rk = TRUST_LEVEL_RANK[tl]
            out = v.get("outcome")
            ck = v.get("certificate", {}).get("certificate_kind")
            p_dir = v.get("certificate", {}).get("propagation", {}).get("direction")
            if out == "confirmed":
                if ck in {"stabilizer_and_lrat", "lean_theorem"} or (ck == "propagation_step" and p_dir == "lower"):
                    lower_ranks.append(rk)
                if ck in {"class_nonexistence_lrat", "lp_farkas_exact", "closed_form_bound", "lean_theorem"} or (
                    ck == "propagation_step" and p_dir == "upper"
                ):
                    upper_ranks.append(rk)
                if ck in {"class_nonexistence_lrat", "lean_theorem"}:
                    class_ranks.append(rk)
                if ck == "lean_theorem":
                    thm_ranks.append(rk)
                if ck == "cell_registry_discharge":
                    table_ranks.append(rk)
            elif out == "upper_bound_verified" and ck == "stabilizer_and_logical_cap" and tl == "L2":
                upper_ranks.append(2)

        if is_lower_only_claim:
            max_supported = max(lower_ranks, default=0)
        elif kind == "nonexistence_bound" or is_upper_only_bound:
            max_supported = max(upper_ranks, default=0)
        elif is_two_sided_claim:
            max_supported = min(max(lower_ranks, default=0), max(upper_ranks, default=0))
        elif kind == "family_classification":
            if isinstance(params, dict):
                if has_d_lower_param and has_d_upper_param:
                    max_supported = min(
                        max(lower_ranks, default=0),
                        max(upper_ranks, default=0),
                        max(class_ranks, default=0),
                    )
                elif has_d_lower_param:
                    max_supported = min(max(lower_ranks, default=0), max(class_ranks, default=0))
                else:
                    max_supported = min(max(upper_ranks, default=0), max(class_ranks, default=0))
            else:
                max_supported = max(class_ranks, default=0)
        elif kind == "general_bound_theorem":
            max_supported = max(thm_ranks, default=0)
        elif kind == "bound_table":
            max_supported = max(table_ranks, default=0)
        else:
            max_supported = 0

        if ht_rank < 2 or ht_rank > max_supported:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/highest_trust_level",
                    "invalid_highest_trust_level",
                    f"highest_trust_level={highest_trust!r} is not supported by relevant assumption-free verifications for kind={kind!r} (max supported rank={max_supported})",
                )
            )

    return diagnostics


def validate_record_semantics(
    schema_name: str,
    data: dict[str, Any],
    display_path: str,
    bundle: SchemaBundle,
    cert_roots: Sequence[Path] = (),
    file_path: Path | None = None,
    repo_root: Path | None = None,
    require_certificates: bool = False,
    cells: Mapping[str, tuple[str, dict[str, Any]]] | None = None,
    cells_cache: dict[Path, tuple[dict[str, tuple[str, dict[str, Any]]], list[Diagnostic]]] | None = None,
    cert_cache: CertValidationCache | None = None,
) -> list[Diagnostic]:
    """Dispatch cross-file semantic validation by schema name."""
    if schema_name == "cell":
        return validate_cell_semantics(
            data,
            display_path=display_path,
            bundle=bundle,
            cert_roots=cert_roots,
            file_path=file_path,
            repo_root=repo_root,
            require_certificates=require_certificates,
            cert_cache=cert_cache,
        )
    if schema_name == "claim":
        return validate_claim_semantics(
            data,
            display_path=display_path,
            bundle=bundle,
            cert_roots=cert_roots,
            file_path=file_path,
            repo_root=repo_root,
            require_certificates=require_certificates,
            cells=cells,
            cells_cache=cells_cache,
            cert_cache=cert_cache,
        )
    if schema_name == "certificate":
        return validate_certificate_semantics(
            data,
            display_path=display_path,
            cert_path=file_path,
            cert_roots=cert_roots,
            repo_root=repo_root,
            require_certificates=require_certificates,
        )
    if schema_name == "paper":
        return []
    return [
        Diagnostic(
            display_path,
            "/",
            "unknown_schema",
            f"Unsupported schema name for semantic validation: {schema_name!r}",
        )
    ]
