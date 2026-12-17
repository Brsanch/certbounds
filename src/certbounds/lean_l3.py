# SPDX-License-Identifier: MIT
"""L3 Lean declaration comparator driver.

For every L3 bound whose certificate is wired to Lean, this module generates
the canonical Lean statement from the record's own parameters (q, n, k, bound
direction, value) and asks Lean, through the pinned `#certbounds_l3_check`
command in `lean/CertBounds/Comparator.lean`, to confirm that

* the named declaration exists and is a theorem,
* its type is syntactically the generated statement, and
* its axioms are a subset of {propext, Classical.choice, Quot.sound}.

Wired: `closed_form_bound` / `quantum_singleton` upper bounds (k = 0 uses the
pure-distance Singleton statement in `CertBounds.Pure`), and `lean_theorem`
d_lower bounds whose `lean_decl` is exactly
`CertBounds.Witnesses.q<q>_n<n>_k<k>_d_lower` (constructive witness) or
`CertBounds.Replay.q<q>_n<n>_k<k>_d_lower` (propagation replay from Lean seeds).
Upper bounds are scoped to
`additive_stabilizer` with degenerate distance. A `lean_theorem` d_lower bound
may be scoped to any additive stabilizer family (`additive_stabilizer`,
`fq_linear_stabilizer`, `fq2_hermitian`, `css`); a degenerate scope maps to
`CertBounds.Spec.LowerBound p m n k d` and a pure scope maps to
`CertBounds.Pure.PureLowerBound p m n k d` (every nonzero normalizer element has
weight >= d); at k = 0 only a pure scope is accepted, with the same
`Pure.PureLowerBound` statement (non-vacuous there because N(S) = S). Every
other L3 pointer fails closed (`L3Unsupported`).
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any, Iterable, Mapping
import uuid

import yaml

SPEC_REL = Path("lean/CertBounds/Spec.lean")
COMPARATOR_REL = Path("lean/CertBounds/Comparator.lean")
CELLS_MODULE_REL = Path("lean/CertBounds/Cells.lean")
LEAN_DIR_REL = Path("lean")
CHECK_FILE_REL = Path("lean/.lake/certbounds-l3/L3Check.lean")
MUTANT_FILE_REL = Path("lean/.lake/certbounds-l3/L3Mutants.lean")

# Pins: any edit to the trusted definitions or the comparator must update these.
SPEC_SHA256 = "sha256:0b9d4104ac50eebf661ffe99823f4deaf652f6bdff51258a72dbc9cf5236d7ce"
COMPARATOR_SHA256 = "sha256:2c0bc4a909192f032cd0dd137f6ef3e633c7a2d140b2673db5748a18243c23a7"

REPORT_ENV = "CERTBOUNDS_L3_REPORT"
REPORT_SCHEMA = "certbounds-l3-report-v1"
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")

SUPPORTED_SCOPE_FAMILY = "additive_stabilizer"
SUPPORTED_DISTANCE_MODE = "degenerate"
# Additive stabilizer families whose codes are additive stabilizer codes in the
# pinned Lean model (`CertBounds.Spec`), so a Lean witness existence statement
# for additive stabilizer codes applies to a bound scoped to any of them.
LOWER_WITNESS_SCOPE_FAMILIES = frozenset(
    {"additive_stabilizer", "fq_linear_stabilizer", "fq2_hermitian", "css"}
)
LEAN_DECL_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)+$")
_LINE_RE = re.compile(
    r"^(?P<file>[^:\n]*L3(?:Check(?:_[A-Za-z0-9_-]+)?|Mutants)\.lean):(?P<line>\d+):(?P<col>\d+): (?P<sev>error|info|warning): (?P<msg>.*)$"
)


class L3Unsupported(ValueError):
    """Raised when an L3 pointer is not covered by the comparator (fails closed)."""


def _is_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def prime_power(q: int) -> tuple[int, int] | None:
    """Return (p, m) with q == p**m and p prime, or None."""
    if not _is_int(q) or q < 2:
        return None
    p = 2
    while p * p <= q and q % p != 0:
        p += 1
    if q % p != 0:
        p = q
    m, rest = 0, q
    while rest % p == 0:
        rest //= p
        m += 1
    return (p, m) if rest == 1 else None


def singleton_ceiling(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def canonical_statement(
    q: int, n: int, k: int, direction: str, value: int, distance_mode: str = "degenerate"
) -> str:
    """Canonical Lean statement for a bound on cell (q, n, k), generated from parameters only."""
    pm = prime_power(q)
    if pm is None:
        raise L3Unsupported(f"q={q!r} is not a prime power")
    if not all(_is_int(x) and x >= 0 for x in (n, k, value)):
        raise L3Unsupported("n, k, and the bound value must be non-negative integers")
    p, m = pm
    if direction == "upper":
        if k == 0:
            return f"CertBounds.Pure.PureUpperBound {p} {m} {n} {value}"
        return f"CertBounds.Spec.UpperBound {p} {m} {n} {k} {value}"
    if direction == "lower":
        # Pure scope (including pure k = 0, where N(S) = S): every nonzero normalizer
        # vector has weight >= d.  `Spec.LowerBound` is vacuous at k = 0.
        if distance_mode == "pure":
            return f"CertBounds.Pure.PureLowerBound {p} {m} {n} {k} {value}"
        return f"CertBounds.Spec.LowerBound {p} {m} {n} {k} {value}"
    raise L3Unsupported(f"unknown bound direction {direction!r}")


def l3_obligation(
    *,
    cert_ptr: Mapping[str, Any],
    scope: Mapping[str, Any],
    bound_value: Any,
    direction: str | None,
    q: Any,
    n: Any,
    k: Any,
    superseded: bool = False,
    active_lower_value: Any = None,
) -> dict[str, Any]:
    """Return the comparator obligation for an L3 pointer or raise L3Unsupported.

    ``active_lower_value`` is the cell's active ``certified.d_lower`` value; it is used only
    for superseded replay-export records (see `_lean_theorem_lower_obligation`).
    """
    kind = cert_ptr.get("certificate_kind")
    if kind == "lean_theorem":
        return _lean_theorem_lower_obligation(
            cert_ptr=cert_ptr, scope=scope, bound_value=bound_value, direction=direction, q=q, n=n, k=k,
            superseded=superseded, active_lower_value=active_lower_value,
        )
    if kind != "closed_form_bound":
        raise L3Unsupported(
            f"certificate_kind={kind!r} is not wired to the comparator (only closed_form_bound/quantum_singleton and lean_theorem d_lower)"
        )
    formula = cert_ptr.get("bound_formula")
    if formula != "quantum_singleton":
        raise L3Unsupported(f"bound_formula={formula!r} has no Lean formalization (only quantum_singleton)")
    if direction != "upper":
        raise L3Unsupported("quantum_singleton certifies only d_upper")
    if not (_is_int(q) and _is_int(n) and _is_int(k)):
        raise L3Unsupported("cell parameters must be integers")
    if k < 0 or k > n:
        raise L3Unsupported("quantum_singleton L3 requires 0 <= k <= n")
    if k == 0:
        # k = 0 uses pure distance, modelled in CertBounds.Pure (separate from the pinned Spec).
        if n < 1:
            raise L3Unsupported("pure-distance Singleton L3 requires n >= 1")
        if scope.get("distance_mode") != "pure":
            raise L3Unsupported("scope.distance_mode must be 'pure' for k = 0 cells")
    elif scope.get("distance_mode") != SUPPORTED_DISTANCE_MODE:
        raise L3Unsupported("scope.distance_mode must be 'degenerate' for the Lean Singleton theorem")
    if scope.get("code_family") != SUPPORTED_SCOPE_FAMILY:
        raise L3Unsupported(
            f"scope.code_family={scope.get('code_family')!r}: the Lean theorem covers additive_stabilizer codes only"
        )
    if scope.get("assumptions"):
        raise L3Unsupported("scope.assumptions must be empty")
    if not _is_int(bound_value) or bound_value != singleton_ceiling(n, k):
        raise L3Unsupported(
            f"value={bound_value!r} is not the Singleton ceiling {singleton_ceiling(n, k)} for (n={n}, k={k})"
        )
    decl = cert_ptr.get("lean_decl")
    if not isinstance(decl, str) or not LEAN_DECL_RE.fullmatch(decl):
        raise L3Unsupported(f"lean_decl={decl!r} is not a qualified Lean name")
    statement = canonical_statement(q, n, k, "upper", bound_value)
    return {
        "lean_decl": decl,
        "statement": statement,
        "direction": "upper",
        "q": q,
        "n": n,
        "k": k,
        "value": bound_value,
    }


# Refined (family-aware) lower-bound statements at q = 4.  The F4-linear predicates
# (`CertBounds.F4Linear.Linear*LowerBound`) additionally require the stabilizer to be
# closed under multiplication by omega; the Hermitian predicate additionally requires the
# stabilizer to be the psi-image of an F16-linear Hermitian self-orthogonal subspace.
LINEAR_STATEMENT_Q = 4
F4_LINEAR_SCOPE_FAMILIES = frozenset({"fq_linear_stabilizer", "css", "graph_state"})
HERMITIAN_SCOPE_FAMILIES = frozenset({"fq2_hermitian"})
# A witness in a narrower family also belongs to every broader family.
LOWER_STATEMENT_FAMILY_RANK = {"additive": 0, "f4_linear": 1, "hermitian": 2}


def linear_canonical_statement(n: int, k: int, value: int, distance_mode: str = "degenerate") -> str:
    """Canonical F4-linear Lean statement for a q = 4 lower bound."""
    if distance_mode == "pure":
        return f"CertBounds.F4Linear.LinearPureLowerBound {n} {k} {value}"
    return f"CertBounds.F4Linear.LinearLowerBound {n} {k} {value}"


def hermitian_canonical_statement(n: int, k: int, value: int, distance_mode: str = "degenerate") -> str:
    """Canonical Hermitian-family Lean statement for a q = 4 lower bound."""
    if distance_mode != "pure":
        raise L3Unsupported(
            "Hermitian-family Lean statements are wired only for scope.distance_mode 'pure'"
        )
    return f"CertBounds.F4Linear.HermitianPureLowerBound {n} {k} {value}"


def linear_witness_decl_name(q: int, n: int, k: int) -> str:
    return f"CertBounds.Witnesses.q{q}_n{n}_k{k}_f4_linear"


def linear_replay_decl_name(q: int, n: int, k: int) -> str:
    return f"CertBounds.LinearReplay.q{q}_n{n}_k{k}_f4_linear"


def hermitian_witness_decl_name(q: int, n: int, k: int) -> str:
    return f"CertBounds.Witnesses.q{q}_n{n}_k{k}_hermitian"


def lower_statement_kind(scope: Mapping[str, Any], q: Any) -> str:
    """Which Lean statement family a lower-bound scope must be matched against.

    Returns "additive", "f4_linear", or "hermitian".  Only q = 4 scopes narrower than
    additive are refined; every other scope keeps the additive statement.
    """
    fam = scope.get("code_family")
    if q == LINEAR_STATEMENT_Q:
        if fam in HERMITIAN_SCOPE_FAMILIES:
            return "hermitian"
        if fam in F4_LINEAR_SCOPE_FAMILIES:
            return "f4_linear"
    return "additive"


def witness_decl_name(q: int, n: int, k: int) -> str:
    """Pinned declaration name for a Lean-checked constructive lower-bound witness."""
    return f"CertBounds.Witnesses.q{q}_n{n}_k{k}_d_lower"


def replay_decl_name(q: int, n: int, k: int) -> str:
    """Pinned declaration name for a lower bound obtained by Lean propagation replay."""
    return f"CertBounds.Replay.q{q}_n{n}_k{k}_d_lower"


def allowed_lower_decl_names(q: int, n: int, k: int, kind: str = "additive") -> tuple[str, ...]:
    if kind == "f4_linear":
        return (linear_witness_decl_name(q, n, k), linear_replay_decl_name(q, n, k))
    if kind == "hermitian":
        return (hermitian_witness_decl_name(q, n, k),)
    return (witness_decl_name(q, n, k), replay_decl_name(q, n, k))


REPLAY_EXPORT_PREFIXES = ("CertBounds.Replay.", "CertBounds.LinearReplay.")


def regenerated_replay_lower_value(cell: Mapping[str, Any]) -> int | None:
    """Return active certified.d_lower.value iff active d_lower is an L3 Replay/LinearReplay export.

    When an L3 replay lower bound is superseded into ``history`` by an L2 bound
    (``stabilizer_and_lrat`` or ``propagation_step``) without regenerating the Lean
    replay modules, the Lean replay declaration continues to prove the superseded
    record's own ``bound_value`` rather than the active L2 value.
    """
    active = (cell.get("certified") or {}).get("d_lower")
    if not isinstance(active, Mapping) or active.get("trust_level") != "L3":
        return None
    cert = active.get("certificate")
    if not isinstance(cert, Mapping) or cert.get("certificate_kind") != "lean_theorem":
        return None
    decl = cert.get("lean_decl")
    if not isinstance(decl, str) or not decl.startswith(REPLAY_EXPORT_PREFIXES):
        return None
    val = active.get("value")
    return val if _is_int(val) else None


def _lean_theorem_lower_obligation(
    *,
    cert_ptr: Mapping[str, Any],
    scope: Mapping[str, Any],
    bound_value: Any,
    direction: str | None,
    q: Any,
    n: Any,
    k: Any,
    superseded: bool = False,
    active_lower_value: Any = None,
) -> dict[str, Any]:
    """Obligation for an L3 `lean_theorem` d_lower bound (fails closed otherwise).

    Wired only for `direction == "lower"` on cells whose `lean_decl` is exactly
    `CertBounds.Witnesses.q<q>_n<n>_k<k>_d_lower` or
    `CertBounds.Replay.q<q>_n<n>_k<k>_d_lower`. The scope family must be
    an additive stabilizer family (the Lean statements quantify over additive
    stabilizer codes, which contain every such family). A degenerate scope maps to
    `CertBounds.Spec.LowerBound p m n k d`; a pure scope maps to
    `CertBounds.Pure.PureLowerBound p m n k d`, which also requires nonzero
    stabilizer elements to have weight >= d. Statements are generated from the
    cell's own parameters and scope.
    At `k = 0` only `distance_mode == "pure"` is accepted: `Spec.LowerBound` is
    vacuous there (the stabilizer is Lagrangian, so `N(S) minus S` is empty), while
    `Pure.PureLowerBound` requires every nonzero normalizer vector to have weight
    >= d, and N(S) = S at k = 0.
    """
    if direction != "lower":
        raise L3Unsupported("lean_theorem is wired to the comparator only for d_lower")
    if not (_is_int(q) and _is_int(n) and _is_int(k)):
        raise L3Unsupported("cell parameters must be integers")
    if prime_power(q) is None:
        raise L3Unsupported(f"q={q!r} is not a prime power")
    if n < 1 or k < 0 or k > n:
        raise L3Unsupported("lean_theorem d_lower requires n >= 1 and 0 <= k <= n")
    mode = scope.get("distance_mode")
    if k == 0 and mode != "pure":
        raise L3Unsupported(
            "lean_theorem d_lower at k = 0 requires scope.distance_mode 'pure' "
            "(Spec.LowerBound is vacuous there)"
        )
    if not _is_int(bound_value) or bound_value < 1:
        raise L3Unsupported("bound value must be a positive integer")
    if scope.get("code_family") not in LOWER_WITNESS_SCOPE_FAMILIES:
        raise L3Unsupported(
            f"scope.code_family={scope.get('code_family')!r}: the Lean lower-bound witness statements cover additive stabilizer families only"
        )
    if mode not in {"degenerate", "pure"}:
        raise L3Unsupported(f"scope.distance_mode={mode!r} must be 'degenerate' or 'pure'")
    if scope.get("assumptions"):
        raise L3Unsupported("scope.assumptions must be empty")
    decl = cert_ptr.get("lean_decl")
    scope_kind = lower_statement_kind(scope, q)
    if superseded:
        # A superseded (history) L3 record is checked against the statement it was
        # certified with, which is named by its own declaration.  The active record is
        # always held to the statement required by its scope family.
        if isinstance(decl, str) and decl.endswith("_hermitian"):
            kind = "hermitian"
        elif isinstance(decl, str) and decl.endswith("_f4_linear"):
            kind = "f4_linear"
        else:
            kind = "additive"
    else:
        kind = scope_kind
    expected = allowed_lower_decl_names(q, n, k, kind)
    if decl not in expected:
        raise L3Unsupported(
            f"lean_decl={decl!r} does not match a pinned {kind} lower-bound declaration for this cell "
            f"({', '.join(expected)}); the scope family {scope.get('code_family')!r} requires the "
            f"{kind} Lean statement"
        )
    if superseded and LOWER_STATEMENT_FAMILY_RANK[kind] < LOWER_STATEMENT_FAMILY_RANK[scope_kind]:
        raise L3Unsupported(
            f"superseded lean_decl={decl!r} proves the {kind} family, which does not imply "
            f"the recorded scope family {scope.get('code_family')!r}"
        )
    checked_value = bound_value
    if (
        superseded
        and isinstance(decl, str)
        and decl.startswith(REPLAY_EXPORT_PREFIXES)
        and _is_int(active_lower_value)
        and active_lower_value > bound_value
    ):
        # The replay exports are regenerated from the registry, so a replay node states the
        # cell's active d_lower value.  A superseded record that named the same export at a
        # smaller value is checked against the current, stronger statement: every lower-bound
        # statement says "every nonzero vector of the relevant set has weight >= d", which
        # implies the same statement for any smaller d.  Witness seeds are never regenerated
        # and are always checked at their recorded value.
        checked_value = active_lower_value
    if kind == "hermitian":
        statement = hermitian_canonical_statement(n, k, checked_value, mode)
    elif kind == "f4_linear":
        statement = linear_canonical_statement(n, k, checked_value, mode)
    else:
        statement = canonical_statement(q, n, k, "lower", checked_value, mode)
    return {
        "lean_decl": decl,
        "statement": statement,
        "direction": "lower",
        "q": q,
        "n": n,
        "k": k,
        "value": bound_value,
    }


def _bound_entries(cell: Mapping[str, Any]) -> Iterable[tuple[str, str, Mapping[str, Any]]]:
    certified = cell.get("certified") or {}
    for direction, key in (("lower", "d_lower"), ("upper", "d_upper")):
        b = certified.get(key)
        if isinstance(b, Mapping):
            yield direction, f"/certified/{key}", b
    for idx, entry in enumerate(cell.get("subfamily_bounds") or []):
        if isinstance(entry, Mapping) and isinstance(entry.get("bound"), Mapping):
            yield str(entry.get("direction", "")), f"/subfamily_bounds/{idx}/bound", entry["bound"]
    for idx, entry in enumerate(cell.get("history") or []):
        if isinstance(entry, Mapping) and isinstance(entry.get("bound"), Mapping):
            yield str(entry.get("direction", "")), f"/history/{idx}/bound", entry["bound"]


def collect_cell_obligations(repo_root: Path) -> tuple[list[dict[str, Any]], list[str]]:
    """Collect comparator obligations for every Lean-backed bound in cells/ (errors fail closed)."""
    obligations: list[dict[str, Any]] = []
    errors: list[str] = []
    cells_dir = repo_root / "cells"
    for path in sorted(cells_dir.rglob("*.yaml")) if cells_dir.is_dir() else []:
        try:
            cell = yaml.load(
                path.read_text(encoding="utf-8"),
                Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader),
            )
        except (OSError, yaml.YAMLError) as exc:
            errors.append(f"{path}: unreadable cell ({exc})")
            continue
        if not isinstance(cell, Mapping):
            continue
        params = cell.get("parameters") or {}
        active_lower = regenerated_replay_lower_value(cell)
        label = path.relative_to(repo_root).as_posix()
        for direction, pointer, bound in _bound_entries(cell):
            cert = bound.get("certificate")
            if not isinstance(cert, Mapping) or cert.get("certificate_kind") not in {"closed_form_bound", "lean_theorem"}:
                continue
            try:
                ob = l3_obligation(
                    cert_ptr=cert,
                    scope=bound.get("scope") or {},
                    bound_value=bound.get("value"),
                    direction=direction,
                    q=params.get("q"),
                    n=params.get("n"),
                    k=params.get("k"),
                    superseded=pointer.startswith("/history/"),
                    active_lower_value=active_lower if direction == "lower" else None,
                )
            except L3Unsupported as exc:
                errors.append(f"{label}{pointer}: {exc}")
                continue
            ob["cell"] = label
            ob["cell_id"] = cell.get("cell_id")
            ob["pointer"] = pointer
            obligations.append(ob)
    return obligations, errors


def file_sha256(path: Path) -> str:
    return "sha256:" + hashlib.sha256(path.read_bytes()).hexdigest()


def verify_pins(repo_root: Path) -> list[str]:
    errors = []
    for rel, pin in ((SPEC_REL, SPEC_SHA256), (COMPARATOR_REL, COMPARATOR_SHA256)):
        path = repo_root / rel
        if not path.is_file():
            errors.append(f"{rel}: missing")
            continue
        got = file_sha256(path)
        if got != pin:
            errors.append(f"{rel}: sha256 {got} does not match pinned {pin}")
    return errors


def render_check_file(checks: Iterable[tuple[str, str]], *, preamble: str = "") -> tuple[str, list[int]]:
    """Render a Lean file running `#certbounds_l3_check` for each (decl, statement); return (text, line numbers)."""
    lines = ["import CertBounds.Comparator", "import CertBounds", ""]
    if preamble:
        lines.extend(preamble.rstrip("\n").split("\n"))
        lines.append("")
    check_lines: list[int] = []
    for decl, statement in checks:
        if not LEAN_DECL_RE.fullmatch(decl):
            raise L3Unsupported(f"refusing to render non-identifier lean_decl {decl!r}")
        lines.append(f"#certbounds_l3_check {decl} : {statement}")
        check_lines.append(len(lines))
    return "\n".join(lines) + "\n", check_lines


def _find_lake(lake: str | None) -> str | None:
    if lake:
        return lake
    env = os.environ.get("CERTBOUNDS_LAKE")
    if env:
        return env
    found = shutil.which("lake")
    if found:
        return found
    home = Path.home() / ".elan" / "bin" / "lake"
    return str(home) if home.is_file() else None


def _run_lean_file(repo_root: Path, rel: Path, text: str, lake: str, timeout: int) -> tuple[int, str]:
    path = repo_root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    proc = subprocess.run(
        [lake, "env", "lean", str(path.relative_to(repo_root / LEAN_DIR_REL))],
        cwd=str(repo_root / LEAN_DIR_REL),
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    return proc.returncode, (proc.stdout or "") + (proc.stderr or "")


def _messages_by_line(output: str) -> dict[int, list[tuple[str, str]]]:
    by_line: dict[int, list[tuple[str, str]]] = {}
    current: tuple[int, str, list[str]] | None = None
    for raw in output.splitlines():
        m = _LINE_RE.match(raw)
        if m:
            if current is not None:
                by_line.setdefault(current[0], []).append((current[1], "\n".join(current[2])))
            current = (int(m.group("line")), m.group("sev"), [m.group("msg")])
        elif current is not None:
            current[2].append(raw)
    if current is not None:
        by_line.setdefault(current[0], []).append((current[1], "\n".join(current[2])))
    return by_line


_OK_RE = re.compile(r"CERTBOUNDS_L3_OK (?P<decl>[^\s]+) axioms=")


def _ok_counts(output: str) -> dict[str, int]:
    counts: dict[str, int] = {}
    for raw in output.splitlines():
        m = _OK_RE.search(raw)
        if m:
            counts[m.group("decl")] = counts.get(m.group("decl"), 0) + 1
    return counts


def _statuses(
    checks: list[tuple[str, int]], by_line: dict[int, list[tuple[str, str]]], output: str
) -> list[tuple[bool, str]]:
    """A check passes iff Lean reported no error on its line and logged CERTBOUNDS_L3_OK for its decl.

    Lean prints the OK info without a position, so OK lines are matched by declaration and
    count: every error-free check of a declaration needs its own OK line.
    """
    ok_counts = _ok_counts(output)
    error_free: dict[str, int] = {}
    prelim: list[tuple[bool, str]] = []
    for decl, line in checks:
        errors = [m for sev, m in by_line.get(line, []) if sev == "error"]
        if errors:
            prelim.append((False, errors[0].splitlines()[0]))
        else:
            error_free[decl] = error_free.get(decl, 0) + 1
            prelim.append((True, "CERTBOUNDS_L3_OK"))
    out: list[tuple[bool, str]] = []
    for (decl, _line), (passed, detail) in zip(checks, prelim):
        if passed and ok_counts.get(decl, 0) < error_free.get(decl, 0):
            out.append((False, "missing CERTBOUNDS_L3_OK message"))
        else:
            out.append((passed, detail))
    return out


def _default_l3_workers(n_obligations: int, workers: int | None) -> int:
    if workers is not None:
        return max(1, min(workers, max(1, n_obligations)))
    env = os.environ.get("CERTBOUNDS_L3_WORKERS")
    if env is not None:
        try:
            return max(1, min(int(env), max(1, n_obligations)))
        except ValueError:
            pass
    if n_obligations >= 200:
        return min(2, max(1, os.cpu_count() or 1))
    return 1


def _run_comparator_chunk(
    repo_root: Path,
    rel: Path,
    chunk: list[dict[str, Any]],
    lake_bin: str,
    timeout: int,
    *,
    cleanup: bool = False,
) -> tuple[list[tuple[bool, str]], list[str], int]:
    text, lines = render_check_file((ob["lean_decl"], ob["statement"]) for ob in chunk)
    try:
        rc, output = _run_lean_file(repo_root, rel, text, lake_bin, timeout)
    finally:
        if cleanup:
            (repo_root / rel).unlink(missing_ok=True)
    by_line = _messages_by_line(output)
    statuses = _statuses([(ob["lean_decl"], ln) for ob, ln in zip(chunk, lines)], by_line, output)
    prefix = f"{rel.name}:" if rel != CHECK_FILE_REL else ""
    stray = [
        f"{prefix}line {ln}: {m.splitlines()[0]}"
        for ln, ms in by_line.items()
        if ln not in lines
        for sev, m in ms
        if sev == "error"
    ]
    return statuses, stray, rc


def run_comparator(
    repo_root: Path,
    *,
    lake: str | None = None,
    obligations: list[dict[str, Any]] | None = None,
    timeout: int = 2400,
    workers: int | None = None,
) -> dict[str, Any]:
    """Run the Lean comparator over all cell obligations and return a report dict."""
    errors = verify_pins(repo_root)
    if obligations is None:
        obligations, collect_errors = collect_cell_obligations(repo_root)
        errors.extend(collect_errors)
    report: dict[str, Any] = {
        "schema": REPORT_SCHEMA,
        "spec_sha256": SPEC_SHA256,
        "comparator_sha256": COMPARATOR_SHA256,
        "allowed_axioms": list(ALLOWED_AXIOMS),
        "lean_toolchain": (repo_root / LEAN_DIR_REL / "lean-toolchain").read_text(encoding="utf-8").strip()
        if (repo_root / LEAN_DIR_REL / "lean-toolchain").is_file()
        else None,
        "entries": [],
        "errors": errors,
        "ok": False,
    }
    if errors:
        return report
    lake_bin = _find_lake(lake)
    if lake_bin is None:
        report["errors"].append("lake not found")
        return report
    n_workers = _default_l3_workers(len(obligations), workers)
    if n_workers <= 1 or len(obligations) < 2:
        chunk_results = [_run_comparator_chunk(repo_root, CHECK_FILE_REL, obligations, lake_bin, timeout)]
    else:
        # Keep contiguous slices so entry ordering matches obligations identically.
        size = (len(obligations) + n_workers - 1) // n_workers
        chunks = [obligations[i : i + size] for i in range(0, len(obligations), size)]
        run_tag = f"{os.getpid()}_{uuid.uuid4().hex[:8]}"
        with ThreadPoolExecutor(max_workers=len(chunks)) as pool:
            futs = [
                pool.submit(
                    _run_comparator_chunk,
                    repo_root,
                    CHECK_FILE_REL.with_name(f"L3Check_{run_tag}_{idx}.lean"),
                    chunk,
                    lake_bin,
                    timeout,
                    cleanup=True,
                )
                for idx, chunk in enumerate(chunks)
            ]
            chunk_results = [f.result() for f in futs]

    statuses: list[tuple[bool, str]] = []
    stray: list[str] = []
    nonzero_rcs: list[int] = []
    for ch_statuses, ch_stray, ch_rc in chunk_results:
        statuses.extend(ch_statuses)
        stray.extend(ch_stray)
        if ch_rc != 0:
            nonzero_rcs.append(ch_rc)

    all_ok = True
    for ob, (ok, detail) in zip(obligations, statuses):
        all_ok = all_ok and ok
        entry = {key: ob.get(key) for key in ("cell", "cell_id", "pointer", "lean_decl", "statement", "direction", "q", "n", "k", "value")}
        entry["status"] = "ok" if ok else "fail"
        entry["detail"] = detail
        report["entries"].append(entry)
    if stray:
        report["errors"].extend(stray)
    if nonzero_rcs and all_ok and not stray:
        report["errors"].append(f"lean exited with code {nonzero_rcs[0]}")
    report["ok"] = all_ok and not nonzero_rcs and not report["errors"]
    return report


def validate_report(report: Any) -> list[str]:
    """Structural validation of a comparator report (pins must match this checkout's pins)."""
    if not isinstance(report, Mapping):
        return ["report is not a JSON object"]
    problems = []
    if report.get("schema") != REPORT_SCHEMA:
        problems.append(f"schema {report.get('schema')!r} != {REPORT_SCHEMA!r}")
    if report.get("spec_sha256") != SPEC_SHA256:
        problems.append("spec_sha256 does not match the pinned Lean spec")
    if report.get("comparator_sha256") != COMPARATOR_SHA256:
        problems.append("comparator_sha256 does not match the pinned comparator")
    if report.get("ok") is not True:
        problems.append("report is not ok")
    if not isinstance(report.get("entries"), list):
        problems.append("entries missing")
    return problems


_REPORT_CACHE: dict[tuple[str, float], tuple[dict[str, Any] | None, list[str]]] = {}
_REPORT_ACCEPTED_INDEX: dict[int, tuple[dict[str, Any], frozenset[tuple[str, str]]]] = {}


def load_report_from_env() -> tuple[dict[str, Any] | None, list[str]]:
    """Load the report named by $CERTBOUNDS_L3_REPORT; return (report or None, problems)."""
    path_str = os.environ.get(REPORT_ENV)
    if not path_str:
        return None, [f"{REPORT_ENV} is not set; run scripts/lean_l3_comparator.py --report <path> first"]
    path = Path(path_str)
    try:
        mtime = path.stat().st_mtime
    except OSError:
        return None, [f"{REPORT_ENV}={path_str} does not exist"]
    key = (str(path.resolve()), mtime)
    if key not in _REPORT_CACHE:
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            _REPORT_CACHE[key] = (None, [f"unreadable comparator report: {exc}"])
        else:
            problems = validate_report(data)
            valid_data = None if problems else data
            if valid_data is not None:
                _REPORT_ACCEPTED_INDEX[id(valid_data)] = (
                    valid_data,
                    frozenset(
                        (str(e["lean_decl"]), str(e["statement"]))
                        for e in valid_data.get("entries", [])
                        if isinstance(e, Mapping)
                        and e.get("status") == "ok"
                        and isinstance(e.get("lean_decl"), str)
                        and isinstance(e.get("statement"), str)
                    ),
                )
            _REPORT_CACHE[key] = (valid_data, problems)
    return _REPORT_CACHE[key]


def report_accepts(report: Mapping[str, Any], obligation: Mapping[str, Any]) -> bool:
    cached_entry = _REPORT_ACCEPTED_INDEX.get(id(report))
    if cached_entry is not None and cached_entry[0] is report:
        return (obligation.get("lean_decl"), obligation.get("statement")) in cached_entry[1]
    for entry in report.get("entries", []):
        if (
            isinstance(entry, Mapping)
            and entry.get("status") == "ok"
            and entry.get("lean_decl") == obligation["lean_decl"]
            and entry.get("statement") == obligation["statement"]
        ):
            return True
    return False


# ---------------------------------------------------------------------------
# Generated per-cell theorem module
# ---------------------------------------------------------------------------


def cell_decl_name(q: int, n: int, k: int) -> str:
    return f"CertBounds.Cells.q{q}_n{n}_k{k}_d_upper"


def render_cells_module(obligations: Iterable[Mapping[str, Any]]) -> str:
    """Render lean/CertBounds/Cells.lean: one Singleton corollary per wired cell obligation."""
    out = [
        "/-",
        "SPDX-License-Identifier: MIT",
        "",
        "Generated by `scripts/lean_l3_comparator.py --write-cells`; do not edit by hand.",
        "Each theorem instantiates `CertBounds.singleton_upperBound` at one cell's",
        "parameters. The comparator checks each statement against the one it",
        "generates from the cell record, independently of this file.",
        "-/",
        "import CertBounds.Singleton",
        "import CertBounds.Pure",
        "",
    ]
    seen = set()
    for ob in sorted(obligations, key=lambda o: o["lean_decl"]):
        if ob.get("direction") != "upper":
            # Witness lower bounds are hand-written modules (CertBounds.Witnesses.*), not generated.
            continue
        if ob["lean_decl"] in seen:
            continue
        seen.add(ob["lean_decl"])
        p, m = prime_power(ob["q"])  # type: ignore[misc]
        if ob["k"] == 0:
            out += [
                f"/-- Pure-distance quantum Singleton bound for `[[{ob['n']}, 0]]_{ob['q']}`: `d ≤ {ob['value']}`. -/",
                f"theorem {ob['lean_decl']} : {ob['statement']} := by",
                f"  haveI : Fact (Nat.Prime {p}) := ⟨by norm_num⟩",
                f"  exact CertBounds.Pure.pure_singleton_upperBound (p := {p}) (m := {m}) (n := {ob['n']})",
                "    (by norm_num) (by norm_num)",
                "",
            ]
            continue
        out += [
            f"/-- Quantum Singleton bound for `[[{ob['n']}, {ob['k']}]]_{ob['q']}`: `d ≤ {ob['value']}`. -/",
            f"theorem {ob['lean_decl']} : {ob['statement']} := by",
            f"  haveI : Fact (Nat.Prime {p}) := ⟨by norm_num⟩",
            f"  exact CertBounds.singleton_upperBound (p := {p}) (m := {m}) (n := {ob['n']}) (k := {ob['k']})",
            "    (by norm_num) (by norm_num) (by norm_num)",
            "",
        ]
    return "\n".join(out)


# ---------------------------------------------------------------------------
# Lean-level mutants (run in the Lean CI job)
# ---------------------------------------------------------------------------


def lean_mutant_cases(base: Mapping[str, Any]) -> tuple[str, list[tuple[str, str, str]]]:
    """Return (preamble, [(mutant_id, decl, statement)]) built around a passing obligation."""
    q, n, k, v, decl = base["q"], base["n"], base["k"], base["value"], base["lean_decl"]
    good = canonical_statement(q, n, k, "upper", v)
    preamble = "\n".join(
        [
            "axiom certboundsMutantAxiom : False",
            f"theorem CertBounds.Mutants.extraAxiom : {good} := certboundsMutantAxiom.elim",
            f"theorem CertBounds.Mutants.usesSorry : {good} := by sorry",
            f"theorem CertBounds.Mutants.usesNativeDecide : {good} := by",
            "  have : (10 : Nat) < 11 := by native_decide",
            f"  exact {decl}",
            f"def CertBounds.Mutants.notATheorem : {good} := {decl}",
        ]
    )
    cases = [
        ("M-L3-00-control", decl, good),
        ("M-L3-01-wrong-n", decl, canonical_statement(q, n + 1, k, "upper", v)),
        ("M-L3-02-wrong-k", decl, canonical_statement(q, n, k + 1, "upper", v)),
        ("M-L3-03-wrong-d", decl, canonical_statement(q, n, k, "upper", v - 1)),
        ("M-L3-04-flipped-direction", decl, canonical_statement(q, n, k, "lower", v)),
        ("M-L3-05-extra-axiom", "CertBounds.Mutants.extraAxiom", good),
        ("M-L3-06-sorry", "CertBounds.Mutants.usesSorry", good),
        ("M-L3-07-renamed-theorem", decl + "_renamed", good),
        ("M-L3-08-native-decide", "CertBounds.Mutants.usesNativeDecide", good),
        ("M-L3-09-not-a-theorem", "CertBounds.Mutants.notATheorem", good),
        ("M-L3-10-wrong-q", decl, canonical_statement(q + 1 if prime_power(q + 1) else q + 2, n, k, "upper", v)),
    ]
    return preamble, cases


def run_lean_mutants(repo_root: Path, base: Mapping[str, Any], *, lake: str | None = None, timeout: int = 1800) -> dict[str, Any]:
    """Every mutant must fail closed and the control must pass."""
    lake_bin = _find_lake(lake)
    if lake_bin is None:
        return {"ok": False, "errors": ["lake not found"], "results": []}
    preamble, cases = lean_mutant_cases(base)
    text, lines = render_check_file(((d, s) for _, d, s in cases), preamble=preamble)
    rc, output = _run_lean_file(repo_root, MUTANT_FILE_REL, text, lake_bin, timeout)
    by_line = _messages_by_line(output)
    statuses = _statuses([(d, ln) for (_, d, _s), ln in zip(cases, lines)], by_line, output)
    results = []
    ok_all = rc != 0  # mutants must make lean exit nonzero
    for (mid, decl, _stmt), (passed, detail) in zip(cases, statuses):
        expected = mid.endswith("control")
        good = passed == expected
        ok_all = ok_all and good
        results.append({"mutant": mid, "comparator_passed": passed, "as_expected": good, "detail": detail})
    return {"ok": ok_all, "errors": [], "results": results, "lean_exit": rc}
