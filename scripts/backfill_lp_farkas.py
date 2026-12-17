#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Deterministic, idempotent backfill of general LP Farkas upper-bound certificates.

Computes the exact LP upper bound d_upper_lp for every slot (q, n, k) with
q in {2, 3, 4, 5, 7, 8, 9}, 1 <= n <= 30, 0 <= k <= n under profile
``macwilliams_rains_shadow_general_v1`` (arXiv:quant-ph/9703048;
arXiv:1708.06298 Theorem 4), asserts soundness against all certified and
literature lower bounds in the dataset, checks contrapositive upper propagation,
and writes content-addressed ``.cert.json`` artifacts plus ``certified.d_upper``
entries (without ever touching ``certified.d_lower``) whenever a cell has no
certified upper bound or ``d_upper_lp`` strictly improves the existing one.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
from typing import Any, Mapping

import yaml

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from certbounds.lp_bounds import (  # noqa: E402
    GENERAL_PROFILE,
    LpRows,
    build_general_rows,
    rows_sha256,
    verify_farkas,
)
from certbounds.propagation import (  # noqa: E402
    load_cells_from_directories,
    validate_single_propagation_step,
)
from certbounds.semantics import jcs_sha256  # noqa: E402
from certbounds.site.data import load_site_dataset  # noqa: E402
from certbounds.stabilizer import default_field_spec  # noqa: E402

try:
    import numpy as _np  # type: ignore[import-not-found]
    from scipy.optimize import linprog as _linprog  # type: ignore[import-not-found]

    _HAS_SCIPY = True
except ImportError:
    _np = None
    _linprog = None
    _HAS_SCIPY = False

VERIFIED_AT = "2026-12-06T00:00:00Z"


def cell_path(repo_root: Path, q: int, n: int, k: int) -> Path:
    return repo_root / "cells" / f"q={q:02d}" / f"n={n:04d}" / f"k={k:04d}.yaml"


def cert_artifact_path(repo_root: Path, artifact_id: str) -> Path:
    hex64 = artifact_id.split(":", 1)[1]
    return repo_root / "certificates" / "sha256" / hex64[:2] / f"{hex64}.cert.json"


def _exact_gauss_solve(
    mat: list[list[int]], rhs: list[int],
) -> list[Fraction] | None:
    """Solve linear system M z = rhs over exact Fractions."""
    m = len(mat)
    n = len(mat[0]) if m else 0
    aug = [[Fraction(v) for v in row] + [Fraction(b)] for row, b in zip(mat, rhs, strict=True)]
    piv_cols: list[int] = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if aug[i][c] != 0), None)
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        sc = aug[r][c]
        aug[r] = [v / sc for v in aug[r]]
        for i in range(m):
            if i != r and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [a - fac * b for a, b in zip(aug[i], aug[r])]
        piv_cols.append(c)
        r += 1
    for i in range(r, m):
        if aug[i][-1] != 0:
            return None
    sol = [Fraction(0)] * n
    for idx, c in enumerate(piv_cols):
        sol[c] = aug[idx][-1]
    return sol


def _primitive_integer_dual(
    ye_f: list[Fraction], yu_f: list[Fraction],
) -> tuple[list[int], list[int]]:
    combined = ye_f + yu_f
    denom = math.lcm(*(f.denominator for f in combined)) if combined else 1
    ints = [int(f * denom) for f in combined]
    divisor = math.gcd(*ints) or 1
    ints = [v // divisor for v in ints]
    return ints[: len(ye_f)], ints[len(ye_f) :]


def _solve_farkas_highs(rows: LpRows) -> tuple[list[int], list[int]] | str | None:
    """Fast L1 HiGHS dual solve + exact active-basis Fraction rationalization."""
    if not _HAS_SCIPY:
        return "FALLBACK"
    m_eq, m_ub, ncol = len(rows.eq_rows), len(rows.ub_rows), rows.width
    e_mat = _np.array(rows.eq_rows, dtype=float)
    u_mat = _np.array(rows.ub_rows, dtype=float)
    b_eq = _np.array(rows.eq_rhs, dtype=float)
    b_ub = _np.array(rows.ub_rhs, dtype=float)
    s_eq = _np.maximum(1.0, _np.max(_np.abs(_np.column_stack([e_mat, b_eq])), axis=1))
    s_ub = _np.maximum(1.0, _np.max(_np.abs(_np.column_stack([u_mat, b_ub])), axis=1))
    es = e_mat / s_eq[:, None]
    us = u_mat / s_ub[:, None]
    bes = b_eq / s_eq
    bus = b_ub / s_ub

    c = _np.concatenate([_np.ones(m_eq), _np.ones(m_eq), _np.ones(m_ub)])
    a_ub_raw = _np.hstack([-es.T, es.T, -us.T])
    rnorm = _np.maximum(1e-300, _np.max(_np.abs(a_ub_raw), axis=1))
    a_ub = a_ub_raw / rnorm[:, None]
    a_eq = _np.concatenate([bes, -bes, bus])[None, :]
    res = _linprog(
        c,
        A_ub=a_ub,
        b_ub=_np.zeros(ncol),
        A_eq=a_eq,
        b_eq=_np.array([-1.0]),
        bounds=(0.0, None),
        method="highs",
    )
    if not res.success:
        return None

    ys = res.x[:m_eq] - res.x[m_eq : 2 * m_eq]
    us_vec = res.x[2 * m_eq :]
    slacks = -(a_ub @ res.x)
    for tol in (1e-9, 1e-11, 1e-8, 1e-7, 1e-13):
        act_eq = [i for i in range(m_eq) if abs(ys[i]) > tol]
        act_ub = [j for j in range(m_ub) if us_vec[j] > tol]
        tight = [col for col in range(ncol) if abs(slacks[col]) <= max(tol * 10, 1e-8)]
        if not (act_eq or act_ub):
            continue
        sys_rows = [
            [rows.eq_rows[i][col] for i in act_eq] + [rows.ub_rows[j][col] for j in act_ub]
            for col in tight
        ]
        sys_rhs = [0] * len(tight)
        sys_rows.append([rows.eq_rhs[i] for i in act_eq] + [rows.ub_rhs[j] for j in act_ub])
        sys_rhs.append(-1)
        sol = _exact_gauss_solve(sys_rows, sys_rhs)
        if sol is None:
            continue
        ye_f = [Fraction(0)] * m_eq
        yu_f = [Fraction(0)] * m_ub
        for idx, i in enumerate(act_eq):
            ye_f[i] = sol[idx]
        for idx, j in enumerate(act_ub):
            yu_f[j] = sol[len(act_eq) + idx]
        if any(v < 0 for v in yu_f):
            continue
        ye, yu = _primitive_integer_dual(ye_f, yu_f)
        if verify_farkas(rows, ye, yu)[0]:
            return ye, yu

    # Secondary rationalization via limit_denominator if basis had near-degenerate slacks
    y_unscaled = ys / s_eq
    u_unscaled = _np.maximum(0.0, us_vec) / s_ub
    for max_den in (10**8, 10**12, 10**16):
        ye_f = [Fraction(float(v)).limit_denominator(max_den) for v in y_unscaled]
        yu_f = [Fraction(float(v)).limit_denominator(max_den) for v in u_unscaled]
        ye, yu = _primitive_integer_dual(ye_f, yu_f)
        if verify_farkas(rows, ye, yu)[0]:
            return ye, yu
    return "FALLBACK"


def solve_farkas_fraction_simplex(rows: LpRows) -> tuple[list[int], list[int]] | None:
    """Pure-stdlib exact Fraction Dual Phase-I simplex solver."""
    m_eq, m_ub, ncol = len(rows.eq_rows), len(rows.ub_rows), rows.width
    if rows.eq_rows[0] != [1] + [0] * (rows.width - 1) or rows.eq_rhs[0] != 1:
        raise ValueError("Expected row 0 to normalize A_0 = 1")
    n_free = m_eq - 1
    n_nonneg = m_ub + ncol

    free_mat: list[list[Fraction]] = []
    nonneg_mat: list[list[Fraction]] = []
    rhs: list[Fraction] = []
    for c in range(ncol):
        fy = [
            Fraction(rows.eq_rows[i][c] - (rows.eq_rhs[i] if c == 0 else 0))
            for i in range(1, m_eq)
        ]
        fu = [
            Fraction(rows.ub_rows[j][c] - (rows.ub_rhs[j] if c == 0 else 0))
            for j in range(m_ub)
        ]
        fs = [Fraction(-1 if sc == c else 0) for sc in range(ncol)]
        free_mat.append(fy)
        nonneg_mat.append(fu + fs)
        rhs.append(Fraction(1 if c == 0 else 0))

    piv_rows: list[tuple[int, int]] = []
    used_row = [False] * ncol
    for f_idx in range(n_free):
        candidates = [r for r in range(ncol) if not used_row[r] and free_mat[r][f_idx] != 0]
        if not candidates:
            continue
        piv_r = min(candidates, key=lambda r: (rhs[r] != 0, abs(free_mat[r][f_idx].numerator)))
        used_row[piv_r] = True
        inv = Fraction(1) / free_mat[piv_r][f_idx]
        free_mat[piv_r] = [v * inv for v in free_mat[piv_r]]
        nonneg_mat[piv_r] = [v * inv for v in nonneg_mat[piv_r]]
        rhs[piv_r] = rhs[piv_r] * inv
        for r in range(ncol):
            if r != piv_r and free_mat[r][f_idx] != 0:
                fac = free_mat[r][f_idx]
                free_mat[r] = [a - fac * b for a, b in zip(free_mat[r], free_mat[piv_r])]
                nonneg_mat[r] = [a - fac * b for a, b in zip(nonneg_mat[r], nonneg_mat[piv_r])]
                rhs[r] = rhs[r] - fac * rhs[piv_r]
        piv_rows.append((f_idx, piv_r))

    rem_rows = [r for r in range(ncol) if not used_row[r]]
    m = len(rem_rows)
    if m == 0:
        x_nonneg = [Fraction(0)] * n_nonneg
    else:
        norm_rows: list[list[Fraction]] = []
        norm_rhs: list[Fraction] = []
        for r in rem_rows:
            row = nonneg_mat[r][:]
            b = rhs[r]
            if b < 0:
                row = [-v for v in row]
                b = -b
            norm_rows.append(row)
            norm_rhs.append(b)

        used_unit_col: set[int] = set()
        row_basis: list[int | None] = [None] * m
        for i in range(m):
            for col in range(n_nonneg):
                if (
                    col not in used_unit_col
                    and norm_rows[i][col] == 1
                    and all(norm_rows[r_i][col] == 0 for r_i in range(m) if r_i != i)
                ):
                    row_basis[i] = col
                    used_unit_col.add(col)
                    break

        art_cols: list[int] = []
        art_map: dict[int, int] = {}
        for i in range(m):
            if row_basis[i] is None:
                art_col = n_nonneg + len(art_cols)
                art_cols.append(art_col)
                art_map[i] = len(art_cols) - 1
                row_basis[i] = art_col
        n_art = len(art_cols)
        total_cols = n_nonneg + n_art

        tab: list[list[Fraction]] = []
        for i in range(m):
            ext = [Fraction(0)] * n_art
            if i in art_map:
                ext[art_map[i]] = Fraction(1)
            tab.append(norm_rows[i] + ext + [norm_rhs[i]])
        basis = [c for c in row_basis if c is not None]

        if n_art > 0:
            obj = [Fraction(1 if j >= n_nonneg else 0) for j in range(total_cols)] + [Fraction(0)]
            for i in range(m):
                if basis[i] >= n_nonneg:
                    obj = [a - b for a, b in zip(obj, tab[i])]

            pivots = 0
            zero = Fraction(0)
            while True:
                if pivots < 40:
                    entering = min(range(total_cols), key=lambda j: (obj[j], j))
                    if obj[entering] >= zero:
                        break
                else:
                    entering_opt = next((j for j in range(total_cols) if obj[j] < zero), None)
                    if entering_opt is None:
                        break
                    entering = entering_opt
                best_i: int | None = None
                best_ratio: Fraction | None = None
                for i in range(m):
                    aij = tab[i][entering]
                    if aij > zero:
                        ratio = tab[i][-1] / aij
                        if (
                            best_ratio is None
                            or ratio < best_ratio
                            or (ratio == best_ratio and best_i is not None and basis[i] < basis[best_i])
                        ):
                            best_ratio = ratio
                            best_i = i
                if best_i is None:
                    break
                inv = Fraction(1) / tab[best_i][entering]
                p_row = [v * inv for v in tab[best_i]]
                tab[best_i] = p_row
                for i in range(m):
                    if i != best_i and tab[i][entering] != zero:
                        fac = tab[i][entering]
                        tab[i] = [a - fac * b for a, b in zip(tab[i], p_row)]
                fac_o = obj[entering]
                obj = [a - fac_o * b for a, b in zip(obj, p_row)]
                basis[best_i] = entering
                pivots += 1

            if obj[-1] != zero:
                return None

        x_nonneg = [Fraction(0)] * n_nonneg
        for i, col in enumerate(basis):
            if col < n_nonneg:
                x_nonneg[col] = tab[i][-1]

    y_eq_f = [Fraction(0)] * m_eq
    for f_idx, piv_r in piv_rows:
        y_eq_f[f_idx + 1] = rhs[piv_r] - sum(
            nonneg_mat[piv_r][j] * x_nonneg[j] for j in range(n_nonneg) if x_nonneg[j] != 0
        )
    y_ub_f = x_nonneg[:m_ub]
    y_eq_f[0] = (
        -Fraction(1)
        - sum(rows.eq_rhs[i] * y_eq_f[i] for i in range(1, m_eq))
        - sum(rows.ub_rhs[j] * y_ub_f[j] for j in range(m_ub))
    )
    ye, yu = _primitive_integer_dual(y_eq_f, y_ub_f)
    valid, reason = verify_farkas(rows, ye, yu)
    if not valid:
        raise RuntimeError(f"Internal Farkas solver produced invalid dual: {reason}")
    return ye, yu


def solve_farkas_dual(rows: LpRows) -> tuple[list[int], list[int]] | None:
    """Solve for an exact verified integer Farkas dual, or None if primal-feasible."""
    res = _solve_farkas_highs(rows)
    if res == "FALLBACK":
        return solve_farkas_fraction_simplex(rows)
    return res  # type: ignore[return-value]


def index_existing_general_certs(
    repo_root: Path,
) -> dict[tuple[int, int, int, int], tuple[str, dict[str, Any]]]:
    """Index committed general_v1 certificates keyed by (q, n, k, d_target)."""
    cert_dir = repo_root / "certificates" / "sha256"
    index: dict[tuple[int, int, int, int], tuple[str, dict[str, Any]]] = {}
    if not cert_dir.is_dir():
        return index
    for path in sorted(cert_dir.glob("*/*.cert.json")):
        try:
            cert = json.loads(path.read_text(encoding="utf-8"))
        except Exception:
            continue
        if cert.get("certificate_kind") != "lp_farkas_exact":
            continue
        proof = cert.get("lp_farkas") or {}
        if proof.get("encoding_profile") != GENERAL_PROFILE:
            continue
        params = cert.get("parameters") or {}
        q, n, k, dt = params.get("q"), params.get("n"), params.get("k"), params.get("d_target")
        if not all(type(v) is int for v in (q, n, k, dt)):
            continue
        rows = build_general_rows(q, n, k, dt)
        if proof.get("rows_sha256") != rows_sha256(rows):
            continue
        try:
            ye = [int(v) for v in proof.get("y_eq", [])]
            yu = [int(v) for v in proof.get("y_ub", [])]
        except Exception:
            continue
        if not verify_farkas(rows, ye, yu)[0]:
            continue
        art_id = jcs_sha256(cert)
        if path.name != f"{art_id.split(':', 1)[1]}.cert.json":
            continue
        index.setdefault((q, n, k, dt), (art_id, cert))
    return index


def build_cert_payload(
    q: int, n: int, k: int, d_target: int, y_eq: list[int], y_ub: list[int],
) -> tuple[str, dict[str, Any]]:
    rows = build_general_rows(q, n, k, d_target)
    valid, reason = verify_farkas(rows, y_eq, y_ub)
    if not valid:
        raise RuntimeError(f"Refusing to build invalid certificate for ({q},{n},{k},{d_target}): {reason}")
    cert: dict[str, Any] = {
        "cert_schema_version": "1.2",
        "certificate_kind": "lp_farkas_exact",
        "field_spec": default_field_spec(q),
        "parameters": {
            "q": q,
            "n": n,
            "k": k,
            "distance_mode": "pure" if k == 0 else "degenerate",
            "d_target": d_target,
        },
        "lp_farkas": {
            "encoding_profile": GENERAL_PROFILE,
            "rows_sha256": rows_sha256(rows),
            "y_eq": [str(v) for v in y_eq],
            "y_ub": [str(v) for v in y_ub],
        },
    }
    return jcs_sha256(cert), cert


def _proves_text(q: int, n: int, k: int, d_target: int) -> str:
    d_upper = d_target - 1
    if k == 0:
        return (
            f"Exact-integer Farkas dual for the quantum MacWilliams and generalized shadow linear "
            f"program (arXiv:quant-ph/9703048; arXiv:1708.06298 Theorem 4) of pure ((n={n}, K=1, "
            f"d>={d_target}))_{q} quantum codes (profile {GENERAL_PROFILE}). The program is "
            f"infeasible, certifying d_upper = {d_upper}."
        )
    return (
        f"Exact-integer Farkas dual for the degenerate Shor-Laflamme MacWilliams and generalized "
        f"shadow linear program (arXiv:quant-ph/9703048; arXiv:1708.06298 Theorem 4) of general "
        f"((n={n}, K={q}^{k}, d>={d_target}))_{q} quantum codes (profile {GENERAL_PROFILE}). The "
        f"program is infeasible, certifying d_upper = {d_upper}."
    )


def build_upper_bound_entry(
    q: int, n: int, k: int, d_upper: int, artifact_id: str,
) -> dict[str, Any]:
    return {
        "value": d_upper,
        "trust_level": "L2",
        "verification_id": artifact_id,
        "scope": {
            "code_family": "general_quantum",
            "distance_mode": "pure" if k == 0 else "degenerate",
            "assumptions": [],
            "proves": _proves_text(q, n, k, d_upper + 1),
        },
        "certificate": {
            "certificate_kind": "lp_farkas_exact",
            "artifact_id": artifact_id,
        },
        "credits": {
            "verification": [
                {"name": "CertBounds lp_farkas_exact checker", "role": "system"},
            ],
        },
        "verified_at": VERIFIED_AT,
    }


def _dump_yaml(data: Any) -> str:
    return yaml.safe_dump(data, sort_keys=False, allow_unicode=True, width=100)


def render_updated_cell_yaml(
    path: Path, q: int, n: int, k: int, new_upper: dict[str, Any],
) -> str:
    """Return updated YAML text setting/superseding certified.d_upper without touching d_lower."""
    if not path.exists():
        data = {
            "schema_version": "1.2",
            "record_type": "cell",
            "cell_id": f"q{q}-n{n}-k{k}",
            "parameters": {"q": q, "n": n, "k": k},
            "default_family": "additive_stabilizer",
            "certified": {"d_upper": new_upper},
            "history": [],
            "disputes": [],
        }
        return _dump_yaml(data)

    text = path.read_text(encoding="utf-8")
    data = yaml.safe_load(text)
    old_upper = (data.get("certified") or {}).get("d_upper")

    new_block_txt = _dump_yaml({"d_upper": new_upper})
    indented_new = [
        ("  " + line if line.strip() else line)
        for line in new_block_txt.splitlines(keepends=True)
    ]
    lines = text.splitlines(keepends=True)
    if lines and not lines[-1].endswith("\n"):
        lines[-1] += "\n"

    cidx = next((i for i, l in enumerate(lines) if l.rstrip("\n") == "certified:"), None)
    cidx_inline = next(
        (
            i
            for i, l in enumerate(lines)
            if l.rstrip("\n") in {"certified: {}", "certified: null", "certified: ~"}
        ),
        None,
    )
    if old_upper is None:
        if cidx_inline is not None:
            lines[cidx_inline : cidx_inline + 1] = ["certified:\n"] + indented_new
        elif cidx is None:
            pos = next(
                (
                    i
                    for i, l in enumerate(lines)
                    if l.startswith("history:") or l.startswith("disputes:")
                ),
                len(lines),
            )
            lines[pos:pos] = ["certified:\n"] + indented_new
        else:
            # Append d_upper at the end of the certified: block (after d_lower if present)
            end_cert = cidx + 1
            while end_cert < len(lines):
                l = lines[end_cert]
                if l.startswith("  "):
                    end_cert += 1
                elif l.strip() == "" and end_cert + 1 < len(lines) and lines[end_cert + 1].startswith("  "):
                    end_cert += 1
                else:
                    break
            lines[end_cert:end_cert] = indented_new
        rendered = "".join(lines)
        parsed = yaml.safe_load(rendered)
        if (parsed.get("certified") or {}).get("d_lower") != (data.get("certified") or {}).get("d_lower"):
            raise RuntimeError(f"{path}: textual insert unexpectedly altered certified.d_lower")
        if (parsed.get("certified") or {}).get("d_upper") != new_upper:
            raise RuntimeError(f"{path}: textual insert failed round-trip check on certified.d_upper")
        return rendered

    if old_upper["value"] <= new_upper["value"]:
        raise RuntimeError(
            f"{path}: refusing to overwrite certified.d_upper={old_upper['value']} with {new_upper['value']}"
        )
    if cidx is None:
        raise RuntimeError(f"{path}: certified key not found for textual supersede")

    start = next(
        i for i in range(cidx + 1, len(lines)) if lines[i].rstrip("\n") == "  d_upper:"
    )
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
        [{"direction": "upper", "superseded_at": VERIFIED_AT, "bound": old_parsed}]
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
    return rendered


def check_contrapositive_upper_propagation(
    lp_uppers: Mapping[tuple[int, int, int], int],
    q_values: tuple[int, ...],
    n_max: int,
) -> list[tuple[str, str, str, int, int]]:
    """Return any (rule, premise_cid, child_cid, derived_val, child_lp_val) where propagation beats LP."""
    improvements: list[tuple[str, str, str, int, int]] = []
    for (q, n, k), u_val in sorted(lp_uppers.items()):
        if k == 0:
            continue
        premise_bound = {
            "value": u_val,
            "trust_level": "L2",
            "scope": {
                "code_family": "general_quantum",
                "distance_mode": "degenerate",
                "assumptions": [],
            },
        }
        for rule, dn, dk, cand_val in (
            ("lengthening", n - 1, k, u_val),
            ("puncturing", n + 1, k, u_val + 1),
            ("subcode", n, k + 1, u_val),
        ):
            if not (1 <= dn <= n_max and 1 <= dk <= dn):
                continue
            target_fam = "additive_stabilizer" if q in (2, 3) else "fq_linear_stabilizer"
            derived_bound = {
                "value": cand_val,
                "trust_level": "L2",
                "scope": {
                    "code_family": target_fam,
                    "distance_mode": "degenerate",
                    "assumptions": [],
                },
            }
            chk = validate_single_propagation_step(
                rule=rule,
                direction="upper",
                parent_params={"q": q, "n": n, "k": k},
                premise_bound=premise_bound,
                derived_params={"q": q, "n": dn, "k": dk},
                derived_bound=derived_bound,
            )
            child_lp = lp_uppers[(q, dn, dk)]
            if chk.ok and cand_val < child_lp:
                improvements.append((rule, f"q{q}-n{n}-k{k}", f"q{q}-n{dn}-k{dk}", cand_val, child_lp))
    return improvements


def run_backfill(
    repo_root: Path,
    *,
    q_values: tuple[int, ...] = (2, 3, 4, 5, 7, 8, 9),
    n_max: int = 30,
    check_only: bool = False,
    apply_cached_only: bool = False,
) -> int:
    dataset = load_site_dataset(repo_root)
    cells_on_disk, load_diags = load_cells_from_directories([repo_root / "cells"], repo_root=repo_root)
    if load_diags:
        raise RuntimeError("Failed loading cells/: " + "; ".join(d.format() for d in load_diags))

    cert_index = index_existing_general_certs(repo_root)
    lp_uppers: dict[tuple[int, int, int], int] = {}
    chosen_certs: dict[tuple[int, int, int], tuple[str, dict[str, Any]]] = {}

    for q in q_values:
        for n in range(1, n_max + 1):
            for k in range(n + 1):
                cid = f"q{q}-n{n}-k{k}"
                slot = dataset.left_to_certify[cid]
                if k == n:
                    lp_uppers[(q, n, k)] = 1
                    continue

                singleton = n // 2 + 1 if k == 0 else (n - k) // 2 + 1
                existing_record = cells_on_disk[cid][1] if cid in cells_on_disk else None
                existing_du = (existing_record.get("certified") or {}).get("d_upper") if existing_record else None
                existing_val = existing_du["value"] if isinstance(existing_du, Mapping) else None

                if apply_cached_only:
                    cached_hits = [
                        (dt, info)
                        for (cq, cn, ck, dt), info in cert_index.items()
                        if (cq, cn, ck) == (q, n, k)
                    ]
                    if cached_hits:
                        dt_min, info = min(cached_hits, key=lambda item: item[0])
                        d_up = dt_min - 1
                        if d_up < slot.d_lower.value:
                            raise AssertionError(
                                f"SOUNDNESS VIOLATION on {cid}: d_upper_lp={d_up} < d_lower={slot.d_lower.value}"
                            )
                        lp_uppers[(q, n, k)] = d_up
                        chosen_certs[(q, n, k)] = info
                    else:
                        if existing_val is None:
                            raise RuntimeError(
                                f"--apply-cached: missing cached certificate for uncertified cell {cid}"
                            )
                        lp_uppers[(q, n, k)] = existing_val
                    continue

                d_up: int | None = None
                best_cert: tuple[str, dict[str, Any]] | None = None
                force_exact = False
                for dt in range(singleton + 1, 1, -1):
                    cached = cert_index.get((q, n, k, dt))
                    if cached is not None:
                        d_up = dt - 1
                        best_cert = cached
                        continue
                    rows = build_general_rows(q, n, k, dt)
                    dual = (
                        solve_farkas_fraction_simplex(rows)
                        if force_exact
                        else solve_farkas_dual(rows)
                    )
                    if dual is None and dt == singleton + 1 and _HAS_SCIPY and not force_exact:
                        force_exact = True
                        dual = solve_farkas_fraction_simplex(rows)
                    if dual is not None:
                        d_up = dt - 1
                        best_cert = build_cert_payload(q, n, k, dt, dual[0], dual[1])
                    else:
                        break

                if d_up is None or best_cert is None or d_up > singleton:
                    raise AssertionError(
                        f"Failed to certify at least Singleton ceiling {singleton} on {cid} (got {d_up})"
                    )
                if d_up < slot.d_lower.value:
                    raise AssertionError(
                        f"SOUNDNESS VIOLATION on {cid}: d_upper_lp={d_up} < d_lower={slot.d_lower.value}"
                    )
                lp_uppers[(q, n, k)] = d_up
                chosen_certs[(q, n, k)] = best_cert

    if not apply_cached_only and set(q_values) >= {2, 3, 4} and n_max == 30:
        prop_improvements = check_contrapositive_upper_propagation(lp_uppers, q_values, n_max)
        if prop_improvements:
            raise AssertionError(
                f"Contrapositive upper propagation beat LP on: {prop_improvements[:5]}"
            )

    certs_written = 0
    cells_created = 0
    cells_added_upper = 0
    cells_tightened_upper = 0
    pending_changes = 0

    for q in q_values:
        for n in range(1, n_max + 1):
            for k in range(n + 1):
                if k == n:
                    continue
                cid = f"q{q}-n{n}-k{k}"
                d_up = lp_uppers[(q, n, k)]
                existing_record = cells_on_disk[cid][1] if cid in cells_on_disk else None
                existing_du = (
                    (existing_record.get("certified") or {}).get("d_upper")
                    if existing_record is not None
                    else None
                )
                existing_val = existing_du["value"] if isinstance(existing_du, Mapping) else None

                needs_cell_update = existing_val is None or d_up < existing_val
                if not needs_cell_update:
                    continue

                art_id, cert_obj = chosen_certs[(q, n, k)]
                cpath = cert_artifact_path(repo_root, art_id)
                expected_cert_bytes = (json.dumps(cert_obj, indent=2) + "\n").encode("utf-8")
                if not cpath.is_file() or cpath.read_bytes() != expected_cert_bytes:
                    pending_changes += 1
                    if not check_only:
                        cpath.parent.mkdir(parents=True, exist_ok=True)
                        cpath.write_bytes(expected_cert_bytes)
                        certs_written += 1

                ypath = cell_path(repo_root, q, n, k)
                new_entry = build_upper_bound_entry(q, n, k, d_up, art_id)
                rendered_yaml = render_updated_cell_yaml(ypath, q, n, k, new_entry)
                existed_before = ypath.is_file()
                old_yaml = ypath.read_text(encoding="utf-8") if existed_before else None
                if old_yaml != rendered_yaml:
                    pending_changes += 1
                    if not check_only:
                        ypath.parent.mkdir(parents=True, exist_ok=True)
                        ypath.write_text(rendered_yaml, encoding="utf-8")
                        if not existed_before:
                            cells_created += 1
                        elif existing_val is None:
                            cells_added_upper += 1
                        else:
                            cells_tightened_upper += 1

    mode_str = "CHECK" if check_only else "BACKFILL"
    print(
        f"[{mode_str}] slots={len(lp_uppers)} pending={pending_changes} "
        f"certs_written={certs_written} cells_created={cells_created} "
        f"cells_added_upper={cells_added_upper} cells_tightened_upper={cells_tightened_upper}"
    )
    if check_only and pending_changes > 0:
        return 1
    if not check_only and (repo_root / "evidence" / "literature" / "papers.yaml").is_file():
        import importlib.util

        sync_spec = importlib.util.spec_from_file_location(
            "sync_literature_claims", REPO_ROOT / "scripts" / "sync_literature_claims.py"
        )
        if sync_spec is not None and sync_spec.loader is not None:
            sync_mod = importlib.util.module_from_spec(sync_spec)
            sync_spec.loader.exec_module(sync_mod)
            sync_mod.sync_literature_claims(repo_root, write=True)
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="Repository root path.")
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify all LP upper bounds and exit non-zero if any certificate or cell is missing/stale.",
    )
    parser.add_argument(
        "--apply-cached",
        action="store_true",
        help="Apply already-committed certificates from certificates/sha256/ without LP solving.",
    )
    parser.add_argument(
        "--q",
        type=int,
        nargs="+",
        default=[2, 3, 4, 5, 7, 8, 9],
        help="Local dimensions q to process (default: 2 3 4 5 7 8 9).",
    )
    parser.add_argument("--n-max", type=int, default=30, help="Maximum blocklength n (default: 30).")
    args = parser.parse_args(argv)
    return run_backfill(
        args.root.resolve(),
        q_values=tuple(args.q),
        n_max=args.n_max,
        check_only=args.check,
        apply_cached_only=args.apply_cached,
    )


if __name__ == "__main__":
    raise SystemExit(main())
