"""Exact LP rows, archived dual conversion, and Stage-1 checker regressions."""

from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import Any

import pytest

from certbounds.lp_bounds import (
    PROFILE,
    LpBoundsError,
    LpRows,
    build_rows,
    rescale_archived_dual,
    rows_sha256,
    solve_unique_enumerator,
    verify_farkas,
)

ARCHIVE = Path(__file__).resolve().parents[1] / "evidence/qutrit-stabilizer-ame/ame_15_3_stage1.json"
ARCHIVE_SHA256 = "0e46210fa14451b57a2a4a32a6b1de40ab94d29fdb359fb9896ce8a42f02750b"


@pytest.fixture
def archive() -> dict[str, Any]:
    raw = ARCHIVE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == ARCHIVE_SHA256
    return json.loads(raw)


def _dual(rows: LpRows, archive: dict[str, Any]) -> tuple[list[int], list[int]]:
    return rescale_archived_dual(
        rows, archive["A_eq"], archive["b_eq"], archive["A_ub"], archive["b_ub"],
        archive["y_eq"], archive["y_ub"],
    )


def test_archived_stage1_rows_and_dual(archive: dict[str, Any]) -> None:
    rows = build_rows(3, 15, 8)
    assert PROFILE == "macwilliams_rains_shadow_selfdual_v1"
    assert rows.eq_names == (
        ["a0", "total"] + [f"zero_{j}" for j in range(1, 9)]
        + [f"mw_{j}" for j in range(16)]
    )
    assert rows.ub_names == [f"shadow_{j}" for j in range(16)]
    assert len(rows.eq_rows) == 26
    assert len(rows.ub_rows) == 16
    for matrix, rhs in ((rows.eq_rows, rows.eq_rhs), (rows.ub_rows, rows.ub_rhs)):
        for row, b in zip(matrix, rhs, strict=True):
            assert len(row) == 16
            assert all(type(value) is int for value in row + [b])
            assert math.gcd(*row, b) == 1
    eq, ub = _dual(rows, archive)
    valid, reason = verify_farkas(rows, eq, ub)
    assert valid, reason
    assert all(type(value) is int for value in eq + ub)
    assert all(value >= 0 for value in ub)
    assert math.gcd(*(eq + ub)) == 1


def test_archived_unique_enumerator(archive: dict[str, Any]) -> None:
    enumerator = solve_unique_enumerator(3, 15, 8)
    assert enumerator == archive["A_unique"]
    assert enumerator is not None
    assert enumerator[8] == 2 * math.comb(15, 8) == 12870
    assert sum(enumerator) == 3**15
    assert enumerator[1:8] == [0] * 7
    assert solve_unique_enumerator(3, 15, 9) is None


def test_rows_hash_uses_canonical_string_integer_json() -> None:
    rows = build_rows(3, 2, 1)
    payload = {
        "profile": PROFILE, "q": "3", "n": "2", "z": "1",
        "eq": [[str(v) for v in row + [rhs]] for row, rhs in zip(rows.eq_rows, rows.eq_rhs)],
        "ub": [[str(v) for v in row + [rhs]] for row, rhs in zip(rows.ub_rows, rows.ub_rhs)],
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    expected = "sha256:" + hashlib.sha256(encoded).hexdigest()
    assert rows_sha256(rows) == expected
    assert rows_sha256(build_rows(3, 15, 8)).startswith("sha256:")


def test_negative_inequality_duals_fail(archive: dict[str, Any]) -> None:
    rows = build_rows(3, 15, 8)
    eq, ub = _dual(rows, archive)
    index = next(i for i, value in enumerate(ub) if value != 0)
    ub[index] = -ub[index]
    assert verify_farkas(rows, eq, ub) == (False, "y_ub entries must be nonnegative")
    _, ub = _dual(rows, archive)
    ub[1] = -1
    assert not verify_farkas(rows, eq, ub)[0]


def test_removing_essential_equality_dual_fails(archive: dict[str, Any]) -> None:
    rows = build_rows(3, 15, 8)
    eq, ub = _dual(rows, archive)
    index = rows.eq_names.index("zero_6")
    assert eq[index] != 0
    eq[index] = 0
    assert not verify_farkas(rows, eq, ub)[0]


@pytest.mark.parametrize("part", ["eq", "ub"])
@pytest.mark.parametrize("bad", [True, False, 1.0, "1", Fraction(1)])
def test_dual_requires_integer_entries(
    archive: dict[str, Any], part: str, bad: Any,
) -> None:
    rows = build_rows(3, 15, 8)
    eq, ub = _dual(rows, archive)
    (eq if part == "eq" else ub)[0] = bad
    valid, reason = verify_farkas(rows, eq, ub)
    assert not valid
    assert "integers" in reason


@pytest.mark.parametrize("part", ["eq", "ub"])
@pytest.mark.parametrize("delta", [-1, 1])
def test_dual_requires_exact_lengths(archive: dict[str, Any], part: str, delta: int) -> None:
    rows = build_rows(3, 15, 8)
    eq, ub = _dual(rows, archive)
    vector = eq if part == "eq" else ub
    if delta == -1:
        vector.pop()
    else:
        vector.append(0)
    valid, reason = verify_farkas(rows, eq, ub)
    assert not valid
    assert "length" in reason


def test_farkas_checks_both_separation_conditions() -> None:
    rows = build_rows(3, 2, 2)
    eq = [1, -1, 1, 1, 0, 0, 0]
    ub = [0, 0, 0]
    assert verify_farkas(rows, eq, ub)[0]
    assert verify_farkas(rows, [10**100 * value for value in eq], ub)[0]
    valid, reason = verify_farkas(rows, [-1] + [0] * 6, ub)
    assert not valid and "column 0" in reason
    valid, reason = verify_farkas(rows, [0] * 7, ub)
    assert not valid and "strictly negative" in reason


@pytest.mark.parametrize("field", ["A_ub", "A_eq", "b_eq", "b_ub"])
def test_tampered_archive_row_rejected(archive: dict[str, Any], field: str) -> None:
    changed = copy.deepcopy(archive)
    if field.startswith("A_"):
        changed[field][0][1] = str(Fraction(changed[field][0][1]) + 1)
    else:
        changed[field][0] = str(Fraction(changed[field][0]) + 1)
    with pytest.raises(LpBoundsError, match="positive rational multiple"):
        _dual(build_rows(3, 15, 8), changed)


def test_negative_archived_row_scaling_rejected(archive: dict[str, Any]) -> None:
    archive["A_ub"][0] = [str(-Fraction(value)) for value in archive["A_ub"][0]]
    with pytest.raises(LpBoundsError, match="positive rational multiple"):
        _dual(build_rows(3, 15, 8), archive)


def test_rescaling_direction_and_primitive_integer_normalization() -> None:
    rows = build_rows(3, 2, 2)
    eq = [1, -1, 1, 1, 0, 0, 0]
    ub = [0, 0, 0]
    archive: dict[str, Any] = {}
    for part, matrix, rhs, dual in (
        ("eq", rows.eq_rows, rows.eq_rhs, eq),
        ("ub", rows.ub_rows, rows.ub_rhs, ub),
    ):
        ratios = [Fraction(2, i + 3) for i in range(len(matrix))]
        archive[f"A_{part}"] = [
            [str(ratio * value) for value in row] for ratio, row in zip(ratios, matrix)
        ]
        archive[f"b_{part}"] = [str(ratio * b) for ratio, b in zip(ratios, rhs)]
        archive[f"y_{part}"] = [str(Fraction(y) / ratio) for ratio, y in zip(ratios, dual)]
    assert _dual(rows, archive) == (eq, ub)


@pytest.mark.parametrize("field", ["A_eq", "A_ub", "b_eq", "b_ub", "y_eq", "y_ub"])
def test_archived_dimension_mismatch_rejected(archive: dict[str, Any], field: str) -> None:
    archive[field].pop()
    with pytest.raises(LpBoundsError):
        _dual(build_rows(3, 15, 8), archive)


@pytest.mark.parametrize("bad", [True, 1.5, "not a fraction", "1/0"])
def test_invalid_archived_rational_rejected(archive: dict[str, Any], bad: Any) -> None:
    archive["A_ub"][0][0] = bad
    with pytest.raises(LpBoundsError):
        _dual(build_rows(3, 15, 8), archive)


def test_negative_archived_inequality_dual_rejected(archive: dict[str, Any]) -> None:
    archive["y_ub"][0] = -1
    with pytest.raises(LpBoundsError, match="nonnegative"):
        _dual(build_rows(3, 15, 8), archive)


@pytest.mark.parametrize("q", [2, 4, 5, True, 3.0])
def test_wrong_q_rejected(q: Any) -> None:
    with pytest.raises(LpBoundsError, match="q == 3"):
        build_rows(q, 15, 8)
    with pytest.raises(LpBoundsError, match="q == 3"):
        solve_unique_enumerator(q, 15, 8)


@pytest.mark.parametrize("z", [-1, 0, 16, True, 8.0])
def test_invalid_z_rejected(z: Any) -> None:
    with pytest.raises(LpBoundsError, match="1 <= z <= n"):
        build_rows(3, 15, z)


@pytest.mark.parametrize("n", [1, 65, True, 15.0])
def test_invalid_n_rejected(n: Any) -> None:
    with pytest.raises(LpBoundsError, match="2 <= n <= 64"):
        build_rows(3, n, 1)


def _transform(enumerator: list[int], *, shadow: bool = False) -> list[int]:
    """Expand each linear factor by convolution, independently of build_rows."""
    n = len(enumerator) - 1
    result = [0] * (n + 1)
    for r, count in enumerate(enumerator):
        polynomial = [1]
        factors = [(1, 8)] * (n - r) + ([(-1, 1)] if shadow else [(1, -1)]) * r
        for constant, linear in factors:
            expanded = [0] * (len(polynomial) + 1)
            for j, value in enumerate(polynomial):
                expanded[j] += constant * value
                expanded[j + 1] += linear * value
            polynomial = expanded
        scale = count * (2 ** (n - r) if shadow else 1)
        result = [a + scale * b for a, b in zip(result, polynomial)]
    return result


@pytest.mark.parametrize(
    "n,d,expected",
    [(2, 2, [1, 0, 8]), (7, 4, [1, 0, 0, 0, 70, 336, 812, 968])],
)
def test_small_integer_enumerators(n: int, d: int, expected: list[int]) -> None:
    assert solve_unique_enumerator(3, n, d) == expected
    assert _transform(expected) == [3**n * value for value in expected]
    assert all(value >= 0 for value in _transform(expected, shadow=True))
    rows = build_rows(3, n, d - 1)
    assert all(
        sum(a * x for a, x in zip(row, expected)) == rhs
        for row, rhs in zip(rows.eq_rows, rows.eq_rhs)
    )
    assert all(
        sum(a * x for a, x in zip(row, expected)) <= rhs
        for row, rhs in zip(rows.ub_rows, rows.ub_rhs)
    )


def test_rows_match_independent_polynomial_expansion() -> None:
    rows = build_rows(3, 7, 3)
    basis = [[int(r == c) for r in range(8)] for c in range(8)]
    macwilliams = [_transform(vector) for vector in basis]
    shadow = [_transform(vector, shadow=True) for vector in basis]
    for j in range(8):
        mw = [macwilliams[r][j] - 3**7 * int(r == j) for r in range(8)]
        ub = [-shadow[r][j] for r in range(8)]
        assert rows.eq_rows[rows.eq_names.index(f"mw_{j}")] == [
            value // math.gcd(*mw) for value in mw
        ]
        assert rows.ub_rows[j] == [value // math.gcd(*ub) for value in ub]


def test_underdetermined_and_inconsistent_equalities() -> None:
    assert solve_unique_enumerator(3, 7, 2) is None
    assert solve_unique_enumerator(3, 2, 3) is None


def test_stage1_cli_from_other_directory(repo_root: Path, tmp_path: Path) -> None:
    result = subprocess.run(
        [sys.executable, str(repo_root / "checkers/check_qutrit_ame_stage1.py")],
        cwd=tmp_path, capture_output=True, text=True, check=False,
    )
    assert result.returncode == 0, result.stderr
    assert result.stderr == ""
    assert len(result.stdout.splitlines()) == 1
    assert "Stage-1 ONLY" in result.stdout
    assert "A_8=12870" in result.stdout
    assert "canonical_dual_nonzero=" in result.stdout
    assert f"rows_sha256={rows_sha256(build_rows(3, 15, 8))}" in result.stdout
    assert f"file_sha256=sha256:{ARCHIVE_SHA256}" in result.stdout
    assert "does not by itself prove non-existence of any code" in result.stdout


@pytest.mark.parametrize("field", ["A_ub", "A_unique", "n", "sense"])
def test_stage1_cli_rejects_tampered_archive(
    archive: dict[str, Any], repo_root: Path, tmp_path: Path, field: str,
) -> None:
    if field == "A_ub":
        archive[field][0][0] = str(Fraction(archive[field][0][0]) + 1)
    elif field == "A_unique":
        archive[field][8] += 1
    elif field == "n":
        archive[field] = 15.0
    else:
        archive[field] = "A_ub x >= b_ub"
    path = tmp_path / "tampered.json"
    path.write_text(json.dumps(archive), encoding="utf-8")
    result = subprocess.run(
        [sys.executable, str(repo_root / "checkers/check_qutrit_ame_stage1.py"), "--archive", str(path)],
        capture_output=True, text=True, check=False,
    )
    assert result.returncode == 1
    assert result.stdout == ""
    assert "Stage-1 check failed:" in result.stderr
    assert "Traceback" not in result.stderr
