"""Exact MacWilliams and shadow rows for pure self-dual qutrit stabilizers."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math

PROFILE = "macwilliams_rains_shadow_selfdual_v1"


class LpBoundsError(ValueError):
    """Invalid profile parameters, rows, or archived rational data."""


@dataclass(frozen=True)
class LpRows:
    """Canonical integer rows with inequalities in the form row . x <= rhs."""

    q: int
    n: int
    z: int
    eq_names: list[str]
    eq_rows: list[list[int]]
    eq_rhs: list[int]
    ub_names: list[str]
    ub_rows: list[list[int]]
    ub_rhs: list[int]


def _canonical_row(coeffs: list[int], rhs: int) -> tuple[list[int], int]:
    divisor = math.gcd(*coeffs, rhs)
    if divisor == 0:
        return coeffs, rhs
    return [value // divisor for value in coeffs], rhs // divisor


def build_rows(q: int, n: int, z: int) -> LpRows:
    """Build the pinned profile; z=d_target-1 yields a pure k=0 distance cap."""
    if type(q) is not int or q != 3:
        raise LpBoundsError(f"{PROFILE} requires q == 3")
    if type(n) is not int or not 2 <= n <= 64:
        raise LpBoundsError("n must be an integer with 2 <= n <= 64")
    if type(z) is not int or not 1 <= z <= n:
        raise LpBoundsError("z must be an integer with 1 <= z <= n")

    krawtchouk = [
        [
            sum(
                (-1) ** b * math.comb(r, b) * math.comb(n - r, j - b)
                * (q * q - 1) ** (j - b)
                for b in range(max(0, j - (n - r)), min(r, j) + 1)
            )
            for r in range(n + 1)
        ]
        for j in range(n + 1)
    ]
    eq_names = ["a0", "total"] + [f"zero_{j}" for j in range(1, z + 1)]
    eq_rows = [[1] + [0] * n, [1] * (n + 1)]
    eq_rhs = [1, q**n]
    for j in range(1, z + 1):
        eq_rows.append([int(r == j) for r in range(n + 1)])
        eq_rhs.append(0)
    for j in range(n + 1):
        coeffs = krawtchouk[j].copy()
        coeffs[j] -= q**n
        row, rhs = _canonical_row(coeffs, 0)
        eq_names.append(f"mw_{j}")
        eq_rows.append(row)
        eq_rhs.append(rhs)

    ub_rows = []
    ub_rhs = []
    for j in range(n + 1):
        coeffs = [
            -((q - 1) ** (n - r)) * (-1) ** r * krawtchouk[j][r]
            for r in range(n + 1)
        ]
        row, rhs = _canonical_row(coeffs, 0)
        ub_rows.append(row)
        ub_rhs.append(rhs)
    return LpRows(
        q, n, z, eq_names, eq_rows, eq_rhs,
        [f"shadow_{j}" for j in range(n + 1)], ub_rows, ub_rhs,
    )


def rows_sha256(rows: LpRows) -> str:
    """Hash the canonical rows.

    Canonical JSON: keys sorted, compact separators, UTF-8, every integer written
    as a decimal string (RFC 8785 numbers cannot carry integers above 2^53).
    """
    payload = {
        "profile": PROFILE,
        "q": str(rows.q),
        "n": str(rows.n),
        "z": str(rows.z),
        "eq": [
            [str(v) for v in row + [rhs]]
            for row, rhs in zip(rows.eq_rows, rows.eq_rhs, strict=True)
        ],
        "ub": [
            [str(v) for v in row + [rhs]]
            for row, rhs in zip(rows.ub_rows, rows.ub_rhs, strict=True)
        ],
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def verify_farkas(
    rows: LpRows, y_eq: Sequence[int], y_ub: Sequence[int],
) -> tuple[bool, str]:
    """Check an integer Farkas dual for nonnegative primal variables."""
    for label, vector, matrix, rhs in (
        ("y_eq", y_eq, rows.eq_rows, rows.eq_rhs),
        ("y_ub", y_ub, rows.ub_rows, rows.ub_rhs),
    ):
        if not isinstance(vector, Sequence) or len(vector) != len(matrix):
            return False, f"{label} has wrong length (expected {len(matrix)})"
        if any(type(value) is not int for value in vector):
            return False, f"{label} entries must be integers, excluding bool"
        if len(rhs) != len(matrix) or any(type(value) is not int for value in rhs):
            return False, f"invalid {label} right-hand sides"
        if any(
            len(row) != rows.n + 1 or any(type(value) is not int for value in row)
            for row in matrix
        ):
            return False, f"invalid {label} coefficient rows"
    if any(value < 0 for value in y_ub):
        return False, "y_ub entries must be nonnegative"

    for c in range(rows.n + 1):
        value = sum(y * row[c] for y, row in zip(y_eq, rows.eq_rows))
        value += sum(y * row[c] for y, row in zip(y_ub, rows.ub_rows))
        if value < 0:
            return False, f"combined coefficient at column {c} is negative: {value}"
    rhs = sum(y * b for y, b in zip(y_eq, rows.eq_rhs))
    rhs += sum(y * b for y, b in zip(y_ub, rows.ub_rhs))
    if rhs >= 0:
        return False, f"combined right-hand side must be strictly negative, got {rhs}"
    return True, f"valid Farkas dual (combined rhs = {rhs})"


def solve_unique_enumerator(q: int, n: int, d: int) -> list[int] | None:
    """Return the unique nonnegative integral equality solution, if it exists."""
    if type(d) is not int:
        raise LpBoundsError("d must be an integer")
    rows = build_rows(q, n, d - 1)
    augmented = [
        [Fraction(value) for value in row + [rhs]]
        for row, rhs in zip(rows.eq_rows, rows.eq_rhs, strict=True)
    ]
    pivots = []
    for c in range(n + 1):
        pivot = next((r for r in range(len(pivots), len(augmented)) if augmented[r][c]), None)
        if pivot is None:
            continue
        rank = len(pivots)
        augmented[rank], augmented[pivot] = augmented[pivot], augmented[rank]
        scale = augmented[rank][c]
        augmented[rank] = [value / scale for value in augmented[rank]]
        for r, row in enumerate(augmented):
            if r != rank and row[c]:
                factor = row[c]
                augmented[r] = [a - factor * b for a, b in zip(row, augmented[rank])]
        pivots.append(c)
    if any(not any(row[:-1]) and row[-1] != 0 for row in augmented):
        return None
    if len(pivots) != n + 1:
        return None
    solution = [augmented[r][-1] for r in range(n + 1)]
    if any(value < 0 or value.denominator != 1 for value in solution):
        return None
    result = [value.numerator for value in solution]
    if any(
        sum(a * x for a, x in zip(row, result)) != rhs
        for row, rhs in zip(rows.eq_rows, rows.eq_rhs, strict=True)
    ):
        return None
    return result


def _fraction(value: str | int | Fraction, label: str) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (str, int, Fraction)):
        raise LpBoundsError(f"{label} must be an exact rational string or integer")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise LpBoundsError(f"invalid rational in {label}: {value!r}") from exc


def _archived_ratios(
    matrix: Sequence[Sequence[str | int | Fraction]],
    rhs: Sequence[str | int | Fraction],
    canonical: list[list[int]],
    canonical_rhs: list[int],
    names: list[str],
) -> list[Fraction]:
    if len(matrix) != len(canonical) or len(rhs) != len(canonical):
        raise LpBoundsError("archived row count does not match canonical rows")
    ratios = []
    for archived, b, row, canonical_b, name in zip(
        matrix, rhs, canonical, canonical_rhs, names, strict=True,
    ):
        if len(archived) != len(row):
            raise LpBoundsError(f"{name}: archived coefficient count mismatch")
        values = [_fraction(value, name) for value in archived] + [_fraction(b, name)]
        entries = row + [canonical_b]
        pivot = next((i for i, value in enumerate(entries) if value != 0), None)
        ratio = values[pivot] / entries[pivot] if pivot is not None else Fraction(1)
        if ratio <= 0 or any(a != ratio * c for a, c in zip(values, entries)):
            raise LpBoundsError(f"{name}: archived row is not a positive rational multiple")
        ratios.append(ratio)
    return ratios


def rescale_archived_dual(
    rows: LpRows,
    archived_eq: Sequence[Sequence[str | int | Fraction]],
    archived_b_eq: Sequence[str | int | Fraction],
    archived_ub: Sequence[Sequence[str | int | Fraction]],
    archived_b_ub: Sequence[str | int | Fraction],
    y_eq: Sequence[str | int | Fraction],
    y_ub: Sequence[str | int | Fraction],
) -> tuple[list[int], list[int]]:
    """Validate positive row scalings and return a primitive canonical integer dual."""
    eq_ratios = _archived_ratios(
        archived_eq, archived_b_eq, rows.eq_rows, rows.eq_rhs, rows.eq_names,
    )
    ub_ratios = _archived_ratios(
        archived_ub, archived_b_ub, rows.ub_rows, rows.ub_rhs, rows.ub_names,
    )
    if len(y_eq) != len(eq_ratios) or len(y_ub) != len(ub_ratios):
        raise LpBoundsError("archived dual length does not match row count")
    eq = [_fraction(y, "y_eq") * ratio for y, ratio in zip(y_eq, eq_ratios)]
    ub = [_fraction(y, "y_ub") * ratio for y, ratio in zip(y_ub, ub_ratios)]
    if any(value < 0 for value in ub):
        raise LpBoundsError("archived y_ub entries must be nonnegative")
    combined = eq + ub
    denominator = math.lcm(*(value.denominator for value in combined))
    integers = [int(value * denominator) for value in combined]
    divisor = math.gcd(*integers) or 1
    integers = [value // divisor for value in integers]
    return integers[:len(eq)], integers[len(eq):]
