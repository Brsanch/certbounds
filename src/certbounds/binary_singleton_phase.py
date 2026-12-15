"""Exact cases for the binary (21,7) additive upper bound.

See docs/design/binary_singleton_phase.md. The five LPs alone do not rule
out a unique short check. Both nonlinear singleton tests must run as well.
"""

from functools import lru_cache
from hashlib import sha256
import json
from math import comb
from pathlib import Path

from certbounds import binary_phase_five, binary_phase_four, binary_projection_split
from certbounds.lp_bounds import LpRows

PROFILE = "binary_singleton_phase_v1"
PARAMETERS = (21, 7, 6)
CUTS = Path(__file__).with_name("binary_phase_cuts.json")
CUTS_SHA256 = "sha256:6c8baff454b85f6ae200ac15fa8bba0b7436bfdcc1782e5f70c9c8fb421007b9"


def _binary_coeff(n: int, r: int, weight: int) -> int:
    if r > n or weight > n:
        return 0
    return sum((-1) ** j * comb(weight, j) * comb(n - weight, r - j) for j in range(r + 1))


def _score(a: int, b: int) -> int:
    """Paired character polynomial at a single-bit and b double-bit positions."""

    def char(c: int, d: int) -> int:
        return 2**c * _binary_coeff(14 - a, c, b) * _binary_coeff(14 - c, d, a)

    delta = int((a + 2 * b) % 4 == 0)
    return (
        50
        - 20 * (4 * delta - 1)
        + 18 * char(0, 1)
        + 14 * char(0, 2)
        + 3 * char(0, 3)
        + 12 * char(2, 0)
        + 8 * char(2, 1)
        + 2 * char(2, 2)
        + 2 * char(4, 0)
        + char(4, 1)
        - delta * (16 * char(0, 2) + 8 * char(2, 1))
    )


def check_fourteen() -> None:
    """Check the finite inequality proving the weight-14 derivative bound."""
    count = 0
    for a in range(0, 15, 2):
        for b in range(15 - a):
            if (a + 2 * b) % 4 == 0 and 0 < min(a + b, 14 - b) < 6:
                continue
            if _score(a, b) < 0:
                raise ValueError("negative paired character score")
            count += 1
    if count != 54 or _score(0, 0) + _score(0, 14) <= 50 * 8192:
        raise ValueError("insufficient weight-14 derivative margin")


@lru_cache(maxsize=1)
def _check_singletons(raw: bytes) -> None:
    # Cache by content. A missing or subsequently changed input must fail
    # even if the same process has already replayed a valid certificate.
    if "sha256:" + sha256(raw).hexdigest() != CUTS_SHA256:
        raise ValueError("phase evidence hash mismatch")
    data = json.loads(raw)
    check_fourteen()
    binary_phase_four.check_even(data["even"])
    binary_phase_four.check_mixed(data["mixed"])
    binary_phase_five.verify(data["five"])


def _threshold(n: int, w: int, d: int) -> list[int]:
    """Sum to 3-L on pairs, L the number of nonidentity words below d."""
    return [
        3 * int(a + b + c == 0) - int(0 < a + b + c < d) - int(0 < a + w - b < d)
        for a in range(n - w + 1)
        for c in range(0, w + 1, 2)
        for b in range((w - c) // 2 + 1)
    ]


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) != PARAMETERS:
        raise ValueError("unsupported binary singleton parameters")
    binary_projection_split.check_parity(n, n - k, d - 1)
    if not all(comb(n - i, d - 1 - i) % 2 for i in range(d)):
        raise ValueError("projection parity does not force an odd number of short checks")
    try:
        _check_singletons(CUTS.read_bytes())
    except OSError as exc:
        raise ValueError(f"missing phase evidence: {exc}") from exc

    cases = []
    for w in range(1, d):
        rows = binary_projection_split.split_case(n, k, d, w, extra_shadow=True)
        if w in (4, 5):
            rows.ub_names.append("at_least_three")
            rows.ub_rows.append(_threshold(n, w, d))
            rows.ub_rhs.append(0)
        cases.append(rows)
    return cases
