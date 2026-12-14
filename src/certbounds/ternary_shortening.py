"""Coupled three-site shortenings for the additive ternary (11,2) ceiling."""

from functools import lru_cache
from pathlib import Path
import subprocess
import tempfile

from certbounds.lp_bounds import LpRows, build_general_rows

PROFILE = "ternary_three_site_shortening_v1"
# Frames, admissible planes, orthogonal pairs, graph edges, triangles, survivors.
PURE = (101, 10_130_271, 11_621_438_118, 1_449_591, 20, 0)
IMPURE = (35, 931_844, 329_626_462, 5_704, 0, 0)


def _counts(lines: list[str], expected: tuple[int, ...]) -> tuple[int, ...]:
    rows = [tuple(map(int, line.split())) for line in lines]
    if (len(rows) != expected[0] or any(
            len(row) != 5 or min(row) < 0 or row[-1] != 0 for row in rows)):
        raise ValueError("incomplete or surviving ternary shortening cases")
    counts = (len(rows), *(sum(xs) for xs in zip(*rows, strict=True)))
    if counts != expected:
        raise ValueError("unexpected ternary shortening counts")
    return counts


@lru_cache(maxsize=1)
def check_shortening() -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Recompute the entire census, retaining the result only in this process."""
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "shortening"
        source = Path(__file__).with_suffix(".cpp")
        try:
            subprocess.run(["c++", "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
            replay = subprocess.run([str(binary)], text=True, stdout=subprocess.PIPE, check=True)
        except (OSError, subprocess.CalledProcessError) as exc:
            raise ValueError(f"ternary shortening checker unavailable or failed: {exc}") from exc
    lines = replay.stdout.splitlines()
    return _counts(lines[:PURE[0]], PURE), _counts(lines[PURE[0]:], IMPURE)


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) != (11, 2, 5):
        raise ValueError("unsupported ternary shortening parameters")
    check_shortening()
    # The finite test handles distance five. Require an additional exact
    # integer contradiction for the strictly greater distances.
    return [build_general_rows(3, n, k, d+1)]
