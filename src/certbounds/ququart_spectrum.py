"""Replay additive Singleton exclusions. See docs/design/ququart_spectrum.md."""

from functools import lru_cache
from pathlib import Path
import subprocess
import tempfile

from certbounds.lp_bounds import LpRows, build_general_rows
from certbounds.ququart_moments import check_moments

PROFILE = "ququart_additive_spectrum_v1"

# g, first excluded t, last t needed in the grid. Shorten to the first
# t on each line. Restrict the certificate language to the 27 new cells.
_RANGES = (
    (6, 4, 4), (7, 5, 7),  # binary alternating checks on lifts
    (8, 5, 5), (9, 5, 9), (10, 4, 6),  # GRS support obstructions
    (11, 7, 11), (12, 5, 7), (13, 5, 10),  # length 18, full line, length 18
)
TARGETS = tuple(
    (g+t, g-t, t+1)
    for g, first, last in _RANGES for t in range(first, last+1)
)

# Sizes 4 to 7, then for each g = 6..9 the number of representatives,
# nonempty lists, labelled lifts, edges and triangles. No pairs needed at g=6.
_CENSUS = (
    3, 22, 341, 3731,
    9372, 435, 80931, 0, 0,
    5663, 214, 48648, 1190, 580,
    1777, 7, 12682, 175, 175,
    817, 4, 8416, 60, 80,
)


@lru_cache(maxsize=1)
def check_spectrum() -> None:
    """Recompute the coverage and all obstructions once per checker process."""
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "spectrum"
        source = Path(__file__).with_suffix(".cpp")
        try:
            subprocess.run(["c++", "-std=c++17", "-O3", str(source), "-o", str(binary)], check=True)
            output = subprocess.check_output([str(binary)], text=True)
        except (OSError, subprocess.CalledProcessError) as exc:
            raise ValueError(f"ququart spectrum replay unavailable or failed: {exc}") from exc
    if tuple(map(int, output.split())) != _CENSUS:
        raise ValueError("unexpected ququart spectrum census")
    check_moments()


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) not in TARGETS:
        raise ValueError("unsupported ququart spectrum parameters")
    check_spectrum()
    # The finite proof rules out equality. Check a separate, exact general
    # dual on the same cell to exclude all distances strictly above it.
    return [build_general_rows(4, n, k, d + 1)]
