"""Binary subspace arcs for ququart Singleton equality. See docs/design/ququart_arc.md."""

from functools import lru_cache
from pathlib import Path
import subprocess
import tempfile

from certbounds.lp_bounds import LpRows, build_general_rows

PROFILE = "ququart_binary_arc_v1"


@lru_cache(maxsize=1)
def check_arc() -> tuple[int, ...]:
    """Replay the finite exclusion once per process, failing closed on every error."""
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "arc"
        source = Path(__file__).with_suffix(".cpp")
        try:
            subprocess.run(["c++", "-std=c++17", "-O3", str(source), "-o", str(binary)], check=True)
            result = subprocess.run([str(binary)], check=True, stdout=subprocess.PIPE, text=True)
        except (OSError, subprocess.CalledProcessError) as exc:
            raise ValueError(f"ququart arc checker unavailable or failed: {exc}") from exc
    values = tuple(map(int, result.stdout.split()))
    # Deterministic traversal counts catch an incomplete enumeration, even
    # if some representatives of both kinds still reach the lift check.
    if values != (3470, 4, 80, 6, 2058):
        raise ValueError("unexpected ququart arc enumeration")
    return values


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if (any(type(x) is not int for x in (n, k, d))
            or not 1 <= k < n <= 30 or n-k != 2*(d-1) or d < 5 or n-(d-1) < 14):
        raise ValueError("unsupported ququart arc parameters")
    check_arc()
    # The arc argument excludes equality in Singleton. For strictly greater
    # distances verify the conventional general-code dual as well.
    return [build_general_rows(4, n, k, d+1)]
