"""Short additive ququart exclusions. See docs/design/ququart_short.md."""

from functools import lru_cache
from pathlib import Path
import subprocess
import tempfile

from certbounds.lp_bounds import LpRows, build_general_rows

PROFILE = "ququart_short_projection_v1"
TARGETS = ((7, 1, 4), (8, 0, 5))
EXPECTED = (
    3, 22, 341,  # partial spreads of sizes 4 to 6
    245, 1311, 3114, 1165, 861,  # six-site decorations, then tests on lifts
    861, 0, 0, 0, 0,  # ranks of the last alternating form
)


@lru_cache(maxsize=1)
def check_projection() -> tuple[int, ...]:
    """Recompute all cases without a database or supplied representatives."""
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "projection"
        source = Path(__file__).with_suffix(".cpp")
        try:
            subprocess.run(["c++", "-std=c++17", "-O3", str(source), "-o", str(binary)], check=True)
            result = subprocess.run([str(binary)], check=True, stdout=subprocess.PIPE, text=True)
        except (OSError, subprocess.CalledProcessError) as exc:
            raise ValueError(f"short ququart projection unavailable or failed: {exc}") from exc
    values = tuple(map(int, result.stdout.split()))
    if values != EXPECTED:
        raise ValueError("unexpected short ququart projection counts")
    return values


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) not in TARGETS:
        raise ValueError("unsupported short ququart projection parameters")
    check_projection()
    return [build_general_rows(4, n, k, d + 1)]
