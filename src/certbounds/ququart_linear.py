"""F4-linear ququart Singleton exclusions. See docs/design/ququart_linear.md."""

from functools import lru_cache
from pathlib import Path
import subprocess
import tempfile

from certbounds.lp_bounds import GENERAL_PROFILE, LpRows

PROFILE = "ququart_linear_arcs_v1"
# m = n - d + 1 is invariant under shortening. The m=7 root at d=5 exists.
TARGETS = frozenset(
    (n, n - 2 * r, r + 1)
    for n in range(9, 18)
    for r in range(4, n // 2 + 1)
    if 6 <= n - r <= 12 and (n, r) != (11, 4)
)

# Each header records block rank, columns, frame orbits, weighted lifts tested
# and projective points. Rows give length, candidates, weighted candidates,
# and normalized weight solutions. Rank three counts only nonfield arcs.
CENSUS = (
    (3, 10372, 18, 2045, 44673025),
    (9, 351845, 0, 0), (10, 38190, 1866, 2045), (11, 14, 0, 0),
    (12, 0, 0, 0),
    (4, 2184, 8, 140, 191100),
    (10, 172844, 0, 0), (11, 5246, 140, 140),
    (12, 1604, 0, 0), (13, 780, 0, 0), (14, 375, 0, 0), (15, 120, 0, 0), (16, 23, 0, 0),
)


@lru_cache(maxsize=1)
def check_arcs() -> None:
    """Replay both exhaustions once per process, including the length-11 positive control."""
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "linear"
        source = Path(__file__).with_suffix(".cpp")
        try:
            subprocess.run(["c++", "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
            result = subprocess.run([str(binary)], capture_output=True, text=True, check=True)
        except (OSError, subprocess.CalledProcessError) as exc:
            raise ValueError(f"F4-linear arc checker unavailable or failed: {exc}") from exc
    if tuple(tuple(map(int, row.split())) for row in result.stdout.splitlines()) != CENSUS:
        raise ValueError("incomplete or unexpected F4-linear arc census")


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) not in TARGETS:
        raise ValueError("unsupported F4-linear parameters")
    check_arcs()
    # Rule out a singular r-site projection. Variables are the ranks on A,B
    # and dimensions of the stabilizers supported on A,B,Ac,Bc, respectively.
    if k:
        inequalities = [[0, 0, 0, 1, -1, 0], [0, 0, 1, 0, 0, -1]]
        names, rhs = ["omitted_site", "inclusion"], [-1, 0]
    else:
        inequalities = [[0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0]]
        names, rhs = ["purity", "rank_defect"], [0, n - 1]
    return [LpRows(
        q=4, n=n, k=k, z=d-1, profile=GENERAL_PROFILE, variables=6,
        eq_names=["local_A", "local_B", "kernel_A", "kernel_B"],
        eq_rows=[[1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0],
                 [1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 1]],
        eq_rhs=[n-k] * 4, ub_names=names, ub_rows=inequalities, ub_rhs=rhs,
    )]
