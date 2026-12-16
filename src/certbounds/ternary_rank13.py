"""Finite exclusion at distance seven and an exact dual for distance eight.

See docs/design/ternary_rank13.md for the reductions to these enumerations.
Only the checked-in programs are run. No paths or commands come from a record.
"""

from functools import cache
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

from certbounds.lp_bounds import LpRows, build_general_rows

PROFILE = "ternary_rank13_v1"
TARGETS = tuple((n, n - 13, 7) for n in (14, 16, *range(18, 25)))
_SOURCE = Path(__file__).resolve().with_name("rank13")


def _check_table(name: str, data: bytes, count: int, ending: bytes) -> None:
    rows = data.splitlines()
    if len(rows) != count or any(not line.endswith(ending) for line in rows):
        raise ValueError(f"invalid or surviving rank-thirteen cases in {name}")


@cache
def _replay(stage: str) -> bytes:
    """Return a digest of the actual finite checks, shared only within this process."""
    digest = sha256(stage.encode("ascii"))
    with tempfile.TemporaryDirectory() as folder:

        def run(name: str, data: bytes = b"") -> bytes:
            source = _SOURCE / name
            if source.suffix == ".cpp":
                program = Path(folder) / source.stem
                subprocess.run(
                    ["c++", "-O3", "-std=c++17", str(source), "-o", str(program)],
                    cwd=folder,
                    check=True,
                )
                cmd = [str(program)]
            else:
                # Ignore user modules and optimization flags. All assertions are required.
                cmd = [sys.executable, "-E", "-s", "-S", "-B", str(source)]
            output = subprocess.run(
                cmd,
                cwd=folder,
                input=data,
                stdout=subprocess.PIPE,
                check=True,
            ).stdout
            if not output:
                raise ValueError(f"empty rank-thirteen transcript from {name}")
            digest.update(name.encode("ascii") + b"\0" + sha256(output).digest())
            return output

        if stage == "diagonal":
            report = run("diagonal.cpp")
            if not report.endswith(
                b"anchors 339 graphs 99339 vertices 1729561 edges 62726 "
                b"maxVertices 66 maxEdges 11 maxClique 3\n"
            ):
                raise ValueError("incomplete or surviving diagonal graph census")
        elif stage == "fourteen":
            # The three alternatives are pure, one shortest word with no disjoint
            # short partner, and one shortest word with a disjoint short partner.
            lifts = run("lift.cpp", run("seed.py"))
            _check_table("pure lifts", lifts, 6, b" edges 0")
            single = run("single.cpp", run("exterior.py"))
            _check_table("single short word", single, 112, b" cliques 0 five 0")
            bases = run("orbit.py")
            pairs = run("disjoint.cpp", bases)
            checked = run("check.py", bases + b"---\n" + pairs)
            _check_table("disjoint pair", checked, 1, b"420 axis sets, no survivors")
        elif stage == "long":
            if not run("purity.py").endswith(b"cosets 531441 short 2961 minimum 12\n"):
                raise ValueError("ten-site coset check failed")
            _check_table("eight sites", run("eight.py"), 1, b"[(0, 0), (0, 0), (16, 4)]")
            digest.update(sha256((_SOURCE / "arcs.txt").read_bytes()).digest())
            cover = run("cover.py", run("frame.cpp"))
            if not cover.endswith(b"uncovered 0\n"):
                raise ValueError("incomplete skew line cover")
        elif stage == "sixteen":
            _check_table(
                "deep classes", run("extension.py"), 1, b"deep projective classes 0 0 2 1 0"
            )
        elif stage == "longer":
            _check_table("thirteenth lines", run("maximal.py"), 6, b" extensions 0")
        else:
            raise ValueError("unsupported rank-thirteen stage")
    return digest.digest()


def census_sha256(n: int, k: int, d: int) -> str:
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) not in TARGETS:
        raise ValueError("unsupported ternary rank-thirteen parameters")
    stages = ("fourteen",) if n == 14 else ("long", "sixteen" if n == 16 else "longer")
    try:
        evidence = b"".join(_replay(stage) for stage in ("diagonal", *stages))
    except (OSError, subprocess.CalledProcessError) as exc:
        raise ValueError(f"rank-thirteen replay unavailable or failed: {exc}") from exc
    return "sha256:" + sha256(evidence).hexdigest()


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    census_sha256(n, k, d)
    return [build_general_rows(3, n, k, d + 1)]
