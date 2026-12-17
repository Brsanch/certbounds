"""Exact finite exclusion for additive ternary stabilizers with seven checks.

See docs/design/ternary_rank7.md. No path or command comes from a record.
"""

from concurrent.futures import ThreadPoolExecutor
from functools import cache
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

PROFILE = "ternary_rank7_v1"
TARGETS = tuple((n, n - 7, 4) for n in range(23, 30))
_SOURCE = Path(__file__).resolve().with_name("rank7")

_FIVE = b"""frame 1 sym 24 sets 84
tests 8 drop0:8
frame 2 sym 64 sets 52
tests 4 drop0:4
frame 3 sym 160 sets 120
tests 5 drop0:5
frame 4 sym 240 sets 207920
tests 1767 drop0:1539 drop1:228
195 frames
visits 1784 8560 96317 700 0 0
"""
_PARITIES = (
    b"parity 0 nodes 1296585132 leaves 53616993 capacity 17005106 minimal 4230358\n"
    b"visits 4230358 42614865 706330915 140918727 1605 0\n",
    b"parity 1 nodes 1304360548 leaves 54070273 capacity 17137108 minimal 4221230\n"
    b"visits 4221230 42525624 704823110 140613703 1712 0\n",
)
_SEEDS_SHA256 = "037973005982c895048aec7d806d019c29c2983b8a7edede980ef4fb12d80864"


@cache
def _replay() -> str:
    """Compile and replay both finite exclusions once per process."""
    digest = sha256(PROFILE.encode("ascii"))
    with tempfile.TemporaryDirectory() as folder:

        def compile_source(name: str) -> str:
            source = _SOURCE / name
            program = Path(folder) / source.stem
            subprocess.run(
                ["c++", "-O3", "-std=c++17", "-UNDEBUG", str(source), "-o", str(program)],
                cwd=folder,
                check=True,
            )
            return str(program)

        def run(command: list[str], data: bytes = b"") -> bytes:
            return subprocess.run(
                command, cwd=folder, input=data, stdout=subprocess.PIPE, check=True
            ).stdout

        def record(stage: str, output: bytes) -> None:
            digest.update(stage.encode("ascii") + b"\0" + sha256(output).digest())

        five = run([compile_source("five.cpp")])
        if five != _FIVE:
            raise ValueError("incomplete or surviving rank-seven five-site census")
        record("five", five)
        seeds = run([sys.executable, "-I", "-S", "-B", str(_SOURCE / "seeds.py")])
        if sha256(seeds).hexdigest() != _SEEDS_SHA256:
            raise ValueError("invalid rank-seven projection seeds")
        record("seeds", seeds)
        four = compile_source("four.cpp")

        def check_parity(parity: int) -> bytes:
            output = run([four, str(parity)], seeds)
            if output != _PARITIES[parity]:
                raise ValueError(f"incomplete or surviving rank-seven census at parity {parity}")
            return output

        # The two disjoint seed classes can run concurrently. Commit to them in index order.
        workers = 2 if os.environ.get("CERTBOUNDS_RANK7_WORKERS") == "2" else 1
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for parity, result in enumerate(pool.map(check_parity, range(2))):
                record(f"parity{parity}", result)
    return "sha256:" + digest.hexdigest()


def census_sha256(n: int, k: int, d: int) -> str:
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) not in TARGETS:
        raise ValueError("unsupported ternary rank-seven parameters")
    try:
        return _replay()
    except (OSError, subprocess.CalledProcessError) as exc:
        raise ValueError(f"rank-seven replay unavailable or failed: {exc}") from exc
