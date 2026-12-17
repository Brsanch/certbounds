"""Distance-six exclusion for rank-eleven additive qutrit stabilizers.

See docs/design/ternary_rank11.md for the mathematical reductions. All
programs are part of the checker. Records supply no paths or commands.
"""

from functools import cache
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

PROFILE = "ternary_rank11_v1"
TARGETS = ((22, 11, 6), (23, 12, 6))
_SOURCE = Path(__file__).resolve().with_name("rank11")

_EXPECTED = {
    "frames": (
        b"points 28 clique 4 frames 105\n"
        b"points 36 clique 12 frames 105\n"
        b"points 48 clique 9 frames 70\n"
        b"points 60 clique 4 frames 210\n"
    ),
    "pencil": (
        b"orientations 25232 A total 49 A nonempty 47 B total 768 "
        b"all nonempty 43 AxB 732 hits 0\n"
    ),
    "slices": (
        b"polynomials 43046721\n"
        b"t 2 minimal 603408 eligible 77526 feasible 602 covers 3456\n"
        b"t 4 minimal 31668 eligible 5348 feasible 0 covers 0\n"
        b"pairs 4865184 single sums 220176 all sums 2160 survivors 0\n"
    ),
}


@cache
def _replay(stage: str) -> bytes:
    """Run one finite check, sharing successful transcripts in this process."""
    if stage not in _EXPECTED:
        raise ValueError("unsupported rank-eleven stage")
    digest = sha256(stage.encode("ascii"))
    with tempfile.TemporaryDirectory() as folder:

        def run(name: str, data: bytes = b"") -> bytes:
            source = _SOURCE / name
            if source.suffix == ".cpp":
                program = Path(folder) / source.stem
                subprocess.run(
                    [
                        "c++",
                        "-O3",
                        "-std=c++17",
                        "-UNDEBUG",
                        str(source),
                        "-o",
                        str(program),
                    ],
                    cwd=folder,
                    check=True,
                )
                cmd = [str(program)]
            else:
                # Ignore user modules and optimization flags. Assertions are required.
                cmd = [sys.executable, "-I", "-S", "-B", str(source)]
            output = subprocess.run(
                cmd,
                cwd=folder,
                input=data,
                stdout=subprocess.PIPE,
                check=True,
            ).stdout
            digest.update(name.encode("ascii") + b"\0" + sha256(output).digest())
            return output

        if stage == "pencil":
            anchors = run("anchor.py")
            if sha256(anchors).hexdigest() != (
                "d12029fad6c684d473ade962ff4447404781f5832f4aecece292846d5d6bf607"
            ):
                raise ValueError("incomplete or changed rank-eleven anchor table")
            report = run("couple.cpp", anchors)
        else:
            report = run(stage + ".cpp")
        if report != _EXPECTED[stage]:
            raise ValueError(f"incomplete or surviving rank-eleven cases in {stage}")
    return digest.digest()


def census_sha256(n: int, k: int, d: int) -> str:
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) not in TARGETS:
        raise ValueError("unsupported ternary rank-eleven parameters")
    stages = ("frames", "pencil", "slices") if n == 22 else ("frames", "pencil")
    try:
        evidence = b"".join(_replay(stage) for stage in stages)
    except (OSError, subprocess.SubprocessError) as exc:
        raise ValueError(f"rank-eleven replay unavailable or failed: {exc}") from exc
    return "sha256:" + sha256(evidence).hexdigest()
