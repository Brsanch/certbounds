"""Exact lower certificate verification for rig oracle pack."""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import threading
from typing import Any
from .math_utils import quantum_singleton  # noqa: E402
_GRAPH_VERIFIER_SRC = Path(__file__).resolve().parent / "graph_k0_exact_verifier.cpp"
_COMPILE_LOCK = threading.Lock()
_DEFAULT_MAX_OPS = 600_000_000
_HEX_RE = re.compile(r"^[0-9a-f]+$")


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def get_graph_k0_verifier_exe() -> Path:
    """Compile independent ``graph_k0_exact_verifier.cpp`` once (cached by source SHA)."""
    if not _GRAPH_VERIFIER_SRC.is_file():
        raise FileNotFoundError(f"Missing standalone verifier source: {_GRAPH_VERIFIER_SRC}")
    cache_dir = Path(os.environ["CERTBOUNDS_NATIVE_CACHE"])
    cache_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    sha12 = hashlib.sha256(_GRAPH_VERIFIER_SRC.read_bytes()).hexdigest()[:12]
    exe = cache_dir / f"graph_k0_exact_verifier_{sha12}"
    with _COMPILE_LOCK:
        if exe.is_file() and os.access(exe, os.X_OK):
            return exe
        cxx = shutil.which("clang++") or shutil.which("g++") or shutil.which("c++") or "/usr/bin/clang++"
        tmp = cache_dir / f".graph_k0_exact_verifier_{sha12}.{os.getpid()}.tmp"
        try:
            proc = subprocess.run(
                [cxx, "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", str(_GRAPH_VERIFIER_SRC), "-o", str(tmp)],
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            if proc.returncode != 0:
                raise RuntimeError(f"Failed to compile graph_k0_exact_verifier: {proc.stderr[-600:]}")
            os.chmod(tmp, 0o755)
            os.replace(tmp, exe)
        finally:
            if tmp.exists():
                try:
                    tmp.unlink()
                except OSError:
                    pass
    return exe


def verify_graph_state_k0_witness(wit: dict[str, Any], *, max_ops: int = _DEFAULT_MAX_OPS) -> dict[str, Any]:
    """Independently verify a binary ``[[n, 0, d]]_2`` graph-state witness."""
    wid = str(wit.get("id", "graph_k0"))
    q = wit.get("q")
    p = wit.get("p", 2)
    m = wit.get("m", 1)
    n = wit.get("n")
    k = wit.get("k")
    d = wit.get("d")
    if not (_is_strict_int(q) and _is_strict_int(p) and _is_strict_int(m) and _is_strict_int(n) and _is_strict_int(k) and _is_strict_int(d)):
        raise ValueError(f"{wid}: non-integer header params")
    if q != 2 or p != 2 or m != 1 or k != 0:
        raise ValueError(f"{wid}: graph_state_k0 requires q=2, p=2, m=1, k=0")
    if not (1 <= n <= 64):
        raise ValueError(f"{wid}: graph_state_k0 requires 1 <= n <= 64, got n={n}")
    d_s = quantum_singleton(n, 0)
    if not (1 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [1, d_S={d_s}]")
    if "pure" in wit and wit["pure"] is not True:
        raise ValueError(f"{wid}: graph_state_k0 requires pure=True when present, got {wit['pure']!r}")
    if "adj_hex" in wit and "matrix" in wit:
        raise ValueError(f"{wid}: graph_state_k0 must not provide both 'adj_hex' and 'matrix'")

    # Accept compact hex adjacency rows ``adj_hex`` OR explicit 0/1 ``matrix``
    if "adj_hex" in wit:
        adj_hex = wit["adj_hex"]
        if not isinstance(adj_hex, list) or len(adj_hex) != n:
            raise ValueError(f"{wid}: adj_hex must be a list of {n} hex strings")
        rows_01: list[str] = []
        for i, hx in enumerate(adj_hex):
            if not isinstance(hx, str) or not _HEX_RE.fullmatch(hx):
                raise ValueError(f"{wid}: adj_hex[{i}] must be lowercase hex, got {hx!r}")
            val = int(hx, 16)
            if val < 0 or val >= (1 << n):
                raise ValueError(f"{wid}: adj_hex[{i}] out of n-bit range")
            rows_01.append("".join("1" if (val >> j) & 1 else "0" for j in range(n)))
    elif "matrix" in wit:
        mat = wit["matrix"]
        if not isinstance(mat, list) or len(mat) != n:
            raise ValueError(f"{wid}: matrix must be {n}x{n}")
        rows_01 = []
        for i, row in enumerate(mat):
            if not isinstance(row, list) or len(row) != n or any(not _is_strict_int(x) or x not in (0, 1) for x in row):
                raise ValueError(f"{wid}: matrix[{i}] must contain {n} binary ints")
            rows_01.append("".join(str(x) for x in row))
    else:
        raise ValueError(f"{wid}: graph_state_k0 requires 'adj_hex' or 'matrix'")

    # Independent Python check of zero diagonal and strict symmetry before C++ call
    for i in range(n):
        if rows_01[i][i] != "0":
            raise ValueError(f"{wid}: nonzero diagonal at ({i},{i})")
        for j in range(i + 1, n):
            if rows_01[i][j] != rows_01[j][i]:
                raise ValueError(f"{wid}: asymmetric adjacency matrix at ({i},{j})")

    exe = get_graph_k0_verifier_exe()
    stdin_text = f"GRAPH_K0 {n} {d} {int(max_ops)}\n" + "\n".join(rows_01) + "\n"
    proc = subprocess.run(
        [str(exe)],
        input=stdin_text,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    out_line = (proc.stdout.strip().splitlines() or [""])[-1]
    if proc.returncode != 0 or not out_line.startswith("PASS GRAPH_K0 "):
        raise ValueError(f"{wid}: exact graph_k0 distance verification failed: {out_line or proc.stderr.strip()}")

    return {
        "q": 2,
        "n": n,
        "k": 0,
        "d": d,
        "pure_to": d,
        "mode": "pure",
        "family": "additive_stabilizer",
        "verifier_line": out_line,
    }
