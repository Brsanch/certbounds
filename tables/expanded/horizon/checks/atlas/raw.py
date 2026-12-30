"""Raw matrix arithmetic and complete support checks."""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from itertools import combinations
import math
import os
from pathlib import Path
import subprocess
from typing import Sequence

from ..fields import get_field


@dataclass(frozen=True)
class VerificationReport:
    ok: bool
    kind: str
    n: int
    k: int
    d_verified: int
    rank_ok: bool
    comm_ok: bool
    dist_ok: bool
    subsets_checked: int
    detail: str
    distance_deferred: bool = False


def verify_hermitian_code(
    p: int,
    m: int,
    H: Sequence[Sequence[int]],
    d_target: int,
    *,
    max_subsets: int = 250_000,
) -> VerificationReport:
    """Independently verify a pure GF(q^2)-Hermitian code [[n, n - 2t, >= d_target]]_q."""
    F2 = get_field(p, 2 * m)
    t = len(H)
    n = len(H[0]) if t else 0
    k = n - 2 * t
    rk_ok = (F2.rank(H) == t)
    comm_ok = F2.verify_hermitian_orth(H)
    w = d_target - 1
    tot = math.comb(n, w) if 0 <= w <= n else 0
    if not (rk_ok and comm_ok):
        return VerificationReport(False, "fq2_hermitian", n, k, d_target, rk_ok, comm_ok, False, 0, "rank/comm fail")
    if w <= 0:
        return VerificationReport(True, "fq2_hermitian", n, k, d_target, True, True, True, 0, "trivial")
    if w > t:
        return VerificationReport(False, "fq2_hermitian", n, k, d_target, True, True, False, 0, "w > t")
    if tot > max_subsets:
        return VerificationReport(False, "fq2_hermitian", n, k, 0, True, True, False, 0,
                                  f"distance unchecked ({tot} subsets exceed cap)", distance_deferred=True)

    checked = 0
    for S in combinations(range(n), w):
        sub = [[H[r][c] for c in S] for r in range(t)]
        checked += 1
        if F2.rank(sub) < w:
            return VerificationReport(False, "fq2_hermitian", n, k, d_target, True, True, False, checked, f"dep at {S}")
    return VerificationReport(True, "fq2_hermitian", n, k, d_target, True, True, True, checked, "exact_all_subsets")


def verify_graph_state(
    p: int,
    m: int,
    A: Sequence[Sequence[int]],
    d_target: int,
    *,
    max_subsets: int = 250_000,
) -> VerificationReport:
    """Independently verify a pure GF(q) graph state [[n, 0, >= d_target]]_q."""
    F = get_field(p, m)
    n = len(A)
    sym_ok = all(A[i][i] == 0 for i in range(n)) and all(A[i][j] == A[j][i] for i in range(n) for j in range(i + 1, n))
    if not sym_ok:
        return VerificationReport(False, "graph_state_fq", n, 0, d_target, True, False, False, 0, "not sym zero-diag")
    w = d_target - 1
    tot = math.comb(n, w) if 0 <= w <= n else 0
    if w <= 0:
        return VerificationReport(True, "graph_state_fq", n, 0, d_target, True, True, True, 0, "trivial")
    if 2 * w > n:
        return VerificationReport(False, "graph_state_fq", n, 0, d_target, True, True, False, 0, "2w > n")
    if tot > max_subsets:
        return VerificationReport(False, "graph_state_fq", n, 0, 0, True, True, False, 0,
                                  f"distance unchecked ({tot} subsets exceed cap)", distance_deferred=True)

    checked = 0
    for S in combinations(range(n), w):
        S_set = set(S)
        Sc = [i for i in range(n) if i not in S_set]
        sub = [[A[i][j] for j in S] for i in Sc]
        checked += 1
        if F.rank(sub) < w:
            return VerificationReport(False, "graph_state_fq", n, 0, d_target, True, True, False, checked, f"dep at {S}")
    return VerificationReport(True, "graph_state_fq", n, 0, d_target, True, True, True, checked, "exact_all_subsets")


def verify_raw_witness_native(wit: dict) -> dict:
    """Check orthogonality or graph symmetry and all supports natively.

    For cyclic length-29 graphs each canonical representative accounts for
    29 supports. Python additionally checks small instances directly.
    """
    p, m, n, k, d = wit["p"], wit["m"], wit["n"], wit["k"], wit["d"]
    kind = wit["kind"]
    mat = wit["matrix"]
    rows = len(mat)
    cols = len(mat[0]) if rows else 0
    w = d - 1
    if not (1 <= n <= 32):
        raise ValueError(f"raw verifier bounds violated: n={n} (expected 1 <= n <= 32)")
    if not (0 <= w <= min(16, n)):
        raise ValueError(f"raw verifier bounds violated: w={w} for n={n} (expected 0 <= w <= min(16, n))")
    if rows < 1 or cols < 1 or any(len(r) != cols for r in mat):
        raise ValueError(f"raw verifier invalid matrix shape: rows={rows}, cols={cols}")

    if kind == "HERM":
        if not (1 <= rows <= 16) or cols != n:
            raise ValueError(
                f"raw verifier HERM bounds violated: t={rows}, cols={cols}, n={n} (expected 1 <= t <= 16 and cols == n)"
            )
        if w > rows:
            raise ValueError(f"raw verifier HERM bounds violated: w={w} > t={rows}")
        py_rep = verify_hermitian_code(p, m, mat, d, max_subsets=250_000)
        F = get_field(p, 2 * m)
        deg = 2 * m
    elif kind == "GRAPH":
        if rows != n or cols != n:
            raise ValueError(
                f"raw verifier GRAPH bounds violated: rows={rows}, cols={cols}, n={n} (expected rows == cols == n)"
            )
        py_rep = verify_graph_state(p, m, mat, d, max_subsets=250_000)
        F = get_field(p, m)
        deg = m
    else:
        raise ValueError(f"Unknown witness kind: {kind}")

    pkg_dir = Path(__file__).resolve().parent
    src = pkg_dir / "raw_verifier.cpp"
    cache_dir = Path(os.environ["CERTBOUNDS_NATIVE_CACHE"])
    cache_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    digest = hashlib.sha256(src.read_bytes()).hexdigest()[:12]
    exe = cache_dir / f"raw_verifier_{digest}"
    if not exe.exists():
        tmp_exe = cache_dir / f"raw_verifier_{digest}.{os.getpid()}.tmp"
        subprocess.run(["c++", "-O3", "-Wall", "-Wextra", "-Werror", "-std=c++17", str(src), "-o", str(tmp_exe)], check=True)
        os.replace(tmp_exe, exe)

    payload_lines = [
        f"{kind} {p} {deg} {n} {rows} {cols} {d}",
        " ".join(str(x) for x in F.mod_poly),
    ]
    for r in mat:
        payload_lines.append(" ".join(str(x) for x in r))
    proc = subprocess.run([str(exe)], input="\n".join(payload_lines) + "\n", capture_output=True, text=True)
    raw_out = proc.stdout.strip()
    raw_ok = (proc.returncode == 0 and raw_out.startswith("OK "))
    expected_subsets = math.comb(n, d - 1)
    if raw_ok:
        # Confirm exact subset count == C(n, d - 1)
        toks = dict(tok.split("=", 1) for tok in raw_out.split()[2:] if "=" in tok)
        subsets_checked = int(toks.get("subsets", "0"))
        if subsets_checked != expected_subsets:
            raise ValueError(f"Subset count mismatch: {subsets_checked} != {expected_subsets}")
    else:
        subsets_checked = 0

    return {
        "ok": bool(raw_ok and py_rep.rank_ok and py_rep.comm_ok and (py_rep.ok or py_rep.distance_deferred)),
        "q": p**m, "n": n, "k": k, "d": d, "kind": kind,
        "method": wit.get("method", ""),
        "layer1_python_ok": py_rep.ok,
        "layer1_distance_deferred": py_rep.distance_deferred,
        "layer1_detail": py_rep.detail,
        "layer2_raw_cpp_ok": raw_ok,
        "layer2_subsets_checked": subsets_checked,
        "expected_C_n_w": expected_subsets,
        "layer2_output": raw_out,
    }
