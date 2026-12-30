"""Exact lower certificate verification for w11 selfdual k0."""
from __future__ import annotations

import hashlib
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import threading
from typing import Any
TARGET_HORIZON_BY_Q: dict[int, int] = {
    2: 256,
    3: 160,
    4: 160,
    5: 160,
    7: 130,
    8: 130,
    9: 130,
    11: 130,
    13: 180,
    16: 100,
    17: 100,
    19: 100,
    23: 100,
    25: 100,
    27: 100,
    29: 100,
    31: 100,
    32: 100,
}
SUBKIND_SPECS: dict[str, tuple[int, int, str, int, int, str]] = {
    "f4_herm_dc":   (2, 4,  "dc",  2, 64, "fq2_hermitian"),
    "f4_herm_bdc":  (2, 4,  "bdc", 2, 63, "fq2_hermitian"),
    "f4_herm_4c":   (2, 4,  "4c",  2, 40, "fq2_hermitian"),
    "f2_type2_bdc": (2, 2,  "bdc", 4, 63, "css"),
    "f2_type2_4c":  (2, 2,  "4c",  4, 40, "css"),
    "f3_type3_bdc": (3, 3,  "bdc", 3, 63, "css"),
    "f3_type3_4c":  (3, 3,  "4c",  3, 40, "css"),
    "f9_herm_dc":   (3, 9,  "dc",  1, 64, "fq2_hermitian"),
    "f9_herm_bdc":  (3, 9,  "bdc", 1, 63, "fq2_hermitian"),
    "f16_herm_dc":  (4, 16, "dc",  1, 64, "fq2_hermitian"),
    "f16_herm_bdc": (4, 16, "bdc", 1, 63, "fq2_hermitian"),
}
DC_WITNESS_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "subkind",
    "q",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "ell",
    "a_coeffs",
    "mult_gens",
})
BDC_WITNESS_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "subkind",
    "q",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "ell",
    "alpha",
    "a_coeffs",
    "mult_gens",
})
FOURC_WITNESS_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "subkind",
    "q",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "m",
    "a_coeffs",
    "b_coeffs",
    "mult_gens",
})
WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")
_VERIFIER_CPP_SRC = Path(__file__).resolve().parent / "selfdual_k0_exact_verifier.cpp"
_COMPILE_LOCK = threading.Lock()
_DEFAULT_THREADS = 2
_DEFAULT_MAX_OPS = 25_000_000_000


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name}: expected strict int, got {type(val).__name__}")
    return int(val)


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _build_f16_tables() -> tuple[list[list[int]], list[list[int]], list[int], list[int]]:
    def _mul16(a: int, b: int) -> int:
        res = 0
        for bit in range(4):
            if (b >> bit) & 1:
                res ^= a << bit
        for bit in range(6, 3, -1):
            if (res >> bit) & 1:
                res ^= 0x13 << (bit - 4)
        return res

    add = [[a ^ b for b in range(16)] for a in range(16)]
    mul = [[_mul16(a, b) for b in range(16)] for a in range(16)]
    conj = [_mul16(_mul16(a, a), _mul16(a, a)) for a in range(16)]
    neg = list(range(16))
    return add, mul, conj, neg


def _build_field_tables(q_eff: int) -> tuple[list[list[int]], list[list[int]], list[int], list[int]]:
    if q_eff == 2:
        return (
            [[a ^ b for b in range(2)] for a in range(2)],
            [[a & b for b in range(2)] for a in range(2)],
            [0, 1],
            [0, 1],
        )
    if q_eff == 3:
        return (
            [[(a + b) % 3 for b in range(3)] for a in range(3)],
            [[(a * b) % 3 for b in range(3)] for a in range(3)],
            [0, 1, 2],
            [0, 2, 1],
        )
    if q_eff == 4:
        return (
            [[a ^ b for b in range(4)] for a in range(4)],
            [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]],
            [0, 1, 3, 2],
            [0, 1, 2, 3],
        )
    if q_eff == 9:
        add = [
            [((a % 3 + b % 3) % 3) + 3 * ((a // 3 + b // 3) % 3) for b in range(9)]
            for a in range(9)
        ]
        mul = [
            [
                (((a % 3) * (b % 3) - (a // 3) * (b // 3)) % 3)
                + 3 * (((a % 3) * (b // 3) + (a // 3) * (b % 3)) % 3)
                for b in range(9)
            ]
            for a in range(9)
        ]
        conj = [(a % 3) + 3 * ((-(a // 3)) % 3) for a in range(9)]
        neg = [((-(a % 3)) % 3) + 3 * ((-(a // 3)) % 3) for a in range(9)]
        return add, mul, conj, neg
    if q_eff == 16:
        return _build_f16_tables()
    raise ValueError(f"Unsupported field size q_eff={q_eff}")
_FIELD_TABLES: dict[int, tuple[list[list[int]], list[list[int]], list[int], list[int]]] = {
    qf: _build_field_tables(qf) for qf in (2, 3, 4, 9, 16)
}


def _build_explicit_M(
    subkind: str,
    block_len: int,
    alpha: int,
    a: list[int],
    b: list[int] | None,
    q_eff: int,
) -> list[list[int]]:
    _, _, conj, neg = _FIELD_TABLES[q_eff]
    _, _, structure, _, _, _ = SUBKIND_SPECS[subkind]

    if structure == "dc":
        ell = block_len
        return [[a[(j - i) % ell] for j in range(ell)] for i in range(ell)]

    if structure == "bdc":
        ell = block_len
        M: list[list[int]] = [[alpha] + [1] * ell]
        for i in range(ell):
            M.append([1] + [a[(j - i) % ell] for j in range(ell)])
        return M

    # 4C: M = [[A, B], [R, S]]
    if not (b is not None):
        raise ValueError("invalid certificate invariant")
    m = block_len
    A = [[a[(j - i) % m] for j in range(m)] for i in range(m)]
    B = [[b[(j - i) % m] for j in range(m)] for i in range(m)]
    A_star = [[conj[A[j][i]] for j in range(m)] for i in range(m)]
    B_star = [[conj[B[j][i]] for j in range(m)] for i in range(m)]
    if subkind == "f3_type3_4c":
        R = [[neg[B_star[i][j]] for j in range(m)] for i in range(m)]
    else:
        R = B_star
    M_4c: list[list[int]] = []
    for i in range(m):
        M_4c.append(A[i] + B[i])
    for i in range(m):
        M_4c.append(R[i] + A_star[i])
    return M_4c


def _verify_full_gram_and_row_weights(
    subkind: str,
    M: list[list[int]],
    q_eff: int,
    d_step: int,
    wid: str,
) -> None:
    """Explicitly check I_N + M M^* == 0 across ALL N x N entries and ALL row weights mod d_step."""
    add, mul, conj, _ = _FIELD_TABLES[q_eff]
    N = len(M)

    # Check row weights of G = [I_N | M]
    for i in range(N):
        rw = 1 + sum(1 for x in M[i] if x != 0)
        if d_step > 1 and (rw % d_step) != 0:
            raise ValueError(f"{wid}: row {i} weight {rw} not divisible by {d_step} for {subkind}")

    # Precompute conjugated rows for fast explicit N x N Gram product
    M_conj = [[conj[x] for x in row] for row in M]
    for i in range(N):
        ri = M[i]
        for j in range(i, N):
            cj = M_conj[j]
            acc = 1 if i == j else 0
            for t in range(N):
                v = ri[t]
                if v:
                    u = cj[t]
                    if u:
                        acc = add[acc][mul[v][u]]
            if acc != 0:
                raise ValueError(f"{wid}: explicit Gram (I + M M^*)[{i},{j}] = {acc} != 0")


def get_exact_verifier_exe() -> Path:
    """Compile independent ``selfdual_k0_exact_verifier.cpp`` once (cached by 12-hex SHA)."""
    if not _VERIFIER_CPP_SRC.is_file():
        raise FileNotFoundError(f"Missing standalone C++17 verifier source: {_VERIFIER_CPP_SRC}")
    cache_dir = Path(os.environ["CERTBOUNDS_NATIVE_CACHE"])
    cache_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    sha12 = hashlib.sha256(_VERIFIER_CPP_SRC.read_bytes()).hexdigest()[:12]
    exe = cache_dir / f"selfdual_k0_exact_verifier_{sha12}"
    with _COMPILE_LOCK:
        if exe.is_file() and os.access(exe, os.X_OK):
            return exe
        cxx = shutil.which("clang++") or shutil.which("g++") or shutil.which("c++") or "/usr/bin/clang++"
        tmp = cache_dir / f".selfdual_k0_exact_verifier_{sha12}.{os.getpid()}.{threading.get_ident()}.tmp"
        try:
            proc = subprocess.run(
                [
                    cxx,
                    "-O3",
                    "-std=c++17",
                    "-pthread",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    str(_VERIFIER_CPP_SRC),
                    "-o",
                    str(tmp),
                ],
                capture_output=True,
                text=True,
                timeout=90,
                check=False,
            )
            if proc.returncode != 0:
                raise RuntimeError(f"Failed to compile selfdual_k0_exact_verifier.cpp: {proc.stderr[-800:]}")
            os.chmod(tmp, 0o755)
            os.replace(tmp, exe)
        finally:
            if tmp.exists():
                try:
                    tmp.unlink()
                except OSError:
                    pass
    return exe


def _parse_coeff_list(raw: Any, length: int, q_eff: int, ctx: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != length:
        raise ValueError(f"{ctx}: expected list of {length} ints")
    out: list[int] = []
    for i, v in enumerate(raw):
        iv = _require_int(v, f"{ctx}[{i}]")
        if not (0 <= iv < q_eff):
            raise ValueError(f"{ctx}[{i}]={iv} outside [0, {q_eff - 1}]")
        out.append(iv)
    return out


def _validate_mult_gens(
    raw: Any,
    block_len: int,
    a: list[int],
    b: list[int] | None,
    ctx: str,
) -> list[int]:
    if not isinstance(raw, list) or len(raw) > block_len:
        raise ValueError(f"{ctx}.mult_gens: expected list of length <= {block_len}")
    gens: list[int] = []
    for i, gv in enumerate(raw):
        g = _require_int(gv, f"{ctx}.mult_gens[{i}]")
        if not (1 <= g < block_len) or math.gcd(g, block_len) != 1:
            raise ValueError(f"{ctx}: invalid multiplier generator g={g} for block_len={block_len}")
        for k in range(block_len):
            gk = (g * k) % block_len
            if a[gk] != a[k]:
                raise ValueError(f"{ctx}: polynomial a not invariant under multiplier {g} at index {k}")
            if b is not None and b[gk] != b[k]:
                raise ValueError(f"{ctx}: polynomial b not invariant under multiplier {g} at index {k}")
        gens.append(g)
    return gens


def verify_witness_record(
    wit: Any,
    *,
    threads: int = _DEFAULT_THREADS,
    max_ops: int = _DEFAULT_MAX_OPS,
) -> dict[str, Any]:
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid witness id: {wid!r}")
    if wit.get("kind") != "exact_selfdual":
        raise ValueError(f"{wid}: unsupported witness kind {wit.get('kind')!r}")
    stage = _require_int(wit.get("stage"), f"{wid}.stage")
    if stage != 1:
        raise ValueError(f"{wid}: expected stage=1, got {stage}")

    subkind = wit.get("subkind")
    if not isinstance(subkind, str) or subkind not in SUBKIND_SPECS:
        raise ValueError(f"{wid}: unsupported subkind {subkind!r}")
    exp_q, q_eff, structure, d_step, max_block, fam = SUBKIND_SPECS[subkind]

    exp_keys = (
        DC_WITNESS_KEYS
        if structure == "dc"
        else (BDC_WITNESS_KEYS if structure == "bdc" else FOURC_WITNESS_KEYS)
    )
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: witness keys mismatch: got {sorted(wit.keys())}")

    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure_to = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]

    if q != exp_q:
        raise ValueError(f"{wid}: subkind {subkind} requires q={exp_q}, got q={q}")
    if k != 0 or mode != "pure" or pure_to != d:
        raise ValueError(f"{wid}: k=0 exact self-dual witness requires k=0, mode='pure', pure_to==d")
    if q not in TARGET_HORIZON_BY_Q or not (1 <= n <= TARGET_HORIZON_BY_Q[q]):
        raise ValueError(f"{wid}: (q={q}, n={n}) outside target horizon")
    d_s = _quantum_singleton(n, 0)
    if not (d_step <= d <= d_s) or (d % d_step) != 0:
        raise ValueError(f"{wid}: invalid d={d} for {subkind} (step={d_step}, d_S={d_s})")

    if structure == "dc":
        block_len = _require_int(wit["ell"], f"{wid}.ell")
        alpha = 0
        if not (2 <= block_len <= max_block) or n != 2 * block_len:
            raise ValueError(f"{wid}: invalid ell={block_len} for n={n}")
        a = _parse_coeff_list(wit["a_coeffs"], block_len, q_eff, f"{wid}.a_coeffs")
        b: list[int] | None = None
    elif structure == "bdc":
        block_len = _require_int(wit["ell"], f"{wid}.ell")
        alpha = _require_int(wit["alpha"], f"{wid}.alpha")
        if not (2 <= block_len <= max_block) or n != 2 * block_len + 2:
            raise ValueError(f"{wid}: invalid ell={block_len} for BDC n={n}")
        if subkind == "f2_type2_bdc":
            if block_len % 4 != 3 or alpha != 0:
                raise ValueError(f"{wid}: f2_type2_bdc requires ell%4==3 and alpha==0")
        elif subkind == "f3_type3_bdc":
            if block_len % 2 != 1 or not (0 <= alpha <= 2):
                raise ValueError(f"{wid}: f3_type3_bdc requires odd ell and alpha in 0..2")
        else:
            if not (0 <= alpha < q_eff):
                raise ValueError(f"{wid}: invalid alpha={alpha} for {subkind}")
        a = _parse_coeff_list(wit["a_coeffs"], block_len, q_eff, f"{wid}.a_coeffs")
        b = None
    else:
        block_len = _require_int(wit["m"], f"{wid}.m")
        alpha = 0
        if not (2 <= block_len <= max_block) or n != 4 * block_len:
            raise ValueError(f"{wid}: invalid m={block_len} for 4C n={n}")
        if subkind == "f2_type2_4c" and (block_len % 2) != 0:
            raise ValueError(f"{wid}: f2_type2_4c requires even m, got {block_len}")
        a = _parse_coeff_list(wit["a_coeffs"], block_len, q_eff, f"{wid}.a_coeffs")
        b = _parse_coeff_list(wit["b_coeffs"], block_len, q_eff, f"{wid}.b_coeffs")

    gens = _validate_mult_gens(wit["mult_gens"], block_len, a, b, wid)

    # 1. Pure-Python full explicit (n/2) x (n/2) Gram matrix + row-weight divisibility check
    M = _build_explicit_M(subkind, block_len, alpha, a, b, q_eff)
    _verify_full_gram_and_row_weights(subkind, M, q_eff, d_step, wid)

    # 2. Independent C++17 exact distance verification (fail-closed)
    eff_threads = max(1, min(6, _require_int(threads, "threads")))
    eff_max_ops = _require_int(max_ops, "max_ops")
    if eff_max_ops <= 0:
        raise ValueError(f"max_ops must be positive, got {eff_max_ops}")

    exe = get_exact_verifier_exe()
    header = f"W11_SD {subkind} {block_len} {d} {alpha} {len(gens)}"
    if gens:
        header += " " + " ".join(str(g) for g in gens)
    lines = [header, " ".join(str(x) for x in a)]
    if b is not None:
        lines.append(" ".join(str(x) for x in b))
    stdin_payload = "\n".join(lines) + "\n"

    proc = subprocess.run(
        [str(exe), "--threads", str(eff_threads), "--max-ops", str(eff_max_ops)],
        input=stdin_payload,
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    out_lines = [ln.strip() for ln in (proc.stdout or "").splitlines() if ln.strip()]
    out_line = out_lines[-1] if out_lines else ""
    exp_prefix = f"PASS W11_SD {subkind} n={n} d={d} ops="
    if proc.returncode != 0 or not out_line.startswith(exp_prefix):
        detail = out_line or (proc.stderr or "").strip() or f"exit_code={proc.returncode}"
        raise ValueError(f"{wid}: C++ exact distance verification failed: {detail}")

    ops_str = out_line[len(exp_prefix):].split()[0]
    ops = int(ops_str)
    return {
        "q": q,
        "n": n,
        "k": 0,
        "d": d,
        "pure_to": d,
        "mode": "pure",
        "family": fam,
        "parents": [],
        "subkind": subkind,
        "ops": ops,
        "verifier_line": out_line,
    }
