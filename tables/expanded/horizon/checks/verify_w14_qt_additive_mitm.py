"""Exact lower certificate verification for w14 qt additive mitm."""
from __future__ import annotations

import hashlib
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
SUBKINDS: frozenset[str] = frozenset({
    "f4_qt_hermitian_cx",
    "f4_qt_aux_cx",
    "f4_additive_cyclic",
    "f9_qt_hermitian_cx",
    "f9_qt_aux_cx",
})
FQ_LINEAR_SUBFAMILIES: frozenset[str] = frozenset({
    "fq2_hermitian",
    "css",
    "graph_state",
    "fq_linear_stabilizer",
})
STABILIZER_FAMILIES: frozenset[str] = FQ_LINEAR_SUBFAMILIES | {"additive_stabilizer"}
QT_HERM_CX_WITNESS_KEYS: frozenset[str] = frozenset({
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
    "B",
    "m_blk",
    "lam",
    "e",
    "m_rows",
    "block_polys",
    "aux_col",
    "aux_scale",
})
QT_AUX_CX_WITNESS_KEYS: frozenset[str] = frozenset({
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
    "B",
    "m_blk",
    "lam",
    "e",
    "m_rows",
    "block_polys",
    "aux_cell_id",
    "n_a",
    "d_a",
})
F4_ADD_CYCLIC_WITNESS_KEYS: frozenset[str] = frozenset({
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
    "rp",
    "rr",
    "d_p",
    "d_r",
    "sym_poly",
})
WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")
_VERIFIER_CPP_SRC = Path(__file__).resolve().parent / "w14_qt_additive_mitm_verifier.cpp"
_COMPILE_LOCK = threading.Lock()
_DEFAULT_THREADS = 2
_DEFAULT_MAX_OPS = 25_000_000_000
_DEFAULT_MAX_TABLE = 60_000_000
_F4_MUL: tuple[tuple[int, ...], ...] = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
_F4_CONJ: tuple[int, ...] = (0, 1, 3, 2)
_F4_INV: tuple[int, ...] = (0, 1, 3, 2)
_F4_UNITARY: frozenset[int] = frozenset({1, 2, 3})


def _build_f9_tables() -> tuple[
    tuple[tuple[int, ...], ...],
    tuple[tuple[int, ...], ...],
    tuple[tuple[int, ...], ...],
    tuple[int, ...],
    tuple[int, ...],
]:
    add_t = [[0] * 9 for _ in range(9)]
    sub_t = [[0] * 9 for _ in range(9)]
    mul_t = [[0] * 9 for _ in range(9)]
    conj_t = [0] * 9
    inv_t = [0] * 9
    for x in range(9):
        ax, bx = x % 3, x // 3
        conj_t[x] = ax + 3 * ((-bx) % 3)
        for y in range(9):
            ay, by = y % 3, y // 3
            add_t[x][y] = (ax + ay) % 3 + 3 * ((bx + by) % 3)
            sub_t[x][y] = (ax - ay) % 3 + 3 * ((bx - by) % 3)
            mul_t[x][y] = (ax * ay - bx * by) % 3 + 3 * ((ax * by + bx * ay) % 3)
    for x in range(1, 9):
        for y in range(1, 9):
            if mul_t[x][y] == 1:
                inv_t[x] = y
                break
    return (
        tuple(tuple(r) for r in add_t),
        tuple(tuple(r) for r in sub_t),
        tuple(tuple(r) for r in mul_t),
        tuple(conj_t),
        tuple(inv_t),
    )
_F9_ADD, _F9_SUB, _F9_MUL, _F9_CONJ, _F9_INV = _build_f9_tables()
_F9_UNITARY: frozenset[int] = frozenset({1, 2, 3, 6})


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name}: expected strict int, got {type(val).__name__}")
    return int(val)


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _popcount_py39(x: int) -> int:
    return bin(x).count("1")


def _f4_rref(mat: list[list[int]]) -> tuple[list[list[int]], list[int]]:
    if not mat:
        return [], []
    rows = [row[:] for row in mat]
    nr, nc = len(rows), len(rows[0])
    r = 0
    pivs: list[int] = []
    for c in range(nc):
        if r >= nr:
            break
        piv = -1
        for i in range(r, nr):
            if rows[i][c]:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            rows[r], rows[piv] = rows[piv], rows[r]
        iv = _F4_INV[rows[r][c]]
        if iv != 1:
            rows[r] = [_F4_MUL[x][iv] for x in rows[r]]
        pr = rows[r]
        for i in range(nr):
            if i != r and rows[i][c]:
                fac = rows[i][c]
                mf = _F4_MUL[fac]
                ri = rows[i]
                for j in range(c, nc):
                    if pr[j]:
                        ri[j] ^= mf[pr[j]]
        pivs.append(c)
        r += 1
    return rows[:r], pivs


def _f4_rank(mat: list[list[int]]) -> int:
    rref, _ = _f4_rref(mat)
    return len(rref)


def _f4_mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    nr = len(A)
    nk = len(B)
    nc = len(B[0]) if B else 0
    out = [[0] * nc for _ in range(nr)]
    for i in range(nr):
        ai = A[i]
        oi = out[i]
        for t in range(nk):
            a_it = ai[t]
            if a_it:
                ma = _F4_MUL[a_it]
                bt = B[t]
                for j in range(nc):
                    if bt[j]:
                        oi[j] ^= ma[bt[j]]
    return out


def _f4_herm_gram(A: list[list[int]], B: list[list[int]] | None = None) -> list[list[int]]:
    """Compute A * B^dagger over F_4 (or A * A^dagger if B is None)."""
    rhs = A if B is None else B
    na = len(A)
    nb = len(rhs)
    nc = len(A[0]) if A else 0
    G = [[0] * nb for _ in range(na)]
    for i in range(na):
        ai = A[i]
        for j in range(nb):
            bj = rhs[j]
            acc = 0
            for c in range(nc):
                x, y = ai[c], bj[c]
                if x and y:
                    acc ^= _F4_MUL[x][_F4_CONJ[y]]
            G[i][j] = acc
    return G


def _f4_left_nullspace(G: list[list[int]]) -> list[list[int]]:
    """Compute an exact basis K of {v : v * G == 0} over F_4 (right nullspace of G^T)."""
    m = len(G)
    if m == 0:
        return []
    nc = len(G[0])
    GT = [[G[i][j] for i in range(m)] for j in range(nc)]
    rref, pivs = _f4_rref(GT)
    piv_set = set(pivs)
    free_cols = [c for c in range(m) if c not in piv_set]
    basis: list[list[int]] = []
    for fc in free_cols:
        vec = [0] * m
        vec[fc] = 1
        for r_idx, pc in enumerate(pivs):
            vec[pc] = rref[r_idx][fc]  # characteristic 2: -c == c
        basis.append(vec)
    return basis


def _f9_rref(mat: list[list[int]]) -> tuple[list[list[int]], list[int]]:
    if not mat:
        return [], []
    rows = [row[:] for row in mat]
    nr, nc = len(rows), len(rows[0])
    r = 0
    pivs: list[int] = []
    for c in range(nc):
        if r >= nr:
            break
        piv = -1
        for i in range(r, nr):
            if rows[i][c]:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            rows[r], rows[piv] = rows[piv], rows[r]
        iv = _F9_INV[rows[r][c]]
        if iv != 1:
            rows[r] = [_F9_MUL[x][iv] for x in rows[r]]
        pr = rows[r]
        for i in range(nr):
            if i != r and rows[i][c]:
                fac = rows[i][c]
                mf = _F9_MUL[fac]
                ri = rows[i]
                for j in range(c, nc):
                    if pr[j]:
                        ri[j] = _F9_SUB[ri[j]][mf[pr[j]]]
        pivs.append(c)
        r += 1
    return rows[:r], pivs


def _f9_rank(mat: list[list[int]]) -> int:
    rref, _ = _f9_rref(mat)
    return len(rref)


def _f9_mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    nr = len(A)
    nk = len(B)
    nc = len(B[0]) if B else 0
    out = [[0] * nc for _ in range(nr)]
    for i in range(nr):
        ai = A[i]
        oi = out[i]
        for t in range(nk):
            a_it = ai[t]
            if a_it:
                ma = _F9_MUL[a_it]
                bt = B[t]
                for j in range(nc):
                    if bt[j]:
                        oi[j] = _F9_ADD[oi[j]][ma[bt[j]]]
    return out


def _f9_herm_gram(A: list[list[int]], B: list[list[int]] | None = None) -> list[list[int]]:
    """Compute A * B^dagger over F_9 (or A * A^dagger if B is None)."""
    rhs = A if B is None else B
    na = len(A)
    nb = len(rhs)
    nc = len(A[0]) if A else 0
    G = [[0] * nb for _ in range(na)]
    for i in range(na):
        ai = A[i]
        for j in range(nb):
            bj = rhs[j]
            acc = 0
            for c in range(nc):
                x, y = ai[c], bj[c]
                if x and y:
                    acc = _F9_ADD[acc][_F9_MUL[x][_F9_CONJ[y]]]
            G[i][j] = acc
    return G


def _f9_left_nullspace(G: list[list[int]]) -> list[list[int]]:
    """Compute an exact basis K of {v : v * G == 0} over F_9 (right nullspace of G^T)."""
    m = len(G)
    if m == 0:
        return []
    nc = len(G[0])
    GT = [[G[i][j] for i in range(m)] for j in range(nc)]
    rref, pivs = _f9_rref(GT)
    piv_set = set(pivs)
    free_cols = [c for c in range(m) if c not in piv_set]
    basis: list[list[int]] = []
    for fc in free_cols:
        vec = [0] * m
        vec[fc] = 1
        for r_idx, pc in enumerate(pivs):
            vec[pc] = _F9_SUB[0][rref[r_idx][fc]]
        basis.append(vec)
    return basis


def _f2_poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def _f2_poly_divmod(a: int, b: int) -> tuple[int, int]:
    if b == 0:
        raise ZeroDivisionError("F_2 polynomial division by zero")
    db = b.bit_length() - 1
    q = 0
    while a and (a.bit_length() - 1) >= db:
        sh = a.bit_length() - 1 - db
        q ^= 1 << sh
        a ^= b << sh
    return q, a


def _f2_poly_gcd(a: int, b: int) -> int:
    while b:
        _, r = _f2_poly_divmod(a, b)
        a, b = b, r
    return a


def _f2_poly_recip(f: int) -> int:
    if f <= 0:
        raise ValueError("Reciprocal requires nonzero polynomial")
    deg = f.bit_length() - 1
    out = 0
    for i in range(deg + 1):
        if (f >> i) & 1:
            out |= 1 << (deg - i)
    return out


def _f2_poly_mul_mod_xn1(a: int, b: int, n: int) -> int:
    prod = _f2_poly_mul(a, b)
    mask = (1 << n) - 1
    res = 0
    while prod:
        res ^= prod & mask
        prod >>= n
    return res


def _f2_rank_int_rows(rows: list[int]) -> int:
    basis: list[tuple[int, int]] = []
    for v in rows:
        cur = v
        for b, pb in basis:
            if (cur >> pb) & 1:
                cur ^= b
        if cur:
            basis.append((cur, cur.bit_length() - 1))
    return len(basis)


def _twisted_shifts(poly: list[int], m_blk: int, lam: int, m_rows: int, mul_tbl: tuple[tuple[int, ...], ...]) -> list[list[int]]:
    cur = list(poly)
    out: list[list[int]] = []
    for _ in range(m_rows):
        out.append(cur[:])
        last = cur[-1]
        cur = [mul_tbl[lam][last]] + cur[:-1]
    return out


def _build_qt_matrix(
    block_polys: list[list[int]],
    m_blk: int,
    lam: int,
    m_rows: int,
    aux_col: list[int],
    mul_tbl: tuple[tuple[int, ...], ...],
) -> list[list[int]]:
    bmats = [_twisted_shifts(bp, m_blk, lam, m_rows, mul_tbl) for bp in block_polys]
    H: list[list[int]] = []
    for r in range(m_rows):
        row: list[int] = []
        for bm in bmats:
            row.extend(bm[r])
        if aux_col:
            row.append(aux_col[r])
        H.append(row)
    return H


def _apply_p_sigma(
    H: list[list[int]],
    B: int,
    m_blk: int,
    lam: int,
    e: int,
    aux_scale: int,
    mul_tbl: tuple[tuple[int, ...], ...],
) -> list[list[int]]:
    shifted: list[list[int]] = []
    for row in H:
        nr: list[int] = []
        for b in range(B):
            blk = row[b * m_blk : (b + 1) * m_blk]
            nr.append(mul_tbl[lam][blk[-1]])
            nr.extend(blk[:-1])
        if e == 1:
            nr.append(mul_tbl[aux_scale][row[B * m_blk]])
        shifted.append(nr)
    return shifted


def _parse_block_polys(
    raw: Any,
    B: int,
    m_blk: int,
    field_max: int,
    ctx: str,
) -> list[list[int]]:
    if not isinstance(raw, list) or len(raw) != B:
        raise ValueError(f"{ctx}.block_polys: expected list of length B={B}")
    out: list[list[int]] = []
    for b_idx, poly in enumerate(raw):
        if not isinstance(poly, list) or len(poly) != m_blk:
            raise ValueError(f"{ctx}.block_polys[{b_idx}]: expected list of length m_blk={m_blk}")
        row: list[int] = []
        for c_idx, val in enumerate(poly):
            iv = _require_int(val, f"{ctx}.block_polys[{b_idx}][{c_idx}]")
            if not (0 <= iv <= field_max):
                raise ValueError(f"{ctx}.block_polys[{b_idx}][{c_idx}]={iv} outside 0..{field_max}")
            row.append(iv)
        out.append(row)
    return out


def _parse_aux_col(raw: Any, e: int, m_rows: int, field_max: int, ctx: str) -> list[int]:
    if not isinstance(raw, list):
        raise ValueError(f"{ctx}.aux_col: expected list")
    if e == 0:
        if len(raw) != 0:
            raise ValueError(f"{ctx}.aux_col: expected empty list when e=0, got len={len(raw)}")
        return []
    if len(raw) != m_rows:
        raise ValueError(f"{ctx}.aux_col: expected list of length m_rows={m_rows} when e=1, got {len(raw)}")
    out: list[int] = []
    for idx, val in enumerate(raw):
        iv = _require_int(val, f"{ctx}.aux_col[{idx}]")
        if not (0 <= iv <= field_max):
            raise ValueError(f"{ctx}.aux_col[{idx}]={iv} outside 0..{field_max}")
        out.append(iv)
    return out


def get_mitm_verifier_exe() -> Path:
    """Compile independent ``w14_qt_additive_mitm_verifier.cpp`` once (cached by 12-hex SHA)."""
    if not _VERIFIER_CPP_SRC.is_file():
        raise FileNotFoundError(f"Missing standalone C++17 verifier source: {_VERIFIER_CPP_SRC}")
    cache_dir = Path(os.environ["CERTBOUNDS_NATIVE_CACHE"])
    cache_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    sha12 = hashlib.sha256(_VERIFIER_CPP_SRC.read_bytes()).hexdigest()[:12]
    exe = cache_dir / f"w14_qt_additive_mitm_verifier_{sha12}"
    with _COMPILE_LOCK:
        if exe.is_file() and os.access(exe, os.X_OK):
            return exe
        cxx = shutil.which("clang++") or shutil.which("g++") or shutil.which("c++") or "/usr/bin/clang++"
        tmp = cache_dir / f".w14_qt_additive_mitm_verifier_{sha12}.{os.getpid()}.{threading.get_ident()}.tmp"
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
                raise RuntimeError(f"Failed to compile w14_qt_additive_mitm_verifier.cpp: {proc.stderr[-800:]}")
            os.chmod(tmp, 0o755)
            os.replace(tmp, exe)
        finally:
            if tmp.exists():
                try:
                    tmp.unlink()
                except OSError:
                    pass
    return exe


def _run_cpp_mitm_matrix(
    mode: str,
    H: list[list[int]],
    B: int,
    m_blk: int,
    d_target: int,
    *,
    threads: int,
    max_ops: int,
    max_table: int,
    ctx: str,
) -> tuple[int, str]:
    m = len(H)
    n = len(H[0]) if H else 0
    magic = "W14_F4_QT" if mode == "f4_qt" else "W14_F9_QT"
    exe = get_mitm_verifier_exe()
    flat = " ".join(str(v) for row in H for v in row)
    payload = f"{magic} {n} {m} {B} {m_blk} {d_target}\n{flat}\n"
    proc = subprocess.run(
        [
            str(exe),
            "--threads",
            str(threads),
            "--max-ops",
            str(max_ops),
            "--max-table",
            str(max_table),
        ],
        input=payload,
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    out_lines = [ln.strip() for ln in (proc.stdout or "").splitlines() if ln.strip()]
    out_line = out_lines[-1] if out_lines else ""
    exp_prefix = f"PASS W14_MITM mode={mode} n={n} m={m} B={B} m_blk={m_blk} d={d_target} ops="
    if proc.returncode != 0 or not out_line.startswith(exp_prefix):
        detail = out_line or (proc.stderr or "").strip() or f"exit_code={proc.returncode}"
        raise ValueError(f"{ctx}: C++ exact MITM verification failed: {detail}")
    ops = int(out_line[len(exp_prefix):].split()[0])
    return ops, out_line


def _run_cpp_mitm_f4_add(
    n: int,
    r: int,
    sx: list[int],
    sz: list[int],
    d_target: int,
    *,
    threads: int,
    max_ops: int,
    max_table: int,
    ctx: str,
) -> tuple[int, str]:
    exe = get_mitm_verifier_exe()
    sx_s = " ".join(f"{v:x}" for v in sx)
    sz_s = " ".join(f"{v:x}" for v in sz)
    payload = f"W14_F4_ADD {n} {r} {d_target}\n{sx_s}\n{sz_s}\n"
    proc = subprocess.run(
        [
            str(exe),
            "--threads",
            str(threads),
            "--max-ops",
            str(max_ops),
            "--max-table",
            str(max_table),
        ],
        input=payload,
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    out_lines = [ln.strip() for ln in (proc.stdout or "").splitlines() if ln.strip()]
    out_line = out_lines[-1] if out_lines else ""
    exp_prefix = f"PASS W14_MITM mode=f4_add n={n} m={r} B=1 m_blk={n} d={d_target} ops="
    if proc.returncode != 0 or not out_line.startswith(exp_prefix):
        detail = out_line or (proc.stderr or "").strip() or f"exit_code={proc.returncode}"
        raise ValueError(f"{ctx}: C++ exact MITM verification failed: {detail}")
    ops = int(out_line[len(exp_prefix):].split()[0])
    return ops, out_line


def verify_witness_record(
    wit: Any,
    *,
    base_cells: dict[str, dict[str, Any]] | None = None,
    threads: int = _DEFAULT_THREADS,
    max_ops: int = _DEFAULT_MAX_OPS,
    max_table: int = _DEFAULT_MAX_TABLE,
) -> dict[str, Any]:
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid witness id: {wid!r}")
    if wit.get("kind") != "w14_qt_additive_mitm":
        raise ValueError(f"{wid}: unsupported witness kind {wit.get('kind')!r}")
    stage = _require_int(wit.get("stage"), f"{wid}.stage")
    subkind = wit.get("subkind")
    if not isinstance(subkind, str) or subkind not in SUBKINDS:
        raise ValueError(f"{wid}: unsupported subkind {subkind!r}")

    if subkind in ("f4_qt_hermitian_cx", "f9_qt_hermitian_cx"):
        exp_keys = QT_HERM_CX_WITNESS_KEYS
        exp_stage = 1
    elif subkind in ("f4_qt_aux_cx", "f9_qt_aux_cx"):
        exp_keys = QT_AUX_CX_WITNESS_KEYS
        exp_stage = 2
    else:
        exp_keys = F4_ADD_CYCLIC_WITNESS_KEYS
        exp_stage = 1

    if stage != exp_stage:
        raise ValueError(f"{wid}: {subkind} requires stage={exp_stage}, got {stage}")
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: witness keys mismatch: got {sorted(wit.keys())}")

    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure_to = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]

    exp_q = 3 if subkind.startswith("f9_") else 2
    if q != exp_q:
        raise ValueError(f"{wid}: {subkind} requires q={exp_q}, got q={q}")
    if not (1 <= n <= TARGET_HORIZON_BY_Q[q]):
        raise ValueError(f"{wid}: n={n} outside q={q} target horizon [1..{TARGET_HORIZON_BY_Q[q]}]")
    if not (0 <= k <= n):
        raise ValueError(f"{wid}: k={k} outside [0..{n}]")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [1..d_S={d_s}]")
    if mode not in ("pure", "degenerate"):
        raise ValueError(f"{wid}: invalid mode {mode!r}")

    eff_threads = max(1, min(6, _require_int(threads, "threads")))
    eff_max_ops = _require_int(max_ops, "max_ops")
    eff_max_table = _require_int(max_table, "max_table")
    if eff_max_ops <= 0 or eff_max_table <= 0:
        raise ValueError("max_ops and max_table must be positive")

    total_ops = 0
    verifier_lines: list[str] = []

    # --- Subkinds 1 & 4: Stage-1 B-Block lambda-QT Hermitian Construction X (F_4 or F_9) ---
    if subkind in ("f4_qt_hermitian_cx", "f9_qt_hermitian_cx"):
        is_f9 = (subkind == "f9_qt_hermitian_cx")
        unitary_set = _F9_UNITARY if is_f9 else _F4_UNITARY
        mul_tbl = _F9_MUL if is_f9 else _F4_MUL
        field_max = 8 if is_f9 else 3
        rank_fn = _f9_rank if is_f9 else _f4_rank
        gram_fn = _f9_herm_gram if is_f9 else _f4_herm_gram
        cpp_mode = "f9_qt" if is_f9 else "f4_qt"

        B = _require_int(wit["B"], f"{wid}.B")
        m_blk = _require_int(wit["m_blk"], f"{wid}.m_blk")
        lam = _require_int(wit["lam"], f"{wid}.lam")
        e = _require_int(wit["e"], f"{wid}.e")
        m_rows = _require_int(wit["m_rows"], f"{wid}.m_rows")
        aux_scale = _require_int(wit["aux_scale"], f"{wid}.aux_scale")

        if B < 1 or m_blk < 2:
            raise ValueError(f"{wid}: requires B >= 1 and m_blk >= 2, got B={B}, m_blk={m_blk}")
        if (not is_f9) and (m_blk % 2 != 1):
            raise ValueError(f"{wid}: f4_qt_hermitian_cx requires odd m_blk, got {m_blk}")
        if is_f9 and (m_blk % 3 == 0):
            raise ValueError(f"{wid}: f9_qt_hermitian_cx requires m_blk % 3 != 0, got {m_blk}")
        if lam not in unitary_set:
            raise ValueError(f"{wid}: lam={lam} not unitary in field")
        if e not in (0, 1):
            raise ValueError(f"{wid}: e={e} must be in {{0, 1}}")
        if e == 0 and aux_scale != 0:
            raise ValueError(f"{wid}: aux_scale must be 0 when e == 0, got {aux_scale}")
        if e == 1 and aux_scale not in unitary_set:
            raise ValueError(f"{wid}: aux_scale={aux_scale} must be unitary when e == 1")
        if not (1 <= m_rows <= 32) or m_rows > m_blk:
            raise ValueError(f"{wid}: m_rows={m_rows} outside [1, min(32, m_blk={m_blk})]")
        if n != B * m_blk + e:
            raise ValueError(f"{wid}: n={n} != B*m_blk + e = {B * m_blk + e}")
        if k != n - 2 * m_rows or k < 0:
            raise ValueError(f"{wid}: k={k} != n - 2*m_rows = {n - 2 * m_rows}")
        if pure_to != d or mode != "pure":
            raise ValueError(f"{wid}: {subkind} requires pure_to == d and mode == 'pure'")

        block_polys = _parse_block_polys(wit["block_polys"], B, m_blk, field_max, wid)
        aux_col = _parse_aux_col(wit["aux_col"], e, m_rows, field_max, wid)
        H = _build_qt_matrix(block_polys, m_blk, lam, m_rows, aux_col, mul_tbl)

        if rank_fn(H) != m_rows:
            raise ValueError(f"{wid}: H does not have full row rank m_rows={m_rows}")

        G = gram_fn(H)
        for i in range(m_rows):
            for j in range(m_rows):
                if G[i][j] != 0:
                    raise ValueError(f"{wid}: H H^dagger != 0 at ({i},{j}) (got {G[i][j]})")

        H_shifted = _apply_p_sigma(H, B, m_blk, lam, e, aux_scale, mul_tbl)
        if rank_fn(H + H_shifted) != m_rows:
            raise ValueError(f"{wid}: P_sigma monomial automorphism does not preserve rowspace(H)")

        ops_h, line_h = _run_cpp_mitm_matrix(
            cpp_mode, H, B, m_blk, d,
            threads=eff_threads, max_ops=eff_max_ops, max_table=eff_max_table,
            ctx=f"{wid}[H]",
        )
        total_ops += ops_h
        verifier_lines.append(line_h)

        return {
            "q": q,
            "n": n,
            "k": k,
            "d": d,
            "pure_to": d,
            "mode": "pure",
            "family": "fq2_hermitian",
            "parents": [],
            "subkind": subkind,
            "ops": total_ops,
            "verifier_lines": verifier_lines,
        }

    # --- Subkinds 2 & 5: Stage-2 Catalytic Auxiliary Construction X (F_4 or F_9) ---
    if subkind in ("f4_qt_aux_cx", "f9_qt_aux_cx"):
        is_f9 = (subkind == "f9_qt_aux_cx")
        unitary_set = _F9_UNITARY if is_f9 else _F4_UNITARY
        mul_tbl = _F9_MUL if is_f9 else _F4_MUL
        mat_mul_fn = _f9_mat_mul if is_f9 else _f4_mat_mul
        field_max = 8 if is_f9 else 3
        rank_fn = _f9_rank if is_f9 else _f4_rank
        gram_fn = _f9_herm_gram if is_f9 else _f4_herm_gram
        lnull_fn = _f9_left_nullspace if is_f9 else _f4_left_nullspace
        cpp_mode = "f9_qt" if is_f9 else "f4_qt"

        B = _require_int(wit["B"], f"{wid}.B")
        m_blk = _require_int(wit["m_blk"], f"{wid}.m_blk")
        lam = _require_int(wit["lam"], f"{wid}.lam")
        e = _require_int(wit["e"], f"{wid}.e")
        m_rows = _require_int(wit["m_rows"], f"{wid}.m_rows")
        n_a = _require_int(wit["n_a"], f"{wid}.n_a")
        d_a = _require_int(wit["d_a"], f"{wid}.d_a")
        aux_cell_id = wit["aux_cell_id"]

        if B < 1 or m_blk < 2:
            raise ValueError(f"{wid}: requires B >= 1 and m_blk >= 2")
        if (not is_f9) and (m_blk % 2 != 1):
            raise ValueError(f"{wid}: f4_qt_aux_cx requires odd m_blk, got {m_blk}")
        if is_f9 and (m_blk % 3 == 0):
            raise ValueError(f"{wid}: f9_qt_aux_cx requires m_blk % 3 != 0, got {m_blk}")
        if lam not in unitary_set:
            raise ValueError(f"{wid}: lam={lam} not unitary")
        if e not in (2, 3, 4):
            raise ValueError(f"{wid}: {subkind} requires e in {{2, 3, 4}}, got {e}")
        if not (1 <= m_rows <= 32) or m_rows > m_blk or e > m_rows:
            raise ValueError(f"{wid}: invalid m_rows={m_rows} for m_blk={m_blk}, e={e}")
        N_0 = B * m_blk
        if not (e < n_a <= TARGET_HORIZON_BY_Q[q]) or d_a < 1:
            raise ValueError(f"{wid}: invalid auxiliary parameters n_a={n_a}, e={e}, d_a={d_a}")
        if n != N_0 + n_a:
            raise ValueError(f"{wid}: n={n} != N_0 + n_a = {N_0 + n_a}")
        if k != N_0 - 2 * m_rows + e:
            raise ValueError(f"{wid}: k={k} != N_0 - 2*m_rows + e = {N_0 - 2 * m_rows + e}")
        if k < 1:
            raise ValueError(f"{wid}: {subkind} strictly requires k >= 1 (got k={k})")
        exp_aux_cid = f"q{q}-n{n_a}-k{e}"
        if not isinstance(aux_cell_id, str) or aux_cell_id != exp_aux_cid:
            raise ValueError(f"{wid}: aux_cell_id={aux_cell_id!r} != {exp_aux_cid!r}")

        if base_cells is None:
            raise ValueError(f"{wid}: Stage-2 {subkind} requires checked parent proofs auxiliary lookup (fail closed)")
        aux_row = base_cells.get(aux_cell_id)
        if aux_row is None:
            raise ValueError(f"{wid}: auxiliary cell {aux_cell_id} not found in live horizon")
        live_d_lo = int(aux_row["d_lo"])
        live_pt = int(aux_row["lo_pure_to"])
        live_fam = str(aux_row.get("lo_fam", "additive_stabilizer"))
        if live_fam not in STABILIZER_FAMILIES:
            raise ValueError(f"{wid}: auxiliary {aux_cell_id} has non-stabilizer family {live_fam!r}")
        if d_a > live_d_lo:
            raise ValueError(f"{wid}: claimed d_a={d_a} > live d_lo={live_d_lo} for {aux_cell_id}")

        # Exact Stage-2 purity rule: live_pt >= d_a guarantees a single aux witness pure up to d_a;
        # otherwise aux at distance d_a may be degenerate (stabilizer weight >= 1).
        exp_pure_to = min(d, d_a) if live_pt >= d_a else 1
        exp_mode = "pure" if exp_pure_to == d else "degenerate"
        if pure_to != exp_pure_to or mode != exp_mode:
            raise ValueError(
                f"{wid}: {subkind} requires pure_to={exp_pure_to}, mode={exp_mode!r} "
                f"(aux {aux_cell_id} has d_a={d_a}, live_pt={live_pt}); got pure_to={pure_to}, mode={mode!r}"
            )
        exp_family = "fq_linear_stabilizer" if live_fam in FQ_LINEAR_SUBFAMILIES else "additive_stabilizer"

        block_polys = _parse_block_polys(wit["block_polys"], B, m_blk, field_max, wid)
        H_base = _build_qt_matrix(block_polys, m_blk, lam, m_rows, [], mul_tbl)
        if rank_fn(H_base) != m_rows:
            raise ValueError(f"{wid}: H_base does not have full row rank m_rows={m_rows}")

        G = gram_fn(H_base)
        if rank_fn(G) != e:
            raise ValueError(f"{wid}: rank(H_base H_base^dagger)={rank_fn(G)} != e={e}")

        # Verify P_sigma preserves H_base
        H_base_sh = _apply_p_sigma(H_base, B, m_blk, lam, 0, 0, mul_tbl)
        if rank_fn(H_base + H_base_sh) != m_rows:
            raise ValueError(f"{wid}: P_sigma does not preserve rowspace(H_base)")

        # Compute exact Hermitian hull H_hull = K * H_base (dim m_rows - e)
        m_hull = m_rows - e
        H_hull: list[list[int]] = []
        if m_hull > 0:
            K = lnull_fn(G)
            if len(K) != m_hull or rank_fn(K) != m_hull:
                raise ValueError(f"{wid}: failed to extract exact left nullspace of G (dim {m_hull})")
            KG = mat_mul_fn(K, G)
            if any(KG[i][j] != 0 for i in range(m_hull) for j in range(m_rows)):
                raise ValueError(f"{wid}: internal left nullspace check K * G != 0")
            H_hull = mat_mul_fn(K, H_base)
            if rank_fn(H_hull) != m_hull:
                raise ValueError(f"{wid}: H_hull does not have full rank {m_hull}")
            GHB = gram_fn(H_hull, H_base)
            if any(GHB[i][j] != 0 for i in range(m_hull) for j in range(m_rows)):
                raise ValueError(f"{wid}: H_hull H_base^dagger != 0")
            H_hull_sh = _apply_p_sigma(H_hull, B, m_blk, lam, 0, 0, mul_tbl)
            if rank_fn(H_hull + H_hull_sh) != m_hull:
                raise ValueError(f"{wid}: P_sigma does not preserve rowspace(H_hull)")

        # Proof 1: d(ker(H_base)) >= d
        ops_base, line_base = _run_cpp_mitm_matrix(
            cpp_mode, H_base, B, m_blk, d,
            threads=eff_threads, max_ops=eff_max_ops, max_table=eff_max_table,
            ctx=f"{wid}[H_base]",
        )
        total_ops += ops_base
        verifier_lines.append(line_base)

        # Proof 2: d(ker(H_hull)) >= max(1, d - d_a)
        d_hull_need = max(1, d - d_a)
        if d_hull_need >= 2:
            if m_hull <= 0:
                raise ValueError(f"{wid}: d(ker(H_hull)) >= {d_hull_need} impossible when m_hull == 0")
            ops_hull, line_hull = _run_cpp_mitm_matrix(
                cpp_mode, H_hull, B, m_blk, d_hull_need,
                threads=eff_threads, max_ops=eff_max_ops, max_table=eff_max_table,
                ctx=f"{wid}[H_hull]",
            )
            total_ops += ops_hull
            verifier_lines.append(line_hull)

        return {
            "q": q,
            "n": n,
            "k": k,
            "d": d,
            "pure_to": exp_pure_to,
            "mode": exp_mode,
            "family": exp_family,
            "parents": [aux_cell_id],
            "subkind": subkind,
            "ops": total_ops,
            "verifier_lines": verifier_lines,
        }

    # --- Subkind 3: f4_additive_cyclic (q=2, binary symplectic cyclic stabilizer) ---
    rp = _require_int(wit["rp"], f"{wid}.rp")
    rr = _require_int(wit["rr"], f"{wid}.rr")
    d_p = _require_int(wit["d_p"], f"{wid}.d_p")
    d_r = _require_int(wit["d_r"], f"{wid}.d_r")
    sym_poly = _require_int(wit["sym_poly"], f"{wid}.sym_poly")

    if not (3 <= n <= 255) or (n % 2 != 1):
        raise ValueError(f"{wid}: f4_additive_cyclic requires odd n in [3, 255], got {n}")
    if rp < 1 or rr < 0:
        raise ValueError(f"{wid}: requires rp >= 1 and rr >= 0, got rp={rp}, rr={rr}")
    r_tot = rp + rr
    if not (1 <= r_tot <= 64) or r_tot > n:
        raise ValueError(f"{wid}: r = rp + rr = {r_tot} outside [1, min(64, n={n})]")
    if k != n - r_tot:
        raise ValueError(f"{wid}: k={k} != n - r = {n - r_tot}")
    if pure_to != d or mode != "pure":
        raise ValueError(f"{wid}: f4_additive_cyclic requires pure_to == d and mode == 'pure'")
    if d_p <= 0 or (d_p.bit_length() - 1) != rp:
        raise ValueError(f"{wid}: deg(d_p)={d_p.bit_length() - 1} != rp={rp}")
    if d_r <= 0 or (d_r.bit_length() - 1) != rr:
        raise ValueError(f"{wid}: deg(d_r)={d_r.bit_length() - 1} != rr={rr}")
    if sym_poly < 0 or sym_poly >= (1 << n):
        raise ValueError(f"{wid}: sym_poly outside [0, 2^n - 1]")
    for i in range(1, (n + 1) // 2):
        if ((sym_poly >> i) & 1) != ((sym_poly >> (n - i)) & 1):
            raise ValueError(f"{wid}: sym_poly not palindromic mod x^{n}-1 at bit {i}")

    xn1 = (1 << n) ^ 1
    p_poly, rem_p = _f2_poly_divmod(xn1, d_p)
    if rem_p != 0:
        raise ValueError(f"{wid}: d_p does not divide x^{n} - 1 over F_2")
    r_poly, rem_r = _f2_poly_divmod(xn1, d_r)
    if rem_r != 0:
        raise ValueError(f"{wid}: d_r does not divide x^{n} - 1 over F_2")
    d_r_star = _f2_poly_recip(d_r)
    if _f2_poly_gcd(d_p, d_r_star) != 1:
        raise ValueError(f"{wid}: gcd(d_p, d_r^*) != 1 over F_2")

    q_poly = _f2_poly_mul_mod_xn1(sym_poly, p_poly, n)
    mask = (1 << n) - 1
    rows_xz: list[tuple[int, int]] = []
    for sh in range(rp):
        xp = ((p_poly << sh) | (p_poly >> (n - sh))) & mask
        zp = ((q_poly << sh) | (q_poly >> (n - sh))) & mask
        rows_xz.append((xp, zp))
    for sh in range(rr):
        zr = ((r_poly << sh) | (r_poly >> (n - sh))) & mask
        rows_xz.append((0, zr))

    packed_S = [x | (z << n) for (x, z) in rows_xz]
    if _f2_rank_int_rows(packed_S) != r_tot:
        raise ValueError(f"{wid}: symplectic matrix S does not have full F_2 rank {r_tot}")

    # Exact binary symplectic self-orthogonality S Omega S^T == 0
    for i in range(r_tot):
        xi, zi = rows_xz[i]
        for j in range(i, r_tot):
            xj, zj = rows_xz[j]
            if ((_popcount_py39(xi & zj) + _popcount_py39(zi & xj)) & 1) != 0:
                raise ValueError(f"{wid}: S Omega S^T != 0 at ({i},{j})")

    # Exact cyclic-shift invariance rank([S; S * P_cyc]) == r_tot
    shifted_S: list[int] = []
    for x, z in rows_xz:
        xs = ((x << 1) | (x >> (n - 1))) & mask
        zs = ((z << 1) | (z >> (n - 1))) & mask
        shifted_S.append(xs | (zs << n))
    if _f2_rank_int_rows(packed_S + shifted_S) != r_tot:
        raise ValueError(f"{wid}: cyclic shift P_cyc does not preserve rowspace(S)")

    # Build column syndromes sx[0..n-1], sz[0..n-1]
    sx = [0] * n
    sz = [0] * n
    for i, (xr, zr) in enumerate(rows_xz):
        bit = 1 << i
        m_val = zr
        while m_val:
            lsb = m_val & -m_val
            sx[lsb.bit_length() - 1] |= bit
            m_val ^= lsb
        m_val = xr
        while m_val:
            lsb = m_val & -m_val
            sz[lsb.bit_length() - 1] |= bit
            m_val ^= lsb

    ops_add, line_add = _run_cpp_mitm_f4_add(
        n, r_tot, sx, sz, d,
        threads=eff_threads, max_ops=eff_max_ops, max_table=eff_max_table,
        ctx=f"{wid}[S]",
    )
    total_ops += ops_add
    verifier_lines.append(line_add)

    return {
        "q": 2,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": d,
        "mode": "pure",
        "family": "fq_linear_stabilizer",
        "parents": [],
        "subkind": subkind,
        "ops": total_ops,
        "verifier_lines": verifier_lines,
    }
