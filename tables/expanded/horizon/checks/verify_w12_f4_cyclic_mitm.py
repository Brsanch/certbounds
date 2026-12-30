"""Exact lower certificate verification for w12 f4 cyclic mitm."""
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
    "f4_herm_cyclic",
    "f4_herm_consta",
    "f4_herm_ext_cx",
    "f4_herm_cx_aux",
})
CYCLIC_WITNESS_KEYS: frozenset[str] = frozenset({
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
    "lam",
    "g_coeffs",
})
EXT_CX_WITNESS_KEYS: frozenset[str] = frozenset({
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
    "n_base",
    "e",
    "lam",
    "g_coeffs",
})
AUX_CX_WITNESS_KEYS: frozenset[str] = frozenset({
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
    "n_base",
    "e",
    "lam",
    "aux_id",
    "g_coeffs",
})
WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")
_VERIFIER_CPP_SRC = Path(__file__).resolve().parent / "f4_cyclic_mitm_verifier.cpp"
_COMPILE_LOCK = threading.Lock()
_DEFAULT_THREADS = 2
_DEFAULT_MAX_OPS = 20_000_000_000
_DEFAULT_MAX_TABLE = 60_000_000
_F4_MUL: tuple[tuple[int, ...], ...] = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
_F4_CONJ: tuple[int, ...] = (0, 1, 3, 2)
_F4_INV: tuple[int, ...] = (0, 1, 3, 2)
AUX_CATALOG: dict[str, dict[str, Any]] = {
    "aux_5_1_3": {
        "e": 1,
        "n_a": 5,
        "d_a": 3,
        "S_a": [
            [1, 3, 3, 1, 0],
            [0, 1, 3, 3, 1],
        ],
        "L_a": [
            [1, 1, 1, 1, 1],
        ],
    },
    "aux_4_2_2": {
        "e": 2,
        "n_a": 4,
        "d_a": 2,
        "S_a": [
            [1, 1, 1, 1],
        ],
        "L_a": [
            [1, 2, 3, 0],
            [1, 3, 2, 0],
        ],
    },
    "aux_8_2_3": {
        "e": 2,
        "n_a": 8,
        "d_a": 3,
        "S_a": [
            [0, 0, 0, 0, 1, 1, 1, 1],
            [0, 1, 1, 1, 0, 1, 2, 3],
            [1, 0, 1, 2, 0, 3, 1, 2],
        ],
        "L_a": [
            [1, 1, 1, 0, 0, 0, 0, 0],
            [1, 2, 3, 0, 1, 1, 0, 0],
        ],
    },
    "aux_9_3_3": {
        "e": 3,
        "n_a": 9,
        "d_a": 3,
        "S_a": [
            [0, 0, 0, 1, 1, 1, 1, 1, 1],
            [1, 1, 1, 0, 0, 0, 1, 2, 3],
            [1, 2, 3, 1, 2, 3, 0, 0, 0],
        ],
        "L_a": [
            [3, 2, 1, 0, 0, 0, 0, 0, 0],
            [2, 3, 1, 1, 1, 0, 0, 0, 0],
            [3, 2, 0, 3, 2, 0, 1, 0, 0],
        ],
    },
}
_AUX_VERIFIED_CACHE: dict[str, dict[str, Any]] = {}
_AUX_LOCK = threading.Lock()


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


def _poly_trim(p: list[int]) -> list[int]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [0]


def _poly_mul(a: list[int], b: list[int]) -> list[int]:
    if a == [0] or b == [0]:
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            mx = _F4_MUL[x]
            for j, y in enumerate(b):
                if y:
                    out[i + j] ^= mx[y]
    return _poly_trim(out)


def _poly_divmod(a: list[int], b: list[int]) -> tuple[list[int], list[int]]:
    rem = list(a)
    div = _poly_trim(b)
    if div == [0]:
        raise ZeroDivisionError("Polynomial division by zero")
    db = len(div) - 1
    ib = _F4_INV[div[-1]]
    if len(rem) - 1 < db:
        return [0], _poly_trim(rem)
    quo = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = rem[i]
        if c:
            fac = _F4_MUL[c][ib]
            quo[i - db] = fac
            mf = _F4_MUL[fac]
            for j in range(db + 1):
                bj = div[j]
                if bj:
                    rem[i - db + j] ^= mf[bj]
    return _poly_trim(quo), _poly_trim(rem)


def _poly_gcd(a: list[int], b: list[int]) -> list[int]:
    x = _poly_trim(a)
    y = _poly_trim(b)
    while y != [0]:
        _, r = _poly_divmod(x, y)
        x, y = y, r
    if x != [0]:
        iv = _F4_INV[x[-1]]
        x = [_F4_MUL[c][iv] for c in x]
    return x


def _poly_hrecip(g: list[int]) -> list[int]:
    """Monic Hermitian reciprocal g^*(x) = conj(g_0)^{-1} * sum conj(g_{r-i}) x^i."""
    g = _poly_trim(g)
    if not g or g[0] == 0:
        raise ValueError("Hermitian reciprocal requires g(0) != 0")
    r = len(g) - 1
    # In F_4^*, conj(c)^{-1} = c
    scale = _F4_INV[_F4_CONJ[g[0]]]
    return [_F4_MUL[scale][_F4_CONJ[g[r - i]]] for i in range(r + 1)]


def _xn_minus_lam(n: int, lam: int) -> list[int]:
    p = [0] * (n + 1)
    p[0] = lam
    p[n] = 1
    return p


def _f4_vec_to_bits(v: list[int]) -> tuple[int, int]:
    lo = 0
    hi = 0
    for i, c in enumerate(v):
        if c & 1:
            lo |= 1 << i
        if c & 2:
            hi |= 1 << i
    return lo, hi


def _f4_hdot_bits(a: tuple[int, int], b: tuple[int, int]) -> int:
    a0, a1 = a
    b0, b1 = b
    lo_bit = _popcount_py39((a0 & b0) ^ (a0 & b1) ^ (a1 & b1)) & 1
    hi_bit = _popcount_py39((a0 & b1) ^ (a1 & b0)) & 1
    return lo_bit | (hi_bit << 1)


def _f4_hdot(u: list[int], v: list[int]) -> int:
    acc = 0
    for a, b in zip(u, v):
        if a and b:
            acc ^= _F4_MUL[a][_F4_CONJ[b]]
    return acc


def _f4_rank(mat: list[list[int]]) -> int:
    if not mat:
        return 0
    rows = [row[:] for row in mat]
    R = len(rows)
    C = len(rows[0])
    r = 0
    for c in range(C):
        piv = -1
        for i in range(r, R):
            if rows[i][c]:
                piv = i
                break
        if piv < 0:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        iv = _F4_INV[rows[r][c]]
        rows[r] = [_F4_MUL[x][iv] for x in rows[r]]
        for i in range(R):
            if i != r and rows[i][c]:
                f = rows[i][c]
                mf = _F4_MUL[f]
                rows[i] = [rows[i][j] ^ mf[rows[r][j]] for j in range(C)]
        r += 1
    return r


def _f4_mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    R = len(A)
    K = len(B)
    C = len(B[0]) if B else 0
    out = [[0] * C for _ in range(R)]
    for i in range(R):
        ai = A[i]
        oi = out[i]
        for t in range(K):
            a_it = ai[t]
            if a_it:
                ma = _F4_MUL[a_it]
                bt = B[t]
                for j in range(C):
                    if bt[j]:
                        oi[j] ^= ma[bt[j]]
    return out


def _f4_mat_hconj(A: list[list[int]]) -> list[list[int]]:
    R = len(A)
    C = len(A[0]) if A else 0
    return [[_F4_CONJ[A[i][j]] for i in range(R)] for j in range(C)]


def _f4_mat_inv(A: list[list[int]]) -> list[list[int]]:
    e = len(A)
    aug = [A[i][:] + [1 if i == j else 0 for j in range(e)] for i in range(e)]
    for c in range(e):
        piv = -1
        for i in range(c, e):
            if aug[i][c]:
                piv = i
                break
        if piv < 0:
            raise ValueError("Matrix is singular over F_4")
        aug[c], aug[piv] = aug[piv], aug[c]
        iv = _F4_INV[aug[c][c]]
        aug[c] = [_F4_MUL[x][iv] for x in aug[c]]
        for i in range(e):
            if i != c and aug[i][c]:
                f = aug[i][c]
                mf = _F4_MUL[f]
                aug[i] = [aug[i][j] ^ mf[aug[c][j]] for j in range(2 * e)]
    return [row[e:] for row in aug]


def _f4_herm_congruence_to_identity(G: list[list[int]]) -> list[list[int]]:
    """Given an e x e non-degenerate Hermitian matrix G over F_4, construct explicit
    invertible P in GL_e(F_4) such that P * G * P^* == I_e."""
    e = len(G)
    if e == 0:
        return []
    for i in range(e):
        for j in range(e):
            if G[i][j] != _F4_CONJ[G[j][i]]:
                raise ValueError(f"Gram matrix not Hermitian at ({i},{j})")
    if _f4_rank(G) != e:
        raise ValueError("Hermitian Gram matrix does not have full rank e")

    def _form(u: list[int], v: list[int]) -> int:
        acc = 0
        for i in range(e):
            ui = u[i]
            if not ui:
                continue
            gi = G[i]
            for j in range(e):
                vj = v[j]
                if vj and gi[j]:
                    acc ^= _F4_MUL[_F4_MUL[ui][gi[j]]][_F4_CONJ[vj]]
        return acc

    # Standard basis vectors
    rem: list[list[int]] = [[1 if j == i else 0 for j in range(e)] for i in range(e)]
    P: list[list[int]] = []

    for _step in range(e):
        # Find an anisotropic vector in span(rem)
        chosen: list[int] | None = None
        for v in rem:
            if _form(v, v) == 1:
                chosen = v[:]
                break
        if chosen is None:
            # All basis vectors in rem are isotropic; pick pair (u, v) with <u, v> != 0
            u = rem[0]
            for v in rem[1:]:
                if _form(u, v) != 0:
                    for a in (1, 2, 3):
                        cand = [_F4_MUL[a][u[t]] ^ v[t] for t in range(e)]
                        if _form(cand, cand) == 1:
                            chosen = cand
                            break
                    if chosen is not None:
                        break
        if chosen is None:
            raise ValueError("Failed to find anisotropic vector in non-degenerate Hermitian space")
        P.append(chosen)
        # Project remaining basis vectors onto chosen^\perp and extract a basis of the complement
        new_rem: list[list[int]] = []
        basis_so_far = [row[:] for row in P]
        for v in rem:
            coeff = _form(v, chosen)
            pv = [v[t] ^ _F4_MUL[coeff][chosen[t]] for t in range(e)]
            if _f4_rank(basis_so_far + [pv]) > len(basis_so_far):
                basis_so_far.append(pv)
                new_rem.append(pv)
        rem = new_rem

    # Explicitly verify P * G * P^* == I_e and rank(P) == e
    if len(P) != e or _f4_rank(P) != e:
        raise ValueError("Constructed congruence matrix P is not invertible")
    prod = _f4_mat_mul(_f4_mat_mul(P, G), _f4_mat_hconj(P))
    for i in range(e):
        for j in range(e):
            exp = 1 if i == j else 0
            if prod[i][j] != exp:
                raise ValueError(f"Congruence check failed: (P G P^*)[{i},{j}] = {prod[i][j]} != {exp}")
    return P


def _verify_aux_code(aux_id: str) -> dict[str, Any]:
    r"""Independently verify built-in auxiliary pure F_4-Hermitian code Q_a = [[n_a, e, d_a]]_2
    from first principles: S_a S_a^* == 0, L_a S_a^* == 0, rank(L_a L_a^*) == e,
    and exhaustive enumeration of all 4^{m_a + e} - 1 nonzero vectors in S_a^{\perp_H}."""
    if aux_id not in AUX_CATALOG:
        raise ValueError(f"Unknown auxiliary code id: {aux_id!r}")
    with _AUX_LOCK:
        cached = _AUX_VERIFIED_CACHE.get(aux_id)
        if cached is not None:
            return cached

    spec = AUX_CATALOG[aux_id]
    e = int(spec["e"])
    n_a = int(spec["n_a"])
    d_a = int(spec["d_a"])
    S_a: list[list[int]] = [row[:] for row in spec["S_a"]]
    L_a: list[list[int]] = [row[:] for row in spec["L_a"]]
    m_a = len(S_a)

    if n_a <= 0 or n_a > 9 or (n_a - e) != 2 * m_a or len(L_a) != e:
        raise ValueError(f"Aux {aux_id}: invalid dimensions")
    for row in S_a + L_a:
        if len(row) != n_a or any(not (0 <= x <= 3) for x in row):
            raise ValueError(f"Aux {aux_id}: invalid matrix entry")

    if _f4_rank(S_a) != m_a:
        raise ValueError(f"Aux {aux_id}: S_a does not have full row rank")
    if _f4_rank(S_a + L_a) != m_a + e:
        raise ValueError(f"Aux {aux_id}: [S_a; L_a] does not have full row rank")

    for i in range(m_a):
        for j in range(i, m_a):
            if _f4_hdot(S_a[i], S_a[j]) != 0:
                raise ValueError(f"Aux {aux_id}: S_a not Hermitian self-orthogonal at ({i},{j})")
    for i in range(e):
        for j in range(m_a):
            if _f4_hdot(L_a[i], S_a[j]) != 0:
                raise ValueError(f"Aux {aux_id}: L_a not orthogonal to S_a at ({i},{j})")

    G_L = [[_f4_hdot(L_a[i], L_a[j]) for j in range(e)] for i in range(e)]
    P_L = _f4_herm_congruence_to_identity(G_L)

    # Exact exhaustive distance verification over all 4^{m_a + e} - 1 nonzero vectors in S_a^{\perp_H}
    dual_rows = S_a + L_a
    dim_dual = len(dual_rows)
    row_bits = [_f4_vec_to_bits(row) for row in dual_rows]
    scaled_bits: list[tuple[tuple[int, int], ...]] = []
    for lo, hi in row_bits:
        scaled_bits.append((
            (0, 0),
            (lo, hi),
            (hi, lo ^ hi),
            (lo ^ hi, lo),
        ))

    min_wt = n_a + 1
    total = 1 << (2 * dim_dual)
    # Gray-like / direct exact enumeration (at most 4^6 = 4096 states)
    for mask in range(1, total):
        lo_acc = 0
        hi_acc = 0
        tmp = mask
        idx = 0
        while tmp:
            c = tmp & 3
            if c:
                rl, rh = scaled_bits[idx][c]
                lo_acc ^= rl
                hi_acc ^= rh
            tmp >>= 2
            idx += 1
        wt = _popcount_py39(lo_acc | hi_acc)
        if wt < min_wt:
            min_wt = wt

    if min_wt != d_a:
        raise ValueError(f"Aux {aux_id}: exhaustive d(S_a^perp)={min_wt} != claimed d_a={d_a}")

    verified = {
        "aux_id": aux_id,
        "e": e,
        "n_a": n_a,
        "d_a": d_a,
        "m_a": m_a,
        "S_a": S_a,
        "L_a": L_a,
        "G_L": G_L,
        "P_L": P_L,
    }
    with _AUX_LOCK:
        _AUX_VERIFIED_CACHE[aux_id] = verified
    return verified


def _verify_cx_quotient_gram(
    n_base: int,
    lam: int,
    g: list[int],
    g_so: list[int],
    g_sd: list[int],
    e: int,
    wid: str,
    aux_info: dict[str, Any] | None = None,
) -> tuple[list[list[int]], list[list[int]], list[list[int]]]:
    r"""Explicitly construct H_0 = C(g_so)^{\perp_H} and complement U of C(g)^{\perp_H} / H_0,
    verify H_0 H_0^* == 0, U H_0^* == 0, full rank e of G_U = U U^*, explicit congruence
    P_U G_U P_U^* == I_e, and (when aux_info is provided) explicit invertible T with
    G_U + T (L_a L_a^*) T^* == 0. Returns (H_0, U_orth, T_or_P_U)."""
    r = len(g) - 1
    r_so = len(g_so) - 1
    f_poly = _xn_minus_lam(n_base, lam)

    g_star = _poly_hrecip(g)
    g_so_star = _poly_hrecip(g_so) if r_so > 0 else [1]

    h_D, rem_D = _poly_divmod(f_poly, g_star)
    if rem_D != [0]:
        raise ValueError(f"{wid}: g^*(x) does not divide x^{n_base} - {lam}")
    h_0, rem_0 = _poly_divmod(f_poly, g_so_star)
    if rem_0 != [0]:
        raise ValueError(f"{wid}: g_so^*(x) does not divide x^{n_base} - {lam}")

    def _shift_vec(poly: list[int], shift: int) -> list[int]:
        vec = [0] * n_base
        for i, c in enumerate(poly):
            if c:
                pos = i + shift
                if pos < n_base:
                    vec[pos] ^= c
                else:
                    vec[pos - n_base] ^= _F4_MUL[c][lam]
        return vec

    H0: list[list[int]] = [_shift_vec(h_0, s) for s in range(r_so)]
    U: list[list[int]] = [_shift_vec(h_D, s) for s in range(e)]

    H0_bits = [_f4_vec_to_bits(row) for row in H0]
    U_bits = [_f4_vec_to_bits(row) for row in U]

    # Verify H_0 H_0^* == 0 across ALL pairs
    for i in range(r_so):
        bi = H0_bits[i]
        for j in range(i, r_so):
            if _f4_hdot_bits(bi, H0_bits[j]) != 0:
                raise ValueError(f"{wid}: H_0 not Hermitian self-orthogonal at ({i},{j})")

    # Verify U H_0^* == 0 across ALL pairs
    for i in range(e):
        ui = U_bits[i]
        for j in range(r_so):
            if _f4_hdot_bits(ui, H0_bits[j]) != 0:
                raise ValueError(f"{wid}: quotient U not Hermitian-orthogonal to H_0 at ({i},{j})")

    # Explicit e x e Hermitian Gram matrix G_U = U U^*
    G_U = [[_f4_hdot_bits(U_bits[i], U_bits[j]) for j in range(e)] for i in range(e)]
    P_U = _f4_herm_congruence_to_identity(G_U)
    U_orth = _f4_mat_mul(P_U, U)

    if aux_info is not None:
        G_L = aux_info["G_L"]
        P_L = aux_info["P_L"]
        P_U_inv = _f4_mat_inv(P_U)
        T = _f4_mat_mul(P_U_inv, P_L)
        if _f4_rank(T) != e:
            raise ValueError(f"{wid}: completion matrix T does not have rank {e}")
        # Explicitly verify U U^* + T (L_a L_a^*) T^* == 0 over F_4
        TLT = _f4_mat_mul(_f4_mat_mul(T, G_L), _f4_mat_hconj(T))
        for i in range(e):
            for j in range(e):
                if (G_U[i][j] ^ TLT[i][j]) != 0:
                    raise ValueError(f"{wid}: (U U^* + T L_a L_a^* T^*)[{i},{j}] != 0")
        return H0, U_orth, T

    return H0, U_orth, P_U


def get_mitm_verifier_exe() -> Path:
    """Compile independent ``f4_cyclic_mitm_verifier.cpp`` once (cached by 12-hex SHA)."""
    if not _VERIFIER_CPP_SRC.is_file():
        raise FileNotFoundError(f"Missing standalone C++17 verifier source: {_VERIFIER_CPP_SRC}")
    cache_dir = Path(os.environ["CERTBOUNDS_NATIVE_CACHE"])
    cache_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    sha12 = hashlib.sha256(_VERIFIER_CPP_SRC.read_bytes()).hexdigest()[:12]
    exe = cache_dir / f"f4_cyclic_mitm_verifier_{sha12}"
    with _COMPILE_LOCK:
        if exe.is_file() and os.access(exe, os.X_OK):
            return exe
        cxx = shutil.which("clang++") or shutil.which("g++") or shutil.which("c++") or "/usr/bin/clang++"
        tmp = cache_dir / f".f4_cyclic_mitm_verifier_{sha12}.{os.getpid()}.{threading.get_ident()}.tmp"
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
                raise RuntimeError(f"Failed to compile f4_cyclic_mitm_verifier.cpp: {proc.stderr[-800:]}")
            os.chmod(tmp, 0o755)
            os.replace(tmp, exe)
        finally:
            if tmp.exists():
                try:
                    tmp.unlink()
                except OSError:
                    pass
    return exe


def _run_cpp_mitm(
    n_base: int,
    lam: int,
    g_poly: list[int],
    d_target: int,
    *,
    threads: int,
    max_ops: int,
    max_table: int,
    ctx: str,
) -> tuple[int, str]:
    r = len(g_poly) - 1
    if r < 1 or r > 64:
        raise ValueError(f"{ctx}: invalid polynomial degree r={r} for MITM (expected 1..64)")
    exe = get_mitm_verifier_exe()
    payload = (
        f"W12_MITM {n_base} {lam} {r} {d_target}\n"
        + " ".join(str(c) for c in g_poly)
        + "\n"
    )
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
    exp_prefix = f"PASS W12_MITM n={n_base} r={r} lam={lam} d={d_target} ops="
    if proc.returncode != 0 or not out_line.startswith(exp_prefix):
        detail = out_line or (proc.stderr or "").strip() or f"exit_code={proc.returncode}"
        raise ValueError(f"{ctx}: C++ exact MITM verification failed: {detail}")
    ops = int(out_line[len(exp_prefix):].split()[0])
    return ops, out_line


def _parse_g_coeffs(raw: Any, ctx: str) -> list[int]:
    if not isinstance(raw, list) or not (2 <= len(raw) <= 65):
        raise ValueError(f"{ctx}.g_coeffs: expected list of length 2..65 (1 <= r <= 64)")
    g: list[int] = []
    for i, v in enumerate(raw):
        iv = _require_int(v, f"{ctx}.g_coeffs[{i}]")
        if not (0 <= iv <= 3):
            raise ValueError(f"{ctx}.g_coeffs[{i}]={iv} outside 0..3")
        g.append(iv)
    if g[-1] != 1:
        raise ValueError(f"{ctx}.g_coeffs: generator polynomial must be monic (g[r] == 1)")
    if g[0] == 0:
        raise ValueError(f"{ctx}.g_coeffs: constant term g[0] must be nonzero")
    return g


def verify_witness_record(
    wit: Any,
    *,
    threads: int = _DEFAULT_THREADS,
    max_ops: int = _DEFAULT_MAX_OPS,
    max_table: int = _DEFAULT_MAX_TABLE,
) -> dict[str, Any]:
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid witness id: {wid!r}")
    if wit.get("kind") != "f4_cyclic_mitm":
        raise ValueError(f"{wid}: unsupported witness kind {wit.get('kind')!r}")
    stage = _require_int(wit.get("stage"), f"{wid}.stage")
    if stage != 1:
        raise ValueError(f"{wid}: expected stage=1, got {stage}")

    subkind = wit.get("subkind")
    if not isinstance(subkind, str) or subkind not in SUBKINDS:
        raise ValueError(f"{wid}: unsupported subkind {subkind!r}")

    if subkind in ("f4_herm_cyclic", "f4_herm_consta"):
        exp_keys = CYCLIC_WITNESS_KEYS
    elif subkind == "f4_herm_ext_cx":
        exp_keys = EXT_CX_WITNESS_KEYS
    else:
        exp_keys = AUX_CX_WITNESS_KEYS

    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: witness keys mismatch: got {sorted(wit.keys())}")

    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure_to = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    lam = _require_int(wit["lam"], f"{wid}.lam")

    if q != 2:
        raise ValueError(f"{wid}: Wave 12 requires q=2, got q={q}")
    if not (1 <= n <= TARGET_HORIZON_BY_Q[2]):
        raise ValueError(f"{wid}: n={n} outside q=2 target horizon [1..{TARGET_HORIZON_BY_Q[2]}]")
    if not (0 <= k <= n):
        raise ValueError(f"{wid}: k={k} outside [0..{n}]")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [1..d_S={d_s}]")
    if mode not in ("pure", "degenerate"):
        raise ValueError(f"{wid}: invalid mode {mode!r}")

    g = _parse_g_coeffs(wit["g_coeffs"], wid)
    r = len(g) - 1

    eff_threads = max(1, min(6, _require_int(threads, "threads")))
    eff_max_ops = _require_int(max_ops, "max_ops")
    eff_max_table = _require_int(max_table, "max_table")
    if eff_max_ops <= 0 or eff_max_table <= 0:
        raise ValueError("max_ops and max_table must be positive")

    total_ops = 0
    verifier_lines: list[str] = []

    if subkind in ("f4_herm_cyclic", "f4_herm_consta"):
        if subkind == "f4_herm_cyclic" and lam != 1:
            raise ValueError(f"{wid}: f4_herm_cyclic requires lam == 1, got {lam}")
        if subkind == "f4_herm_consta" and lam not in (2, 3):
            raise ValueError(f"{wid}: f4_herm_consta requires lam in {{2, 3}}, got {lam}")
        if not (5 <= n <= 255) or (n % 2) == 0:
            raise ValueError(f"{wid}: {subkind} requires odd n in [5, 255], got {n}")
        if r >= n or k != n - 2 * r or k < 0:
            raise ValueError(f"{wid}: invalid k={k} for n={n}, r={r} (expected n - 2r >= 0)")
        if pure_to != d or mode != "pure":
            raise ValueError(f"{wid}: {subkind} requires pure_to == d and mode == 'pure'")

        f_poly = _xn_minus_lam(n, lam)
        g_star = _poly_hrecip(g)
        gg_star = _poly_mul(g, g_star)
        _, rem = _poly_divmod(f_poly, gg_star)
        if rem != [0]:
            raise ValueError(f"{wid}: g(x) * g^*(x) does not divide x^{n} - {lam}")
        if _poly_gcd(g, g_star) != [1]:
            raise ValueError(f"{wid}: gcd(g, g^*) != 1 for {subkind}")

        ops_g, line_g = _run_cpp_mitm(
            n, lam, g, d,
            threads=eff_threads, max_ops=eff_max_ops, max_table=eff_max_table, ctx=f"{wid}[g]"
        )
        total_ops += ops_g
        verifier_lines.append(line_g)

    elif subkind == "f4_herm_ext_cx":
        if lam not in (1, 2, 3):
            raise ValueError(f"{wid}: f4_herm_ext_cx requires lam in {{1,2,3}}, got {lam}")
        n_base = _require_int(wit["n_base"], f"{wid}.n_base")
        e = _require_int(wit["e"], f"{wid}.e")
        if not (5 <= n_base <= 255) or (n_base % 2) == 0:
            raise ValueError(f"{wid}: n_base={n_base} must be odd in [5, 255]")
        if not (1 <= e <= 8):
            raise ValueError(f"{wid}: f4_herm_ext_cx requires 1 <= e <= 8, got {e}")
        if n != n_base + e or n > 256:
            raise ValueError(f"{wid}: n={n} must equal n_base + e = {n_base + e} <= 256")
        if r >= n_base or k != n - 2 * r or k < 0:
            raise ValueError(f"{wid}: invalid k={k} for N={n}, r={r}")
        if pure_to != d or mode != "pure":
            raise ValueError(f"{wid}: f4_herm_ext_cx requires pure_to == d and mode == 'pure'")

        f_poly = _xn_minus_lam(n_base, lam)
        _, rem_g = _poly_divmod(f_poly, g)
        if rem_g != [0]:
            raise ValueError(f"{wid}: g(x) does not divide x^{n_base} - {lam}")
        g_star = _poly_hrecip(g)
        g_sd = _poly_gcd(g, g_star)
        if len(g_sd) - 1 != e:
            raise ValueError(f"{wid}: deg(gcd(g, g^*))={len(g_sd) - 1} != e={e}")
        g_so, rem_so = _poly_divmod(g, g_sd)
        if rem_so != [0]:
            raise ValueError(f"{wid}: internal division error g / g_sd")
        r_so = len(g_so) - 1
        g_so_star = _poly_hrecip(g_so) if r_so > 0 else [1]
        if _poly_gcd(g_so, g_sd) != [1] or _poly_gcd(g_so, g_so_star) != [1]:
            raise ValueError(f"{wid}: g_so, g_so^*, g_sd must be pairwise coprime")
        _, rem_lcm = _poly_divmod(f_poly, _poly_mul(_poly_mul(g_so, g_so_star), g_sd))
        if rem_lcm != [0]:
            raise ValueError(f"{wid}: g_so * g_so^* * g_sd does not divide x^{n_base} - {lam}")

        # Explicit pure-Python H_0 orthogonality + full-rank e Gram matrix + I_e congruence
        _verify_cx_quotient_gram(n_base, lam, g, g_so, g_sd, e, wid)

        # Proof 1: d(C(g)) >= d
        ops_g, line_g = _run_cpp_mitm(
            n_base, lam, g, d,
            threads=eff_threads, max_ops=eff_max_ops, max_table=eff_max_table, ctx=f"{wid}[g]"
        )
        total_ops += ops_g
        verifier_lines.append(line_g)

        # Proof 2: d(C(g_so)) >= d - 1
        d_so_need = d - 1
        if d_so_need >= 2:
            if r_so < 1:
                raise ValueError(f"{wid}: d(C(g_so)) >= {d_so_need} impossible when deg(g_so) == 0")
            ops_so, line_so = _run_cpp_mitm(
                n_base, lam, g_so, d_so_need,
                threads=eff_threads, max_ops=eff_max_ops, max_table=eff_max_table, ctx=f"{wid}[g_so]"
            )
            total_ops += ops_so
            verifier_lines.append(line_so)

    else:  # f4_herm_cx_aux
        if lam not in (1, 2, 3):
            raise ValueError(f"{wid}: f4_herm_cx_aux requires lam in {{1,2,3}}, got {lam}")
        n_base = _require_int(wit["n_base"], f"{wid}.n_base")
        e = _require_int(wit["e"], f"{wid}.e")
        aux_id = wit["aux_id"]
        if not isinstance(aux_id, str) or aux_id not in AUX_CATALOG:
            raise ValueError(f"{wid}: unsupported aux_id {aux_id!r}")
        aux = _verify_aux_code(aux_id)
        if not (5 <= n_base <= 255) or (n_base % 2) == 0:
            raise ValueError(f"{wid}: n_base={n_base} must be odd in [5, 255]")
        if e not in (1, 2, 3) or e != aux["e"]:
            raise ValueError(f"{wid}: e={e} does not match aux {aux_id} (e={aux['e']})")
        n_a = int(aux["n_a"])
        d_a = int(aux["d_a"])
        if n != n_base + n_a or n > 256:
            raise ValueError(f"{wid}: n={n} must equal n_base + n_a = {n_base + n_a} <= 256")
        if r >= n_base or k != n_base - 2 * r + e:
            raise ValueError(f"{wid}: invalid k={k} for n_base={n_base}, r={r}, e={e}")
        if k < 1:
            raise ValueError(f"{wid}: f4_herm_cx_aux strictly requires k >= 1 (got k={k})")
        exp_pure_to = min(d, d_a)
        exp_mode = "pure" if exp_pure_to == d else "degenerate"
        if pure_to != exp_pure_to or mode != exp_mode:
            raise ValueError(
                f"{wid}: f4_herm_cx_aux requires pure_to={exp_pure_to}, mode={exp_mode!r}; "
                f"got pure_to={pure_to}, mode={mode!r}"
            )

        f_poly = _xn_minus_lam(n_base, lam)
        _, rem_g = _poly_divmod(f_poly, g)
        if rem_g != [0]:
            raise ValueError(f"{wid}: g(x) does not divide x^{n_base} - {lam}")
        g_star = _poly_hrecip(g)
        g_sd = _poly_gcd(g, g_star)
        if len(g_sd) - 1 != e:
            raise ValueError(f"{wid}: deg(gcd(g, g^*))={len(g_sd) - 1} != e={e}")
        g_so, rem_so = _poly_divmod(g, g_sd)
        if rem_so != [0]:
            raise ValueError(f"{wid}: internal division error g / g_sd")
        r_so = len(g_so) - 1
        g_so_star = _poly_hrecip(g_so) if r_so > 0 else [1]
        if _poly_gcd(g_so, g_sd) != [1] or _poly_gcd(g_so, g_so_star) != [1]:
            raise ValueError(f"{wid}: g_so, g_so^*, g_sd must be pairwise coprime")
        _, rem_lcm = _poly_divmod(f_poly, _poly_mul(_poly_mul(g_so, g_so_star), g_sd))
        if rem_lcm != [0]:
            raise ValueError(f"{wid}: g_so * g_so^* * g_sd does not divide x^{n_base} - {lam}")

        # Explicit pure-Python H_0 orthogonality + full-rank e Gram + invertible T with U U^* + T L_a L_a^* T^* == 0
        _verify_cx_quotient_gram(n_base, lam, g, g_so, g_sd, e, wid, aux_info=aux)

        # Proof 1: d(C(g)) >= d
        ops_g, line_g = _run_cpp_mitm(
            n_base, lam, g, d,
            threads=eff_threads, max_ops=eff_max_ops, max_table=eff_max_table, ctx=f"{wid}[g]"
        )
        total_ops += ops_g
        verifier_lines.append(line_g)

        # Proof 2: d(C(g_so)) >= max(1, d - d_a)
        d_so_need = max(1, d - d_a)
        if d_so_need >= 2:
            if r_so < 1:
                raise ValueError(f"{wid}: d(C(g_so)) >= {d_so_need} impossible when deg(g_so) == 0")
            ops_so, line_so = _run_cpp_mitm(
                n_base, lam, g_so, d_so_need,
                threads=eff_threads, max_ops=eff_max_ops, max_table=eff_max_table, ctx=f"{wid}[g_so]"
            )
            total_ops += ops_so
            verifier_lines.append(line_so)

    return {
        "q": 2,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": pure_to,
        "mode": mode,
        "family": "fq2_hermitian",
        "parents": [],
        "subkind": subkind,
        "ops": total_ops,
        "verifier_lines": verifier_lines,
    }
