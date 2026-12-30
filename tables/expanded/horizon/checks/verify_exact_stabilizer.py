"""Exact lower certificate verification for exact stabilizer."""
from __future__ import annotations

import hashlib
from itertools import combinations
import math
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
import threading
from typing import Any
SCHEMA_NAME = "exact_stabilizer_v1"
WITNESS_KINDS: frozenset[str] = frozenset({
    "symplectic_fp",
    "hermitian_so_fq2",
    "css_fp",
    "construction_x_nested",
})
STABILIZER_FAMILIES: frozenset[str] = frozenset({
    "fq2_hermitian",
    "css",
    "graph_state",
    "fq_linear_stabilizer",
    "additive_stabilizer",
})
WITNESS_REQUIRED_KEYS: frozenset[str] = frozenset({
    "schema",
    "id",
    "kind",
    "q",
    "p",
    "m",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "family",
    "payload",
})
WITNESS_OPTIONAL_KEYS: frozenset[str] = frozenset({
    "automorphisms",
})
WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")
_VERIFIER_CPP_SRC = Path(__file__).resolve().parent / "exact_stabilizer_verifier.cpp"
_COMPILE_LOCK = threading.Lock()
_DEFAULT_THREADS = 2
_DEFAULT_MAX_OPS = 20_000_000_000
_DEFAULT_MAX_TABLE = 80_000_000
_TINY_PY_SUBSETS = 2_000
_MAX_N = 256
_MAX_Q_FIELD = 256
_MAX_FP_COLS = 1024


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name}: expected strict int, got {type(val).__name__}")
    return int(val)


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _is_prime(n: int) -> bool:
    if not _is_strict_int(n) or n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def _distinct_prime_factors(n: int) -> list[int]:
    out: list[int] = []
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        out.append(x)
    return out


def _poly_trim_fp(a: list[int], p: int) -> list[int]:
    out = [x % p for x in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [0]


def _poly_sub_fp(a: list[int], b: list[int], p: int) -> list[int]:
    m = max(len(a), len(b))
    out = [0] * m
    for i in range(m):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        out[i] = (va - vb) % p
    return _poly_trim_fp(out, p)


def _poly_mul_fp(a: list[int], b: list[int], p: int) -> list[int]:
    if a == [0] or b == [0]:
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] = (out[i + j] + x * y) % p
    return _poly_trim_fp(out, p)


def _poly_mod_fp(a: list[int], mod: list[int], p: int) -> list[int]:
    rem = [x % p for x in a]
    div = _poly_trim_fp(mod, p)
    if div == [0]:
        raise ZeroDivisionError("Polynomial division by zero")
    dm = len(div) - 1
    inv_lead = pow(div[-1], p - 2, p)
    while len(rem) - 1 >= dm:
        c = (rem[-1] * inv_lead) % p
        shift = len(rem) - 1 - dm
        if c:
            for j in range(dm + 1):
                rem[shift + j] = (rem[shift + j] - c * div[j]) % p
        rem.pop()
    return _poly_trim_fp(rem, p)


def _poly_gcd_fp(a: list[int], b: list[int], p: int) -> list[int]:
    x = _poly_trim_fp(a, p)
    y = _poly_trim_fp(b, p)
    while y != [0]:
        r = _poly_mod_fp(x, y, p)
        x, y = y, r
    if x != [0]:
        inv_l = pow(x[-1], p - 2, p)
        x = [(c * inv_l) % p for c in x]
    return x


def _poly_powmod_fp(base: list[int], exp: int, mod: list[int], p: int) -> list[int]:
    res = [1]
    b = _poly_mod_fp(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _poly_mod_fp(_poly_mul_fp(res, b, p), mod, p)
        b = _poly_mod_fp(_poly_mul_fp(b, b, p), mod, p)
        e >>= 1
    return res


def is_irreducible_fp(mod_poly: list[int], p: int) -> bool:
    """Exact Rabin irreducibility test for monic polynomial mod_poly in F_p[x]."""
    if not _is_prime(p) or not isinstance(mod_poly, list) or len(mod_poly) < 2:
        return False
    for c in mod_poly:
        if not _is_strict_int(c) or not (0 <= c < p):
            return False
    if mod_poly[-1] != 1:
        return False
    deg = len(mod_poly) - 1
    if deg == 1:
        return True
    if mod_poly[0] == 0:
        return False

    x_poly = [0, 1]
    check_ks = {deg // ell for ell in _distinct_prime_factors(deg)}
    h = list(x_poly)
    for k in range(1, deg + 1):
        h = _poly_powmod_fp(h, p, mod_poly, p)
        if k in check_ks:
            g = _poly_gcd_fp(_poly_sub_fp(h, x_poly, p), mod_poly, p)
            if g != [1]:
                return False
    return h == x_poly


class FiniteField:
    """Exact finite field F_{p^deg} (order <= 256) with integer base-p encoding."""

    def __init__(self, p: int, mod_poly: tuple[int, ...]) -> None:
        if not _is_prime(p):
            raise ValueError(f"Characteristic p={p} is not prime")
        mp = list(mod_poly)
        if not is_irreducible_fp(mp, p):
            raise ValueError(f"mod_poly={mp} is not monic irreducible over F_{p}")
        self.p = p
        self.mod_poly = mod_poly
        self.deg = len(mod_poly) - 1
        self.order = p ** self.deg
        if self.order > _MAX_Q_FIELD:
            raise ValueError(f"Field order {self.order} exceeds {_MAX_Q_FIELD}")

        if self.deg == 1:
            self.add_t = [[(a + b) % p for b in range(p)] for a in range(p)]
            self.sub_t = [[(a - b) % p for b in range(p)] for a in range(p)]
            self.mul_t = [[(a * b) % p for b in range(p)] for a in range(p)]
            self.neg_t = [(-a) % p for a in range(p)]
            self.inv_t = [0] + [pow(a, p - 2, p) for a in range(1, p)]
        else:
            vecs: list[tuple[int, ...]] = []
            v2i: dict[tuple[int, ...], int] = {}
            for x in range(self.order):
                digs = [0] * self.deg
                rem = x
                for j in range(self.deg):
                    digs[j] = rem % p
                    rem //= p
                t_d = tuple(digs)
                vecs.append(t_d)
                v2i[t_d] = x
            self.add_t = [[0] * self.order for _ in range(self.order)]
            self.sub_t = [[0] * self.order for _ in range(self.order)]
            self.mul_t = [[0] * self.order for _ in range(self.order)]
            for a in range(self.order):
                va = vecs[a]
                for b in range(self.order):
                    vb = vecs[b]
                    self.add_t[a][b] = v2i[tuple((va[k] + vb[k]) % p for k in range(self.deg))]
                    self.sub_t[a][b] = v2i[tuple((va[k] - vb[k]) % p for k in range(self.deg))]
                    if a and b:
                        prod = _poly_mod_fp(_poly_mul_fp(list(va), list(vb), p), mp, p)
                        if len(prod) < self.deg:
                            prod.extend([0] * (self.deg - len(prod)))
                        self.mul_t[a][b] = v2i[tuple(prod)]
            self.neg_t = [self.sub_t[0][a] for a in range(self.order)]
            self.inv_t = [0] * self.order
            for a in range(1, self.order):
                for b in range(1, self.order):
                    if self.mul_t[a][b] == 1:
                        self.inv_t[a] = b
                        break
                if self.inv_t[a] == 0:
                    raise ValueError(f"Element {a} lacks multiplicative inverse")

        # Hermitian involution x -> x^{p^{deg/2}} when deg is even
        self.conj_t: list[int] = list(range(self.order))
        if self.deg % 2 == 0:
            exp_q = p ** (self.deg // 2)
            self.conj_t = [self.pow(a, exp_q) for a in range(self.order)]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        res = 1
        b = a
        ee = e
        mul_t = self.mul_t
        while ee > 0:
            if ee & 1:
                res = mul_t[res][b]
            b = mul_t[b][b]
            ee >>= 1
        return res

    def rref(self, mat: list[list[int]], ncols: int) -> tuple[list[list[int]], list[int]]:
        rows = [row[:] for row in mat]
        R = len(rows)
        pivs: list[int] = []
        r = 0
        sub_t, mul_t, inv_t = self.sub_t, self.mul_t, self.inv_t
        for c in range(ncols):
            if r >= R:
                break
            piv = -1
            for i in range(r, R):
                if rows[i][c]:
                    piv = i
                    break
            if piv < 0:
                continue
            if piv != r:
                rows[r], rows[piv] = rows[piv], rows[r]
            iv = inv_t[rows[r][c]]
            if iv != 1:
                mi = mul_t[iv]
                rows[r] = [mi[x] for x in rows[r]]
            rr = rows[r]
            for i in range(R):
                if i != r and rows[i][c]:
                    mf = mul_t[rows[i][c]]
                    ri = rows[i]
                    for j in range(ncols):
                        if rr[j]:
                            ri[j] = sub_t[ri[j]][mf[rr[j]]]
            pivs.append(c)
            r += 1
        return rows[:r], pivs

    def rank(self, mat: list[list[int]], ncols: int) -> int:
        if not mat or ncols <= 0:
            return 0
        _, pivs = self.rref(mat, ncols)
        return len(pivs)

    def nullspace(self, mat: list[list[int]], ncols: int) -> list[list[int]]:
        rref_rows, pivs = self.rref(mat, ncols)
        piv_set = set(pivs)
        neg_t = self.neg_t
        out: list[list[int]] = []
        for fc in range(ncols):
            if fc in piv_set:
                continue
            v = [0] * ncols
            v[fc] = 1
            for r_idx, pc in enumerate(pivs):
                val = rref_rows[r_idx][fc]
                if val:
                    v[pc] = neg_t[val]
            out.append(v)
        return out

    def in_rowspace(self, rref_rows: list[list[int]], pivs: list[int], vec: list[int]) -> bool:
        tmp = vec[:]
        sub_t, mul_t = self.sub_t, self.mul_t
        ncols = len(tmp)
        for i, pc in enumerate(pivs):
            fac = tmp[pc]
            if not fac:
                continue
            mf = mul_t[fac]
            ri = rref_rows[i]
            for c in range(ncols):
                if ri[c]:
                    tmp[c] = sub_t[tmp[c]][mf[ri[c]]]
        return all(x == 0 for x in tmp)

    def mat_mul(self, A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
        if not A or not B:
            return []
        R = len(A)
        K = len(B)
        C = len(B[0])
        add_t, mul_t = self.add_t, self.mul_t
        out = [[0] * C for _ in range(R)]
        for i in range(R):
            ai = A[i]
            oi = out[i]
            for t in range(K):
                ait = ai[t]
                if ait:
                    ma = mul_t[ait]
                    bt = B[t]
                    for j in range(C):
                        if bt[j]:
                            oi[j] = add_t[oi[j]][ma[bt[j]]]
        return out

    def mat_inv(self, A: list[list[int]]) -> list[list[int]]:
        n = len(A)
        aug = [A[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
        rref_rows, pivs = self.rref(aug, 2 * n)
        if len(pivs) < n or pivs[:n] != list(range(n)):
            raise ValueError("Matrix is not invertible over finite field")
        return [row[n:] for row in rref_rows[:n]]

    def hdot(self, u: list[int], v: list[int]) -> int:
        add_t, mul_t, conj_t = self.add_t, self.mul_t, self.conj_t
        acc = 0
        for a, b in zip(u, v):
            if a and b:
                acc = add_t[acc][mul_t[a][conj_t[b]]]
        return acc

    def edot(self, u: list[int], v: list[int]) -> int:
        add_t, mul_t = self.add_t, self.mul_t
        acc = 0
        for a, b in zip(u, v):
            if a and b:
                acc = add_t[acc][mul_t[a][b]]
        return acc

    def herm_congruence(self, G: list[list[int]], target_diag: int) -> list[list[int]]:
        """Find invertible e x e matrix P over F_{q^2} such that P * G * P^* == target_diag * I_e.

        Requires G to be non-degenerate Hermitian (G == G^* and rank == e) and target_diag in F_q^*.
        """
        e = len(G)
        if e == 0:
            return []
        if self.conj_t[target_diag] != target_diag or target_diag == 0:
            raise ValueError(f"target_diag={target_diag} must lie in F_q^*")
        for i in range(e):
            for j in range(e):
                if G[i][j] != self.conj_t[G[j][i]]:
                    raise ValueError(f"Gram matrix not Hermitian at ({i},{j})")
        if self.rank(G, e) != e:
            raise ValueError("Hermitian Gram matrix is singular")

        # Norm roots: map norm value nu in F_q^* -> alpha in F_{q^2}^* with alpha * conj(alpha) == nu
        norm_root: dict[int, int] = {}
        for x in range(1, self.order):
            nu = self.mul_t[x][self.conj_t[x]]
            if nu not in norm_root:
                norm_root[nu] = x
        if target_diag not in norm_root:
            raise ValueError(f"No norm root found for target_diag={target_diag}")

        def _form(u: list[int], v: list[int]) -> int:
            Gv = [0] * e
            for i in range(e):
                acc = 0
                for j in range(e):
                    if G[i][j] and v[j]:
                        acc = self.add_t[acc][self.mul_t[G[i][j]][self.conj_t[v[j]]]]
                Gv[i] = acc
            acc2 = 0
            for i in range(e):
                if u[i] and Gv[i]:
                    acc2 = self.add_t[acc2][self.mul_t[u[i]][Gv[i]]]
            return acc2

        def _scale_to_target(vec: list[int], cur_val: int) -> list[int]:
            # Need |alpha|^2 * cur_val == target_diag => |alpha|^2 == target_diag * cur_val^{-1}
            ratio = self.mul_t[target_diag][self.inv_t[cur_val]]
            if ratio not in norm_root:
                raise ValueError(f"Norm root missing for ratio={ratio}")
            alpha = norm_root[ratio]
            return [self.mul_t[alpha][x] for x in vec]

        rem = [[1 if i == j else 0 for j in range(e)] for i in range(e)]
        P: list[list[int]] = []
        for _ in range(e):
            chosen: list[int] | None = None
            for v in rem:
                fv = _form(v, v)
                if fv != 0:
                    chosen = _scale_to_target(v, fv)
                    break
            if chosen is None:
                u = rem[0]
                for v in rem[1:]:
                    if _form(u, v) != 0:
                        for a in range(1, self.order):
                            cand = [self.add_t[self.mul_t[a][u[t]]][v[t]] for t in range(e)]
                            fc = _form(cand, cand)
                            if fc != 0:
                                chosen = _scale_to_target(cand, fc)
                                break
                        if chosen is not None:
                            break
            if chosen is None:
                raise ValueError("Failed to find anisotropic vector in non-degenerate Hermitian space")
            P.append(chosen)
            # Project remaining vectors onto chosen^\perp
            inv_tgt = self.inv_t[target_diag]
            new_rem: list[list[int]] = []
            basis_so_far = [row[:] for row in P]
            for v in rem:
                coeff = self.mul_t[_form(v, chosen)][inv_tgt]
                pv = [self.sub_t[v[t]][self.mul_t[coeff][chosen[t]]] for t in range(e)]
                if self.rank(basis_so_far + [pv], e) > len(basis_so_far):
                    basis_so_far.append(pv)
                    new_rem.append(pv)
            rem = new_rem

        # Independent check P * G * P^* == target_diag * I_e
        if len(P) != e or self.rank(P, e) != e:
            raise ValueError("Constructed Hermitian congruence matrix P is singular")
        P_star = [[self.conj_t[P[j][i]] for j in range(e)] for i in range(e)]
        prod = self.mat_mul(self.mat_mul(P, G), P_star)
        for i in range(e):
            for j in range(e):
                exp = target_diag if i == j else 0
                if prod[i][j] != exp:
                    raise ValueError(f"Hermitian congruence check failed at ({i},{j}): {prod[i][j]} != {exp}")
        return P
_FIELD_CACHE: dict[tuple[int, tuple[int, ...]], FiniteField] = {}
_FIELD_CACHE_LOCK = threading.Lock()


def get_field(p: int, mod_poly: list[int] | tuple[int, ...] | None) -> FiniteField:
    mp = (0, 1) if mod_poly is None else tuple(int(x) for x in mod_poly)
    key = (p, mp)
    with _FIELD_CACHE_LOCK:
        cached = _FIELD_CACHE.get(key)
        if cached is not None:
            return cached
    ff = FiniteField(p, mp)
    with _FIELD_CACHE_LOCK:
        _FIELD_CACHE[key] = ff
    return ff


def get_exact_verifier_exe() -> Path:
    """Compile independent ``exact_stabilizer_verifier.cpp`` once (cached by SHA)."""
    if not _VERIFIER_CPP_SRC.is_file():
        raise FileNotFoundError(f"Missing standalone C++17 verifier source: {_VERIFIER_CPP_SRC}")
    cache_dir = Path(os.environ["CERTBOUNDS_NATIVE_CACHE"])
    cache_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    sha12 = hashlib.sha256(_VERIFIER_CPP_SRC.read_bytes()).hexdigest()[:12]
    exe = cache_dir / f"exact_stabilizer_verifier_{sha12}"
    with _COMPILE_LOCK:
        if exe.is_file() and os.access(exe, os.X_OK):
            return exe
        cxx = shutil.which("clang++") or shutil.which("g++") or shutil.which("c++") or "/usr/bin/clang++"
        tmp = cache_dir / f".exact_stabilizer_verifier_{sha12}.{os.getpid()}.{threading.get_ident()}.tmp"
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
                raise RuntimeError(f"Failed to compile exact_stabilizer_verifier.cpp: {proc.stderr[-800:]}")
            os.chmod(tmp, 0o755)
            os.replace(tmp, exe)
        finally:
            if tmp.exists():
                try:
                    tmp.unlink()
                except OSError:
                    pass
    return exe


def _parse_cpp_line(stdout: str, rc: int) -> dict[str, Any]:
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    last = lines[-1] if lines else ""
    parts = last.split()
    toks: dict[str, str] = {}
    for tok in parts:
        if "=" in tok:
            k_t, v_t = tok.split("=", 1)
            toks[k_t] = v_t
    return {
        "ok": rc == 0 and len(parts) >= 2 and parts[0] == "PASS",
        "rc": rc,
        "status": parts[1] if len(parts) >= 2 else "ERROR",
        "toks": toks,
        "raw": last,
    }


def _run_subprocess_supervised(
    cmd: list[str],
    *,
    input_text: str,
    timeout_sec: float,
) -> tuple[int, str, str]:
    """Run native verifier in the SAME POSIX process group as this script so parent killpg
    terminates both atomically, AND explicitly terminate/reap on timeout or SIGTERM/SIGINT."""
    proc = subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=False,
    )

    def _kill_and_reap() -> None:
        if proc.poll() is not None:
            return
        try:
            proc.terminate()
        except OSError:
            pass
        try:
            proc.wait(timeout=1.5)
            return
        except subprocess.TimeoutExpired:
            pass
        try:
            proc.kill()
        except OSError:
            pass
        try:
            proc.wait(timeout=2.0)
        except subprocess.TimeoutExpired:
            pass

    prev_sigterm = None
    in_main_thread = threading.current_thread() is threading.main_thread()
    if in_main_thread:
        def _on_term(signum: int, _frame: Any) -> None:
            _kill_and_reap()
            raise SystemExit(128 + signum)
        prev_sigterm = signal.signal(signal.SIGTERM, _on_term)

    try:
        stdout, stderr = proc.communicate(input=input_text, timeout=timeout_sec)
        return int(proc.returncode), stdout or "", stderr or ""
    except BaseException:
        _kill_and_reap()
        raise
    finally:
        if in_main_thread and prev_sigterm is not None:
            signal.signal(signal.SIGTERM, prev_sigterm)


def _run_cpp_linear(
    ff: FiniteField,
    n: int,
    H: list[list[int]],
    S: list[list[int]],
    k_val: int,
    d_target: int,
    pure_to: int,
    auts: list[tuple[list[int], list[int]]],
    *,
    threads: int,
    max_ops: int,
    max_table: int,
) -> dict[str, Any]:
    exe = get_exact_verifier_exe()
    lines = [
        f"LINEAR {ff.p} {ff.deg} {n} {len(H)} {len(S)} {k_val} {d_target} {pure_to} {len(auts)}",
        " ".join(str(x) for x in ff.mod_poly),
    ]
    for row in H:
        lines.append(" ".join(str(x) for x in row))
    for row in S:
        lines.append(" ".join(str(x) for x in row))
    for perm, scale in auts:
        lines.append(" ".join(str(x) for x in perm) + " " + " ".join(str(x) for x in scale))
    rc, stdout, _ = _run_subprocess_supervised(
        [
            str(exe),
            "--threads", str(threads),
            "--max-ops", str(max_ops),
            "--max-table", str(max_table),
        ],
        input_text="\n".join(lines) + "\n",
        timeout_sec=1200.0,
    )
    return _parse_cpp_line(stdout, rc)


def _run_cpp_symplectic(
    p: int,
    m: int,
    n: int,
    S: list[list[int]],
    k_val: int,
    d_target: int,
    pure_to: int,
    aut_perms: list[list[int]],
    *,
    threads: int,
    max_ops: int,
    max_table: int,
) -> dict[str, Any]:
    exe = get_exact_verifier_exe()
    lines = [
        f"SYMPLECTIC {p} {m} {n} {len(S)} {k_val} {d_target} {pure_to} {len(aut_perms)}",
    ]
    for row in S:
        lines.append(" ".join(str(x) for x in row))
    for perm in aut_perms:
        lines.append(" ".join(str(x) for x in perm))
    rc, stdout, _ = _run_subprocess_supervised(
        [
            str(exe),
            "--threads", str(threads),
            "--max-ops", str(max_ops),
            "--max-table", str(max_table),
        ],
        input_text="\n".join(lines) + "\n",
        timeout_sec=1200.0,
    )
    return _parse_cpp_line(stdout, rc)


def _verify_linear_distance_py_tiny(
    ff: FiniteField,
    n: int,
    H: list[list[int]],
    S: list[list[int]],
    k_val: int,
    d_target: int,
    pure_to: int,
    ctx: str,
    *,
    max_ops: int = _DEFAULT_MAX_OPS,
) -> dict[str, Any] | None:
    """Exact pure-Python column-rank duality verifier when C(n, d-1) <= min(_TINY_PY_SUBSETS, max_ops)."""
    if d_target <= 1:
        return {"algo": "py_trivial", "ops": 0}
    w_sub = d_target - 1
    if w_sub > n:
        raise ValueError(f"{ctx}: d_target={d_target} > n+1={n+1}")
    total_sub = math.comb(n, w_sub)
    r_H = len(H)
    r_S = len(S)
    pure_only = (k_val == 0 or r_S == 0 or pure_to == d_target)
    purity_sub = math.comb(n, pure_to - 1) if (not pure_only and pure_to >= 2) else 0
    if total_sub > _TINY_PY_SUBSETS or (total_sub + purity_sub) > max_ops:
        return None
    K_S = ff.nullspace(S, n) if not pure_only else []

    ops = 0
    for T in combinations(range(n), w_sub):
        rk_H = ff.rank([[H[r][c] for c in T] for r in range(r_H)], w_sub) if r_H else 0
        ops += 1
        if pure_only:
            if rk_H < w_sub:
                raise ValueError(f"{ctx}: pure linear distance fails on subset {list(T)} (rk={rk_H} < {w_sub})")
        else:
            rk_K = ff.rank([[K_S[r][c] for c in T] for r in range(len(K_S))], w_sub) if K_S else 0
            if rk_H < rk_K:
                raise ValueError(f"{ctx}: non-stabilizer logical operator on subset {list(T)} (rk_H={rk_H} < rk_K={rk_K})")

    if not pure_only and pure_to >= 2:
        w_p = pure_to - 1
        for T in combinations(range(n), w_p):
            rk_K = ff.rank([[K_S[r][c] for c in T] for r in range(len(K_S))], w_p) if K_S else 0
            ops += 1
            if rk_K < w_p:
                raise ValueError(f"{ctx}: purity pure_to={pure_to} violated by stabilizer on subset {list(T)}")
    return {"algo": "py_subsets", "ops": ops}


def _verify_symplectic_distance_py_tiny(
    p: int,
    m: int,
    n: int,
    S: list[list[int]],
    H_symp: list[list[int]],
    k_val: int,
    d_target: int,
    pure_to: int,
    ctx: str,
    *,
    max_ops: int = _DEFAULT_MAX_OPS,
) -> dict[str, Any] | None:
    if d_target <= 1:
        return {"algo": "py_trivial", "ops": 0}
    w_sub = d_target - 1
    if w_sub > n:
        raise ValueError(f"{ctx}: d_target={d_target} > n+1={n+1}")
    total_sub = math.comb(n, w_sub)
    pure_only = (k_val == 0 or pure_to == d_target)
    purity_sub = math.comb(n, pure_to - 1) if (not pure_only and pure_to >= 2) else 0
    if total_sub > _TINY_PY_SUBSETS or (total_sub + purity_sub) > max_ops:
        return None
    fp = get_field(p, None)
    mn = m * n
    ncols = 2 * mn
    r_fp = len(S)
    K_S = fp.nullspace(S, ncols) if not pure_only else []

    def _site_cols(sites: tuple[int, ...]) -> list[int]:
        cols: list[int] = []
        for s in sites:
            for o in range(m):
                cols.append(m * s + o)
            for o in range(m):
                cols.append(mn + m * s + o)
        return cols

    ops = 0
    for T in combinations(range(n), w_sub):
        cols = _site_cols(T)
        rk_H = fp.rank([[H_symp[r][c] for c in cols] for r in range(r_fp)], len(cols)) if r_fp else 0
        ops += 1
        if pure_only:
            if rk_H < 2 * m * w_sub:
                raise ValueError(f"{ctx}: pure symplectic distance fails on sites {list(T)}")
        else:
            rk_K = fp.rank([[K_S[r][c] for c in cols] for r in range(len(K_S))], len(cols)) if K_S else 0
            if rk_H < rk_K:
                raise ValueError(f"{ctx}: symplectic logical operator on sites {list(T)}")

    if not pure_only and pure_to >= 2:
        w_p = pure_to - 1
        for T in combinations(range(n), w_p):
            cols = _site_cols(T)
            rk_K = fp.rank([[K_S[r][c] for c in cols] for r in range(len(K_S))], len(cols)) if K_S else 0
            ops += 1
            if rk_K < 2 * m * w_p:
                raise ValueError(f"{ctx}: symplectic purity pure_to={pure_to} violated on sites {list(T)}")
    return {"algo": "py_symp_subsets", "ops": ops}


def _verify_linear_distance(
    ff: FiniteField,
    n: int,
    H: list[list[int]],
    S: list[list[int]],
    k_val: int,
    d_target: int,
    pure_to: int,
    auts: list[tuple[list[int], list[int]]],
    ctx: str,
    *,
    threads: int,
    max_ops: int,
    max_table: int,
) -> dict[str, Any]:
    tiny = _verify_linear_distance_py_tiny(ff, n, H, S, k_val, d_target, pure_to, ctx, max_ops=max_ops)
    if tiny is not None:
        return tiny
    res = _run_cpp_linear(
        ff, n, H, S, k_val, d_target, pure_to, auts,
        threads=threads, max_ops=max_ops, max_table=max_table,
    )
    if not res["ok"]:
        raise ValueError(f"{ctx}: exact C++17 verifier rejected distance d={d_target}: {res['raw']}")
    return {"algo": res["toks"].get("algo", "cpp"), "ops": int(res["toks"].get("ops", "0"))}


def _validate_matrix(
    raw: Any,
    name: str,
    *,
    expected_cols: int,
    mod_bound: int,
    allow_empty: bool,
    ctx: str,
) -> list[list[int]]:
    if not isinstance(raw, list):
        raise ValueError(f"{ctx}.{name}: expected list of rows")
    if not raw and not allow_empty:
        raise ValueError(f"{ctx}.{name}: matrix must be non-empty")
    out: list[list[int]] = []
    for r_idx, row in enumerate(raw):
        if not isinstance(row, list) or len(row) != expected_cols:
            raise ValueError(f"{ctx}.{name}[{r_idx}]: expected row of length {expected_cols}")
        parsed_row: list[int] = []
        for c_idx, val in enumerate(row):
            iv = _require_int(val, f"{ctx}.{name}[{r_idx}][{c_idx}]")
            if not (0 <= iv < mod_bound):
                raise ValueError(f"{ctx}.{name}[{r_idx}][{c_idx}]={iv} outside [0, {mod_bound})")
            parsed_row.append(iv)
        out.append(parsed_row)
    return out


def _parse_automorphisms(
    raw: Any,
    n: int,
    q_field: int,
    ctx: str,
    *,
    require_unit_scale: bool = False,
) -> list[tuple[list[int], list[int]]]:
    if raw is None:
        return []
    if not isinstance(raw, list) or len(raw) > 64:
        raise ValueError(f"{ctx}.automorphisms: expected list of at most 64 generators")
    out: list[tuple[list[int], list[int]]] = []
    for idx, item in enumerate(raw):
        if not isinstance(item, dict):
            raise ValueError(f"{ctx}.automorphisms[{idx}]: expected object")
        atype = item.get("type")
        if atype == "monomial":
            allowed = {"type", "perm", "scale"}
            if set(item.keys()) != allowed:
                raise ValueError(f"{ctx}.automorphisms[{idx}]: exact keys {sorted(allowed)} required")
            perm_raw = item["perm"]
            scale_raw = item["scale"]
            if not isinstance(perm_raw, list) or len(perm_raw) != n:
                raise ValueError(f"{ctx}.automorphisms[{idx}].perm: expected length {n}")
            if not isinstance(scale_raw, list) or len(scale_raw) != n:
                raise ValueError(f"{ctx}.automorphisms[{idx}].scale: expected length {n}")
            perm = [_require_int(x, f"{ctx}.aut[{idx}].perm[{j}]") for j, x in enumerate(perm_raw)]
            scale = [_require_int(x, f"{ctx}.aut[{idx}].scale[{j}]") for j, x in enumerate(scale_raw)]
            if sorted(perm) != list(range(n)):
                raise ValueError(f"{ctx}.automorphisms[{idx}].perm: not a bijection on 0..{n-1}")
            for j, sc in enumerate(scale):
                if not (1 <= sc < q_field):
                    raise ValueError(f"{ctx}.automorphisms[{idx}].scale[{j}]={sc} outside [1, {q_field})")
                if require_unit_scale and sc != 1:
                    raise ValueError(f"{ctx}.automorphisms[{idx}].scale[{j}]={sc}: symplectic automorphisms require scale=1")
            out.append((perm, scale))
        elif atype == "constacyclic":
            allowed = {"type", "lam"}
            if set(item.keys()) != allowed:
                raise ValueError(f"{ctx}.automorphisms[{idx}]: exact keys {sorted(allowed)} required")
            lam = _require_int(item["lam"], f"{ctx}.aut[{idx}].lam")
            if not (1 <= lam < q_field):
                raise ValueError(f"{ctx}.automorphisms[{idx}].lam={lam} outside [1, {q_field})")
            if require_unit_scale and lam != 1:
                raise ValueError(f"{ctx}.automorphisms[{idx}]: symplectic constacyclic requires lam=1")
            perm = [(j + 1) % n for j in range(n)]
            scale = [1] * (n - 1) + [lam]
            out.append((perm, scale))
        else:
            raise ValueError(f"{ctx}.automorphisms[{idx}]: unknown type {atype!r}")
    return out


def _verify_linear_automorphisms(
    ff: FiniteField,
    n: int,
    H: list[list[int]],
    H_rref: list[list[int]],
    H_pivs: list[int],
    S: list[list[int]],
    S_rref: list[list[int]],
    S_pivs: list[int],
    k_val: int,
    auts: list[tuple[list[int], list[int]]],
    ctx: str,
) -> None:
    """Check that every monomial generator preserves ker(H) (and S if k >= 1)."""
    mul_t = ff.mul_t
    for ai, (perm, scale) in enumerate(auts):
        for row in H:
            pulled = [mul_t[row[perm[j]]][scale[j]] for j in range(n)]
            if not ff.in_rowspace(H_rref, H_pivs, pulled):
                raise ValueError(f"{ctx}: automorphism[{ai}] does not preserve ker(H)")
        if k_val >= 1 and S:
            for row in S:
                pushed = [0] * n
                for j in range(n):
                    pushed[perm[j]] = mul_t[row[j]][scale[j]]
                if not ff.in_rowspace(S_rref, S_pivs, pushed):
                    raise ValueError(f"{ctx}: automorphism[{ai}] does not preserve S")


def verify_witness(
    wit: dict[str, Any],
    *,
    threads: int = _DEFAULT_THREADS,
    max_ops: int = _DEFAULT_MAX_OPS,
    max_table: int = _DEFAULT_MAX_TABLE,
) -> dict[str, Any]:
    """Independently verify one ``exact_stabilizer_v1`` witness from first principles."""
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    keys = set(wit.keys())
    missing = WITNESS_REQUIRED_KEYS - keys
    extra = keys - (WITNESS_REQUIRED_KEYS | WITNESS_OPTIONAL_KEYS)
    if missing or extra:
        raise ValueError(f"Witness key mismatch: missing={sorted(missing)}, extra={sorted(extra)}")
    if wit["schema"] != SCHEMA_NAME:
        raise ValueError(f"Unexpected witness schema {wit['schema']!r}, expected {SCHEMA_NAME!r}")
    wid = wit["id"]
    if not isinstance(wid, str) or not WITNESS_ID_RE.match(wid):
        raise ValueError(f"Invalid witness id {wid!r}")
    kind = wit["kind"]
    if kind not in WITNESS_KINDS:
        raise ValueError(f"{wid}: unknown witness kind {kind!r}")

    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure_to = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]
    family = wit["family"]
    payload = wit["payload"]

    # Bound p, m, q BEFORE primality testing or computing p**m (prevents DoS on huge exponents).
    if not (2 <= p <= _MAX_Q_FIELD) or not (1 <= m <= 8) or not (2 <= q <= _MAX_Q_FIELD):
        raise ValueError(f"{wid}: field params out of bounds (p={p}, m={m}, q={q})")
    if not _is_prime(p) or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power field params (p={p}, m={m}, q={q})")
    if not (1 <= n <= _MAX_N) or not (0 <= k <= n):
        raise ValueError(f"{wid}: invalid (n={n}, k={k})")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [1, d_S={d_s}]")
    if mode not in ("pure", "degenerate"):
        raise ValueError(f"{wid}: invalid mode {mode!r}")
    if k == 0:
        if pure_to != d or mode != "pure":
            raise ValueError(f"{wid}: k=0 requires pure_to==d=={d} and mode='pure'")
    else:
        if not (1 <= pure_to <= d):
            raise ValueError(f"{wid}: pure_to={pure_to} outside [1, {d}]")
        expected_mode = "pure" if pure_to == d else "degenerate"
        if mode != expected_mode:
            raise ValueError(f"{wid}: mode={mode!r} disagrees with pure_to={pure_to}, d={d}")
    if family not in STABILIZER_FAMILIES:
        raise ValueError(f"{wid}: invalid family {family!r}")
    if not isinstance(payload, dict):
        raise ValueError(f"{wid}: payload must be a JSON object")

    raw_auts = wit.get("automorphisms")

    # -----------------------------------------------------------------------
    # 1. symplectic_fp
    # -----------------------------------------------------------------------
    if kind == "symplectic_fp":
        allowed_fams = {"additive_stabilizer"}
        if m == 1:
            allowed_fams.add("fq_linear_stabilizer")
            if k == 0:
                allowed_fams.add("graph_state")
        if family not in allowed_fams:
            raise ValueError(f"{wid}: symplectic_fp (m={m}, k={k}) cannot claim family={family!r}")
        if set(payload.keys()) != {"rows", "r_fp"}:
            raise ValueError(f"{wid}: symplectic_fp payload requires exact keys ['r_fp', 'rows']")
        r_fp = _require_int(payload["r_fp"], f"{wid}.r_fp")
        expected_r_fp = m * (n - k)
        if r_fp != expected_r_fp:
            raise ValueError(f"{wid}: r_fp={r_fp} != m*(n-k)={expected_r_fp}")
        mn = m * n
        ncols = 2 * mn
        if ncols > _MAX_FP_COLS:
            raise ValueError(f"{wid}: 2*m*n={ncols} exceeds {_MAX_FP_COLS}")
        S = _validate_matrix(
            payload["rows"], "rows",
            expected_cols=ncols, mod_bound=p, allow_empty=(r_fp == 0), ctx=wid,
        )
        if len(S) != r_fp:
            raise ValueError(f"{wid}: len(rows)={len(S)} != r_fp={r_fp}")
        fp = get_field(p, None)
        S_rref, S_pivs = fp.rref(S, ncols)
        if len(S_pivs) != r_fp:
            raise ValueError(f"{wid}: rank(S)={len(S_pivs)} != r_fp={r_fp}")
        # Symplectic commutation X Z^T - Z X^T == 0 mod p
        for a in range(r_fp):
            sa = S[a]
            for b in range(a, r_fp):
                sb = S[b]
                acc = 0
                for j in range(mn):
                    acc += sa[j] * sb[mn + j] - sa[mn + j] * sb[j]
                if acc % p != 0:
                    raise ValueError(f"{wid}: symplectic commutation failed at ({a},{b}) mod {p}")

        auts_full = _parse_automorphisms(raw_auts, n, p, wid, require_unit_scale=True)
        aut_perms = [perm for perm, _ in auts_full]
        for ai, perm in enumerate(aut_perms):
            for row in S:
                pushed = [0] * ncols
                for s in range(n):
                    dst = perm[s]
                    for o in range(m):
                        pushed[m * dst + o] = row[m * s + o]
                        pushed[mn + m * dst + o] = row[mn + m * s + o]
                if not fp.in_rowspace(S_rref, S_pivs, pushed):
                    raise ValueError(f"{wid}: symplectic automorphism[{ai}] does not preserve S")

        H_symp = [[fp.neg_t[S[r][mn + j]] for j in range(mn)] + [S[r][j] for j in range(mn)] for r in range(r_fp)]
        tiny = _verify_symplectic_distance_py_tiny(p, m, n, S, H_symp, k, d, pure_to, wid, max_ops=max_ops)
        if tiny is not None:
            dist_info = tiny
        else:
            res = _run_cpp_symplectic(
                p, m, n, S, k, d, pure_to, aut_perms,
                threads=threads, max_ops=max_ops, max_table=max_table,
            )
            if not res["ok"]:
                raise ValueError(f"{wid}: exact C++17 symplectic verifier rejected d={d}: {res['raw']}")
            dist_info = {"algo": res["toks"].get("algo", "cpp"), "ops": int(res["toks"].get("ops", "0"))}

        return {"id": wid, "kind": kind, "q": q, "n": n, "k": k, "d": d, "pure_to": pure_to, "mode": mode, "family": family, **dist_info}

    # -----------------------------------------------------------------------
    # 2. hermitian_so_fq2
    # -----------------------------------------------------------------------
    if kind == "hermitian_so_fq2":
        if family not in {"fq2_hermitian", "fq_linear_stabilizer", "additive_stabilizer"}:
            raise ValueError(f"{wid}: hermitian_so_fq2 cannot claim family={family!r}")
        if (n - k) % 2 != 0:
            raise ValueError(f"{wid}: hermitian_so_fq2 requires n - k even, got n={n}, k={k}")
        if set(payload.keys()) != {"mod_poly", "H"}:
            raise ValueError(f"{wid}: hermitian_so_fq2 payload requires exact keys ['H', 'mod_poly']")
        mp_raw = payload["mod_poly"]
        if not isinstance(mp_raw, list) or len(mp_raw) != 2 * m + 1:
            raise ValueError(f"{wid}: mod_poly must have degree 2m={2*m}")
        mp = [_require_int(x, f"{wid}.mod_poly[{i}]") for i, x in enumerate(mp_raw)]
        ff = get_field(p, mp)
        if ff.order != q * q:
            raise ValueError(f"{wid}: field order {ff.order} != q^2={q*q}")
        r = (n - k) // 2
        H = _validate_matrix(
            payload["H"], "H",
            expected_cols=n, mod_bound=ff.order, allow_empty=(r == 0), ctx=wid,
        )
        if len(H) != r:
            raise ValueError(f"{wid}: len(H)={len(H)} != r=(n-k)//2={r}")
        H_rref, H_pivs = ff.rref(H, n)
        if len(H_pivs) != r:
            raise ValueError(f"{wid}: rank(H)={len(H_pivs)} != r={r}")
        for a in range(r):
            for b in range(a, r):
                if ff.hdot(H[a], H[b]) != 0:
                    raise ValueError(f"{wid}: Hermitian self-orthogonality H*H^* failed at ({a},{b})")

        H_conj = [[ff.conj_t[x] for x in row] for row in H]
        Hc_rref, Hc_pivs = ff.rref(H_conj, n)
        auts = _parse_automorphisms(raw_auts, n, ff.order, wid)
        _verify_linear_automorphisms(ff, n, H_conj, Hc_rref, Hc_pivs, H, H_rref, H_pivs, k, auts, wid)

        dist_info = _verify_linear_distance(
            ff, n, H_conj, H, k, d, pure_to, auts, wid,
            threads=threads, max_ops=max_ops, max_table=max_table,
        )
        return {"id": wid, "kind": kind, "q": q, "n": n, "k": k, "d": d, "pure_to": pure_to, "mode": mode, "family": family, **dist_info}

    # -----------------------------------------------------------------------
    # 3. css_fp
    # -----------------------------------------------------------------------
    if kind == "css_fp":
        if family not in {"css", "fq_linear_stabilizer", "additive_stabilizer"}:
            raise ValueError(f"{wid}: css_fp cannot claim family={family!r}")
        if set(payload.keys()) != {"mod_poly", "H_X", "H_Z"}:
            raise ValueError(f"{wid}: css_fp payload requires exact keys ['H_X', 'H_Z', 'mod_poly']")
        mp_raw = payload["mod_poly"]
        if m == 1:
            if mp_raw is not None:
                raise ValueError(f"{wid}: css_fp with m=1 requires mod_poly=null")
            ff = get_field(p, None)
        else:
            if not isinstance(mp_raw, list) or len(mp_raw) != m + 1:
                raise ValueError(f"{wid}: css_fp with m={m} requires mod_poly of length {m+1}")
            mp = [_require_int(x, f"{wid}.mod_poly[{i}]") for i, x in enumerate(mp_raw)]
            ff = get_field(p, mp)
        H_X = _validate_matrix(payload["H_X"], "H_X", expected_cols=n, mod_bound=ff.order, allow_empty=True, ctx=wid)
        H_Z = _validate_matrix(payload["H_Z"], "H_Z", expected_cols=n, mod_bound=ff.order, allow_empty=True, ctx=wid)
        r_x, r_z = len(H_X), len(H_Z)
        if r_x + r_z != n - k:
            raise ValueError(f"{wid}: r_x+r_z={r_x+r_z} != n-k={n-k}")
        HX_rref, HX_pivs = ff.rref(H_X, n)
        HZ_rref, HZ_pivs = ff.rref(H_Z, n)
        if len(HX_pivs) != r_x:
            raise ValueError(f"{wid}: rank(H_X)={len(HX_pivs)} != {r_x}")
        if len(HZ_pivs) != r_z:
            raise ValueError(f"{wid}: rank(H_Z)={len(HZ_pivs)} != {r_z}")
        for a in range(r_x):
            for b in range(r_z):
                if ff.edot(H_X[a], H_Z[b]) != 0:
                    raise ValueError(f"{wid}: CSS orthogonality H_X * H_Z^T failed at ({a},{b})")

        auts = _parse_automorphisms(raw_auts, n, ff.order, wid)
        _verify_linear_automorphisms(ff, n, H_Z, HZ_rref, HZ_pivs, H_X, HX_rref, HX_pivs, k, auts, f"{wid}[X]")
        if H_X != H_Z:
            _verify_linear_automorphisms(ff, n, H_X, HX_rref, HX_pivs, H_Z, HZ_rref, HZ_pivs, k, auts, f"{wid}[Z]")

        info_x = _verify_linear_distance(
            ff, n, H_Z, H_X, k, d, pure_to, auts, f"{wid}[X]",
            threads=threads, max_ops=max_ops, max_table=max_table,
        )
        if H_X == H_Z:
            info_z = {"algo": "symmetric_skip", "ops": 0}
        else:
            info_z = _verify_linear_distance(
                ff, n, H_X, H_Z, k, d, pure_to, auts, f"{wid}[Z]",
                threads=threads, max_ops=max_ops, max_table=max_table,
            )

        return {
            "id": wid, "kind": kind, "q": q, "n": n, "k": k, "d": d,
            "pure_to": pure_to, "mode": mode, "family": family,
            "algo": f"{info_x['algo']}/{info_z['algo']}",
            "ops": info_x["ops"] + info_z["ops"],
        }

    # -----------------------------------------------------------------------
    # 4. construction_x_nested (Exact Component Theorem Verification)
    # -----------------------------------------------------------------------
    base_kind = payload.get("base_kind")
    if base_kind not in ("hermitian_so_fq2", "css_fp"):
        raise ValueError(f"{wid}: construction_x_nested base_kind must be 'hermitian_so_fq2' or 'css_fp'")
    aux = payload.get("aux")
    if not isinstance(aux, dict):
        raise ValueError(f"{wid}: construction_x_nested payload.aux must be an object")
    aux_type = aux.get("type")
    if aux_type not in ("trivial_I_e", "explicit"):
        raise ValueError(f"{wid}: invalid aux.type={aux_type!r}")
    e = _require_int(aux.get("e"), f"{wid}.aux.e")
    n_base = _require_int(payload.get("n_base"), f"{wid}.payload.n_base")
    if e < 1 or n_base < 1 or n_base > _MAX_N:
        raise ValueError(f"{wid}: invalid (n_base={n_base}, e={e})")

    if base_kind == "hermitian_so_fq2":
        if family not in {"fq2_hermitian", "fq_linear_stabilizer", "additive_stabilizer"}:
            raise ValueError(f"{wid}: Hermitian CX cannot claim family={family!r}")
        expected_pl_keys = {"base_kind", "n_base", "mod_poly", "H_0", "U", "d_1", "d_2", "aux"}
        if set(payload.keys()) != expected_pl_keys:
            raise ValueError(f"{wid}: Hermitian CX payload exact keys {sorted(expected_pl_keys)} required")
        mp_raw = payload["mod_poly"]
        if not isinstance(mp_raw, list) or len(mp_raw) != 2 * m + 1:
            raise ValueError(f"{wid}: Hermitian CX mod_poly must have degree 2m={2*m}")
        mp = [_require_int(x, f"{wid}.mod_poly[{i}]") for i, x in enumerate(mp_raw)]
        ff = get_field(p, mp)
        if ff.order != q * q:
            raise ValueError(f"{wid}: field order mismatch")
        H_0 = _validate_matrix(payload["H_0"], "H_0", expected_cols=n_base, mod_bound=ff.order, allow_empty=True, ctx=wid)
        U = _validate_matrix(payload["U"], "U", expected_cols=n_base, mod_bound=ff.order, allow_empty=False, ctx=wid)
        r_0 = len(H_0)
        if len(U) != e:
            raise ValueError(f"{wid}: len(U)={len(U)} != e={e}")
        H_all = H_0 + U
        r_all = r_0 + e
        H0_rref, H0_pivs = ff.rref(H_0, n_base)
        Hall_rref, Hall_pivs = ff.rref(H_all, n_base)
        if len(H0_pivs) != r_0:
            raise ValueError(f"{wid}: rank(H_0)={len(H0_pivs)} != r_0={r_0}")
        if len(Hall_pivs) != r_all:
            raise ValueError(f"{wid}: rank([H_0; U])={len(Hall_pivs)} != {r_all}")
        for a in range(r_0):
            for b in range(a, r_0):
                if ff.hdot(H_0[a], H_0[b]) != 0:
                    raise ValueError(f"{wid}: H_0 not Hermitian self-orthogonal at ({a},{b})")
        for a in range(e):
            for b in range(r_0):
                if ff.hdot(U[a], H_0[b]) != 0:
                    raise ValueError(f"{wid}: U not Hermitian-orthogonal to H_0 at ({a},{b})")
        G_U = [[ff.hdot(U[i], U[j]) for j in range(e)] for i in range(e)]
        # Verify non-degenerate quotient Gram and existence of explicit congruence P_U G_U P_U^* == -I_e
        ff.herm_congruence(G_U, ff.neg_t[1])

        d_1 = _require_int(payload["d_1"], f"{wid}.d_1")
        d_2 = _require_int(payload["d_2"], f"{wid}.d_2")
        if d_1 < 1 or d_2 < d_1 or d_2 > n_base + 1:
            raise ValueError(f"{wid}: invalid (d_1={d_1}, d_2={d_2})")

        if aux_type == "trivial_I_e":
            if set(aux.keys()) != {"type", "e"}:
                raise ValueError(f"{wid}.aux: trivial_I_e requires exact keys ['e', 'type']")
            n_a = e
            d_a = 1
            if n != n_base + e or k != n_base - 2 * r_0 - e:
                raise ValueError(f"{wid}: trivial_I_e params mismatch (expected n={n_base+e}, k={n_base-2*r_0-e})")
            d_bound = min(d_2, d_1 + 1)
            if d > d_bound:
                raise ValueError(f"{wid}: claimed d={d} > min(d_2={d_2}, d_1+1={d_1+1})")
            # Pure orthonormal completion guarantees pure_to == d
        else:
            if set(aux.keys()) != {"type", "e", "n_a", "d_a", "S_a", "L_a"}:
                raise ValueError(f"{wid}.aux: explicit Hermitian aux requires exact keys ['L_a', 'S_a', 'd_a', 'e', 'n_a', 'type']")
            n_a = _require_int(aux["n_a"], f"{wid}.aux.n_a")
            d_a = _require_int(aux["d_a"], f"{wid}.aux.d_a")
            if n != n_base + n_a or k != n_base - 2 * r_0 - e:
                raise ValueError(f"{wid}: explicit CX params mismatch (expected n={n_base+n_a}, k={n_base-2*r_0-e})")
            if n_a < e or (n_a - e) % 2 != 0 or d_a < 1 or d_a > _quantum_singleton(n_a, e):
                raise ValueError(f"{wid}: invalid aux [[{n_a},{e},{d_a}]]")
            m_a = (n_a - e) // 2
            S_a = _validate_matrix(aux["S_a"], "S_a", expected_cols=n_a, mod_bound=ff.order, allow_empty=(m_a == 0), ctx=wid)
            L_a = _validate_matrix(aux["L_a"], "L_a", expected_cols=n_a, mod_bound=ff.order, allow_empty=False, ctx=wid)
            if len(S_a) != m_a or len(L_a) != e:
                raise ValueError(f"{wid}: aux matrix row count mismatch")
            if ff.rank(S_a, n_a) != m_a or ff.rank(S_a + L_a, n_a) != m_a + e:
                raise ValueError(f"{wid}: aux [S_a; L_a] rank deficiency")
            for a in range(m_a):
                for b in range(a, m_a):
                    if ff.hdot(S_a[a], S_a[b]) != 0:
                        raise ValueError(f"{wid}: aux S_a not Hermitian SO")
            for a in range(e):
                for b in range(m_a):
                    if ff.hdot(L_a[a], S_a[b]) != 0:
                        raise ValueError(f"{wid}: aux L_a not orthogonal to S_a")
            G_L = [[ff.hdot(L_a[i], L_a[j]) for j in range(e)] for i in range(e)]
            ff.herm_congruence(G_L, 1)
            # Independently verify pure distance d(S_a^{perp_H}) >= d_a
            Sa_conj = [[ff.conj_t[x] for x in row] for row in S_a]
            _verify_linear_distance(
                ff, n_a, Sa_conj, S_a, 0, d_a, d_a, [], f"{wid}[aux]",
                threads=threads, max_ops=max_ops, max_table=max_table,
            )
            d_bound = min(d_2, d_1 + d_a)
            if d > d_bound:
                raise ValueError(f"{wid}: claimed d={d} > min(d_2={d_2}, d_1+d_a={d_1+d_a})")
            if pure_to > min(d, d_a):
                raise ValueError(f"{wid}: claimed pure_to={pure_to} > min(d={d}, d_a={d_a})")

        # Independently verify d(H_0^{perp_H}) >= d_1 and d([H_0; U]^{perp_H}) >= d_2
        auts_base = _parse_automorphisms(raw_auts, n_base, ff.order, wid)
        H0_conj = [[ff.conj_t[x] for x in row] for row in H_0]
        Hall_conj = [[ff.conj_t[x] for x in row] for row in H_all]
        H0c_rref, H0c_pivs = ff.rref(H0_conj, n_base)
        Hallc_rref, Hallc_pivs = ff.rref(Hall_conj, n_base)
        # Only pass automorphisms that preserve each respective component
        auts_c1 = [
            (pm, sc) for pm, sc in auts_base
            if all(ff.in_rowspace(H0c_rref, H0c_pivs, [ff.mul_t[row[pm[j]]][sc[j]] for j in range(n_base)]) for row in H0_conj)
        ]
        auts_c2 = [
            (pm, sc) for pm, sc in auts_base
            if all(ff.in_rowspace(Hallc_rref, Hallc_pivs, [ff.mul_t[row[pm[j]]][sc[j]] for j in range(n_base)]) for row in Hall_conj)
        ]
        if len(auts_c1) != len(auts_base) or len(auts_c2) != len(auts_base):
            raise ValueError(f"{wid}: every supplied automorphism must preserve both C_1 and C_2")

        i1 = _verify_linear_distance(
            ff, n_base, H0_conj, [], 0, d_1, d_1, auts_c1, f"{wid}[C1]",
            threads=threads, max_ops=max_ops, max_table=max_table,
        )
        i2 = _verify_linear_distance(
            ff, n_base, Hall_conj, [], 0, d_2, d_2, auts_c2, f"{wid}[C2]",
            threads=threads, max_ops=max_ops, max_table=max_table,
        )
        return {
            "id": wid, "kind": kind, "q": q, "n": n, "k": k, "d": d,
            "pure_to": pure_to, "mode": mode, "family": family,
            "algo": f"cx:{i1['algo']}+{i2['algo']}",
            "ops": i1["ops"] + i2["ops"],
        }

    # CSS Construction X
    if family not in {"css", "fq_linear_stabilizer", "additive_stabilizer"}:
        raise ValueError(f"{wid}: CSS CX cannot claim family={family!r}")
    expected_pl_keys = {"base_kind", "n_base", "mod_poly", "H_X0", "U_X", "H_Z0", "U_Z", "d_X1", "d_X2", "d_Z1", "d_Z2", "aux"}
    if set(payload.keys()) != expected_pl_keys:
        raise ValueError(f"{wid}: CSS CX payload exact keys {sorted(expected_pl_keys)} required")
    mp_raw = payload["mod_poly"]
    if m == 1:
        if mp_raw is not None:
            raise ValueError(f"{wid}: CSS CX with m=1 requires mod_poly=null")
        ff = get_field(p, None)
    else:
        if not isinstance(mp_raw, list) or len(mp_raw) != m + 1:
            raise ValueError(f"{wid}: CSS CX with m={m} requires mod_poly of length {m+1}")
        ff = get_field(p, [_require_int(x, f"{wid}.mod_poly[{i}]") for i, x in enumerate(mp_raw)])

    H_X0 = _validate_matrix(payload["H_X0"], "H_X0", expected_cols=n_base, mod_bound=ff.order, allow_empty=True, ctx=wid)
    U_X = _validate_matrix(payload["U_X"], "U_X", expected_cols=n_base, mod_bound=ff.order, allow_empty=False, ctx=wid)
    H_Z0 = _validate_matrix(payload["H_Z0"], "H_Z0", expected_cols=n_base, mod_bound=ff.order, allow_empty=True, ctx=wid)
    U_Z = _validate_matrix(payload["U_Z"], "U_Z", expected_cols=n_base, mod_bound=ff.order, allow_empty=False, ctx=wid)
    if len(U_X) != e or len(U_Z) != e:
        raise ValueError(f"{wid}: CSS CX len(U_X) and len(U_Z) must equal e={e}")
    rx0, rz0 = len(H_X0), len(H_Z0)
    if ff.rank(H_X0, n_base) != rx0 or ff.rank(H_X0 + U_X, n_base) != rx0 + e:
        raise ValueError(f"{wid}: CSS CX X-matrix rank deficiency")
    if ff.rank(H_Z0, n_base) != rz0 or ff.rank(H_Z0 + U_Z, n_base) != rz0 + e:
        raise ValueError(f"{wid}: CSS CX Z-matrix rank deficiency")
    for row_x in H_X0:
        for row_z in H_Z0 + U_Z:
            if ff.edot(row_x, row_z) != 0:
                raise ValueError(f"{wid}: CSS CX H_X0 not orthogonal to [H_Z0; U_Z]")
    for row_x in U_X:
        for row_z in H_Z0:
            if ff.edot(row_x, row_z) != 0:
                raise ValueError(f"{wid}: CSS CX U_X not orthogonal to H_Z0")
    G_U = [[ff.edot(U_X[i], U_Z[j]) for j in range(e)] for i in range(e)]
    ff.mat_inv(G_U)  # proves G_U is invertible

    d_X1 = _require_int(payload["d_X1"], f"{wid}.d_X1")
    d_X2 = _require_int(payload["d_X2"], f"{wid}.d_X2")
    d_Z1 = _require_int(payload["d_Z1"], f"{wid}.d_Z1")
    d_Z2 = _require_int(payload["d_Z2"], f"{wid}.d_Z2")
    if d_X1 < 1 or d_X2 < d_X1 or d_Z1 < 1 or d_Z2 < d_Z1:
        raise ValueError(f"{wid}: invalid CSS CX component distances")

    if aux_type == "trivial_I_e":
        if set(aux.keys()) != {"type", "e"}:
            raise ValueError(f"{wid}.aux: trivial_I_e requires exact keys ['e', 'type']")
        d_a = 1
        if n != n_base + e or k != n_base - rx0 - rz0 - e:
            raise ValueError(f"{wid}: CSS CX trivial_I_e params mismatch")
    else:
        req_aux = {"type", "e", "n_a", "d_a", "S_aX", "L_aX", "S_aZ", "L_aZ"}
        if set(aux.keys()) != req_aux:
            raise ValueError(f"{wid}.aux: explicit CSS aux requires exact keys {sorted(req_aux)}")
        n_a = _require_int(aux["n_a"], f"{wid}.aux.n_a")
        d_a = _require_int(aux["d_a"], f"{wid}.aux.d_a")
        if n != n_base + n_a or k != n_base - rx0 - rz0 - e:
            raise ValueError(f"{wid}: explicit CSS CX params mismatch")
        S_aX = _validate_matrix(aux["S_aX"], "S_aX", expected_cols=n_a, mod_bound=ff.order, allow_empty=True, ctx=wid)
        L_aX = _validate_matrix(aux["L_aX"], "L_aX", expected_cols=n_a, mod_bound=ff.order, allow_empty=False, ctx=wid)
        S_aZ = _validate_matrix(aux["S_aZ"], "S_aZ", expected_cols=n_a, mod_bound=ff.order, allow_empty=True, ctx=wid)
        L_aZ = _validate_matrix(aux["L_aZ"], "L_aZ", expected_cols=n_a, mod_bound=ff.order, allow_empty=False, ctx=wid)
        if len(L_aX) != e or len(L_aZ) != e or len(S_aX) + len(S_aZ) != n_a - e:
            raise ValueError(f"{wid}: CSS aux dims mismatch")
        if ff.rank(S_aX, n_a) != len(S_aX) or ff.rank(S_aX + L_aX, n_a) != len(S_aX) + e:
            raise ValueError(f"{wid}: CSS aux X rank deficiency")
        if ff.rank(S_aZ, n_a) != len(S_aZ) or ff.rank(S_aZ + L_aZ, n_a) != len(S_aZ) + e:
            raise ValueError(f"{wid}: CSS aux Z rank deficiency")
        for rx in S_aX:
            for rz in S_aZ + L_aZ:
                if ff.edot(rx, rz) != 0:
                    raise ValueError(f"{wid}: CSS aux S_aX not orthogonal to [S_aZ; L_aZ]")
        for rx in L_aX:
            for rz in S_aZ:
                if ff.edot(rx, rz) != 0:
                    raise ValueError(f"{wid}: CSS aux L_aX not orthogonal to S_aZ")
        ff.mat_inv([[ff.edot(L_aX[i], L_aZ[j]) for j in range(e)] for i in range(e)])
        _verify_linear_distance(ff, n_a, S_aZ, [], 0, d_a, d_a, [], f"{wid}[auxX]", threads=threads, max_ops=max_ops, max_table=max_table)
        _verify_linear_distance(ff, n_a, S_aX, [], 0, d_a, d_a, [], f"{wid}[auxZ]", threads=threads, max_ops=max_ops, max_table=max_table)
        if pure_to > min(d, d_a):
            raise ValueError(f"{wid}: claimed pure_to={pure_to} > min(d={d}, d_a={d_a})")

    d_bound = min(d_X2, d_X1 + d_a, d_Z2, d_Z1 + d_a)
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > CSS CX bound {d_bound}")

    # Parse and strictly validate automorphisms on ALL four CSS CX component codes!
    auts_base = _parse_automorphisms(raw_auts, n_base, ff.order, wid)
    if auts_base:
        for comp_name, comp_mat in (
            ("X1", H_Z0),
            ("X2", H_Z0 + U_Z),
            ("Z1", H_X0),
            ("Z2", H_X0 + U_X),
        ):
            cr, cp = ff.rref(comp_mat, n_base)
            _verify_linear_automorphisms(ff, n_base, comp_mat, cr, cp, [], [], [], 0, auts_base, f"{wid}[{comp_name}]")

    ix1 = _verify_linear_distance(ff, n_base, H_Z0, [], 0, d_X1, d_X1, auts_base, f"{wid}[X1]", threads=threads, max_ops=max_ops, max_table=max_table)
    ix2 = _verify_linear_distance(ff, n_base, H_Z0 + U_Z, [], 0, d_X2, d_X2, auts_base, f"{wid}[X2]", threads=threads, max_ops=max_ops, max_table=max_table)
    iz1 = _verify_linear_distance(ff, n_base, H_X0, [], 0, d_Z1, d_Z1, auts_base, f"{wid}[Z1]", threads=threads, max_ops=max_ops, max_table=max_table)
    iz2 = _verify_linear_distance(ff, n_base, H_X0 + U_X, [], 0, d_Z2, d_Z2, auts_base, f"{wid}[Z2]", threads=threads, max_ops=max_ops, max_table=max_table)
    return {
        "id": wid, "kind": kind, "q": q, "n": n, "k": k, "d": d,
        "pure_to": pure_to, "mode": mode, "family": family,
        "algo": f"css_cx:{ix1['algo']}+{ix2['algo']}+{iz1['algo']}+{iz2['algo']}",
        "ops": ix1["ops"] + ix2["ops"] + iz1["ops"] + iz2["ops"],
    }
