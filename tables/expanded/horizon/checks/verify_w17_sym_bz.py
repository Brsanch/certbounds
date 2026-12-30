"""Exact lower certificate verification for w17 sym bz."""
from __future__ import annotations

import hashlib
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import threading
import time
from typing import Any
SCHEMA_NAME = "w17_sym_bz_v1"
WITNESS_KINDS: frozenset[str] = frozenset({
    "hermitian_2trans_symbz",
    "hermitian_2inf_symbz",
    "hermitian_orbit_bz",
    "hermitian_cx_orbit_bz",
    "hermitian_plotkin_double",
    "hermitian_plotkin_cx",
    "paley_graph_3proj",
    "constacyclic_shift_bound",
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
WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")
_VERIFIER_CPP_SRC = Path(__file__).resolve().parent / "w17_sym_bz_verifier.cpp"
_VERIFIER_METAL_H = Path(__file__).resolve().parent / "w17_sym_bz_metal.h"
_VERIFIER_METAL_MM = Path(__file__).resolve().parent / "w17_sym_bz_metal.mm"
_VERIFIER_METAL_SHADER = Path(__file__).resolve().parent / "w17_sym_bz_metal.metal"
_COMPILE_LOCK = threading.Lock()
_DEFAULT_THREADS = 2
_DEFAULT_MAX_OPS = 120_000_000_000_000
_DEFAULT_TIMEOUT_SEC = 14400
_MAX_TIMEOUT_SEC = 86400
_MAX_AUT_GROUP = 4096
_MAX_AUT_GROUP_V2 = 65536
_MAX_N = 128
_MAX_N_ALGEBRAIC = 256
_MAX_Q_FIELD = 256
_MAX_GRS_Q_FIELD = 1024
_MAX_VLW_NODES = 2048
_MAX_VLW_OPS = 256
_MAX_VLW_FROB_EXP = 64
_HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})
_ROOS_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "J"})
_VLW_CERT_KEYS: frozenset[str] = frozenset({"kind", "target_d", "tree"})


def _is_strict_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _require_int(v: Any, name: str) -> int:
    if not _is_strict_int(v):
        raise ValueError(f"{name}: expected strict integer, got {type(v).__name__}")
    return int(v)


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def _prime_power_factors(q: int) -> tuple[int, int]:
    if q < 2:
        raise ValueError(f"Not a prime power: q={q}")
    d = 2
    while d * d <= q:
        if q % d == 0:
            m = 0
            rem = q
            while rem % d == 0:
                rem //= d
                m += 1
            if rem != 1:
                raise ValueError(f"Not a prime power: q={q}")
            return d, m
        d += 1
    return q, 1


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _poly_trim(a: list[int]) -> list[int]:
    while a and a[-1] == 0:
        a.pop()
    return a


def _poly_mod(a: list[int], m: list[int], p: int) -> list[int]:
    r = _poly_trim([x % p for x in a])
    d = _poly_trim([x % p for x in m])
    if not d:
        raise ValueError("Polynomial division by zero")
    dm = len(d) - 1
    inv_lc = 1 if d[-1] == 1 else pow(d[-1], -1, p)
    while r and len(r) - 1 >= dm:
        c = (r[-1] * inv_lc) % p
        sh = len(r) - 1 - dm
        for i in range(dm + 1):
            r[sh + i] = (r[sh + i] - c * d[i]) % p
        _poly_trim(r)
    return r


def _poly_mul_mod(a: list[int], b: list[int], m: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = (out[i + j] + ai * bj) % p
    return _poly_mod(out, m, p)


def _poly_pow_mod(base: list[int], exp: int, m: list[int], p: int) -> list[int]:
    res = [1]
    b = _poly_mod(base, m, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _poly_mul_mod(res, b, m, p)
        e >>= 1
        if e > 0:
            b = _poly_mul_mod(b, b, m, p)
    return res


def _poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    x = _poly_trim([v % p for v in a])
    y = _poly_trim([v % p for v in b])
    while y:
        r = _poly_mod(x, y, p)
        x, y = y, r
    if x:
        inv_lc = pow(x[-1], -1, p)
        x = [(v * inv_lc) % p for v in x]
    return x


def is_irreducible_rabin(p: int, deg: int, poly: list[int]) -> bool:
    if not _is_prime(p) or deg < 1 or len(poly) != deg + 1 or poly[-1] != 1:
        return False
    if any(not _is_strict_int(v) or not (0 <= v < p) for v in poly):
        return False
    if deg == 1:
        return True
    x_poly = [0, 1]
    x_pow = x_poly
    for _ in range(deg):
        x_pow = _poly_pow_mod(x_pow, p, poly, p)
    diff = list(x_pow)
    while len(diff) < 2:
        diff.append(0)
    diff[1] = (diff[1] - 1) % p
    _poly_trim(diff)
    if diff:
        return False
    tmp = deg
    pfacs: list[int] = []
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            pfacs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        pfacs.append(tmp)
    for pf in pfacs:
        e = deg // pf
        xp = x_poly
        for _ in range(e):
            xp = _poly_pow_mod(xp, p, poly, p)
        while len(xp) < 2:
            xp.append(0)
        xp[1] = (xp[1] - 1) % p
        _poly_trim(xp)
        if _poly_gcd(poly, xp, p) != [1]:
            return False
    return True


def _check_deadline(deadline: float | None, context: str) -> None:
    if deadline is not None and time.monotonic() > deadline:
        raise TimeoutError(f"w17_sym_bz algebraic verification timed out ({context})")


class _ExactFQ2:
    """Pure-Python exact F_{q^2} table for independent Python pre-verification."""

    def __init__(self, p: int, m: int, mod_poly: list[int], *, deadline: float | None = None) -> None:
        _check_deadline(deadline, "fq2_init")
        if not _is_prime(p) or not (1 <= m <= 4):
            raise ValueError(f"Invalid field parameters (p={p}, m={m})")
        q = p ** m
        Q = q * q
        if Q > _MAX_Q_FIELD:
            raise ValueError(f"q^2={Q} exceeds max {_MAX_Q_FIELD}")
        deg = 2 * m
        if not is_irreducible_rabin(p, deg, mod_poly):
            raise ValueError(f"mod_poly {mod_poly} is not irreducible of deg {deg} over F_{p}")
        self.p = p
        self.m = m
        self.q = q
        self.Q = Q
        self.deg = deg
        pw = [p ** i for i in range(deg)]
        dec = [[(u // pw[i]) % p for i in range(deg)] for u in range(Q)]
        self.add = [[0] * Q for _ in range(Q)]
        self.sub = [[0] * Q for _ in range(Q)]
        self.mul = [[0] * Q for _ in range(Q)]
        for a in range(Q):
            _check_deadline(deadline, "fq2_tables")
            da = dec[a]
            for b in range(Q):
                db = dec[b]
                sa = 0
                sd = 0
                for i in range(deg):
                    sa += ((da[i] + db[i]) % p) * pw[i]
                    sd += ((da[i] - db[i]) % p) * pw[i]
                self.add[a][b] = sa
                self.sub[a][b] = sd
                pr = [0] * (2 * deg - 1)
                for i in range(deg):
                    if da[i]:
                        for j in range(deg):
                            if db[j]:
                                pr[i + j] = (pr[i + j] + da[i] * db[j]) % p
                for k_i in range(2 * deg - 2, deg - 1, -1):
                    c = pr[k_i]
                    if c:
                        sh = k_i - deg
                        for j in range(deg + 1):
                            pr[sh + j] = (pr[sh + j] - c * mod_poly[j]) % p
                sm = 0
                for i in range(deg):
                    sm += pr[i] * pw[i]
                self.mul[a][b] = sm
        self.inv = [0] * Q
        for a in range(1, Q):
            _check_deadline(deadline, "fq2_inv")
            for b in range(1, Q):
                if self.mul[a][b] == 1:
                    self.inv[a] = b
                    break
            if self.inv[a] == 0:
                raise ValueError(f"No inverse for {a} in F_{Q}")
        self.neg = [self.sub[0][a] for a in range(Q)]
        self.conj = [0] * Q
        for a in range(1, Q):
            r = 1
            base = a
            e = q
            while e > 0:
                if e & 1:
                    r = self.mul[r][base]
                base = self.mul[base][base]
                e >>= 1
            self.conj[a] = r
        self.frob: list[list[int]] = [[0] * Q for _ in range(deg)]
        for a in range(Q):
            self.frob[0][a] = a
            if a == 0:
                self.frob[1][a] = 0
            else:
                rp = 1
                bp = a
                ep = p
                while ep > 0:
                    if ep & 1:
                        rp = self.mul[rp][bp]
                    bp = self.mul[bp][bp]
                    ep >>= 1
                self.frob[1][a] = rp
        for e in range(2, deg):
            prev = self.frob[e - 1]
            f1 = self.frob[1]
            cur = self.frob[e]
            for a in range(Q):
                cur[a] = f1[prev[a]]
        if self.frob[m] != self.conj:
            raise ValueError("Internal Frobenius consistency check failed (frob[m] != conj)")

    def rref(
        self,
        mat: list[list[int]],
        col_order: list[int],
        *,
        deadline: float | None = None,
    ) -> tuple[list[list[int]], list[int]]:
        M = [list(row) for row in mat]
        rows = len(M)
        cols = len(col_order)
        pivs: list[int] = []
        r = 0
        for c in col_order:
            _check_deadline(deadline, "rref")
            if r >= rows:
                break
            piv = -1
            for i in range(r, rows):
                if M[i][c]:
                    piv = i
                    break
            if piv < 0:
                continue
            if piv != r:
                M[r], M[piv] = M[piv], M[r]
            ip = self.inv[M[r][c]]
            if ip != 1:
                mr = M[r]
                mul_ip = self.mul[ip]
                for j in range(cols):
                    mr[j] = mul_ip[mr[j]]
            mr = M[r]
            for i in range(rows):
                if i != r and M[i][c]:
                    mi = M[i]
                    mul_f = self.mul[mi[c]]
                    sub_t = self.sub
                    for j in range(cols):
                        if mr[j]:
                            mi[j] = sub_t[mi[j]][mul_f[mr[j]]]
            pivs.append(c)
            r += 1
        return M, pivs

    def in_rowspace(self, rref_mat: list[list[int]], pivs: list[int], vec: list[int]) -> bool:
        tmp = list(vec)
        cols = len(tmp)
        for i, pc in enumerate(pivs):
            fac = tmp[pc]
            if not fac:
                continue
            ri = rref_mat[i]
            mul_f = self.mul[fac]
            sub_t = self.sub
            for c in range(cols):
                if ri[c]:
                    tmp[c] = sub_t[tmp[c]][mul_f[ri[c]]]
        return all(v == 0 for v in tmp)

    def nullspace(self, mat: list[list[int]], n_cols: int) -> list[list[int]]:
        rref_m, pivs = self.rref(mat, list(range(n_cols)))
        piv_set = set(pivs)
        free_cols = [c for c in range(n_cols) if c not in piv_set]
        basis: list[list[int]] = []
        for fc in free_cols:
            vec = [0] * n_cols
            vec[fc] = 1
            for r_i, pc in enumerate(pivs):
                v = rref_m[r_i][fc]
                if v:
                    vec[pc] = self.sub[0][v]
            basis.append(vec)
        return basis

    def rank(self, mat: list[list[int]], n_cols: int, *, deadline: float | None = None) -> int:
        if not mat or n_cols <= 0:
            return 0
        _, pivs = self.rref(mat, list(range(n_cols)), deadline=deadline)
        return len(pivs)

    def hdot(self, u: list[int], v: list[int]) -> int:
        add_t, mul_t, conj_t = self.add, self.mul, self.conj
        acc = 0
        for a, b in zip(u, v):
            if a and b:
                acc = add_t[acc][mul_t[a][conj_t[b]]]
        return acc

    def mat_mul(
        self,
        A: list[list[int]],
        B: list[list[int]],
        *,
        deadline: float | None = None,
    ) -> list[list[int]]:
        if not A or not B:
            return []
        rows = len(A)
        inner = len(B)
        cols = len(B[0])
        add_t, mul_t = self.add, self.mul
        out = [[0] * cols for _ in range(rows)]
        for i in range(rows):
            _check_deadline(deadline, "mat_mul")
            ai = A[i]
            oi = out[i]
            for t in range(inner):
                ait = ai[t]
                if ait:
                    ma = mul_t[ait]
                    bt = B[t]
                    for j in range(cols):
                        if bt[j]:
                            oi[j] = add_t[oi[j]][ma[bt[j]]]
        return out

    def herm_congruence(
        self,
        G: list[list[int]],
        target_diag: int,
        *,
        deadline: float | None = None,
    ) -> list[list[int]]:
        """Construct invertible e x e matrix P over F_{q^2} with P G P^dagger == target_diag * I_e."""
        _check_deadline(deadline, "herm_congruence")
        e = len(G)
        if e == 0:
            return []
        if target_diag == 0 or self.conj[target_diag] != target_diag:
            raise ValueError(f"target_diag={target_diag} must lie in F_q^*")
        for i in range(e):
            if len(G[i]) != e:
                raise ValueError(f"Gram matrix row {i} length != {e}")
            for j in range(e):
                if G[i][j] != self.conj[G[j][i]]:
                    raise ValueError(f"Gram matrix not Hermitian at ({i},{j})")
        if self.rank(G, e, deadline=deadline) != e:
            raise ValueError("Hermitian Gram matrix is singular")

        norm_root: dict[int, int] = {}
        for x in range(1, self.Q):
            nu = self.mul[x][self.conj[x]]
            if nu not in norm_root:
                norm_root[nu] = x
        if target_diag not in norm_root:
            raise ValueError(f"No norm root found for target_diag={target_diag}")

        def _form(u: list[int], v: list[int]) -> int:
            acc2 = 0
            for i in range(e):
                ui = u[i]
                if not ui:
                    continue
                gi = G[i]
                gvi = 0
                for j in range(e):
                    if gi[j] and v[j]:
                        gvi = self.add[gvi][self.mul[gi[j]][self.conj[v[j]]]]
                if gvi:
                    acc2 = self.add[acc2][self.mul[ui][gvi]]
            return acc2

        def _scale_to_target(vec: list[int], cur_val: int) -> list[int]:
            ratio = self.mul[target_diag][self.inv[cur_val]]
            if ratio not in norm_root:
                raise ValueError(f"Norm root missing for ratio={ratio}")
            alpha = norm_root[ratio]
            return [self.mul[alpha][x] for x in vec]

        rem = [[1 if i == j else 0 for j in range(e)] for i in range(e)]
        P: list[list[int]] = []
        inv_tgt = self.inv[target_diag]
        for _ in range(e):
            _check_deadline(deadline, "herm_congruence")
            chosen: list[int] | None = None
            drop_idx = -1
            for idx, v in enumerate(rem):
                _check_deadline(deadline, "herm_congruence")
                fv = _form(v, v)
                if fv != 0:
                    chosen = _scale_to_target(v, fv)
                    drop_idx = idx
                    break
            if chosen is None:
                u = rem[0]
                for j0 in range(1, len(rem)):
                    _check_deadline(deadline, "herm_congruence")
                    if _form(u, rem[j0]) == 0:
                        continue
                    for a in range(1, self.Q):
                        _check_deadline(deadline, "herm_congruence")
                        cand = [self.add[self.mul[a][u[t]]][rem[j0][t]] for t in range(e)]
                        fc = _form(cand, cand)
                        if fc != 0:
                            chosen = _scale_to_target(cand, fc)
                            drop_idx = j0
                            break
                    if chosen is not None:
                        break
            if chosen is None or drop_idx < 0:
                raise ValueError("Failed to find anisotropic vector in non-degenerate Hermitian space")
            P.append(chosen)
            new_rem: list[list[int]] = []
            for j, v in enumerate(rem):
                _check_deadline(deadline, "herm_congruence")
                if j == drop_idx:
                    continue
                coeff = self.mul[_form(v, chosen)][inv_tgt]
                pv = [self.sub[v[t]][self.mul[coeff][chosen[t]]] for t in range(e)]
                new_rem.append(pv)
            rem = new_rem

        if len(P) != e or self.rank(P, e, deadline=deadline) != e:
            raise ValueError("Constructed Hermitian congruence matrix P is singular")
        P_star = [[self.conj[P[j][i]] for j in range(e)] for i in range(e)]
        prod = self.mat_mul(self.mat_mul(P, G, deadline=deadline), P_star, deadline=deadline)
        for i in range(e):
            for j in range(e):
                exp = target_diag if i == j else 0
                if prod[i][j] != exp:
                    raise ValueError(f"Hermitian congruence check failed at ({i},{j}): {prod[i][j]} != {exp}")
        return P


def _close_perm_group_strict(
    n: int,
    gens: list[list[int]],
    cap: int = _MAX_AUT_GROUP,
    *,
    deadline: float | None = None,
) -> list[tuple[int, ...]]:
    """Strictly close permutation subgroup <gens> <= Sym(n); raise ValueError if > cap."""
    _check_deadline(deadline, "close_perm_group")
    ident = tuple(range(n))
    elems: list[tuple[int, ...]] = [ident]
    seen: set[tuple[int, ...]] = {ident}
    if not gens:
        return elems
    idx = 0
    steps = 0
    while idx < len(elems):
        cur = elems[idx]
        idx += 1
        for g in gens:
            steps += 1
            if (steps & 255) == 0:
                _check_deadline(deadline, "close_perm_group")
            prod = tuple(g[cur[i]] for i in range(n))
            if prod not in seen:
                if len(elems) >= cap:
                    raise ValueError(f"Covering automorphism group exceeds strict cap {cap}")
                seen.add(prod)
                elems.append(prod)
    _check_deadline(deadline, "close_perm_group")
    return elems


def compute_w_orbit_exact(m_max: int, denom: int, d_target: int, div: int, k_dual: int) -> int:
    """Exact integer orbit-covered multi-info-set pigeonhole bound."""
    if d_target <= 1:
        return 0
    t_max = ((d_target - 1) // div) * div
    w_max = (m_max * t_max) // denom
    return min(w_max, k_dual)


def compute_w_var_exact(n: int, d_target: int, div: int) -> int:
    """Exact integer 2-transitive variance bound (zero floats)."""
    w_var = 0
    nm1 = n - 1
    for t in range(1, d_target):
        if div > 1 and (t % div) != 0:
            continue
        rhs = t * (n - t)
        best_a = 0
        a = 0
        while 2 * a <= t:
            diff = t - 2 * a
            if nm1 * diff * diff >= rhs:
                best_a = a
            a += 1
        if best_a > w_var:
            w_var = best_a
    return w_var


def compute_w_pigeonhole_exact(d_target: int, div: int) -> int:
    """Exact integer pigeonhole bound for two disjoint complementary info sets."""
    if d_target <= 1:
        return 0
    t_max = ((d_target - 1) // div) * div
    return t_max // 2


class _ExactFQ2Compact:
    """Compact pure-Python exact F_{q^2} arithmetic (no Q x Q tables; supports Q <= 1024)."""

    def __init__(self, p: int, m: int, mod_poly: list[int]) -> None:
        if not _is_prime(p) or not (1 <= m <= 5):
            raise ValueError(f"Invalid compact field parameters (p={p}, m={m})")
        q = p ** m
        Q = q * q
        if Q > _MAX_GRS_Q_FIELD:
            raise ValueError(f"q^2={Q} exceeds compact field cap {_MAX_GRS_Q_FIELD}")
        deg = 2 * m
        if not is_irreducible_rabin(p, deg, mod_poly):
            raise ValueError(f"mod_poly {mod_poly} is not irreducible of deg {deg} over F_{p}")
        self.p = p
        self.m = m
        self.q = q
        self.Q = Q
        self.deg = deg
        self.mod_poly = list(mod_poly)
        self.pw = [p ** i for i in range(deg)]
        self.dec = [[(u // self.pw[i]) % p for i in range(deg)] for u in range(Q)]

    def add(self, a: int, b: int) -> int:
        if a == 0:
            return b
        if b == 0:
            return a
        da = self.dec[a]
        db = self.dec[b]
        p = self.p
        pw = self.pw
        s = 0
        for i in range(self.deg):
            s += ((da[i] + db[i]) % p) * pw[i]
        return s

    def mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        if a == 1:
            return b
        if b == 1:
            return a
        da = self.dec[a]
        db = self.dec[b]
        p = self.p
        deg = self.deg
        pr = [0] * (2 * deg - 1)
        for i in range(deg):
            ai = da[i]
            if ai:
                for j in range(deg):
                    bj = db[j]
                    if bj:
                        pr[i + j] = (pr[i + j] + ai * bj) % p
        mp = self.mod_poly
        for k_i in range(2 * deg - 2, deg - 1, -1):
            c = pr[k_i]
            if c:
                sh = k_i - deg
                for j in range(deg + 1):
                    pr[sh + j] = (pr[sh + j] - c * mp[j]) % p
        pw = self.pw
        s = 0
        for i in range(deg):
            s += pr[i] * pw[i]
        return s

    def pow(self, a: int, exp: int) -> int:
        if exp == 0:
            return 1
        if a == 0:
            return 0
        res = 1
        base = a
        e = exp
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def conj(self, a: int) -> int:
        return self.pow(a, self.q)


def _cyclotomic_coset(rep: int, modulus: int, mult: int) -> frozenset[int]:
    c: set[int] = set()
    cur = rep % modulus
    while cur not in c:
        c.add(cur)
        cur = (cur * mult) % modulus
    return frozenset(c)


def _validate_constacyclic_zeros(
    raw: Any,
    name: str,
    *,
    modulus: int,
    mult: int,
    step: int,
    allow_empty: bool = False,
) -> set[int]:
    if not isinstance(raw, list):
        raise ValueError(f"{name}: must be a list of integers")
    if not raw and not allow_empty:
        raise ValueError(f"{name}: must be non-empty")
    rem = 1 % step
    zset: set[int] = set()
    for idx, val in enumerate(raw):
        z = _require_int(val, f"{name}[{idx}]")
        if not (0 <= z < modulus):
            raise ValueError(f"{name}[{idx}]={z} out of [0, {modulus})")
        if z % step != rem:
            raise ValueError(f"{name}[{idx}]={z} violates z % {step} == {rem}")
        if z in zset:
            raise ValueError(f"{name}: duplicate exponent {z}")
        zset.add(z)
    for z in sorted(zset):
        mate = (z * mult) % modulus
        if mate not in zset:
            raise ValueError(f"{name}: not closed under *{mult} mod {modulus}: {z} -> {mate}")
    return zset


def _verify_ht_roos_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int = 1,
    deadline: float | None = None,
) -> int:
    _check_deadline(deadline, name)
    if not isinstance(cert, dict):
        raise ValueError(f"{name}: certificate must be an object")
    if not zeros:
        raise ValueError(f"{name}: empty defining set cannot certify d >= 2")
    keys = set(cert.keys())
    if keys != _HT_CERT_KEYS and keys != _ROOS_CERT_KEYS:
        raise ValueError(f"{name}: invalid HT/Roos cert keys {sorted(keys)}")
    n_mod = step * n_len
    rem = 1 % step
    z0 = _require_int(cert["z0"], f"{name}.z0")
    c1 = _require_int(cert["c1"], f"{name}.c1")
    c2 = _require_int(cert["c2"], f"{name}.c2")
    delta = _require_int(cert["delta"], f"{name}.delta")
    if not (0 <= z0 < n_mod) or z0 % step != rem:
        raise ValueError(f"{name}.z0={z0} invalid for step={step}, n_mod={n_mod}")
    if not (1 <= c1 < n_len) or math.gcd(c1, n_len) != 1:
        raise ValueError(f"{name}.c1={c1} invalid for n={n_len}")
    if not (1 <= c2 < n_len) or math.gcd(c2, n_len) != 1:
        raise ValueError(f"{name}.c2={c2} invalid for n={n_len}")
    if delta < 2:
        raise ValueError(f"{name}.delta={delta} < 2")

    if keys == _HT_CERT_KEYS:
        s = _require_int(cert["s"], f"{name}.s")
        if s < 0:
            raise ValueError(f"{name}.s={s} < 0")
        bound = delta + s
        if bound > n_len or bound > len(zeros) + 1:
            raise ValueError(f"{name}: HT bound {bound} exceeds cap min({n_len}, {len(zeros) + 1})")
        j_list = list(range(s + 1))
    else:
        raw_j = cert["J"]
        if not isinstance(raw_j, list) or len(raw_j) < 2:
            raise ValueError(f"{name}.J must be a list of >= 2 integers")
        j_list = [_require_int(v, f"{name}.J[{i}]") for i, v in enumerate(raw_j)]
        if j_list[0] != 0 or any(j_list[i] <= j_list[i - 1] for i in range(1, len(j_list))):
            raise ValueError(f"{name}.J must be strictly increasing starting at 0")
        if j_list[-1] >= n_len:
            raise ValueError(f"{name}.J[-1]={j_list[-1]} >= n={n_len}")
        gaps = (j_list[-1] + 1) - len(j_list)
        if gaps > delta - 2:
            raise ValueError(f"{name}: Roos gap count {gaps} > delta - 2 = {delta - 2}")
        bound = delta + len(j_list) - 1
        if bound > n_len or bound > len(zeros) + 1:
            raise ValueError(f"{name}: Roos bound {bound} exceeds cap min({n_len}, {len(zeros) + 1})")

    for j in j_list:
        _check_deadline(deadline, name)
        base_j = (z0 + j * c2 * step) % n_mod
        for i in range(delta - 1):
            idx = (base_j + i * c1 * step) % n_mod
            if idx not in zeros:
                raise ValueError(f"{name}: missing root {idx} at (i={i}, j={j})")
    return bound


def _verify_vlw_shift_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    mult: int,
    p: int,
    step: int = 1,
    deadline: float | None = None,
) -> tuple[int, int, int]:
    """Verify a van Lint-Wilson (1986) cyclotomic-branching shift+Frobenius+AP-seed tree.

    Returns (target_d, nodes_seen, max_depth).
    """
    _check_deadline(deadline, f"{name}.vlw")
    if not isinstance(cert, dict) or set(cert.keys()) != _VLW_CERT_KEYS or cert.get("kind") != "vlw":
        raise ValueError(f"{name}: malformed vLW certificate")
    target_d = _require_int(cert["target_d"], f"{name}.target_d")
    if target_d < 2 or target_d > n_len or target_d > len(zeros) + 1:
        raise ValueError(f"{name}: target_d={target_d} out of range [2, min({n_len}, {len(zeros) + 1})]")
    n_mod = step * n_len
    rem = 1 % step
    if math.gcd(p, n_mod) != 1:
        raise ValueError(f"{name}: characteristic p={p} not coprime to r*n={n_mod}")
    nodes_seen = [0]
    max_depth = [0]

    def check_node(node: Any, z_in: frozenset[int], z_out: frozenset[int], depth: int) -> None:
        _check_deadline(deadline, f"{name}.vlw")
        nodes_seen[0] += 1
        if nodes_seen[0] > _MAX_VLW_NODES:
            raise ValueError(f"{name}: vLW tree exceeds max node cap {_MAX_VLW_NODES}")
        if depth > 64:
            raise ValueError(f"{name}: vLW tree exceeds max depth 64")
        if depth > max_depth[0]:
            max_depth[0] = depth
        if not isinstance(node, dict) or "t" not in node:
            raise ValueError(f"{name}: malformed vLW node")
        t = node["t"]
        if t == "full":
            if set(node.keys()) != {"t"}:
                raise ValueError(f"{name}: invalid 'full' leaf keys {sorted(node.keys())}")
            if len(z_in) != n_len:
                raise ValueError(f"{name}: 'full' leaf requires |Z_in| == {n_len}, got {len(z_in)}")
            return
        if t == "ht":
            if set(node.keys()) != {"t", "cert"}:
                raise ValueError(f"{name}: invalid 'ht' leaf keys {sorted(node.keys())}")
            bd = _verify_ht_roos_cert(node["cert"], f"{name}.ht", zeros=set(z_in), n_len=n_len, step=step, deadline=deadline)
            if bd < target_d:
                raise ValueError(f"{name}: 'ht' leaf bound {bd} < target_d={target_d}")
            return
        if t == "chain":
            nkeys = set(node.keys())
            if nkeys != {"t", "ops"} and nkeys != {"t", "init_ap", "ops"}:
                raise ValueError(f"{name}: invalid 'chain' leaf keys {sorted(nkeys)}")
            A: set[int] = set()
            if "init_ap" in node:
                ap = node["init_ap"]
                if not isinstance(ap, dict) or set(ap.keys()) != {"z0", "c1", "length"}:
                    raise ValueError(f"{name}.init_ap: requires exact keys ['c1', 'length', 'z0']")
                ap_z0 = _require_int(ap["z0"], f"{name}.init_ap.z0")
                ap_c1 = _require_int(ap["c1"], f"{name}.init_ap.c1")
                ap_len = _require_int(ap["length"], f"{name}.init_ap.length")
                if not (0 <= ap_z0 < n_mod) or ap_z0 % step != rem:
                    raise ValueError(f"{name}.init_ap.z0={ap_z0} invalid")
                if not (1 <= ap_c1 < n_len) or math.gcd(ap_c1, n_len) != 1:
                    raise ValueError(f"{name}.init_ap.c1={ap_c1} invalid")
                if not (1 <= ap_len < n_len):
                    raise ValueError(f"{name}.init_ap.length={ap_len} out of [1, {n_len})")
                A = {(ap_z0 + i * ap_c1 * step) % n_mod for i in range(ap_len)}
                if len(A) != ap_len or not (A <= z_in):
                    raise ValueError(f"{name}.init_ap: AP of length {ap_len} not contained in Z_in")
            raw_ops = node["ops"]
            if not isinstance(raw_ops, list) or len(raw_ops) > _MAX_VLW_OPS:
                raise ValueError(f"{name}.ops: must be a list of length <= {_MAX_VLW_OPS}")
            for step_idx, raw_op in enumerate(raw_ops):
                _check_deadline(deadline, f"{name}.vlw")
                if not isinstance(raw_op, list) or len(raw_op) != 3:
                    raise ValueError(f"{name}.ops[{step_idx}]: expected [frob_exp, s, b]")
                frob_exp = _require_int(raw_op[0], f"{name}.ops[{step_idx}][0]")
                s = _require_int(raw_op[1], f"{name}.ops[{step_idx}][1]")
                b = _require_int(raw_op[2], f"{name}.ops[{step_idx}][2]")
                if not (0 <= frob_exp < _MAX_VLW_FROB_EXP):
                    raise ValueError(f"{name}.ops[{step_idx}]: frob_exp={frob_exp} out of range")
                if not (0 <= s < n_len):
                    raise ValueError(f"{name}.ops[{step_idx}]: shift s={s} out of [0, {n_len})")
                if not (0 <= b < n_mod) or b % step != rem:
                    raise ValueError(f"{name}.ops[{step_idx}]: extension b={b} invalid")
                p_pow = pow(p, frob_exp, n_mod)
                delta_shift = (rem - p_pow * rem + s * step) % n_mod
                shifted = {(p_pow * a + delta_shift) % n_mod for a in A}
                if len(shifted) != len(A):
                    raise ValueError(f"{name}.ops[{step_idx}]: affine shift collapsed A")
                if not (shifted <= z_in):
                    raise ValueError(f"{name}.ops[{step_idx}]: shifted A not subset of Z_in")
                if b not in z_out or b in shifted:
                    raise ValueError(f"{name}.ops[{step_idx}]: extension b={b} not in Z_out \\ shifted")
                A = shifted | {b}
            if len(A) < target_d:
                raise ValueError(f"{name}: chain reached |A|={len(A)} < target_d={target_d}")
            return
        if t == "branch":
            if set(node.keys()) != {"t", "rep", "out", "in"}:
                raise ValueError(f"{name}: invalid 'branch' node keys {sorted(node.keys())}")
            rep = _require_int(node["rep"], f"{name}.rep")
            if not (0 <= rep < n_mod) or rep % step != rem:
                raise ValueError(f"{name}: invalid branch rep={rep}")
            coset = _cyclotomic_coset(rep, n_mod, mult)
            if not coset or any(x % step != rem for x in coset):
                raise ValueError(f"{name}: branch coset of {rep} escapes ambient residue class")
            if (coset & z_in) or (coset & z_out):
                raise ValueError(f"{name}: branch coset of {rep} already decided")
            check_node(node["out"], z_in, z_out | coset, depth + 1)
            check_node(node["in"], z_in | coset, z_out, depth + 1)
            return
        raise ValueError(f"{name}: unknown vLW node type {t!r}")

    check_node(cert["tree"], frozenset(zeros), frozenset(), 0)
    return target_d, nodes_seen[0], max_depth[0]


def _verify_constacyclic_distance_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    mult: int,
    p: int,
    step: int = 1,
    deadline: float | None = None,
) -> tuple[int, int, int]:
    """Verify HT, Roos, or vLW shift-tree distance certificate; return (bound, nodes, depth)."""
    if isinstance(cert, dict) and cert.get("kind") == "vlw":
        return _verify_vlw_shift_cert(
            cert, name, zeros=zeros, n_len=n_len, mult=mult, p=p, step=step, deadline=deadline
        )
    bd = _verify_ht_roos_cert(cert, name, zeros=zeros, n_len=n_len, step=step, deadline=deadline)
    return bd, 1, 0


def _check_min_dist_small_fq2(
    ff: _ExactFQ2,
    S_a: list[list[int]],
    n_a: int,
    d_a: int,
    *,
    deadline: float | None = None,
) -> None:
    """Exact pure-Python check that d(S_a^{perp_H}) = d(ker(S_a)) >= d_a for d_a <= 4."""
    _check_deadline(deadline, "explicit_hermitian.min_dist")
    if d_a <= 1:
        return
    if d_a > 4:
        raise ValueError(
            f"explicit_hermitian aux supports exact column check up to d_a <= 4, got d_a={d_a}"
        )
    m_a = len(S_a)
    if m_a == 0:
        raise ValueError(f"Empty S_a cannot certify d_a={d_a} >= 2")
    cols = [[S_a[r][c] for r in range(m_a)] for c in range(n_a)]
    norm_cols: dict[tuple[int, ...], int] = {}
    for j, col in enumerate(cols):
        _check_deadline(deadline, "explicit_hermitian.min_dist")
        first_nz = -1
        for r in range(m_a):
            if col[r] != 0:
                first_nz = r
                break
        if first_nz < 0:
            raise ValueError(f"explicit_hermitian aux S_a has zero column {j} (d_a = 1 < {d_a})")
        if d_a >= 3:
            inv_lead = ff.inv[col[first_nz]]
            ncol = tuple(ff.mul[inv_lead][v] for v in col)
            if ncol in norm_cols:
                raise ValueError(
                    f"explicit_hermitian aux S_a columns {norm_cols[ncol]} and {j} are proportional (d_a <= 2 < {d_a})"
                )
            norm_cols[ncol] = j
    if d_a == 4:
        if n_a > 32:
            raise ValueError(f"explicit_hermitian aux d_a=4 check caps n_a <= 32, got {n_a}")
        for i in range(n_a):
            ci = cols[i]
            for j in range(i + 1, n_a):
                _check_deadline(deadline, "explicit_hermitian.min_dist")
                cj = cols[j]
                for l_idx in range(j + 1, n_a):
                    cl = cols[l_idx]
                    sub_mat = [[ci[r], cj[r], cl[r]] for r in range(m_a)]
                    if ff.rank(sub_mat, 3, deadline=deadline) < 3:
                        raise ValueError(
                            f"explicit_hermitian aux S_a columns ({i},{j},{l_idx}) are linearly dependent (d_a <= 3 < 4)"
                        )


def _verify_constacyclic_shift_bound(
    wid: str,
    q: int,
    p: int,
    m: int,
    n: int,
    k: int,
    d: int,
    pure_to: int,
    mode: str,
    fam: str,
    pl: dict[str, Any],
    *,
    deadline: float | None = None,
) -> dict[str, Any]:
    """Fail-closed zero-op pure-Python verification of mode #6 constacyclic_shift_bound."""
    _check_deadline(deadline, wid)
    if fam != "fq2_hermitian":
        raise ValueError(f"constacyclic_shift_bound requires family='fq2_hermitian', got {fam!r}")
    submode = pl.get("submode")
    if submode not in ("hermitian_so", "hermitian_cx"):
        raise ValueError(f"constacyclic_shift_bound invalid submode={submode!r}")

    if submode == "hermitian_so":
        req_pl = {"submode", "r", "Z", "dist_cert"}
        if set(pl.keys()) != req_pl:
            raise ValueError(f"constacyclic_shift_bound(hermitian_so) keys mismatch: {sorted(pl.keys())}")
        if pure_to != d or mode != "pure":
            raise ValueError(f"hermitian_so requires pure_to == d ({d}) and mode='pure', got pure_to={pure_to}, mode={mode!r}")
        if math.gcd(n, p) != 1:
            raise ValueError(f"hermitian_so requires gcd(n={n}, p={p}) == 1")
        r_tw = _require_int(pl["r"], "r")
        if r_tw < 1 or r_tw > q + 1 or (q + 1) % r_tw != 0:
            raise ValueError(f"r={r_tw} must divide q + 1 = {q + 1}")
        n_mod = r_tw * n
        Z = _validate_constacyclic_zeros(pl["Z"], "Z", modulus=n_mod, mult=q * q, step=r_tw, allow_empty=False)
        exp_zlen = (n - k) // 2
        if len(Z) != exp_zlen:
            raise ValueError(f"|Z|={len(Z)} != (n - k)//2 = {exp_zlen}")
        if Z & {(-q * z) % n_mod for z in Z}:
            raise ValueError("Z is not Hermitian self-orthogonal (Z cap (-q*Z) != empty)")
        dist_cert = pl["dist_cert"]
        if d == 1:
            if dist_cert is not None:
                raise ValueError("dist_cert must be null when d == 1")
            vlw_nodes, vlw_depth = 0, 0
        else:
            bd, vlw_nodes, vlw_depth = _verify_constacyclic_distance_cert(
                dist_cert, "dist_cert", zeros=Z, n_len=n, mult=q * q, p=p, step=r_tw, deadline=deadline
            )
            if bd < d:
                raise ValueError(f"dist_cert certified bound {bd} < claimed d={d}")
        return {
            "id": wid,
            "kind": "constacyclic_shift_bound",
            "submode": "hermitian_so",
            "q": q,
            "n": n,
            "k": k,
            "d": d,
            "pure_to": d,
            "mode": "pure",
            "family": fam,
            "algo": "constacyclic_shift_bound",
            "r": r_tw,
            "z_len": len(Z),
            "vlw_nodes": vlw_nodes,
            "vlw_depth": vlw_depth,
            "ops": 0,
        }

    # submode == "hermitian_cx"
    req_pl = {"submode", "n_base", "r", "Z_0", "d_1", "d_2", "hull_cert", "base_cert", "aux"}
    if set(pl.keys()) != req_pl:
        raise ValueError(f"constacyclic_shift_bound(hermitian_cx) keys mismatch: {sorted(pl.keys())}")
    n_base = _require_int(pl["n_base"], "n_base")
    if not (2 <= n_base < n):
        raise ValueError(f"n_base={n_base} outside [2, {n - 1}]")
    if math.gcd(n_base, p) != 1:
        raise ValueError(f"hermitian_cx requires gcd(n_base={n_base}, p={p}) == 1")
    r_tw = _require_int(pl["r"], "r")
    if r_tw < 1 or r_tw > q + 1 or (q + 1) % r_tw != 0:
        raise ValueError(f"r={r_tw} must divide q + 1 = {q + 1}")
    n_mod = r_tw * n_base
    Z_0 = _validate_constacyclic_zeros(pl["Z_0"], "Z_0", modulus=n_mod, mult=q * q, step=r_tw, allow_empty=False)
    ov = Z_0 & {(-q * z) % n_mod for z in Z_0}
    e = len(ov)
    if e < 1:
        raise ValueError("hermitian_cx requires Hermitian defect e = |Z_0 cap (-q*Z_0)| >= 1")
    Z_clean = Z_0 - ov
    r_0 = len(Z_clean)
    if 2 * r_0 + e > n_base:
        raise ValueError(f"2*r_0 + e = {2 * r_0 + e} > n_base = {n_base}")
    exp_k = n_base - 2 * r_0 - e
    if k != exp_k:
        raise ValueError(f"k={k} != n_base - 2*r_0 - e = {exp_k}")

    d_1 = _require_int(pl["d_1"], "d_1")
    d_2 = _require_int(pl["d_2"], "d_2")
    if not (1 <= d_1 <= r_0 + 1):
        raise ValueError(f"d_1={d_1} outside [1, r_0+1={r_0 + 1}]")
    if not (d_1 <= d_2 <= len(Z_0) + 1):
        raise ValueError(f"d_2={d_2} outside [d_1={d_1}, |Z_0|+1={len(Z_0) + 1}]")

    total_nodes = 0
    max_depth = 0
    hull_cert = pl["hull_cert"]
    if d_1 == 1:
        if hull_cert is not None:
            raise ValueError("hull_cert must be null when d_1 == 1")
    else:
        bd1, n1, dp1 = _verify_constacyclic_distance_cert(
            hull_cert, "hull_cert", zeros=Z_clean, n_len=n_base, mult=q * q, p=p, step=r_tw, deadline=deadline
        )
        if bd1 < d_1:
            raise ValueError(f"hull_cert certified bound {bd1} < claimed d_1={d_1}")
        total_nodes += n1
        max_depth = max(max_depth, dp1)

    base_cert = pl["base_cert"]
    if d_2 == 1 or len(Z_0) == n_base:
        if base_cert is not None:
            raise ValueError("base_cert must be null when d_2 == 1 or |Z_0| == n_base")
    else:
        bd2, n2, dp2 = _verify_constacyclic_distance_cert(
            base_cert, "base_cert", zeros=Z_0, n_len=n_base, mult=q * q, p=p, step=r_tw, deadline=deadline
        )
        if bd2 < d_2:
            raise ValueError(f"base_cert certified bound {bd2} < claimed d_2={d_2}")
        total_nodes += n2
        max_depth = max(max_depth, dp2)

    aux = pl["aux"]
    if not isinstance(aux, dict):
        raise ValueError("aux must be a JSON object")
    aux_type = aux.get("type")
    if aux_type not in ("trivial_I_e", "parity_d2", "constacyclic", "hermitian_grs", "explicit_hermitian"):
        raise ValueError(f"Unsupported constacyclic_shift_bound aux.type={aux_type!r}")

    if aux_type == "trivial_I_e":
        if set(aux.keys()) != {"type", "e"}:
            raise ValueError(f"aux(trivial_I_e) requires exact keys ['e', 'type'], got {sorted(aux.keys())}")
        aux_e = _require_int(aux["e"], "aux.e")
        if aux_e != e:
            raise ValueError(f"aux.e={aux_e} != defect e={e}")
        n_a = e
        d_a = 1
        if n != n_base + e:
            raise ValueError(f"trivial_I_e requires n={n_base + e}, got n={n}")
        if pure_to != d or mode != "pure":
            raise ValueError(f"trivial_I_e requires pure_to == d ({d}) and mode='pure'")
    elif aux_type == "parity_d2":
        if set(aux.keys()) != {"type", "e"}:
            raise ValueError(f"aux(parity_d2) requires exact keys ['e', 'type'], got {sorted(aux.keys())}")
        aux_e = _require_int(aux["e"], "aux.e")
        if aux_e != e:
            raise ValueError(f"aux.e={aux_e} != defect e={e}")
        if q == 2 and (e % 2) != 0:
            raise ValueError(f"aux(parity_d2) over q=2 requires even e, got e={e}")
        n_a = e + 2
        d_a = 2
        if n != n_base + n_a:
            raise ValueError(f"parity_d2 requires n={n_base + n_a}, got n={n}")
        # S_a = span(v) has all entries nonzero, so d(S_a) = e + 2; hence S_comp has d(S_comp) >= min(d_2, d_1 + 2, e + 2).
        max_pure_a = min(d, e + 2)
        if not (1 <= pure_to <= max_pure_a):
            raise ValueError(f"pure_to={pure_to} outside [1, min(d={d}, e+2={e + 2})]")
    elif aux_type == "constacyclic":
        req_aux = {"type", "e", "n_a", "r_a", "Z_a", "d_a", "aux_cert"}
        if set(aux.keys()) != req_aux:
            raise ValueError(f"aux(constacyclic) requires exact keys {sorted(req_aux)}, got {sorted(aux.keys())}")
        aux_e = _require_int(aux["e"], "aux.e")
        if aux_e != e:
            raise ValueError(f"aux.e={aux_e} != defect e={e}")
        n_a = _require_int(aux["n_a"], "aux.n_a")
        r_a = _require_int(aux["r_a"], "aux.r_a")
        d_a = _require_int(aux["d_a"], "aux.d_a")
        if n != n_base + n_a:
            raise ValueError(f"aux(constacyclic) requires n={n_base + n_a}, got n={n}")
        if n_a < e + 2 or (n_a - e) % 2 != 0 or math.gcd(n_a, p) != 1:
            raise ValueError(f"aux(constacyclic) invalid n_a={n_a} for e={e}, p={p}")
        if r_a < 1 or r_a > q + 1 or (q + 1) % r_a != 0:
            raise ValueError(f"aux.r_a={r_a} must divide q + 1 = {q + 1}")
        d_sa = _quantum_singleton(n_a, e)
        if not (1 <= d_a <= d_sa):
            raise ValueError(f"aux.d_a={d_a} outside [1, d_S={d_sa}]")
        if not (1 <= pure_to <= min(d, d_a)):
            raise ValueError(f"pure_to={pure_to} outside [1, min(d={d}, d_a={d_a})]")
        na_mod = r_a * n_a
        Z_a = _validate_constacyclic_zeros(aux["Z_a"], "aux.Z_a", modulus=na_mod, mult=q * q, step=r_a, allow_empty=False)
        if len(Z_a) != (n_a - e) // 2:
            raise ValueError(f"|aux.Z_a|={len(Z_a)} != (n_a - e)//2 = {(n_a - e) // 2}")
        if Z_a & {(-q * z) % na_mod for z in Z_a}:
            raise ValueError("aux.Z_a is not Hermitian self-orthogonal")
        aux_cert = aux["aux_cert"]
        if d_a == 1:
            if aux_cert is not None:
                raise ValueError("aux.aux_cert must be null when d_a == 1")
        else:
            bda, na_nd, na_dp = _verify_constacyclic_distance_cert(
                aux_cert, "aux.aux_cert", zeros=Z_a, n_len=n_a, mult=q * q, p=p, step=r_a, deadline=deadline
            )
            if bda < d_a:
                raise ValueError(f"aux.aux_cert certified bound {bda} < claimed d_a={d_a}")
            total_nodes += na_nd
            max_depth = max(max_depth, na_dp)
    elif aux_type == "hermitian_grs":
        req_aux = {"type", "e", "n_a", "d_a", "mod_poly", "S", "w"}
        if set(aux.keys()) != req_aux:
            raise ValueError(f"aux(hermitian_grs) requires exact keys {sorted(req_aux)}, got {sorted(aux.keys())}")
        aux_e = _require_int(aux["e"], "aux.e")
        if aux_e != e:
            raise ValueError(f"aux.e={aux_e} != defect e={e}")
        n_a = _require_int(aux["n_a"], "aux.n_a")
        d_a = _require_int(aux["d_a"], "aux.d_a")
        if n != n_base + n_a:
            raise ValueError(f"aux(hermitian_grs) requires n={n_base + n_a}, got n={n}")
        if n_a < e + 2 or (n_a - e) % 2 != 0:
            raise ValueError(f"aux(hermitian_grs) invalid n_a={n_a} for e={e}")
        t_a = (n_a - e) // 2
        if not (2 <= d_a <= t_a + 1):
            raise ValueError(f"aux(hermitian_grs) d_a={d_a} outside [2, t_a+1={t_a + 1}]")
        # S_a is an [n_a, t_a, n_a - t_a + 1] MDS (extended) GRS code, so d(S_a) = e + t_a + 1; hence d(S_comp) >= min(d_2, d_1 + d_a, e + t_a + 1).
        max_pure_a = min(d, e + t_a + 1)
        if not (1 <= pure_to <= max_pure_a):
            raise ValueError(f"pure_to={pure_to} outside [1, min(d={d}, e+t_a+1={e + t_a + 1})]")
        mod_poly_raw = aux["mod_poly"]
        if not isinstance(mod_poly_raw, list) or len(mod_poly_raw) != 2 * m + 1:
            raise ValueError("aux.mod_poly invalid length")
        mod_poly = [_require_int(x, "aux.mod_poly") for x in mod_poly_raw]
        ff_c = _ExactFQ2Compact(p, m, mod_poly)
        S_raw = aux["S"]
        w_raw = aux["w"]
        if not isinstance(S_raw, list) or len(S_raw) != n_a or not isinstance(w_raw, list) or len(w_raw) != n_a:
            raise ValueError(f"aux.S and aux.w must have length n_a={n_a}")
        S_pts: list[int | str] = []
        seen_s: set[int | str] = set()
        inf_idx = -1
        for idx, sv in enumerate(S_raw):
            if sv == "inf":
                if inf_idx >= 0:
                    raise ValueError("aux.S duplicate 'inf'")
                inf_idx = idx
                seen_s.add("inf")
                S_pts.append("inf")
            else:
                xi = _require_int(sv, f"aux.S[{idx}]")
                if not (0 <= xi < ff_c.Q) or xi in seen_s:
                    raise ValueError(f"aux.S[{idx}]={xi} invalid or duplicate")
                seen_s.add(xi)
                S_pts.append(xi)
        w_vec: list[int] = []
        for idx, wv in enumerate(w_raw):
            wi = _require_int(wv, f"aux.w[{idx}]")
            if not (1 <= wi < ff_c.Q) or ff_c.conj(wi) != wi:
                raise ValueError(f"aux.w[{idx}]={wi} is not in F_{q}*")
            w_vec.append(wi)
        # Precompute x_i^a and (x_i^q)^b for all finite points
        fin_pows: list[tuple[int, list[int], list[int]]] = []
        for x, wi in zip(S_pts, w_vec):
            _check_deadline(deadline, f"{wid}.hermitian_grs")
            if x == "inf":
                continue
            xi = int(x)
            xc = ff_c.conj(xi)
            xp = [1] * t_a
            cp = [1] * t_a
            for deg_i in range(1, t_a):
                xp[deg_i] = ff_c.mul(xp[deg_i - 1], xi)
                cp[deg_i] = ff_c.mul(cp[deg_i - 1], xc)
            fin_pows.append((wi, xp, cp))
        w_inf = w_vec[inf_idx] if inf_idx >= 0 else 0
        for a_i in range(t_a):
            for b_i in range(t_a):
                _check_deadline(deadline, f"{wid}.hermitian_grs")
                acc = w_inf if (inf_idx >= 0 and a_i == t_a - 1 and b_i == t_a - 1) else 0
                for wi, xp, cp in fin_pows:
                    term = ff_c.mul(wi, ff_c.mul(xp[a_i], cp[b_i]))
                    if term:
                        acc = ff_c.add(acc, term)
                if acc != 0:
                    raise ValueError(f"aux(hermitian_grs) Hermitian moment ({a_i},{b_i}) != 0 (got {acc})")
    else:
        # explicit_hermitian: exact S_a/L_a rank, orthogonality, herm_congruence(+I_e), exact column min-dist (d_a <= 4)
        req_aux = {"type", "e", "n_a", "d_a", "mod_poly", "S_a", "L_a"}
        if set(aux.keys()) != req_aux:
            raise ValueError(f"aux(explicit_hermitian) requires exact keys {sorted(req_aux)}, got {sorted(aux.keys())}")
        aux_e = _require_int(aux["e"], "aux.e")
        if aux_e != e:
            raise ValueError(f"aux.e={aux_e} != defect e={e}")
        n_a = _require_int(aux["n_a"], "aux.n_a")
        d_a = _require_int(aux["d_a"], "aux.d_a")
        if n != n_base + n_a:
            raise ValueError(f"aux(explicit_hermitian) requires n={n_base + n_a}, got n={n}")
        if n_a < e or (n_a - e) % 2 != 0:
            raise ValueError(f"aux(explicit_hermitian) requires n_a >= e with (n_a - e) even, got n_a={n_a}, e={e}")
        m_a = (n_a - e) // 2
        d_sa = _quantum_singleton(n_a, e)
        if not (1 <= d_a <= d_sa):
            raise ValueError(f"aux.d_a={d_a} outside [1, d_S={d_sa}]")
        if not (1 <= pure_to <= min(d, d_a)):
            raise ValueError(f"pure_to={pure_to} outside [1, min(d={d}, d_a={d_a})]")
        mod_poly_raw = aux["mod_poly"]
        if not isinstance(mod_poly_raw, list) or len(mod_poly_raw) != 2 * m + 1:
            raise ValueError("aux.mod_poly invalid length")
        mod_poly = [_require_int(x, "aux.mod_poly") for x in mod_poly_raw]
        ff = _ExactFQ2(p, m, mod_poly, deadline=deadline)
        S_a = _validate_matrix_fq2(aux["S_a"], "aux.S_a", n_a, ff.Q, allow_empty=(m_a == 0))
        L_a = _validate_matrix_fq2(aux["L_a"], "aux.L_a", n_a, ff.Q, allow_empty=False)
        if len(S_a) != m_a or len(L_a) != e:
            raise ValueError(f"aux matrix row count mismatch: len(S_a)={len(S_a)}/{m_a}, len(L_a)={len(L_a)}/{e}")
        if m_a > 0:
            if ff.rank(S_a, n_a, deadline=deadline) != m_a:
                raise ValueError(f"aux S_a rank < m_a={m_a}")
            for a_i in range(m_a):
                _check_deadline(deadline, f"{wid}.explicit_hermitian")
                for b_i in range(a_i, m_a):
                    if ff.hdot(S_a[a_i], S_a[b_i]) != 0:
                        raise ValueError(f"aux S_a not Hermitian self-orthogonal at ({a_i},{b_i})")
        if ff.rank(S_a + L_a, n_a, deadline=deadline) != m_a + e:
            raise ValueError(f"rank([S_a; L_a]) != {m_a + e}")
        for a_i in range(e):
            _check_deadline(deadline, f"{wid}.explicit_hermitian")
            for b_i in range(m_a):
                if ff.hdot(L_a[a_i], S_a[b_i]) != 0:
                    raise ValueError(f"aux L_a not Hermitian-orthogonal to S_a at ({a_i},{b_i})")
        G_L: list[list[int]] = []
        for i in range(e):
            _check_deadline(deadline, f"{wid}.explicit_hermitian")
            G_L.append([ff.hdot(L_a[i], L_a[j]) for j in range(e)])
        ff.herm_congruence(G_L, 1, deadline=deadline)
        _check_min_dist_small_fq2(ff, S_a, n_a, d_a, deadline=deadline)

    d_bound = min(d_2, d_1 + d_a)
    if d > d_bound:
        raise ValueError(f"claimed d={d} > min(d_2={d_2}, d_1+d_a={d_1 + d_a})")

    return {
        "id": wid,
        "kind": "constacyclic_shift_bound",
        "submode": "hermitian_cx",
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": pure_to,
        "mode": mode,
        "family": fam,
        "algo": "constacyclic_shift_bound",
        "n_base": n_base,
        "r": r_tw,
        "r_0": r_0,
        "e": e,
        "d_1": d_1,
        "d_2": d_2,
        "aux_type": aux_type,
        "n_a": n_a,
        "d_a": d_a,
        "vlw_nodes": total_nodes,
        "vlw_depth": max_depth,
        "ops": 0,
    }


def _metal_toolchain_available() -> bool:
    if (
        sys.platform != "darwin"
        or not _VERIFIER_METAL_H.is_file()
        or not _VERIFIER_METAL_MM.is_file()
        or not _VERIFIER_METAL_SHADER.is_file()
        or shutil.which("xcrun") is None
    ):
        return False
    for tool in ("metal", "metallib"):
        p = subprocess.run(["xcrun", "--find", tool], capture_output=True, text=True, timeout=15, check=False)
        if p.returncode != 0 or not p.stdout.strip():
            return False
    return True


def get_verifier_cpp_exe(*, use_gpu: bool = False) -> Path:
    if not _VERIFIER_CPP_SRC.is_file():
        raise FileNotFoundError(f"Missing C++17 verifier source: {_VERIFIER_CPP_SRC}")
    cache_dir = Path(os.environ["CERTBOUNDS_NATIVE_CACHE"])
    cache_dir.mkdir(parents=True, exist_ok=True, mode=0o700)

    if use_gpu and not _metal_toolchain_available():
        raise RuntimeError("Metal toolchain (xcrun metal/metallib) or Metal sources unavailable for --gpu")

    h = hashlib.sha256()
    h.update(_VERIFIER_CPP_SRC.read_bytes())
    if use_gpu:
        h.update(_VERIFIER_METAL_H.read_bytes())
        h.update(_VERIFIER_METAL_MM.read_bytes())
        h.update(_VERIFIER_METAL_SHADER.read_bytes())
        tag = "m"
    else:
        tag = "c"
    sha12 = h.hexdigest()[:12]
    exe = cache_dir / f"w17_sym_bz_verifier_{tag}{sha12}"
    metallib = cache_dir / f"w17_sym_bz_verifier_{tag}{sha12}.metallib"
    with _COMPILE_LOCK:
        if exe.is_file() and os.access(exe, os.X_OK) and (not use_gpu or metallib.is_file()):
            return exe
        cxx = shutil.which("clang++") or shutil.which("g++") or shutil.which("c++") or "/usr/bin/clang++"
        suffix = f"{os.getpid()}.{threading.get_ident()}"
        tmp = cache_dir / f".w17_sym_bz_verifier_{tag}{sha12}.{suffix}.tmp"
        tmp_air = cache_dir / f".w17_sym_bz_metal_{sha12}.{suffix}.air"
        tmp_lib = cache_dir / f".w17_sym_bz_metal_{sha12}.{suffix}.metallib"
        tmp_cpp_o = cache_dir / f".w17_sym_bz_cpp_{sha12}.{suffix}.o"
        tmp_mm_o = cache_dir / f".w17_sym_bz_mm_{sha12}.{suffix}.o"
        try:
            if use_gpu:
                p_air = subprocess.run(
                    ["xcrun", "metal", "-O3", "-Wall", "-Werror", "-c", str(_VERIFIER_METAL_SHADER), "-o", str(tmp_air)],
                    capture_output=True,
                    text=True,
                    timeout=90,
                    check=False,
                )
                if p_air.returncode != 0:
                    raise RuntimeError(f"Failed to compile w17_sym_bz_metal.metal: {p_air.stderr[-800:]}")
                p_lib = subprocess.run(
                    ["xcrun", "metallib", str(tmp_air), "-o", str(tmp_lib)],
                    capture_output=True,
                    text=True,
                    timeout=90,
                    check=False,
                )
                if p_lib.returncode != 0:
                    raise RuntimeError(f"Failed to link w17_sym_bz_metal.metallib: {p_lib.stderr[-800:]}")
                lib_sha = hashlib.sha256(tmp_lib.read_bytes()).hexdigest()
                p_cpp = subprocess.run(
                    [
                        cxx, "-O3", "-std=c++17", "-DW17_HAS_METAL=1", "-Wall", "-Wextra", "-Werror",
                        "-c", str(_VERIFIER_CPP_SRC), "-o", str(tmp_cpp_o),
                    ],
                    capture_output=True,
                    text=True,
                    timeout=90,
                    check=False,
                )
                if p_cpp.returncode != 0:
                    raise RuntimeError(f"Failed to compile w17_sym_bz_verifier.cpp: {p_cpp.stderr[-800:]}")
                p_mm = subprocess.run(
                    [
                        cxx, "-O3", "-std=c++17", "-ObjC++", "-fobjc-arc", "-Wall", "-Wextra", "-Werror",
                        f'-DW17_METALLIB_SHA256="{lib_sha}"',
                        "-c", str(_VERIFIER_METAL_MM), "-o", str(tmp_mm_o),
                    ],
                    capture_output=True,
                    text=True,
                    timeout=90,
                    check=False,
                )
                if p_mm.returncode != 0:
                    raise RuntimeError(f"Failed to compile w17_sym_bz_metal.mm: {p_mm.stderr[-800:]}")
                proc = subprocess.run(
                    [
                        cxx, "-O3", "-pthread", str(tmp_cpp_o), str(tmp_mm_o),
                        "-framework", "Metal", "-framework", "Foundation", "-o", str(tmp),
                    ],
                    capture_output=True,
                    text=True,
                    timeout=90,
                    check=False,
                )
                if proc.returncode != 0:
                    raise RuntimeError(f"Failed to link w17_sym_bz_verifier (Metal): {proc.stderr[-800:]}")
                os.chmod(tmp_lib, 0o644)
                os.replace(tmp_lib, metallib)
            else:
                proc = subprocess.run(
                    [cxx, "-O3", "-std=c++17", "-pthread", "-Wall", "-Wextra", "-Werror", str(_VERIFIER_CPP_SRC), "-o", str(tmp)],
                    capture_output=True,
                    text=True,
                    timeout=90,
                    check=False,
                )
                if proc.returncode != 0:
                    raise RuntimeError(f"Failed to compile w17_sym_bz_verifier.cpp: {proc.stderr[-800:]}")
            os.chmod(tmp, 0o755)
            os.replace(tmp, exe)
        finally:
            for p_tmp in (tmp, tmp_air, tmp_lib, tmp_cpp_o, tmp_mm_o):
                if p_tmp.exists():
                    try:
                        p_tmp.unlink()
                    except OSError:
                        pass
    return exe


def _validate_mono_aut_dict(
    raw: Any,
    n: int,
    Q: int,
    name: str,
    *,
    allow_frob: bool = False,
    m: int = 1,
) -> tuple[list[int], list[int], int]:
    if not isinstance(raw, dict):
        raise ValueError(f"{name}: expected dict")
    req = {"perm", "scale"}
    opt = {"frob_exp", "frob_p_exp"} if allow_frob else set()
    if not req.issubset(raw.keys()) or not set(raw.keys()).issubset(req | opt):
        raise ValueError(f"{name}: unexpected keys {sorted(raw.keys())}")
    perm = raw["perm"]
    scale = raw["scale"]
    if not isinstance(perm, list) or len(perm) != n:
        raise ValueError(f"{name}.perm: expected list of length {n}")
    if not isinstance(scale, list) or len(scale) != n:
        raise ValueError(f"{name}.scale: expected list of length {n}")
    p_ints = [_require_int(x, f"{name}.perm") for x in perm]
    s_ints = [_require_int(x, f"{name}.scale") for x in scale]
    if sorted(p_ints) != list(range(n)):
        raise ValueError(f"{name}.perm: not a bijection on 0..{n-1}")
    if any(not (1 <= sv < Q) for sv in s_ints):
        raise ValueError(f"{name}.scale: entries must be in 1..{Q-1}")
    p_exp = 0
    if allow_frob:
        if "frob_exp" in raw and "frob_p_exp" in raw:
            raise ValueError(f"{name}: cannot specify both frob_exp and frob_p_exp")
        if "frob_exp" in raw:
            fe = _require_int(raw["frob_exp"], f"{name}.frob_exp")
            if fe not in (0, 1):
                raise ValueError(f"{name}.frob_exp must be 0 or 1")
            p_exp = fe * m
        elif "frob_p_exp" in raw:
            fpe = _require_int(raw["frob_p_exp"], f"{name}.frob_p_exp")
            if not (0 <= fpe < 2 * m):
                raise ValueError(f"{name}.frob_p_exp must be in 0..{2 * m - 1}")
            p_exp = fpe
    return p_ints, s_ints, p_exp


def _format_frob_cpp(p_exp: int, m: int, prime_frob: bool) -> int:
    if prime_frob:
        return p_exp
    if p_exp == 0:
        return 0
    if p_exp == m:
        return 1
    raise ValueError(f"Prime-field Frobenius exponent {p_exp} requires V3/Plotkin prime-frob mode")


def _bfs_transitive(n: int, perms: list[list[int]], allowed: set[int], start: int) -> bool:
    if start not in allowed:
        return False
    vis = {start}
    stack = [start]
    while stack:
        u = stack.pop()
        for pm in perms:
            v = pm[u]
            if v in allowed and v not in vis:
                vis.add(v)
                stack.append(v)
    return vis == allowed


def _validate_matrix_fq2(
    raw: Any,
    name: str,
    expected_cols: int,
    Q: int,
    *,
    allow_empty: bool = False,
) -> list[list[int]]:
    if not isinstance(raw, list):
        raise ValueError(f"{name}: expected matrix (list of rows)")
    if not raw and not allow_empty:
        raise ValueError(f"{name}: empty matrix not allowed")
    out: list[list[int]] = []
    for r_i, row in enumerate(raw):
        if not isinstance(row, list) or len(row) != expected_cols:
            raise ValueError(f"{name}[{r_i}] must have length {expected_cols}")
        r_ints = [_require_int(v, f"{name}[{r_i}]") for v in row]
        if any(not (0 <= v < Q) for v in r_ints):
            raise ValueError(f"{name}[{r_i}] entry out of range 0..{Q-1}")
        out.append(r_ints)
    return out


def _check_hermitian_norm_const(ff: _ExactFQ2, scale: list[int], label: str) -> None:
    if not scale:
        raise ValueError(f"{label}: empty scale")
    nu0 = ff.mul[scale[0]][ff.conj[scale[0]]]
    if nu0 == 0:
        raise ValueError(f"{label}: zero Hermitian norm")
    for j in range(1, len(scale)):
        if ff.mul[scale[j]][ff.conj[scale[j]]] != nu0:
            raise ValueError(
                f"{label}: scale does not preserve Hermitian inner product (norm mismatch at coord {j})"
            )


def _check_preserves_dual_nullspace(
    ff: _ExactFQ2,
    H_conj: list[list[int]],
    G_dual: list[list[int]],
    n_len: int,
    perm: list[int],
    scale: list[int],
    fe: int,
    label: str,
) -> None:
    if not H_conj:
        return
    for row in G_dual:
        img = [0] * n_len
        for j in range(n_len):
            v = ff.mul[row[j]][scale[j]]
            if fe > 0:
                v = ff.frob[fe][v]
            img[perm[j]] = v
        for hrow in H_conj:
            acc = 0
            for c in range(n_len):
                if hrow[c] and img[c]:
                    acc = ff.add[acc][ff.mul[hrow[c]][img[c]]]
            if acc != 0:
                raise ValueError(f"{label} fails H^* * g(G_D)^T == 0 (does not preserve D)")


def _reslock_blocks_gpu() -> bool:
    held = os.environ.get("RESLOCK_HELD", "").strip()
    if not held:
        return True
    return re.search(r"(?:^|[,;\s])gpu:([1-9]\d*)(?:$|[,;\s])", held) is None


def _run_cpp_verifier(
    exe: Path,
    feed: str,
    *,
    threads: int,
    max_ops: int,
    timeout_sec: int,
    deadline: float | None = None,
    force_scalar: bool = False,
    force_cpu: bool = False,
    part: tuple[int, int] | None,
    use_gpu: bool = False,
) -> subprocess.CompletedProcess[str]:
    if use_gpu and (force_cpu or force_scalar):
        raise ValueError("Cannot combine use_gpu=True with force_cpu=True or force_scalar=True")
    if use_gpu and _reslock_blocks_gpu():
        raise ValueError("Cannot use --gpu under CPU-only RESLOCK_HELD without an active gpu:>=1 lease")
    rem_sec = float(timeout_sec)
    if deadline is not None:
        rem_sec = deadline - time.monotonic()
        if rem_sec <= 0.0:
            raise TimeoutError("w17_sym_bz verification timed out before invoking C++ verifier")
    cpp_timeout_ms = max(1, min(_MAX_TIMEOUT_SEC * 1000, int(rem_sec * 1000.0)))
    cmd = [
        str(exe),
        "--threads",
        str(threads),
        "--max-ops",
        str(max_ops),
        "--timeout-ms",
        str(cpp_timeout_ms),
    ]
    if part is not None:
        cmd.extend(["--part", str(part[0]), str(part[1])])
    if force_scalar:
        cmd.append("--force-scalar")
    if force_cpu:
        cmd.append("--force-cpu")
    if use_gpu:
        cmd.append("--gpu")
    try:
        proc = subprocess.run(
            cmd,
            input=feed,
            capture_output=True,
            text=True,
            timeout=max(0.05, rem_sec),
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        raise TimeoutError(f"w17_sym_bz C++ verifier timed out after {rem_sec:.3f}s") from exc
    out_lines = (proc.stdout or "").strip().splitlines()
    first_line = out_lines[0] if out_lines else ""
    if proc.returncode == 3 or first_line.startswith("FAIL TIMEOUT"):
        raise TimeoutError(f"w17_sym_bz C++ verifier hit deadline: {first_line}")
    _check_deadline(deadline, "w17_sym_bz_cpp_post")
    return proc


def _validate_linear_orbit_cert(
    ff: _ExactFQ2,
    n_len: int,
    H_mat: list[list[int]],
    d_target: int,
    cert_raw: Any,
    label: str,
    *,
    div: int = 1,
    require_herm_isometry: bool = True,
    require_herm_so_code: bool = False,
    deadline: float | None = None,
) -> tuple[
    list[list[int]],
    list[tuple[list[int], list[int], int]],
    list[tuple[list[int], list[int], int]],
    list[list[int]],
    list[list[tuple[list[int], list[int], int]]],
    int,
    bool,
    bool,
]:
    """Independently validate one orbit-BZ certificate for D = ker(H_mat^*)."""
    _check_deadline(deadline, label)
    if not isinstance(cert_raw, dict):
        raise ValueError(f"{label}: expected dict")
    req_keys = {"info_sets", "cover_gens", "stab_gens"}
    opt_keys = {"aut_gens", "free_cols"}
    if not req_keys.issubset(cert_raw.keys()) or not set(cert_raw.keys()).issubset(req_keys | opt_keys):
        raise ValueError(f"{label}: unexpected keys {sorted(cert_raw.keys())}")
    is_v2 = ("aut_gens" in cert_raw) or ("free_cols" in cert_raw)
    prime_frob = False
    r_H = len(H_mat)
    if not (0 <= r_H < n_len):
        raise ValueError(f"{label}: invalid matrix row count r_H={r_H} for n={n_len}")
    if not (1 <= d_target <= r_H + 1):
        raise ValueError(f"{label}: d_target={d_target} outside [1, {r_H + 1}]")
    k_dual = n_len - r_H

    H_conj: list[list[int]] = []
    H_rref: list[list[int]] = []
    H_pivs: list[int] = []
    if r_H == 0:
        G_dual = [[1 if c == r else 0 for c in range(n_len)] for r in range(n_len)]
    else:
        H_rref, H_pivs = ff.rref(H_mat, list(range(n_len)), deadline=deadline)
        if len(H_pivs) != r_H:
            raise ValueError(f"{label}: parity-check matrix rank < {r_H}")
        H_conj = [[ff.conj[v] for v in row] for row in H_mat]
        G_dual = ff.nullspace(H_conj, n_len)
        if len(G_dual) != k_dual:
            raise ValueError(f"{label}: dual basis dim {len(G_dual)} != {k_dual}")
    Gd_rref, Gd_pivs = ff.rref(G_dual, list(range(n_len)), deadline=deadline)
    if len(Gd_pivs) != k_dual:
        raise ValueError(f"{label}: dual basis rank {len(Gd_pivs)} != {k_dual}")

    def _check_preserves_D(perm: list[int], scale: list[int], fe: int, g_label: str) -> None:
        for row in G_dual:
            img = [0] * n_len
            for j in range(n_len):
                v = ff.mul[row[j]][scale[j]]
                if fe > 0:
                    v = ff.frob[fe][v]
                img[perm[j]] = v
            if not ff.in_rowspace(Gd_rref, Gd_pivs, img):
                raise ValueError(f"{g_label} does not preserve dual code D = ker(H^*)")

    cover_raw = cert_raw["cover_gens"]
    if not isinstance(cover_raw, list) or len(cover_raw) > 64:
        raise ValueError(f"{label}.cover_gens must be a list of 0..64 generators")
    cover_parsed = [
        _validate_mono_aut_dict(g, n_len, ff.Q, f"{label}.cover_gens[{i}]", allow_frob=True, m=ff.m)
        for i, g in enumerate(cover_raw)
    ]
    for i, (pm, sc, fe) in enumerate(cover_parsed):
        _check_deadline(deadline, f"{label}.cover_gens")
        if fe not in (0, ff.m):
            prime_frob = True
            is_v2 = True
        _check_preserves_D(pm, sc, fe, f"{label}.cover_gens[{i}]")

    aut_parsed: list[tuple[list[int], list[int], int]] = []
    if "aut_gens" in cert_raw and cert_raw["aut_gens"] is not None:
        aut_raw = cert_raw["aut_gens"]
        if not isinstance(aut_raw, list) or len(aut_raw) > 64:
            raise ValueError(f"{label}.aut_gens must be a list of 0..64 generators")
        aut_parsed = [
            _validate_mono_aut_dict(g, n_len, ff.Q, f"{label}.aut_gens[{i}]", allow_frob=True, m=ff.m)
            for i, g in enumerate(aut_raw)
        ]
        for i, (pm, sc, fe) in enumerate(aut_parsed):
            _check_deadline(deadline, f"{label}.aut_gens")
            if fe not in (0, ff.m):
                prime_frob = True
                is_v2 = True
            if require_herm_isometry:
                _check_hermitian_norm_const(ff, sc, f"{label}.aut_gens[{i}]")
            _check_preserves_dual_nullspace(ff, H_conj, G_dual, n_len, pm, sc, fe, f"{label}.aut_gens[{i}]")
            _check_preserves_D(pm, sc, fe, f"{label}.aut_gens[{i}]")
            if require_herm_so_code and r_H > 0:
                for row in H_mat:
                    img = [0] * n_len
                    for j in range(n_len):
                        v = ff.mul[row[j]][sc[j]]
                        if fe > 0:
                            v = ff.frob[fe][v]
                        img[pm[j]] = v
                    if not ff.in_rowspace(H_rref, H_pivs, img):
                        raise ValueError(f"{label}.aut_gens[{i}] does not preserve C = rowspace(H)")

    aut_cap = _MAX_AUT_GROUP_V2 if aut_parsed else _MAX_AUT_GROUP
    A_elems = _close_perm_group_strict(
        n_len,
        [g[0] for g in cover_parsed] + [g[0] for g in aut_parsed],
        cap=aut_cap,
        deadline=deadline,
    )

    info_raw = cert_raw["info_sets"]
    stab_raw = cert_raw["stab_gens"]
    if not isinstance(info_raw, list) or not (1 <= len(info_raw) <= 16):
        raise ValueError(f"{label}.info_sets must be a list of 1..16 information sets")
    if not isinstance(stab_raw, list) or len(stab_raw) != len(info_raw):
        raise ValueError(f"{label}.stab_gens must match info_sets length")

    free_raw = cert_raw.get("free_cols")
    if free_raw is not None:
        if not isinstance(free_raw, list) or len(free_raw) != len(info_raw):
            raise ValueError(f"{label}.free_cols must match info_sets length")

    info_sets: list[list[int]] = []
    free_cols_all: list[list[int]] = []
    u_sets: list[list[int]] = []
    stab_parsed_all: list[list[tuple[list[int], list[int], int]]] = []
    for t, (It_raw, st_list_raw) in enumerate(zip(info_raw, stab_raw)):
        _check_deadline(deadline, f"{label}.info_sets[{t}]")
        if not isinstance(It_raw, list) or len(It_raw) != k_dual:
            raise ValueError(f"{label}.info_sets[{t}] must have length {k_dual}")
        It = [_require_int(x, f"{label}.info_sets[{t}]") for x in It_raw]
        It_set = set(It)
        if len(It_set) != k_dual or any(not (0 <= x < n_len) for x in It):
            raise ValueError(f"{label}.info_sets[{t}] must contain {k_dual} distinct indices in 0..{n_len-1}")
        Ft: list[int] = []
        if free_raw is not None:
            ft_raw = free_raw[t]
            if not isinstance(ft_raw, list) or len(ft_raw) > 2 or len(ft_raw) >= k_dual:
                raise ValueError(f"{label}.free_cols[{t}] must have length 0..min(2, k_dual-1)")
            Ft = [_require_int(x, f"{label}.free_cols[{t}]") for x in ft_raw]
            if len(set(Ft)) != len(Ft) or any(x not in It_set for x in Ft):
                raise ValueError(f"{label}.free_cols[{t}] must be distinct elements of info_sets[{t}]")
        Ft_set = set(Ft)
        Ut = [c for c in It if c not in Ft_set]
        Ut_set = set(Ut)
        other_t = [c for c in range(n_len) if c not in It_set]
        _, piv_t = ff.rref(G_dual, Ut + Ft + other_t, deadline=deadline)
        if piv_t != Ut + Ft:
            raise ValueError(f"{label}.info_sets[{t}] does not have full rank {k_dual} on D")
        info_sets.append(It)
        free_cols_all.append(Ft)
        u_sets.append(Ut)

        if not isinstance(st_list_raw, list) or len(st_list_raw) > 64:
            raise ValueError(f"{label}.stab_gens[{t}] must be a list of 0..64 generators")
        st_parsed = [
            _validate_mono_aut_dict(g, n_len, ff.Q, f"{label}.stab_gens[{t}][{si}]", allow_frob=True, m=ff.m)
            for si, g in enumerate(st_list_raw)
        ]
        for si, (pm, sc, fe) in enumerate(st_parsed):
            if fe not in (0, ff.m):
                prime_frob = True
                is_v2 = True
            if {pm[c] for c in Ut} != Ut_set:
                raise ValueError(f"{label}.stab_gens[{t}][{si}] does not stabilize U_{t}")
            _check_preserves_D(pm, sc, fe, f"{label}.stab_gens[{t}][{si}]")
        stab_parsed_all.append(st_parsed)

    cov = [0] * n_len
    for Ut in u_sets:
        for ai, a_perm in enumerate(A_elems):
            if (ai & 255) == 0:
                _check_deadline(deadline, f"{label}.coverage")
            for col in Ut:
                cov[a_perm[col]] += 1
    exp_m_max = max(cov)
    denom = len(info_sets) * len(A_elems)
    max_k_u = max(len(Ut) for Ut in u_sets)
    exp_w_max = compute_w_orbit_exact(exp_m_max, denom, d_target, div, max_k_u)
    return info_sets, cover_parsed, aut_parsed, free_cols_all, stab_parsed_all, exp_w_max, is_v2, prime_frob


def _format_linear_orbit_cert_lines(
    info_sets: list[list[int]],
    cover_parsed: list[tuple[list[int], list[int], int]],
    stab_parsed_all: list[list[tuple[list[int], list[int], int]]],
    *,
    m: int = 1,
    is_v2: bool = False,
    prime_frob: bool = False,
    aut_parsed: list[tuple[list[int], list[int], int]] | None = None,
    free_cols_all: list[list[int]] | None = None,
) -> list[str]:
    out = [f"{len(info_sets)} {len(cover_parsed)}"]
    for pm, sc, fe in cover_parsed:
        out.append(" ".join(str(x) for x in pm) + " " + " ".join(str(x) for x in sc) + f" {_format_frob_cpp(fe, m, prime_frob)}")
    if is_v2:
        auts = aut_parsed or []
        out.append(str(len(auts)))
        for pm, sc, fe in auts:
            out.append(" ".join(str(x) for x in pm) + " " + " ".join(str(x) for x in sc) + f" {_format_frob_cpp(fe, m, prime_frob)}")
    for t, (It, st_parsed) in enumerate(zip(info_sets, stab_parsed_all)):
        out.append(" ".join(str(x) for x in It))
        if is_v2:
            ft = free_cols_all[t] if free_cols_all is not None else []
            out.append(str(len(ft)) + ((" " + " ".join(str(x) for x in ft)) if ft else ""))
        out.append(str(len(st_parsed)))
        for pm, sc, fe in st_parsed:
            out.append(" ".join(str(x) for x in pm) + " " + " ".join(str(x) for x in sc) + f" {_format_frob_cpp(fe, m, prime_frob)}")
    return out


def _parse_pass_kv(line: str) -> dict[str, str]:
    kv: dict[str, str] = {}
    for tok in line.strip().split()[2:]:
        if "=" in tok:
            k_s, v_s = tok.split("=", 1)
            kv[k_s] = v_s
    return kv


def verify_witness(wit, **kwargs):
    """Verify every canonical support."""
    return _verify_impl(wit, part=None, **kwargs)


def verify_piece(wit, index, total, **kwargs):
    """Partial CPU replay for a single member of an exhaustive job matrix."""
    if (type(total) is not int or type(index) is not int or not 0 <= index < total
            or not 2 <= total <= 256 or not wit["kind"].startswith("hermitian_")):
        raise ValueError("invalid CPU partition")
    result = _verify_impl(wit, part=(index, total), force_cpu=True, **kwargs)
    return {"partial": (index, total), "claim": result}


def _verify_impl(
    wit: dict[str, Any],
    *,
    threads: int = _DEFAULT_THREADS,
    max_ops: int = _DEFAULT_MAX_OPS,
    timeout_sec: int = _DEFAULT_TIMEOUT_SEC,
    force_scalar: bool = False,
    force_cpu: bool = False,
    part: tuple[int, int] | None,
    use_gpu: bool = False,
    _deadline: float | None = None,
) -> dict[str, Any]:
    """Fail-closed independent verification of one w17_sym_bz_v1 witness."""
    if not _is_strict_int(timeout_sec) or not (1 <= timeout_sec <= _MAX_TIMEOUT_SEC):
        raise ValueError(f"timeout_sec={timeout_sec!r} outside [1, {_MAX_TIMEOUT_SEC}]")
    deadline = _deadline if _deadline is not None else (time.monotonic() + float(timeout_sec))
    _check_deadline(deadline, "verify_witness_start")
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    if set(wit.keys()) != WITNESS_REQUIRED_KEYS:
        raise ValueError(f"Witness keys {sorted(wit.keys())} != required {sorted(WITNESS_REQUIRED_KEYS)}")
    if wit["schema"] != SCHEMA_NAME:
        raise ValueError(f"Unsupported witness schema {wit['schema']!r}")
    wid = wit["id"]
    if not isinstance(wid, str) or not WITNESS_ID_RE.match(wid):
        raise ValueError(f"Invalid witness id {wid!r}")
    kind = wit["kind"]
    if kind not in WITNESS_KINDS:
        raise ValueError(f"Unsupported witness kind {kind!r}")

    q = _require_int(wit["q"], "q")
    p = _require_int(wit["p"], "p")
    m = _require_int(wit["m"], "m")
    n = _require_int(wit["n"], "n")
    k = _require_int(wit["k"], "k")
    d = _require_int(wit["d"], "d")
    pure_to = _require_int(wit["pure_to"], "pure_to")
    mode = wit["mode"]
    fam = wit["family"]
    pl = wit["payload"]

    if not (2 <= p <= _MAX_Q_FIELD) or not (1 <= m <= 8) or not (2 <= q <= _MAX_Q_FIELD):
        raise ValueError(f"Field parameters out of bounds (p={p}, m={m}, q={q})")
    ep, em = _prime_power_factors(q)
    if p != ep or m != em:
        raise ValueError(f"({p},{m}) disagrees with prime power q={q}")
    max_n_allowed = (
        _MAX_N_ALGEBRAIC
        if kind in ("constacyclic_shift_bound", "hermitian_plotkin_double", "hermitian_plotkin_cx")
        else _MAX_N
    )
    if not (2 <= n <= max_n_allowed):
        raise ValueError(f"n={n} outside [2, {max_n_allowed}]")
    if kind in ("hermitian_orbit_bz", "hermitian_cx_orbit_bz", "constacyclic_shift_bound"):
        if not (0 <= k < n) or ((n - k) % 2) != 0:
            raise ValueError(f"{kind} requires 0 <= k < n with (n - k) even, got n={n}, k={k}")
    else:
        if k != 0:
            raise ValueError(f"{kind} strictly requires self-dual k=0, got k={k}")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s):
        raise ValueError(f"d={d} outside [1, d_S={d_s}]")
    if kind in ("hermitian_cx_orbit_bz", "constacyclic_shift_bound"):
        if mode not in ("pure", "degenerate"):
            raise ValueError(f"{kind} invalid mode={mode!r}")
        if k == 0:
            if pure_to != d or mode != "pure":
                raise ValueError(f"{kind} with k=0 requires pure_to == d ({d}) and mode='pure'")
        else:
            if not (1 <= pure_to <= d):
                raise ValueError(f"{kind} pure_to={pure_to} outside [1, {d}]")
            exp_mode = "pure" if pure_to == d else "degenerate"
            if mode != exp_mode:
                raise ValueError(f"{kind} mode={mode!r} disagrees with pure_to={pure_to}, d={d}")
    else:
        if pure_to != d or mode != "pure":
            raise ValueError(f"{kind} requires pure_to == d ({d}) and mode='pure', got pure_to={pure_to}, mode={mode!r}")
    if not isinstance(pl, dict):
        raise ValueError("payload must be a JSON object")

    if kind == "constacyclic_shift_bound":
        return _verify_constacyclic_shift_bound(
            wid, q, p, m, n, k, d, pure_to, mode, fam, pl, deadline=deadline
        )

    if use_gpu and (force_cpu or force_scalar):
        raise ValueError("Cannot combine use_gpu=True with force_cpu=True or force_scalar=True")
    expected_rc = 0 if part is None else 6
    marker = "PASS" if part is None else f"PARTIAL-{part[0]}/{part[1]}"
    exe = get_verifier_cpp_exe(use_gpu=use_gpu)

    if kind in ("hermitian_2trans_symbz", "hermitian_2inf_symbz"):
        is_2trans = (kind == "hermitian_2trans_symbz")
        if fam != "fq2_hermitian":
            raise ValueError(f"{kind} requires family='fq2_hermitian', got {fam!r}")
        if (n % 2) != 0:
            raise ValueError(f"{kind} requires even n, got n={n}")
        if is_2trans:
            req_pl = {"mod_poly", "H", "info_set_0", "trans_gens", "stab_point", "stab_gens", "h_gens"}
        else:
            req_pl = {"mod_poly", "H", "info_set_0", "h_gens"}
        opt_pl = {"swap_aut", "aut_gens"}
        if not req_pl.issubset(pl.keys()) or not set(pl.keys()).issubset(req_pl | opt_pl):
            raise ValueError(f"{kind} payload keys mismatch: {sorted(pl.keys())}")

        k_dim = n // 2
        mod_poly_raw = pl["mod_poly"]
        if not isinstance(mod_poly_raw, list) or len(mod_poly_raw) != 2 * m + 1:
            raise ValueError("Invalid mod_poly length")
        mod_poly = [_require_int(x, "mod_poly") for x in mod_poly_raw]
        ff = _ExactFQ2(p, m, mod_poly)

        H_raw = pl["H"]
        if not isinstance(H_raw, list) or len(H_raw) != k_dim:
            raise ValueError(f"H must have {k_dim} rows")
        H: list[list[int]] = []
        for r_i, row in enumerate(H_raw):
            if not isinstance(row, list) or len(row) != n:
                raise ValueError(f"H[{r_i}] must have length {n}")
            r_ints = [_require_int(v, f"H[{r_i}]") for v in row]
            if any(not (0 <= v < ff.Q) for v in r_ints):
                raise ValueError(f"H[{r_i}] entry out of range 0..{ff.Q-1}")
            H.append(r_ints)

        # Pure-Python independent check: rank(H) == k_dim and H * H^dagger == 0
        H_rref, H_pivs = ff.rref(H, list(range(n)))
        if len(H_pivs) != k_dim:
            raise ValueError(f"H rank {len(H_pivs)} != {k_dim}")
        for a in range(k_dim):
            ha = H[a]
            for b in range(a, k_dim):
                hb = H[b]
                acc = 0
                for c in range(n):
                    if ha[c] and hb[c]:
                        acc = ff.add[acc][ff.mul[ha[c]][ff.conj[hb[c]]]]
                if acc != 0:
                    raise ValueError(f"H not Hermitian self-orthogonal at ({a},{b})")

        I0_raw = pl["info_set_0"]
        if not isinstance(I0_raw, list) or len(I0_raw) != k_dim:
            raise ValueError(f"info_set_0 must have length {k_dim}")
        I0 = [_require_int(x, "info_set_0") for x in I0_raw]
        I0_set = set(I0)
        if len(I0_set) != k_dim or any(not (0 <= x < n) for x in I0):
            raise ValueError("info_set_0 must contain k distinct indices in 0..n-1")
        I1 = [j for j in range(n) if j not in I0_set]

        # Pure-Python check: both I0 and I1 have full rank k_dim
        _, p0 = ff.rref(H, I0 + I1)
        if p0 != I0:
            raise ValueError("info_set_0 does not have full rank k")
        _, p1 = ff.rref(H, I1 + I0)
        if p1 != I1:
            raise ValueError("complement info_set_1 does not have full rank k")

        def _check_preserves(perm: list[int], scale: list[int], fe: int, label: str) -> None:
            for row in H:
                img = [0] * n
                for j in range(n):
                    v = ff.mul[row[j]][scale[j]]
                    if fe > 0:
                        v = ff.frob[fe][v]
                    img[perm[j]] = v
                if not ff.in_rowspace(H_rref, H_pivs, img):
                    raise ValueError(f"{label} does not preserve rowspace(H)")

        stab_pt = 0
        trans_parsed: list[tuple[list[int], list[int], int]] = []
        stab_parsed: list[tuple[list[int], list[int], int]] = []
        if is_2trans:
            stab_pt = _require_int(pl["stab_point"], "stab_point")
            if not (0 <= stab_pt < n):
                raise ValueError("stab_point out of range")
            trans_raw = pl["trans_gens"]
            stab_raw = pl["stab_gens"]
            if not isinstance(trans_raw, list) or not (1 <= len(trans_raw) <= 64):
                raise ValueError("trans_gens must be a list of 1..64 generators")
            if not isinstance(stab_raw, list) or not (1 <= len(stab_raw) <= 64):
                raise ValueError("stab_gens must be a list of 1..64 generators")
            trans_parsed = [
                _validate_mono_aut_dict(g, n, ff.Q, f"trans_gens[{i}]", allow_frob=False)
                for i, g in enumerate(trans_raw)
            ]
            stab_parsed = [
                _validate_mono_aut_dict(g, n, ff.Q, f"stab_gens[{i}]", allow_frob=False)
                for i, g in enumerate(stab_raw)
            ]
            for i, (pm, sc, fe) in enumerate(trans_parsed):
                _check_preserves(pm, sc, fe, f"trans_gens[{i}]")
            for i, (pm, sc, fe) in enumerate(stab_parsed):
                if pm[stab_pt] != stab_pt:
                    raise ValueError(f"stab_gens[{i}] does not fix stab_point={stab_pt}")
                _check_preserves(pm, sc, fe, f"stab_gens[{i}]")
            if not _bfs_transitive(n, [g[0] for g in trans_parsed] + [g[0] for g in stab_parsed], set(range(n)), stab_pt):
                raise ValueError("G = <trans_gens, stab_gens> is not transitive on 0..n-1")
            other_pts = set(range(n)) - {stab_pt}
            if not _bfs_transitive(n, [g[0] for g in stab_parsed], other_pts, 1 if stab_pt == 0 else 0):
                raise ValueError("G_{stab_point} is not transitive on {0..n-1} \\ {stab_point}")

        h_raw = pl["h_gens"]
        if not isinstance(h_raw, list) or len(h_raw) > 64:
            raise ValueError("h_gens must be a list of 0..64 generators")
        h_parsed = [
            _validate_mono_aut_dict(g, n, ff.Q, f"h_gens[{i}]", allow_frob=False)
            for i, g in enumerate(h_raw)
        ]

        has_swap = 0
        swap_parsed: tuple[list[int], list[int], int] | None = None
        if "swap_aut" in pl and pl["swap_aut"] is not None:
            swap_parsed = _validate_mono_aut_dict(pl["swap_aut"], n, ff.Q, "swap_aut", allow_frob=True, m=ff.m)
            if {swap_parsed[0][c] for c in I0} != set(I1):
                raise ValueError("swap_aut does not map info_set_0 bijectively onto I_1")
            _check_preserves(swap_parsed[0], swap_parsed[1], swap_parsed[2], "swap_aut")
            has_swap = 1

        for i, (pm, sc, fe) in enumerate(h_parsed):
            if {pm[c] for c in I0} != I0_set:
                raise ValueError(f"h_gens[{i}] does not stabilize info_set_0")
            _check_preserves(pm, sc, fe, f"h_gens[{i}]")

        aut_parsed: list[tuple[list[int], list[int], int]] = []
        if ("aut_gens" in pl) and (pl["aut_gens"] is not None):
            aut_raw = pl["aut_gens"]
            if not isinstance(aut_raw, list) or len(aut_raw) > 64:
                raise ValueError("aut_gens must be a list of 0..64 generators")
            aut_parsed = [
                _validate_mono_aut_dict(g, n, ff.Q, f"aut_gens[{i}]", allow_frob=True, m=ff.m)
                for i, g in enumerate(aut_raw)
            ]
            for i, (pm, sc, fe) in enumerate(aut_parsed):
                _check_deadline(deadline, f"aut_gens[{i}]")
                _check_hermitian_norm_const(ff, sc, f"aut_gens[{i}]")
                _check_preserves(pm, sc, fe, f"aut_gens[{i}]")
        use_v3 = (swap_parsed is not None and swap_parsed[2] not in (0, ff.m)) or any(
            fe not in (0, ff.m) for _, _, fe in aut_parsed
        )
        has_v2 = (len(aut_parsed) > 0) or use_v3
        if len(aut_parsed) > 0:
            _close_perm_group_strict(
                n,
                [g[0] for g in h_parsed] + [g[0] for g in aut_parsed],
                cap=_MAX_AUT_GROUP_V2,
                deadline=deadline,
            )

        # Format stdin for independent C++17 verifier
        if is_2trans:
            if use_v3:
                hdr = f"HERMITIAN_2TRANS_SYMBZ_V3 {p} {m} {n} {d} {has_swap} {len(trans_parsed)} {len(stab_parsed)} {stab_pt} {len(h_parsed)} {len(aut_parsed)}"
            elif has_v2:
                hdr = f"HERMITIAN_2TRANS_SYMBZ_V2 {p} {m} {n} {d} {has_swap} {len(trans_parsed)} {len(stab_parsed)} {stab_pt} {len(h_parsed)} {len(aut_parsed)}"
            else:
                hdr = f"HERMITIAN_2TRANS_SYMBZ {p} {m} {n} {d} {has_swap} {len(trans_parsed)} {len(stab_parsed)} {stab_pt} {len(h_parsed)}"
            pass_prefix = f"{marker} HERMITIAN_2TRANS_SYMBZ "
        else:
            if use_v3:
                hdr = f"HERMITIAN_2INF_SYMBZ_V3 {p} {m} {n} {d} {has_swap} {len(h_parsed)} {len(aut_parsed)}"
            elif has_v2:
                hdr = f"HERMITIAN_2INF_SYMBZ_V2 {p} {m} {n} {d} {has_swap} {len(h_parsed)} {len(aut_parsed)}"
            else:
                hdr = f"HERMITIAN_2INF_SYMBZ {p} {m} {n} {d} {has_swap} {len(h_parsed)}"
            pass_prefix = f"{marker} HERMITIAN_2INF_SYMBZ "
        lines = [
            hdr,
            " ".join(str(x) for x in mod_poly),
        ]
        for row in H:
            lines.append(" ".join(str(x) for x in row))
        lines.append(" ".join(str(x) for x in I0))
        if swap_parsed is not None:
            lines.append(
                " ".join(str(x) for x in swap_parsed[0])
                + " "
                + " ".join(str(x) for x in swap_parsed[1])
                + f" {_format_frob_cpp(swap_parsed[2], ff.m, use_v3)}"
            )
        if is_2trans:
            for pm, sc, _ in trans_parsed:
                lines.append(" ".join(str(x) for x in pm) + " " + " ".join(str(x) for x in sc))
            for pm, sc, _ in stab_parsed:
                lines.append(" ".join(str(x) for x in pm) + " " + " ".join(str(x) for x in sc))
        for pm, sc, _ in h_parsed:
            lines.append(" ".join(str(x) for x in pm) + " " + " ".join(str(x) for x in sc))
        if has_v2:
            for pm, sc, fe in aut_parsed:
                lines.append(" ".join(str(x) for x in pm) + " " + " ".join(str(x) for x in sc) + f" {_format_frob_cpp(fe, ff.m, use_v3)}")
        feed = "\n".join(lines) + "\n"

        proc = _run_cpp_verifier(
            exe,
            feed,
            threads=threads,
            max_ops=max_ops,
            timeout_sec=timeout_sec,
            deadline=deadline,
            force_scalar=force_scalar,
            force_cpu=force_cpu,
            part=part,
            use_gpu=use_gpu,
        )
        out_line = (proc.stdout or "").strip().splitlines()
        first_line = out_line[0] if out_line else ""
        if proc.returncode != expected_rc or not first_line.startswith(pass_prefix):
            raise ValueError(
                f"w17_sym_bz C++ verifier rejected {wid} (rc={proc.returncode}): "
                f"{first_line or (proc.stderr or '').strip()}"
            )
        kv = _parse_pass_kv(first_line)
        div = 2 if q == 2 else 1
        if is_2trans:
            exp_w_var = compute_w_var_exact(n, d, div)
            if int(kv.get("d", "-1")) != d or int(kv.get("w_var", "-1")) != exp_w_var:
                raise ValueError(f"C++ verifier summary mismatch on {wid}: {first_line}")
            return {
                "id": wid,
                "kind": kind,
                "q": q,
                "n": n,
                "k": 0,
                "d": d,
                "pure_to": d,
                "mode": "pure",
                "family": fam,
                "algo": "hermitian_2trans_symbz",
                "w_var": exp_w_var,
                "h_ord": int(kv.get("h_ord", "1")),
                "ops": int(kv.get("ops", "0")),
            }
        exp_w_max = compute_w_pigeonhole_exact(d, div)
        if int(kv.get("d", "-1")) != d or int(kv.get("w_max", "-1")) != exp_w_max:
            raise ValueError(f"C++ verifier summary mismatch on {wid}: {first_line}")
        return {
            "id": wid,
            "kind": kind,
            "q": q,
            "n": n,
            "k": 0,
            "d": d,
            "pure_to": d,
            "mode": "pure",
            "family": fam,
            "algo": "hermitian_2inf_symbz",
            "w_max": exp_w_max,
            "h0_ord": int(kv.get("h0_ord", "1")),
            "h1_ord": int(kv.get("h1_ord", "1")),
            "ops": int(kv.get("ops", "0")),
        }

    if kind == "hermitian_orbit_bz":
        if fam != "fq2_hermitian":
            raise ValueError(f"hermitian_orbit_bz requires family='fq2_hermitian', got {fam!r}")
        req_pl = {"mod_poly", "H", "info_sets", "cover_gens", "stab_gens"}
        opt_pl = {"aut_gens", "free_cols"}
        if not req_pl.issubset(pl.keys()) or not set(pl.keys()).issubset(req_pl | opt_pl):
            raise ValueError(f"hermitian_orbit_bz payload keys mismatch: {sorted(pl.keys())}")
        is_v2 = ("aut_gens" in pl) or ("free_cols" in pl)

        r_H = (n - k) // 2
        k_dual = n - r_H
        mod_poly_raw = pl["mod_poly"]
        if not isinstance(mod_poly_raw, list) or len(mod_poly_raw) != 2 * m + 1:
            raise ValueError("Invalid mod_poly length")
        mod_poly = [_require_int(x, "mod_poly") for x in mod_poly_raw]
        ff = _ExactFQ2(p, m, mod_poly, deadline=deadline)

        H_raw = pl["H"]
        if not isinstance(H_raw, list) or len(H_raw) != r_H:
            raise ValueError(f"H must have {r_H} rows")
        H_mat: list[list[int]] = []
        for r_i, row in enumerate(H_raw):
            if not isinstance(row, list) or len(row) != n:
                raise ValueError(f"H[{r_i}] must have length {n}")
            r_ints = [_require_int(v, f"H[{r_i}]") for v in row]
            if any(not (0 <= v < ff.Q) for v in r_ints):
                raise ValueError(f"H[{r_i}] entry out of range 0..{ff.Q-1}")
            H_mat.append(r_ints)

        # Pure-Python independent check: rank(H) == r_H and H * H^dagger == 0
        H_rref, H_pivs = ff.rref(H_mat, list(range(n)), deadline=deadline)
        if len(H_pivs) != r_H:
            raise ValueError(f"H rank {len(H_pivs)} != {r_H}")
        for a in range(r_H):
            ha = H_mat[a]
            for b in range(a, r_H):
                hb = H_mat[b]
                acc = 0
                for c in range(n):
                    if ha[c] and hb[c]:
                        acc = ff.add[acc][ff.mul[ha[c]][ff.conj[hb[c]]]]
                if acc != 0:
                    raise ValueError(f"H not Hermitian self-orthogonal at ({a},{b})")

        # Build exact dual basis G_dual of D = C^{perp_H} = ker(H^*)
        H_conj = [[ff.conj[v] for v in row] for row in H_mat]
        G_dual = ff.nullspace(H_conj, n)
        if len(G_dual) != k_dual:
            raise ValueError(f"Dual basis dim {len(G_dual)} != {k_dual}")
        Gd_rref, Gd_pivs = ff.rref(G_dual, list(range(n)), deadline=deadline)
        if len(Gd_pivs) != k_dual:
            raise ValueError(f"Dual basis rank {len(Gd_pivs)} != {k_dual}")

        def _check_preserves_D(perm: list[int], scale: list[int], fe: int, label: str) -> None:
            for row in G_dual:
                img = [0] * n
                for j in range(n):
                    v = ff.mul[row[j]][scale[j]]
                    if fe > 0:
                        v = ff.frob[fe][v]
                    img[perm[j]] = v
                if not ff.in_rowspace(Gd_rref, Gd_pivs, img):
                    raise ValueError(f"{label} does not preserve dual code D = ker(H^*)")

        cover_raw = pl["cover_gens"]
        if not isinstance(cover_raw, list) or len(cover_raw) > 64:
            raise ValueError("cover_gens must be a list of 0..64 generators")
        cover_parsed = [
            _validate_mono_aut_dict(g, n, ff.Q, f"cover_gens[{i}]", allow_frob=True, m=ff.m)
            for i, g in enumerate(cover_raw)
        ]
        use_v3 = False
        for i, (pm, sc, fe) in enumerate(cover_parsed):
            if fe not in (0, ff.m):
                use_v3 = True
                is_v2 = True
            _check_preserves_D(pm, sc, fe, f"cover_gens[{i}]")

        aut_parsed: list[tuple[list[int], list[int], int]] = []
        if "aut_gens" in pl and pl["aut_gens"] is not None:
            aut_raw = pl["aut_gens"]
            if not isinstance(aut_raw, list) or len(aut_raw) > 64:
                raise ValueError("aut_gens must be a list of 0..64 generators")
            aut_parsed = [
                _validate_mono_aut_dict(g, n, ff.Q, f"aut_gens[{i}]", allow_frob=True, m=ff.m)
                for i, g in enumerate(aut_raw)
            ]
            for i, (pm, sc, fe) in enumerate(aut_parsed):
                if fe not in (0, ff.m):
                    use_v3 = True
                    is_v2 = True
                _check_hermitian_norm_const(ff, sc, f"aut_gens[{i}]")
                _check_preserves_dual_nullspace(ff, H_conj, G_dual, n, pm, sc, fe, f"aut_gens[{i}]")
                _check_preserves_D(pm, sc, fe, f"aut_gens[{i}]")
                for row in H_mat:
                    img = [0] * n
                    for j in range(n):
                        v = ff.mul[row[j]][sc[j]]
                        if fe > 0:
                            v = ff.frob[fe][v]
                        img[pm[j]] = v
                    if not ff.in_rowspace(H_rref, H_pivs, img):
                        raise ValueError(f"aut_gens[{i}] does not preserve C = rowspace(H)")

        aut_cap = _MAX_AUT_GROUP_V2 if aut_parsed else _MAX_AUT_GROUP
        A_elems = _close_perm_group_strict(
            n,
            [g[0] for g in cover_parsed] + [g[0] for g in aut_parsed],
            cap=aut_cap,
            deadline=deadline,
        )

        info_raw = pl["info_sets"]
        stab_raw = pl["stab_gens"]
        if not isinstance(info_raw, list) or not (1 <= len(info_raw) <= 16):
            raise ValueError("info_sets must be a list of 1..16 information sets")
        if not isinstance(stab_raw, list) or len(stab_raw) != len(info_raw):
            raise ValueError("stab_gens must match info_sets length")
        free_raw = pl.get("free_cols")
        if free_raw is not None:
            if not isinstance(free_raw, list) or len(free_raw) != len(info_raw):
                raise ValueError("free_cols must match info_sets length")

        info_sets: list[list[int]] = []
        free_cols_all: list[list[int]] = []
        u_sets: list[list[int]] = []
        stab_parsed_all: list[list[tuple[list[int], list[int], int]]] = []
        for t, (It_raw, st_list_raw) in enumerate(zip(info_raw, stab_raw)):
            if not isinstance(It_raw, list) or len(It_raw) != k_dual:
                raise ValueError(f"info_sets[{t}] must have length {k_dual}")
            It = [_require_int(x, f"info_sets[{t}]") for x in It_raw]
            It_set = set(It)
            if len(It_set) != k_dual or any(not (0 <= x < n) for x in It):
                raise ValueError(f"info_sets[{t}] must contain {k_dual} distinct indices in 0..{n-1}")
            Ft: list[int] = []
            if free_raw is not None:
                ft_raw = free_raw[t]
                if not isinstance(ft_raw, list) or len(ft_raw) > 2 or len(ft_raw) >= k_dual:
                    raise ValueError(f"free_cols[{t}] must have length 0..min(2, k_dual-1)")
                Ft = [_require_int(x, f"free_cols[{t}]") for x in ft_raw]
                if len(set(Ft)) != len(Ft) or any(x not in It_set for x in Ft):
                    raise ValueError(f"free_cols[{t}] must be distinct elements of info_sets[{t}]")
            Ft_set = set(Ft)
            Ut = [c for c in It if c not in Ft_set]
            Ut_set = set(Ut)
            other_t = [c for c in range(n) if c not in It_set]
            _, piv_t = ff.rref(G_dual, Ut + Ft + other_t, deadline=deadline)
            if piv_t != Ut + Ft:
                raise ValueError(f"info_sets[{t}] does not have full rank {k_dual} on D")
            info_sets.append(It)
            free_cols_all.append(Ft)
            u_sets.append(Ut)

            if not isinstance(st_list_raw, list) or len(st_list_raw) > 64:
                raise ValueError(f"stab_gens[{t}] must be a list of 0..64 generators")
            st_parsed = [
                _validate_mono_aut_dict(g, n, ff.Q, f"stab_gens[{t}][{si}]", allow_frob=True, m=ff.m)
                for si, g in enumerate(st_list_raw)
            ]
            for si, (pm, sc, fe) in enumerate(st_parsed):
                if fe not in (0, ff.m):
                    use_v3 = True
                    is_v2 = True
                if {pm[c] for c in Ut} != Ut_set:
                    raise ValueError(f"stab_gens[{t}][{si}] does not stabilize info_sets[{t}]")
                _check_preserves_D(pm, sc, fe, f"stab_gens[{t}][{si}]")
            stab_parsed_all.append(st_parsed)

        # Compute exact orbit coverage multiplicity and pigeonhole depth in Python
        cov = [0] * n
        for Ut in u_sets:
            for ai, a_perm in enumerate(A_elems):
                if (ai & 255) == 0:
                    _check_deadline(deadline, "hermitian_orbit_bz.coverage")
                for col in Ut:
                    cov[a_perm[col]] += 1
        exp_m_max = max(cov)
        denom = len(info_sets) * len(A_elems)
        div = 2 if (q == 2 and k == 0) else 1
        max_k_u = max(len(Ut) for Ut in u_sets)
        exp_w_max = compute_w_orbit_exact(exp_m_max, denom, d, div, max_k_u)

        if use_v3:
            mode_hdr = "HERMITIAN_ORBIT_BZ_V3"
        elif is_v2:
            mode_hdr = "HERMITIAN_ORBIT_BZ_V2"
        else:
            mode_hdr = "HERMITIAN_ORBIT_BZ"
        lines = [
            f"{mode_hdr} {p} {m} {n} {k} {d} {len(info_sets)} {len(cover_parsed)}",
            " ".join(str(x) for x in mod_poly),
        ]
        for row in H_mat:
            lines.append(" ".join(str(x) for x in row))
        for pm, sc, fe in cover_parsed:
            lines.append(" ".join(str(x) for x in pm) + " " + " ".join(str(x) for x in sc) + f" {_format_frob_cpp(fe, ff.m, use_v3)}")
        if is_v2:
            lines.append(str(len(aut_parsed)))
            for pm, sc, fe in aut_parsed:
                lines.append(" ".join(str(x) for x in pm) + " " + " ".join(str(x) for x in sc) + f" {_format_frob_cpp(fe, ff.m, use_v3)}")
        for t, (It, st_parsed) in enumerate(zip(info_sets, stab_parsed_all)):
            lines.append(" ".join(str(x) for x in It))
            if is_v2:
                ft = free_cols_all[t]
                lines.append(str(len(ft)) + ((" " + " ".join(str(x) for x in ft)) if ft else ""))
            lines.append(str(len(st_parsed)))
            for pm, sc, fe in st_parsed:
                lines.append(" ".join(str(x) for x in pm) + " " + " ".join(str(x) for x in sc) + f" {_format_frob_cpp(fe, ff.m, use_v3)}")
        feed = "\n".join(lines) + "\n"

        proc = _run_cpp_verifier(
            exe,
            feed,
            threads=threads,
            max_ops=max_ops,
            timeout_sec=timeout_sec,
            deadline=deadline,
            force_scalar=force_scalar,
            force_cpu=force_cpu,
            part=part,
            use_gpu=use_gpu,
        )
        out_line = (proc.stdout or "").strip().splitlines()
        first_line = out_line[0] if out_line else ""
        if proc.returncode != expected_rc or not first_line.startswith(f"{marker} HERMITIAN_ORBIT_BZ "):
            raise ValueError(
                f"w17_sym_bz C++ verifier rejected {wid} (rc={proc.returncode}): "
                f"{first_line or (proc.stderr or '').strip()}"
            )
        kv = _parse_pass_kv(first_line)
        if (
            int(kv.get("d", "-1")) != d
            or int(kv.get("k", "-1")) != k
            or int(kv.get("w_max", "-1")) != exp_w_max
            or int(kv.get("m_max", "-1")) != exp_m_max
            or int(kv.get("a_ord", "-1")) != len(A_elems)
            or int(kv.get("n_info", "-1")) != len(info_sets)
        ):
            raise ValueError(f"C++ verifier summary mismatch on {wid}: {first_line}")
        return {
            "id": wid,
            "kind": kind,
            "q": q,
            "n": n,
            "k": k,
            "d": d,
            "pure_to": d,
            "mode": "pure",
            "family": fam,
            "algo": "hermitian_orbit_bz",
            "w_max": exp_w_max,
            "m_max": exp_m_max,
            "a_ord": len(A_elems),
            "n_info": len(info_sets),
            "ops": int(kv.get("ops", "0")),
        }

    if kind == "hermitian_cx_orbit_bz":
        if fam != "fq2_hermitian":
            raise ValueError(f"hermitian_cx_orbit_bz requires family='fq2_hermitian', got {fam!r}")
        req_pl = {
            "mod_poly",
            "n_base",
            "H_0",
            "U",
            "d_1",
            "d_2",
            "hull_dual_cert",
            "base_dual_cert",
            "aux",
        }
        if set(pl.keys()) != req_pl:
            raise ValueError(f"hermitian_cx_orbit_bz payload keys mismatch: {sorted(pl.keys())}")

        mod_poly_raw = pl["mod_poly"]
        if not isinstance(mod_poly_raw, list) or len(mod_poly_raw) != 2 * m + 1:
            raise ValueError("Invalid mod_poly length")
        mod_poly = [_require_int(x, "mod_poly") for x in mod_poly_raw]
        ff = _ExactFQ2(p, m, mod_poly)

        n_base = _require_int(pl["n_base"], "n_base")
        if not (1 <= n_base < n):
            raise ValueError(f"n_base={n_base} outside [1, {n - 1}]")
        H_0 = _validate_matrix_fq2(pl["H_0"], "H_0", n_base, ff.Q, allow_empty=True)
        U = _validate_matrix_fq2(pl["U"], "U", n_base, ff.Q, allow_empty=False)
        r_0 = len(H_0)
        e = len(U)
        if 2 * r_0 + e > n_base:
            raise ValueError(f"2*r_0 + e = {2 * r_0 + e} > n_base = {n_base}")
        if k != n_base - 2 * r_0 - e:
            raise ValueError(f"k={k} != n_base - 2*r_0 - e = {n_base - 2 * r_0 - e}")

        # Pure-Python independent check: rank(H_0)==r_0, H_0 H_0^dagger==0,
        # rank([H_0; U])==r_0+e, U H_0^dagger==0, and P_U (U U^dagger) P_U^dagger == -I_e
        if r_0 > 0:
            if ff.rank(H_0, n_base) != r_0:
                raise ValueError(f"H_0 rank < r_0={r_0}")
            for a in range(r_0):
                for b in range(a, r_0):
                    if ff.hdot(H_0[a], H_0[b]) != 0:
                        raise ValueError(f"H_0 not Hermitian self-orthogonal at ({a},{b})")
        H_all = H_0 + U
        if ff.rank(H_all, n_base) != r_0 + e:
            raise ValueError(f"rank([H_0; U]) != {r_0 + e}")
        for a in range(e):
            for b in range(r_0):
                if ff.hdot(U[a], H_0[b]) != 0:
                    raise ValueError(f"U not Hermitian-orthogonal to H_0 at ({a},{b})")
        G_U = [[ff.hdot(U[i], U[j]) for j in range(e)] for i in range(e)]
        ff.herm_congruence(G_U, ff.neg[1])

        d_1 = _require_int(pl["d_1"], "d_1")
        d_2 = _require_int(pl["d_2"], "d_2")
        if not (1 <= d_1 <= r_0 + 1):
            raise ValueError(f"d_1={d_1} outside [1, r_0+1={r_0 + 1}]")
        if not (d_1 <= d_2 <= r_0 + e + 1):
            raise ValueError(f"d_2={d_2} outside [d_1={d_1}, r_0+e+1={r_0 + e + 1}]")

        aux = pl["aux"]
        if not isinstance(aux, dict):
            raise ValueError("aux must be a JSON object")
        aux_type_str = aux.get("type")
        if aux_type_str not in ("trivial_I_e", "explicit"):
            raise ValueError(f"Invalid aux.type={aux_type_str!r}")

        aux_type_int = 0
        S_a: list[list[int]] = []
        L_a: list[list[int]] = []
        cert_a_data: tuple[Any, ...] | None = None
        exp_wa = 0
        any_cx_v2 = False
        any_cx_v3 = False
        if aux_type_str == "trivial_I_e":
            if set(aux.keys()) != {"type", "e"}:
                raise ValueError(f"aux (trivial_I_e) requires exact keys ['e', 'type'], got {sorted(aux.keys())}")
            aux_e = _require_int(aux["e"], "aux.e")
            if aux_e != e:
                raise ValueError(f"aux.e={aux_e} != len(U)={e}")
            n_a = e
            d_a = 1
            if n != n_base + e:
                raise ValueError(f"trivial_I_e requires n={n_base + e}, got n={n}")
            if pure_to != d or mode != "pure":
                raise ValueError(f"trivial_I_e requires pure_to == d ({d}) and mode='pure'")
        else:
            aux_type_int = 1
            req_aux = {"type", "e", "n_a", "d_a", "S_a", "L_a", "aux_dual_cert"}
            if set(aux.keys()) != req_aux:
                raise ValueError(f"aux (explicit) requires exact keys {sorted(req_aux)}, got {sorted(aux.keys())}")
            aux_e = _require_int(aux["e"], "aux.e")
            if aux_e != e:
                raise ValueError(f"aux.e={aux_e} != len(U)={e}")
            n_a = _require_int(aux["n_a"], "aux.n_a")
            d_a = _require_int(aux["d_a"], "aux.d_a")
            if n != n_base + n_a:
                raise ValueError(f"explicit aux requires n={n_base + n_a}, got n={n}")
            if n_a < e or (n_a - e) % 2 != 0:
                raise ValueError(f"explicit aux requires n_a >= e with (n_a - e) even, got n_a={n_a}, e={e}")
            m_a = (n_a - e) // 2
            d_sa = _quantum_singleton(n_a, e)
            if not (1 <= d_a <= d_sa):
                raise ValueError(f"aux.d_a={d_a} outside [1, d_S={d_sa}]")
            if not (1 <= pure_to <= min(d, d_a)):
                raise ValueError(f"pure_to={pure_to} outside [1, min(d={d}, d_a={d_a})]")

            S_a = _validate_matrix_fq2(aux["S_a"], "aux.S_a", n_a, ff.Q, allow_empty=(m_a == 0))
            L_a = _validate_matrix_fq2(aux["L_a"], "aux.L_a", n_a, ff.Q, allow_empty=False)
            if len(S_a) != m_a or len(L_a) != e:
                raise ValueError(f"aux matrix row count mismatch: len(S_a)={len(S_a)}/{m_a}, len(L_a)={len(L_a)}/{e}")
            if m_a > 0:
                if ff.rank(S_a, n_a, deadline=deadline) != m_a:
                    raise ValueError(f"aux S_a rank < m_a={m_a}")
                for a in range(m_a):
                    for b in range(a, m_a):
                        if ff.hdot(S_a[a], S_a[b]) != 0:
                            raise ValueError(f"aux S_a not Hermitian self-orthogonal at ({a},{b})")
            if ff.rank(S_a + L_a, n_a, deadline=deadline) != m_a + e:
                raise ValueError(f"rank([S_a; L_a]) != {m_a + e}")
            for a in range(e):
                for b in range(m_a):
                    if ff.hdot(L_a[a], S_a[b]) != 0:
                        raise ValueError(f"aux L_a not Hermitian-orthogonal to S_a at ({a},{b})")
            G_L = [[ff.hdot(L_a[i], L_a[j]) for j in range(e)] for i in range(e)]
            ff.herm_congruence(G_L, 1, deadline=deadline)

            aux_cert_raw = aux["aux_dual_cert"]
            if d_a == 1:
                if aux_cert_raw is not None:
                    raise ValueError("aux.aux_dual_cert must be null when d_a == 1")
            else:
                info_a, cov_a, aut_a, fr_a, stab_a, exp_wa, v2_a, v3_a = _validate_linear_orbit_cert(
                    ff, n_a, S_a, d_a, aux_cert_raw, "aux.aux_dual_cert",
                    require_herm_isometry=True, require_herm_so_code=(m_a > 0), deadline=deadline,
                )
                cert_a_data = (info_a, cov_a, aut_a, fr_a, stab_a)
                any_cx_v2 = any_cx_v2 or v2_a
                any_cx_v3 = any_cx_v3 or v3_a

        d_bound = min(d_2, d_1 + d_a)
        if d > d_bound:
            raise ValueError(f"claimed d={d} > min(d_2={d_2}, d_1+d_a={d_1 + d_a})")

        cert_1_data: tuple[Any, ...] | None = None
        exp_w1 = 0
        c1_raw = pl["hull_dual_cert"]
        if d_1 == 1:
            if c1_raw is not None:
                raise ValueError("hull_dual_cert must be null when d_1 == 1")
        else:
            info_1, cov_1, aut_1, fr_1, stab_1, exp_w1, v2_1, v3_1 = _validate_linear_orbit_cert(
                ff, n_base, H_0, d_1, c1_raw, "hull_dual_cert",
                require_herm_isometry=True, require_herm_so_code=(r_0 > 0), deadline=deadline,
            )
            cert_1_data = (info_1, cov_1, aut_1, fr_1, stab_1)
            any_cx_v2 = any_cx_v2 or v2_1
            any_cx_v3 = any_cx_v3 or v3_1

        cert_2_data: tuple[Any, ...] | None = None
        exp_w2 = 0
        c2_raw = pl["base_dual_cert"]
        if d_2 == 1 or (r_0 + e) == n_base:
            if c2_raw is not None:
                raise ValueError("base_dual_cert must be null when d_2 == 1 or r_0 + e == n_base")
        else:
            info_2, cov_2, aut_2, fr_2, stab_2, exp_w2, v2_2, v3_2 = _validate_linear_orbit_cert(
                ff, n_base, H_all, d_2, c2_raw, "base_dual_cert",
                require_herm_isometry=True, require_herm_so_code=False, deadline=deadline,
            )
            cert_2_data = (info_2, cov_2, aut_2, fr_2, stab_2)
            any_cx_v2 = any_cx_v2 or v2_2
            any_cx_v3 = any_cx_v3 or v3_2

        cert_1_lines = (
            _format_linear_orbit_cert_lines(
                cert_1_data[0], cert_1_data[1], cert_1_data[4],
                m=ff.m, is_v2=any_cx_v2, prime_frob=any_cx_v3, aut_parsed=cert_1_data[2], free_cols_all=cert_1_data[3],
            )
            if cert_1_data is not None
            else []
        )
        cert_2_lines = (
            _format_linear_orbit_cert_lines(
                cert_2_data[0], cert_2_data[1], cert_2_data[4],
                m=ff.m, is_v2=any_cx_v2, prime_frob=any_cx_v3, aut_parsed=cert_2_data[2], free_cols_all=cert_2_data[3],
            )
            if cert_2_data is not None
            else []
        )
        cert_a_lines = (
            _format_linear_orbit_cert_lines(
                cert_a_data[0], cert_a_data[1], cert_a_data[4],
                m=ff.m, is_v2=any_cx_v2, prime_frob=any_cx_v3, aut_parsed=cert_a_data[2], free_cols_all=cert_a_data[3],
            )
            if cert_a_data is not None
            else []
        )

        is_pure_int = 1 if mode == "pure" else 0
        if any_cx_v3:
            cx_hdr = "HERMITIAN_CX_ORBIT_BZ_V3"
        elif any_cx_v2:
            cx_hdr = "HERMITIAN_CX_ORBIT_BZ_V2"
        else:
            cx_hdr = "HERMITIAN_CX_ORBIT_BZ"
        lines = [
            f"{cx_hdr} {p} {m} {n} {k} {d} {pure_to} {is_pure_int} "
            f"{n_base} {r_0} {e} {d_1} {d_2} {aux_type_int} {n_a} {d_a}",
            " ".join(str(x) for x in mod_poly),
        ]
        for row in H_0:
            lines.append(" ".join(str(x) for x in row))
        for row in U:
            lines.append(" ".join(str(x) for x in row))
        lines.extend(cert_1_lines)
        lines.extend(cert_2_lines)
        if aux_type_int == 1:
            for row in S_a:
                lines.append(" ".join(str(x) for x in row))
            for row in L_a:
                lines.append(" ".join(str(x) for x in row))
            lines.extend(cert_a_lines)
        feed = "\n".join(lines) + "\n"

        proc = _run_cpp_verifier(
            exe,
            feed,
            threads=threads,
            max_ops=max_ops,
            timeout_sec=timeout_sec,
            deadline=deadline,
            force_scalar=force_scalar,
            force_cpu=force_cpu,
            part=part,
            use_gpu=use_gpu,
        )
        out_line = (proc.stdout or "").strip().splitlines()
        first_line = out_line[0] if out_line else ""
        if proc.returncode != expected_rc or not first_line.startswith(f"{marker} HERMITIAN_CX_ORBIT_BZ "):
            raise ValueError(
                f"w17_sym_bz C++ verifier rejected {wid} (rc={proc.returncode}): "
                f"{first_line or (proc.stderr or '').strip()}"
            )
        kv = _parse_pass_kv(first_line)
        if (
            int(kv.get("d", "-1")) != d
            or int(kv.get("pure_to", "-1")) != pure_to
            or int(kv.get("k", "-1")) != k
            or int(kv.get("d1", "-1")) != d_1
            or int(kv.get("d2", "-1")) != d_2
            or int(kv.get("da", "-1")) != d_a
            or int(kv.get("w1", "-1")) != exp_w1
            or int(kv.get("w2", "-1")) != exp_w2
            or int(kv.get("wa", "-1")) != exp_wa
        ):
            raise ValueError(f"C++ verifier summary mismatch on {wid}: {first_line}")
        return {
            "id": wid,
            "kind": kind,
            "q": q,
            "n": n,
            "k": k,
            "d": d,
            "pure_to": pure_to,
            "mode": mode,
            "family": fam,
            "algo": "hermitian_cx_orbit_bz",
            "n_base": n_base,
            "r_0": r_0,
            "e": e,
            "d_1": d_1,
            "d_2": d_2,
            "aux_type": aux_type_str,
            "n_a": n_a,
            "d_a": d_a,
            "w1": exp_w1,
            "w2": exp_w2,
            "wa": exp_wa,
            "ops": int(kv.get("ops", "0")),
        }

    if kind == "hermitian_plotkin_double":
        if fam != "fq2_hermitian":
            raise ValueError(f"hermitian_plotkin_double requires family='fq2_hermitian', got {fam!r}")
        if (n % 2) != 0:
            raise ValueError(f"hermitian_plotkin_double requires even n, got n={n}")
        req_pl = {"mod_poly", "n_base", "H", "omega", "d_dual", "d_stab", "dual_cert", "stab_cert"}
        if set(pl.keys()) != req_pl:
            raise ValueError(f"hermitian_plotkin_double payload keys mismatch: {sorted(pl.keys())}")

        mod_poly_raw = pl["mod_poly"]
        if not isinstance(mod_poly_raw, list) or len(mod_poly_raw) != 2 * m + 1:
            raise ValueError("Invalid mod_poly length")
        mod_poly = [_require_int(x, "mod_poly") for x in mod_poly_raw]
        ff = _ExactFQ2(p, m, mod_poly, deadline=deadline)

        n_base = _require_int(pl["n_base"], "n_base")
        if n_base != n // 2 or not (2 <= n_base <= _MAX_N):
            raise ValueError(f"n_base={n_base} must equal n//2 ({n // 2}) in [2, {_MAX_N}]")
        H_mat = _validate_matrix_fq2(pl["H"], "H", n_base, ff.Q, allow_empty=False)
        r_H = len(H_mat)
        if not (1 <= r_H <= n_base // 2):
            raise ValueError(f"H row count r_H={r_H} outside [1, {n_base // 2}]")
        omega = _require_int(pl["omega"], "omega")
        if not (1 <= omega < ff.Q) or ff.mul[omega][ff.conj[omega]] != ff.neg[1]:
            raise ValueError(f"omega={omega} does not satisfy omega^(q+1) == -1 in F_{ff.Q}")

        # Pure-Python independent check: rank(H)==r_H, H H^dagger==0, and G_dual = ker(H^*)
        if ff.rank(H_mat, n_base, deadline=deadline) != r_H:
            raise ValueError(f"H rank < r_H={r_H}")
        for a in range(r_H):
            for b in range(a, r_H):
                if ff.hdot(H_mat[a], H_mat[b]) != 0:
                    raise ValueError(f"H not Hermitian self-orthogonal at ({a},{b})")
        H_conj = [[ff.conj[v] for v in row] for row in H_mat]
        G_dual = ff.nullspace(H_conj, n_base)
        k_dual = n_base - r_H
        if len(G_dual) != k_dual or ff.rank(G_dual, n_base, deadline=deadline) != k_dual:
            raise ValueError(f"Dual basis rank/dim mismatch ({len(G_dual)} != {k_dual})")

        d_dual = _require_int(pl["d_dual"], "d_dual")
        d_stab = _require_int(pl["d_stab"], "d_stab")
        if not (1 <= d_dual <= r_H + 1):
            raise ValueError(f"d_dual={d_dual} outside [1, r_H+1={r_H + 1}]")
        if not (1 <= d_stab <= k_dual + 1):
            raise ValueError(f"d_stab={d_stab} outside [1, n_base-r_H+1={k_dual + 1}]")
        if d > min(2 * d_dual, d_stab):
            raise ValueError(f"claimed d={d} > min(2*d_dual={2 * d_dual}, d_stab={d_stab})")

        cert_d_data: tuple[Any, ...] | None = None
        exp_wd = 0
        cd_raw = pl["dual_cert"]
        if d_dual == 1:
            if cd_raw is not None:
                raise ValueError("dual_cert must be null when d_dual == 1")
        else:
            info_d, cov_d, aut_d, fr_d, stab_d, exp_wd, _, _ = _validate_linear_orbit_cert(
                ff, n_base, H_mat, d_dual, cd_raw, "dual_cert",
                div=1, require_herm_isometry=True, require_herm_so_code=True, deadline=deadline,
            )
            cert_d_data = (info_d, cov_d, aut_d, fr_d, stab_d)

        div_stab = 2 if q == 2 else 1
        cert_s_data: tuple[Any, ...] | None = None
        exp_ws = 0
        cs_raw = pl["stab_cert"]
        if d_stab == 1:
            if cs_raw is not None:
                raise ValueError("stab_cert must be null when d_stab == 1")
        else:
            info_s, cov_s, aut_s, fr_s, stab_s, exp_ws, _, _ = _validate_linear_orbit_cert(
                ff, n_base, G_dual, d_stab, cs_raw, "stab_cert",
                div=div_stab, require_herm_isometry=True, require_herm_so_code=False, deadline=deadline,
            )
            cert_s_data = (info_s, cov_s, aut_s, fr_s, stab_s)

        lines = [
            f"HERMITIAN_PLOTKIN_DOUBLE {p} {m} {n} {d} {n_base} {r_H} {omega} {d_dual} {d_stab}",
            " ".join(str(x) for x in mod_poly),
        ]
        for row in H_mat:
            lines.append(" ".join(str(x) for x in row))
        if cert_d_data is not None:
            lines.extend(
                _format_linear_orbit_cert_lines(
                    cert_d_data[0], cert_d_data[1], cert_d_data[4],
                    m=ff.m, is_v2=True, prime_frob=True, aut_parsed=cert_d_data[2], free_cols_all=cert_d_data[3],
                )
            )
        if cert_s_data is not None:
            lines.extend(
                _format_linear_orbit_cert_lines(
                    cert_s_data[0], cert_s_data[1], cert_s_data[4],
                    m=ff.m, is_v2=True, prime_frob=True, aut_parsed=cert_s_data[2], free_cols_all=cert_s_data[3],
                )
            )
        feed = "\n".join(lines) + "\n"

        proc = _run_cpp_verifier(
            exe,
            feed,
            threads=threads,
            max_ops=max_ops,
            timeout_sec=timeout_sec,
            deadline=deadline,
            force_scalar=force_scalar,
            force_cpu=force_cpu,
            part=part,
            use_gpu=use_gpu,
        )
        out_line = (proc.stdout or "").strip().splitlines()
        first_line = out_line[0] if out_line else ""
        if proc.returncode != expected_rc or not first_line.startswith(f"{marker} HERMITIAN_PLOTKIN_DOUBLE "):
            raise ValueError(
                f"w17_sym_bz C++ verifier rejected {wid} (rc={proc.returncode}): "
                f"{first_line or (proc.stderr or '').strip()}"
            )
        kv = _parse_pass_kv(first_line)
        if (
            int(kv.get("d", "-1")) != d
            or int(kv.get("n", "-1")) != n
            or int(kv.get("n_base", "-1")) != n_base
            or int(kv.get("r", "-1")) != r_H
            or int(kv.get("d_dual", "-1")) != d_dual
            or int(kv.get("d_stab", "-1")) != d_stab
            or int(kv.get("w_d", "-1")) != exp_wd
            or int(kv.get("w_s", "-1")) != exp_ws
        ):
            raise ValueError(f"C++ verifier summary mismatch on {wid}: {first_line}")
        return {
            "id": wid,
            "kind": kind,
            "q": q,
            "n": n,
            "k": 0,
            "d": d,
            "pure_to": d,
            "mode": "pure",
            "family": fam,
            "algo": "hermitian_plotkin_double",
            "n_base": n_base,
            "r_H": r_H,
            "d_dual": d_dual,
            "d_stab": d_stab,
            "w_d": exp_wd,
            "w_s": exp_ws,
            "ops": int(kv.get("ops", "0")),
        }

    if kind == "hermitian_plotkin_cx":
        if fam != "fq2_hermitian":
            raise ValueError(f"hermitian_plotkin_cx requires family='fq2_hermitian', got {fam!r}")
        if (n % 2) != 0 or n < 6:
            raise ValueError(f"hermitian_plotkin_cx requires even n >= 6, got n={n}")
        req_pcx = {
            "mod_poly",
            "n_base",
            "H_A",
            "H_B_ext",
            "omega",
            "d_HB",
            "d_HA",
            "d_SB",
            "d_SA",
            "HB_cert",
            "HA_cert",
            "SB_cert",
            "SA_cert",
        }
        if set(pl.keys()) != req_pcx:
            raise ValueError(f"hermitian_plotkin_cx payload keys mismatch: {sorted(pl.keys())}")

        mod_poly_raw = pl["mod_poly"]
        if not isinstance(mod_poly_raw, list) or len(mod_poly_raw) != 2 * m + 1:
            raise ValueError("Invalid mod_poly length")
        mod_poly = [_require_int(x, "mod_poly") for x in mod_poly_raw]
        ff = _ExactFQ2(p, m, mod_poly, deadline=deadline)

        n_base = _require_int(pl["n_base"], "n_base")
        if not (2 <= n_base <= _MAX_N):
            raise ValueError(f"n_base={n_base} outside [2, {_MAX_N}]")
        H_A = _validate_matrix_fq2(pl["H_A"], "H_A", n_base, ff.Q, allow_empty=False)
        H_B_ext = _validate_matrix_fq2(pl["H_B_ext"], "H_B_ext", n_base, ff.Q, allow_empty=True)
        r_A = len(H_A)
        r_ext = len(H_B_ext)
        r_B = r_A + r_ext
        if r_A + r_B >= n_base:
            raise ValueError(
                f"hermitian_plotkin_cx requires r_A + r_B < n_base (e >= 1), got r_A={r_A}, r_B={r_B}, n_base={n_base}"
            )
        e = n_base - (r_A + r_B)
        if n != 2 * n_base + 2 * e:
            raise ValueError(
                f"hermitian_plotkin_cx requires n == 2*n_base + 2*e ({2 * n_base + 2 * e}), got n={n}"
            )
        omega = _require_int(pl["omega"], "omega")
        if not (1 <= omega < ff.Q) or ff.mul[omega][ff.conj[omega]] != ff.neg[1]:
            raise ValueError(f"omega={omega} does not satisfy omega^(q+1) == -1 in F_{ff.Q}")

        H_B = H_A + H_B_ext
        if ff.rank(H_A, n_base, deadline=deadline) != r_A:
            raise ValueError(f"H_A rank < r_A={r_A}")
        if ff.rank(H_B, n_base, deadline=deadline) != r_B:
            raise ValueError(f"H_B rank < r_B={r_B}")
        for a in range(r_A):
            for b in range(r_B):
                if ff.hdot(H_A[a], H_B[b]) != 0:
                    raise ValueError(f"H_A not Hermitian orthogonal to H_B at ({a},{b})")

        H_A_conj = [[ff.conj[v] for v in row] for row in H_A]
        H_B_conj = [[ff.conj[v] for v in row] for row in H_B]
        S_B = ff.nullspace(H_A_conj, n_base)
        S_A = ff.nullspace(H_B_conj, n_base)
        if len(S_B) != n_base - r_A or ff.rank(S_B, n_base, deadline=deadline) != n_base - r_A:
            raise ValueError("S_B = H_A^{perp_H} basis rank/dim mismatch")
        if len(S_A) != n_base - r_B or ff.rank(S_A, n_base, deadline=deadline) != n_base - r_B:
            raise ValueError("S_A = H_B^{perp_H} basis rank/dim mismatch")

        d_HB = _require_int(pl["d_HB"], "d_HB")
        d_HA = _require_int(pl["d_HA"], "d_HA")
        d_SB = _require_int(pl["d_SB"], "d_SB")
        d_SA = _require_int(pl["d_SA"], "d_SA")
        if not (1 <= d_HB <= n_base - r_B + 1):
            raise ValueError(f"d_HB={d_HB} outside [1, {n_base - r_B + 1}]")
        if not (1 <= d_HA <= n_base - r_A + 1):
            raise ValueError(f"d_HA={d_HA} outside [1, {n_base - r_A + 1}]")
        if not (1 <= d_SB <= r_A + 1):
            raise ValueError(f"d_SB={d_SB} outside [1, {r_A + 1}]")
        if not (1 <= d_SA <= r_B + 1):
            raise ValueError(f"d_SA={d_SA} outside [1, {r_B + 1}]")
        d_bound = min(2 * d_HB, d_HA, 2 * d_SB + 1, d_SA + 1)
        if d > d_bound:
            raise ValueError(
                f"claimed d={d} > min(2*d_HB={2 * d_HB}, d_HA={d_HA}, 2*d_SB+1={2 * d_SB + 1}, d_SA+1={d_SA + 1})"
            )

        def _val_sub(
            parity_mat: list[list[int]], target_d: int, raw_cert: Any, label: str, div_val: int
        ) -> tuple[tuple[Any, ...] | None, int]:
            if target_d == 1:
                if raw_cert is not None:
                    raise ValueError(f"{label} must be null when target distance == 1")
                return None, 0
            info_c, cov_c, aut_c, fr_c, stab_c, exp_wc, _, _ = _validate_linear_orbit_cert(
                ff, n_base, parity_mat, target_d, raw_cert, label,
                div=div_val, require_herm_isometry=False, require_herm_so_code=False, deadline=deadline,
            )
            return (info_c, cov_c, aut_c, fr_c, stab_c), exp_wc

        c_HB, exp_wHB = _val_sub(S_A, d_HB, pl["HB_cert"], "HB_cert", 1)
        c_HA, exp_wHA = _val_sub(S_B, d_HA, pl["HA_cert"], "HA_cert", 2 if q == 2 else 1)
        c_SB, exp_wSB = _val_sub(H_A, d_SB, pl["SB_cert"], "SB_cert", 1)
        c_SA, exp_wSA = _val_sub(H_B, d_SA, pl["SA_cert"], "SA_cert", 1)

        lines = [
            f"HERMITIAN_PLOTKIN_CX {p} {m} {n} {d} {n_base} {r_A} {r_ext} {omega} {d_HB} {d_HA} {d_SB} {d_SA}",
            " ".join(str(x) for x in mod_poly),
        ]
        for row in H_A:
            lines.append(" ".join(str(x) for x in row))
        for row in H_B_ext:
            lines.append(" ".join(str(x) for x in row))
        for cdata in (c_HB, c_HA, c_SB, c_SA):
            if cdata is not None:
                lines.extend(
                    _format_linear_orbit_cert_lines(
                        cdata[0], cdata[1], cdata[4],
                        m=ff.m, is_v2=True, prime_frob=True, aut_parsed=cdata[2], free_cols_all=cdata[3],
                    )
                )
        feed = "\n".join(lines) + "\n"

        proc = _run_cpp_verifier(
            exe,
            feed,
            threads=threads,
            max_ops=max_ops,
            timeout_sec=timeout_sec,
            deadline=deadline,
            force_scalar=force_scalar,
            force_cpu=force_cpu,
            part=part,
            use_gpu=use_gpu,
        )
        out_line = (proc.stdout or "").strip().splitlines()
        first_line = out_line[0] if out_line else ""
        if proc.returncode != expected_rc or not first_line.startswith(f"{marker} HERMITIAN_PLOTKIN_CX "):
            raise ValueError(
                f"w17_sym_bz C++ verifier rejected {wid} (rc={proc.returncode}): "
                f"{first_line or (proc.stderr or '').strip()}"
            )
        kv = _parse_pass_kv(first_line)
        if (
            int(kv.get("d", "-1")) != d
            or int(kv.get("n", "-1")) != n
            or int(kv.get("n_base", "-1")) != n_base
            or int(kv.get("r_A", "-1")) != r_A
            or int(kv.get("r_B", "-1")) != r_B
            or int(kv.get("e", "-1")) != e
            or int(kv.get("d_HB", "-1")) != d_HB
            or int(kv.get("d_HA", "-1")) != d_HA
            or int(kv.get("d_SB", "-1")) != d_SB
            or int(kv.get("d_SA", "-1")) != d_SA
            or int(kv.get("w_HB", "-1")) != exp_wHB
            or int(kv.get("w_HA", "-1")) != exp_wHA
            or int(kv.get("w_SB", "-1")) != exp_wSB
            or int(kv.get("w_SA", "-1")) != exp_wSA
        ):
            raise ValueError(f"C++ verifier summary mismatch on {wid}: {first_line}")
        return {
            "id": wid,
            "kind": kind,
            "q": q,
            "n": n,
            "k": 0,
            "d": d,
            "pure_to": d,
            "mode": "pure",
            "family": fam,
            "algo": "hermitian_plotkin_cx",
            "n_base": n_base,
            "r_A": r_A,
            "r_B": r_B,
            "e": e,
            "d_HB": d_HB,
            "d_HA": d_HA,
            "d_SB": d_SB,
            "d_SA": d_SA,
            "w_HB": exp_wHB,
            "w_HA": exp_wHA,
            "w_SB": exp_wSB,
            "w_SA": exp_wSA,
            "ops": int(kv.get("ops", "0")),
        }

    # Kind 2: paley_graph_3proj
    if q != 2 or p != 2 or m != 1:
        raise ValueError(f"paley_graph_3proj requires q=2, got q={q}")
    if fam not in ("graph_state", "additive_stabilizer"):
        raise ValueError(f"paley_graph_3proj requires family in ('graph_state','additive_stabilizer'), got {fam!r}")
    if set(pl.keys()) != {"A", "aut_gens"}:
        raise ValueError(f"paley_graph_3proj payload keys must be ['A', 'aut_gens'], got {sorted(pl.keys())}")
    A_raw = pl["A"]
    if not isinstance(A_raw, list) or len(A_raw) != n:
        raise ValueError(f"A must be an {n}x{n} binary matrix")
    A: list[list[int]] = []
    for i, row in enumerate(A_raw):
        if not isinstance(row, list) or len(row) != n:
            raise ValueError(f"A[{i}] must have length {n}")
        r_ints = [_require_int(v, f"A[{i}]") for v in row]
        if any(v not in (0, 1) for v in r_ints):
            raise ValueError(f"A[{i}] must be binary")
        A.append(r_ints)
    for i in range(n):
        if A[i][i] != 0:
            raise ValueError(f"A[{i}][{i}] must be 0")
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                raise ValueError(f"A not symmetric at ({i},{j})")

    aut_raw = pl["aut_gens"]
    if not isinstance(aut_raw, list) or len(aut_raw) > 64:
        raise ValueError("aut_gens must be a list of 0..64 permutations")
    auts: list[list[int]] = []
    for ai, pm_raw in enumerate(aut_raw):
        if not isinstance(pm_raw, list) or len(pm_raw) != n:
            raise ValueError(f"aut_gens[{ai}] must have length {n}")
        pm = [_require_int(x, f"aut_gens[{ai}]") for x in pm_raw]
        if sorted(pm) != list(range(n)):
            raise ValueError(f"aut_gens[{ai}] not a bijection on 0..{n-1}")
        for i in range(n):
            pi = pm[i]
            ai_row = A[i]
            api_row = A[pi]
            for j in range(n):
                if api_row[pm[j]] != ai_row[j]:
                    raise ValueError(f"aut_gens[{ai}] does not preserve adjacency matrix A")
        auts.append(pm)

    lines = [f"PALEY_3PROJ {n} {d} {len(auts)}"]
    for row in A:
        lines.append(" ".join(str(x) for x in row))
    for pm in auts:
        lines.append(" ".join(str(x) for x in pm))
    feed = "\n".join(lines) + "\n"

    proc = _run_cpp_verifier(
        exe,
        feed,
        threads=threads,
        max_ops=max_ops,
        timeout_sec=timeout_sec,
        deadline=deadline,
        force_scalar=force_scalar,
        force_cpu=force_cpu,
        part=part,
        use_gpu=use_gpu,
    )
    out_line = (proc.stdout or "").strip().splitlines()
    first_line = out_line[0] if out_line else ""
    if proc.returncode != expected_rc or not first_line.startswith(f"{marker} PALEY_3PROJ "):
        raise ValueError(
            f"w17_sym_bz C++ verifier rejected {wid} (rc={proc.returncode}): "
            f"{first_line or (proc.stderr or '').strip()}"
        )
    kv = _parse_pass_kv(first_line)
    exp_w_max = (2 * (d - 1)) // 3
    if int(kv.get("d", "-1")) != d or int(kv.get("w_max", "-1")) != exp_w_max:
        raise ValueError(f"C++ verifier summary mismatch on {wid}: {first_line}")
    return {
        "id": wid,
        "kind": kind,
        "q": 2,
        "n": n,
        "k": 0,
        "d": d,
        "pure_to": d,
        "mode": "pure",
        "family": fam,
        "algo": "paley_3proj",
        "w_max": exp_w_max,
        "aut_ord": int(kv.get("aut_ord", "1")),
        "ops": int(kv.get("ops", "0")),
    }
