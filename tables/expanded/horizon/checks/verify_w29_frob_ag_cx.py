"""Exact lower certificate verification for w29 frob ag cx."""
from __future__ import annotations

import functools
import math
import re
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
VALID_STABILIZER_FAMILIES: frozenset[str] = frozenset({
    "fq2_hermitian",
    "css",
    "graph_state",
    "fq_linear_stabilizer",
    "additive_stabilizer",
})
CAB_EQ_TYPES: frozenset[str] = frozenset({
    "kummer",
    "additive",
    "char2_hyperelliptic",
})
FROB_PFAFFIAN_AG_CX_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "q_out",
    "q",
    "p",
    "m",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "eq_type",
    "a",
    "b",
    "mod_poly",
    "f_coeffs",
    "y_terms",
    "h_coeffs",
    "supp",
    "r0",
    "r1",
    "d0",
    "d1",
    "e_p",
    "weights",
    "aux_cell_id",
})
WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")
MAX_FIELD_SIZE = 4096


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name}: expected strict int, got {type(val).__name__}")
    return int(val)


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def _prime_factors(n: int) -> list[int]:
    factors: list[int] = []
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            factors.append(d)
            while rem % d == 0:
                rem //= d
        d += 1 if d == 2 else 2
    if rem > 1:
        factors.append(rem)
    return factors


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _fp_strip(poly: list[int], p: int) -> list[int]:
    out = [c % p for c in poly]
    while out and out[-1] == 0:
        out.pop()
    return out


def _fp_poly_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] = a[i] % p
    for i in range(len(b)):
        out[i] = (out[i] - b[i]) % p
    return _fp_strip(out, p)


def _fp_poly_mod(a: list[int], b: list[int], p: int) -> list[int]:
    r = _fp_strip(a, p)
    b = _fp_strip(b, p)
    if not b:
        raise ValueError("Division by zero polynomial over F_p")
    db = len(b) - 1
    inv_lc = pow(b[-1], p - 2, p)
    while len(r) - 1 >= db and r:
        coef = (r[-1] * inv_lc) % p
        shift = len(r) - 1 - db
        for i in range(db + 1):
            r[shift + i] = (r[shift + i] - coef * b[i]) % p
        while r and r[-1] == 0:
            r.pop()
    return r


def _fp_poly_mul_mod(a: list[int], b: list[int], mod_poly: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    prod = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    prod[i + j] = (prod[i + j] + ai * bj) % p
    return _fp_poly_mod(prod, mod_poly, p)


def _fp_poly_pow_mod(base: list[int], exp: int, mod_poly: list[int], p: int) -> list[int]:
    res = [1]
    b = _fp_poly_mod(base, mod_poly, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _fp_poly_mul_mod(res, b, mod_poly, p)
        e >>= 1
        if e:
            b = _fp_poly_mul_mod(b, b, mod_poly, p)
    return res


def _fp_poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = _fp_strip(a, p)
    b = _fp_strip(b, p)
    while b:
        a, b = b, _fp_poly_mod(a, b, p)
    if a:
        inv_lc = pow(a[-1], p - 2, p)
        a = [(c * inv_lc) % p for c in a]
    return a


@functools.lru_cache(maxsize=256)
def _is_irreducible_fp(mod_poly: tuple[int, ...], p: int) -> bool:
    """Exact Rabin irreducibility test for monic polynomial over F_p."""
    if not _is_prime(p):
        return False
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] % p != 1:
        return False
    if deg == 1:
        return True
    mp = [c % p for c in mod_poly]
    x_poly = [0, 1]
    for pf in _prime_factors(deg):
        xp = _fp_poly_pow_mod(x_poly, p ** (deg // pf), mp, p)
        diff = _fp_poly_sub(xp, x_poly, p)
        if _fp_poly_gcd(diff, mp, p) != [1]:
            return False
    xp_full = _fp_poly_pow_mod(x_poly, p ** deg, mp, p)
    return _fp_poly_sub(xp_full, x_poly, p) == []


def _validate_mod_poly(raw: Any, p: int, deg: int, ctx: str) -> tuple[int, ...]:
    if deg < 2:
        raise ValueError(f"{ctx}: extension field degree must be >= 2, got {deg}")
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{ctx}: expected mod_poly of length {deg + 1}")
    coeffs = tuple(_require_int(c, f"{ctx}[{i}]") for i, c in enumerate(raw))
    if any(not (0 <= c < p) for c in coeffs) or coeffs[-1] != 1:
        raise ValueError(f"{ctx}: mod_poly must be monic over F_{p}")
    if not _is_irreducible_fp(coeffs, p):
        raise ValueError(f"{ctx}: mod_poly {list(coeffs)} is reducible over F_{p}")
    return coeffs


class ExactFiniteField:
    """Exact finite field F_{p^d} with log/exp tables and dense tables for size <= 256."""

    def __init__(self, p: int, mod_poly: tuple[int, ...]) -> None:
        if not _is_prime(p):
            raise ValueError(f"Characteristic p={p} is not prime")
        if not _is_irreducible_fp(mod_poly, p):
            raise ValueError(f"mod_poly {mod_poly} is not monic irreducible over F_{p}")
        self.p = p
        self.deg = len(mod_poly) - 1
        self.mod_poly = mod_poly
        self.size = p ** self.deg
        if self.size > MAX_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}")
        self.order = self.size - 1
        self._char2 = (p == 2)
        self._pows_p = [p ** i for i in range(self.deg)]

        self._to_vec: list[tuple[int, ...]] = []
        for x in range(self.size):
            tmp = x
            vec = []
            for _ in range(self.deg):
                vec.append(tmp % p)
                tmp //= p
            self._to_vec.append(tuple(vec))

        self.neg_tbl = [0] * self.size
        for x in range(self.size):
            if self._char2:
                self.neg_tbl[x] = x
            else:
                vx = self._to_vec[x]
                nv = 0
                for i in range(self.deg):
                    nv += ((-vx[i]) % p) * self._pows_p[i]
                self.neg_tbl[x] = nv

        facs = _prime_factors(self.order)
        gen = -1
        for cand in range(2, self.size):
            if self._raw_pow(cand, self.order) != 1:
                continue
            if all(self._raw_pow(cand, self.order // pf) != 1 for pf in facs):
                gen = cand
                break
        if gen < 0:
            raise ValueError(f"No primitive element found for F_{self.size}")
        self.prim = gen
        self.exp_tbl = [0] * (2 * self.order + 2)
        self.log_tbl = [-1] * self.size
        cur = 1
        for e in range(self.order):
            self.exp_tbl[e] = cur
            self.exp_tbl[e + self.order] = cur
            self.log_tbl[cur] = e
            cur = self._raw_mul(cur, gen)
        self.exp_tbl[2 * self.order] = 1
        self.inv_tbl = [0] + [self.exp_tbl[self.order - self.log_tbl[a]] for a in range(1, self.size)]

        if self.size <= 256:
            self.add_tbl: list[list[int]] | None = [
                [self._add_slow(a, b) for b in range(self.size)] for a in range(self.size)
            ]
            self.sub_tbl: list[list[int]] | None = [
                [self._sub_slow(a, b) for b in range(self.size)] for a in range(self.size)
            ]
            self.mul_tbl: list[list[int]] | None = [
                [self._mul_slow(a, b) for b in range(self.size)] for a in range(self.size)
            ]
        else:
            self.add_tbl = None
            self.sub_tbl = None
            self.mul_tbl = None

    def _raw_mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        p = self.p
        deg = self.deg
        mp = self.mod_poly
        va = self._to_vec[a]
        vb = self._to_vec[b]
        prod = [0] * (2 * deg - 1)
        for i in range(deg):
            ai = va[i]
            if ai:
                for j in range(deg):
                    bj = vb[j]
                    if bj:
                        prod[i + j] = (prod[i + j] + ai * bj) % p
        for k in range(2 * deg - 2, deg - 1, -1):
            ck = prod[k]
            if ck:
                shift = k - deg
                for i in range(deg):
                    if mp[i]:
                        prod[shift + i] = (prod[shift + i] - ck * mp[i]) % p
                prod[k] = 0
        res = 0
        for i in range(deg):
            res += prod[i] * self._pows_p[i]
        return res

    def _raw_pow(self, a: int, e: int) -> int:
        res = 1
        cur = a
        while e > 0:
            if e & 1:
                res = self._raw_mul(res, cur)
            e >>= 1
            if e:
                cur = self._raw_mul(cur, cur)
        return res

    def _add_slow(self, a: int, b: int) -> int:
        if self._char2:
            return a ^ b
        p = self.p
        va = self._to_vec[a]
        vb = self._to_vec[b]
        res = 0
        pows = self._pows_p
        for i in range(self.deg):
            c = va[i] + vb[i]
            if c >= p:
                c -= p
            res += c * pows[i]
        return res

    def _sub_slow(self, a: int, b: int) -> int:
        if self._char2:
            return a ^ b
        return self._add_slow(a, self.neg_tbl[b])

    def _mul_slow(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]]

    def add(self, a: int, b: int) -> int:
        if self.add_tbl is not None:
            return self.add_tbl[a][b]
        return self._add_slow(a, b)

    def sub(self, a: int, b: int) -> int:
        if self.sub_tbl is not None:
            return self.sub_tbl[a][b]
        return self._sub_slow(a, b)

    def neg(self, a: int) -> int:
        return self.neg_tbl[a]

    def mul(self, a: int, b: int) -> int:
        if self.mul_tbl is not None:
            return self.mul_tbl[a][b]
        return self._mul_slow(a, b)

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Inverse of 0")
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.exp_tbl[(self.log_tbl[a] * (e % self.order)) % self.order]

    def eval_poly(self, coeffs: list[int], x: int) -> int:
        acc = 0
        for c in reversed(coeffs):
            acc = self.add(self.mul(acc, x), c)
        return acc

    def trace_fp(self, a: int) -> int:
        acc = 0
        cur = a
        for _ in range(self.deg):
            acc = self.add(acc, cur)
            cur = self.pow(cur, self.p)
        if not (0 <= acc < self.p):
            raise RuntimeError(f"Trace {acc} not in F_{self.p}")
        return acc

    def rank(self, mat: list[list[int]]) -> int:
        """Compute exact F_{p^d}-rank of matrix via Gaussian elimination."""
        if not mat:
            return 0
        nrows = len(mat)
        ncols = len(mat[0])
        A = [list(r) for r in mat]
        rk = 0
        mt = self.mul_tbl
        st = self.sub_tbl
        it = self.inv_tbl
        for col in range(ncols):
            piv = -1
            for r in range(rk, nrows):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv < 0:
                continue
            if piv != rk:
                A[rk], A[piv] = A[piv], A[rk]
            inv_p = it[A[rk][col]]
            row_rk = A[rk]
            if inv_p != 1:
                if mt is not None:
                    m_inv = mt[inv_p]
                    for c in range(col, ncols):
                        if row_rk[c]:
                            row_rk[c] = m_inv[row_rk[c]]
                else:
                    for c in range(col, ncols):
                        if row_rk[c]:
                            row_rk[c] = self.mul(row_rk[c], inv_p)
            for r in range(rk + 1, nrows):
                fac = A[r][col]
                if fac:
                    row_r = A[r]
                    row_r[col] = 0
                    if mt is not None and st is not None:
                        m_fac = mt[fac]
                        for c in range(col + 1, ncols):
                            if row_rk[c]:
                                row_r[c] = st[row_r[c]][m_fac[row_rk[c]]]
                    else:
                        for c in range(col + 1, ncols):
                            if row_rk[c]:
                                row_r[c] = self.sub(row_r[c], self.mul(fac, row_rk[c]))
            rk += 1
            if rk == nrows:
                break
        return rk


@functools.lru_cache(maxsize=64)
def _get_field(p: int, mod_poly: tuple[int, ...]) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


def _fp_matrix_rank(mat: list[list[int]], p: int) -> int:
    """Compute exact rank of a matrix over F_p (fast bit-int elimination for p == 2)."""
    if not mat:
        return 0
    nrows = len(mat)
    ncols = len(mat[0])
    if ncols == 0:
        return 0
    if p == 2:
        pivs: dict[int, int] = {}
        for row in mat:
            bits = 0
            for c, v in enumerate(row):
                if v & 1:
                    bits |= (1 << c)
            while bits:
                lsb = (bits & -bits).bit_length() - 1
                prow = pivs.get(lsb)
                if prow is None:
                    pivs[lsb] = bits
                    break
                bits ^= prow
        return len(pivs)

    A = [[x % p for x in r] for r in mat]
    rk = 0
    inv_t = [0] + [pow(a, p - 2, p) for a in range(1, p)]
    for col in range(ncols):
        piv = -1
        for r in range(rk, nrows):
            if A[r][col] != 0:
                piv = r
                break
        if piv < 0:
            continue
        if piv != rk:
            A[rk], A[piv] = A[piv], A[rk]
        iv = inv_t[A[rk][col]]
        row_rk = A[rk]
        if iv != 1:
            for c in range(col, ncols):
                if row_rk[c]:
                    row_rk[c] = (row_rk[c] * iv) % p
        nz_cols = [c for c in range(col + 1, ncols) if row_rk[c]]
        for r in range(rk + 1, nrows):
            fac = A[r][col]
            if fac:
                row_r = A[r]
                row_r[col] = 0
                for c in nz_cols:
                    row_r[c] = (row_r[c] - fac * row_rk[c]) % p
        rk += 1
        if rk == nrows:
            break
    return rk


@functools.lru_cache(maxsize=32)
def _frob_r1_context(
    p: int, m: int, mod_poly: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...], tuple[int, ...]]:
    """Precompute canonical F_p-basis, b_u*b_v^p, pair differences, and F_p-traces for F_{p^{2m}}."""
    F2 = _get_field(p, mod_poly)
    deg2 = 2 * m
    Q = F2.size
    basis = tuple(p ** i for i in range(deg2))
    pows_p = tuple(F2.pow(x, p) for x in range(Q))
    b_uv = tuple(
        tuple(F2.mul(basis[u], pows_p[basis[v]]) for v in range(deg2))
        for u in range(deg2)
    )
    pair_diff = tuple(
        tuple(F2.sub(b_uv[u][v], b_uv[v][u]) for v in range(deg2))
        for u in range(deg2)
    )
    traces = tuple(F2.trace_fp(x) for x in range(Q))
    return pows_p, b_uv, pair_diff, traces


@functools.lru_cache(maxsize=8192)
def _frob_r1_rank(p: int, m: int, mod_poly: tuple[int, ...], c: int) -> int:
    """Exact F_p-rank of B_c(u, v) = Tr_{F_{p^{2m}}/F_p}(c * (u*v^p - u^p*v))."""
    if c == 0:
        return 0
    F2 = _get_field(p, mod_poly)
    _, _, pair_diff, traces = _frob_r1_context(p, m, mod_poly)
    deg2 = 2 * m
    gram = [
        [traces[F2.mul(c, pair_diff[i][j])] for j in range(deg2)]
        for i in range(deg2)
    ]
    return _fp_matrix_rank(gram, p)


def _fq_poly_strip(poly: list[int]) -> list[int]:
    out = list(poly)
    while out and out[-1] == 0:
        out.pop()
    return out


def _fq_poly_add(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    la, lb = len(a), len(b)
    n = max(la, lb)
    return _fq_poly_strip([F.add(a[i] if i < la else 0, b[i] if i < lb else 0) for i in range(n)])


def _fq_poly_mul(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    a = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = F.add(out[i + j], F.mul(ai, bj))
    return _fq_poly_strip(out)


def _fq_poly_deriv(F: ExactFiniteField, a: list[int]) -> list[int]:
    p = F.p
    if len(a) <= 1:
        return []
    out = []
    for i in range(1, len(a)):
        mult = i % p
        if mult == 0 or a[i] == 0:
            out.append(0)
        else:
            acc = 0
            cur = a[i]
            rem = mult
            while rem > 0:
                if rem & 1:
                    acc = F.add(acc, cur)
                rem >>= 1
                if rem:
                    cur = F.add(cur, cur)
            out.append(acc)
    return _fq_poly_strip(out)


def _fq_poly_gcd(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    a = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    while b:
        inv_lc = F.inv(b[-1])
        db = len(b) - 1
        r = list(a)
        while len(r) - 1 >= db and r:
            coef = F.mul(r[-1], inv_lc)
            shift = len(r) - 1 - db
            for i in range(db + 1):
                if b[i]:
                    r[shift + i] = F.sub(r[shift + i], F.mul(coef, b[i]))
            while r and r[-1] == 0:
                r.pop()
        a, b = b, r
    if a:
        inv_lc = F.inv(a[-1])
        a = [F.mul(c, inv_lc) for c in a]
    return a


def _fq_is_squarefree(F: ExactFiniteField, coeffs: list[int]) -> bool:
    c = _fq_poly_strip(coeffs)
    if len(c) <= 1:
        return False
    dc = _fq_poly_deriv(F, c)
    if not dc:
        return False
    return len(_fq_poly_gcd(F, c, dc)) == 1


@functools.lru_cache(maxsize=256)
def _semigroup_data(gens: tuple[int, ...], limit: int) -> tuple[tuple[int, ...], tuple[bool, ...]]:
    in_h = [False] * (limit + 1)
    in_h[0] = True
    for g_val in gens:
        for v in range(g_val, limit + 1):
            if in_h[v - g_val]:
                in_h[v] = True
    return tuple(v for v in range(limit + 1) if in_h[v]), tuple(in_h)


@functools.lru_cache(maxsize=4096)
def compute_feng_rao_order_bound(generators: tuple[int, ...], g: int, r: int) -> tuple[int, int]:
    """Compute exact Feng-Rao order bound d_ORD(r) and r-th pole order rho_{r-1} for <generators>."""
    if r < 1 or g < 0:
        raise ValueError(f"Invalid r={r}, g={g}")
    lim = max(4 * g + 4 * r + 4 * max(generators) + 24, 64)
    H, in_h = _semigroup_data(generators, lim)
    while len(H) <= r or H[r] + 2 * g + 2 > lim:
        lim *= 2
        H, in_h = _semigroup_data(generators, lim)
    gaps = sum(1 for v in range(2 * g + 1) if not in_h[v])
    if gaps != g:
        raise ValueError(f"Semigroup {generators} has {gaps} gaps != expected g={g}")
    rho_rm1 = H[r - 1]
    cutoff = H[r] + 2 * g
    best_nu = cutoff + 1
    for ell_idx in range(r, len(H)):
        m_val = H[ell_idx]
        if m_val > cutoff:
            break
        nu = 0
        for s_val in H:
            if s_val > m_val:
                break
            if in_h[m_val - s_val]:
                nu += 1
        if nu < best_nu:
            best_nu = nu
    return best_nu, rho_rm1


def _validate_poly_coeffs(raw: Any, F: ExactFiniteField, expected_deg: int, name: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != expected_deg + 1:
        raise ValueError(f"{name}: expected polynomial of length {expected_deg + 1}")
    out = [_require_int(c, f"{name}[{i}]") for i, c in enumerate(raw)]
    if any(not (0 <= c < F.size) for c in out) or out[-1] == 0:
        raise ValueError(f"{name}: invalid coeff or zero leading term (deg {expected_deg})")
    return out


def _validate_additive_y_terms(raw: Any, F: ExactFiniteField, a: int, name: str) -> list[tuple[int, int]]:
    p = F.p
    if a < p:
        raise ValueError(f"{name}: a={a} < p={p}")
    rem = a
    s = 0
    while rem % p == 0:
        rem //= p
        s += 1
    if rem != 1 or s < 1:
        raise ValueError(f"{name}: a={a} must be a positive power of p={p}")
    if not isinstance(raw, list) or len(raw) < 2:
        raise ValueError(f"{name}: y_terms must have >= 2 terms")
    allowed = {p ** j for j in range(s + 1)}
    seen: set[int] = set()
    terms: list[tuple[int, int]] = []
    for idx, pair in enumerate(raw):
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError(f"{name}[{idx}]: expected [exp, coeff]")
        ex = _require_int(pair[0], f"{name}[{idx}][0]")
        co = _require_int(pair[1], f"{name}[{idx}][1]")
        if ex not in allowed or ex in seen or not (1 <= co < F.size):
            raise ValueError(f"{name}[{idx}]: invalid/duplicate additive y-term")
        seen.add(ex)
        terms.append((ex, co))
    if 1 not in seen or a not in seen:
        raise ValueError(f"{name}: y_terms must include nonzero y^{a} and y^1 (for smoothness)")
    return terms


def _validate_cab_equation(
    F2: ExactFiniteField,
    eq_type: Any,
    a: int,
    b: int,
    f_raw: Any,
    y_terms_raw: Any,
    h_raw: Any,
    wid: str,
) -> tuple[int, list[int], list[tuple[int, int]], list[int]]:
    """Validate smooth projective C_{a,b} curve (kummer, additive, or char2_hyperelliptic)."""
    if eq_type not in CAB_EQ_TYPES:
        raise ValueError(f"{wid}: unsupported eq_type {eq_type!r}")
    if not (2 <= a <= 256) or not (2 <= b <= 256) or math.gcd(a, b) != 1:
        raise ValueError(f"{wid}: C_{{a,b}} requires 2 <= a,b <= 256 and gcd(a,b)==1")
    g = (a - 1) * (b - 1) // 2
    fc = _validate_poly_coeffs(f_raw, F2, b, f"{wid}.f_coeffs")
    yt: list[tuple[int, int]] = []
    hc: list[int] = []

    if eq_type == "kummer":
        if y_terms_raw is not None or h_raw is not None:
            raise ValueError(f"{wid}: kummer requires y_terms=null and h_coeffs=null")
        if a % F2.p == 0:
            raise ValueError(f"{wid}: kummer requires p={F2.p} not dividing a={a}")
        if not _fq_is_squarefree(F2, fc):
            raise ValueError(f"{wid}: kummer f_coeffs is NOT squarefree")
    elif eq_type == "additive":
        if h_raw is not None:
            raise ValueError(f"{wid}: additive requires h_coeffs=null")
        if b % F2.p == 0:
            raise ValueError(f"{wid}: additive requires p={F2.p} not dividing b={b}")
        yt = _validate_additive_y_terms(y_terms_raw, F2, a, f"{wid}.y_terms")
    else:  # char2_hyperelliptic
        if y_terms_raw is not None:
            raise ValueError(f"{wid}: char2_hyperelliptic requires y_terms=null")
        if F2.p != 2 or a != 2 or b % 2 != 1 or b < 3:
            raise ValueError(f"{wid}: char2_hyperelliptic requires p=2, a=2, odd b>=3")
        if not isinstance(h_raw, list) or not (1 <= len(h_raw) <= g + 1):
            raise ValueError(f"{wid}: h_coeffs invalid length (expected 1..{g + 1})")
        hc = _fq_poly_strip([_require_int(c, f"{wid}.h_coeffs[{i}]") for i, c in enumerate(h_raw)])
        if not hc or any(not (0 <= c < F2.size) for c in hc):
            raise ValueError(f"{wid}: invalid h_coeffs")
        hp = _fq_poly_deriv(F2, hc)
        fp = _fq_poly_deriv(F2, fc)
        disc = _fq_poly_add(
            F2,
            _fq_poly_mul(F2, _fq_poly_mul(F2, hp, hp), fc),
            _fq_poly_mul(F2, fp, fp),
        )
        if len(_fq_poly_gcd(F2, hc, disc)) != 1:
            raise ValueError(f"{wid}: char2_hyperelliptic curve is SINGULAR")

    return g, fc, yt, hc


@functools.lru_cache(maxsize=128)
def enumerate_cab_points_canonical(
    p: int,
    mod_poly: tuple[int, ...],
    eq_type: str,
    a: int,
    f_coeffs: tuple[int, ...],
    y_terms: tuple[tuple[int, int], ...] | None,
    h_coeffs: tuple[int, ...] | None,
) -> tuple[tuple[int, int], ...]:
    """Canonically enumerate all affine F_2-rational points on smooth C_{a,b} in lexicographic (x, y) order."""
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    fc_list = list(f_coeffs)
    pts: list[tuple[int, int]] = []

    if eq_type == "kummer":
        by_val: dict[int, list[int]] = {}
        for y in range(Q):
            by_val.setdefault(F2.pow(y, a), []).append(y)
        for x in range(Q):
            ys = by_val.get(F2.eval_poly(fc_list, x))
            if ys:
                for y in ys:
                    pts.append((x, y))
        return tuple(pts)

    if eq_type == "additive":
        if not (y_terms is not None):
            raise ValueError("invalid certificate invariant")
        by_val = {}
        for y in range(Q):
            lhs = 0
            for ex, co in y_terms:
                lhs = F2.add(lhs, F2.mul(co, F2.pow(y, ex)))
            by_val.setdefault(lhs, []).append(y)
        for x in range(Q):
            ys = by_val.get(F2.eval_poly(fc_list, x))
            if ys:
                for y in ys:
                    pts.append((x, y))
        return tuple(pts)

    # char2_hyperelliptic: y^2 + h(x)*y = f(x) over char-2 field F_2
    if not (h_coeffs is not None and F2.p == 2):
        raise ValueError("invalid certificate invariant")
    hc_list = list(h_coeffs)
    sqrt_tbl = [0] * Q
    artin_map: dict[int, list[int]] = {}
    for t in range(Q):
        t2 = F2.mul(t, t)
        sqrt_tbl[t2] = t
        artin_map.setdefault(F2.add(t2, t), []).append(t)
    for x in range(Q):
        hx = F2.eval_poly(hc_list, x)
        fx = F2.eval_poly(fc_list, x)
        if hx == 0:
            pts.append((x, sqrt_tbl[fx]))
        else:
            inv_h2 = F2.inv(F2.mul(hx, hx))
            roots_t = artin_map.get(F2.mul(fx, inv_h2))
            if roots_t:
                ys = sorted(F2.mul(hx, t) for t in roots_t)
                for y in ys:
                    pts.append((x, y))
    return tuple(pts)


def _cab_monomials_up_to(a: int, b: int, max_pole: int) -> list[tuple[int, int, int]]:
    """Return all (i, j, a*i + b*j) with 0 <= j < a and a*i + b*j <= max_pole, sorted by pole order."""
    mons: list[tuple[int, int, int]] = []
    for j in range(a):
        bj = b * j
        if bj > max_pole:
            break
        max_i = (max_pole - bj) // a
        for i in range(max_i + 1):
            mons.append((i, j, a * i + bj))
    mons.sort(key=lambda item: item[2])
    return mons


def _eval_cab_rows(
    F2: ExactFiniteField, a: int, b: int, max_pole: int, pts: list[tuple[int, int]]
) -> tuple[list[tuple[int, int, int]], list[list[int]]]:
    mons = _cab_monomials_up_to(a, b, max_pole)
    n_pts = len(pts)
    max_i = max((i for i, _, _ in mons), default=0)
    x_pows = [[1] * n_pts for _ in range(max_i + 1)]
    for i in range(1, max_i + 1):
        prev = x_pows[i - 1]
        x_pows[i] = [F2.mul(prev[idx], pts[idx][0]) for idx in range(n_pts)]
    y_pows = [[1] * n_pts for _ in range(a)]
    for j in range(1, a):
        prev = y_pows[j - 1]
        y_pows[j] = [F2.mul(prev[idx], pts[idx][1]) for idx in range(n_pts)]
    rows = [
        [F2.mul(x_pows[i][idx], y_pows[j][idx]) for idx in range(n_pts)]
        for i, j, _ in mons
    ]
    return mons, rows


def _verify_aux_cell(
    aux_id: Any,
    *,
    q_out: int,
    c_req: int,
    available_cells: dict[str, dict[str, Any]] | None,
    ctx_name: str,
) -> tuple[int, int, list[str]]:
    """Resolve auxiliary stabilizer [[n_aux, >= c_req, d_aux]]_{q_out} or 'identity'."""
    if aux_id == "identity":
        return c_req, 1, []
    if not isinstance(aux_id, str) or not aux_id:
        raise ValueError(f"{ctx_name}: invalid aux_cell_id {aux_id!r}")
    if available_cells is None:
        raise ValueError(f"{ctx_name}: non-identity aux {aux_id!r} requires available_cells")
    if aux_id not in available_cells:
        raise ValueError(f"{ctx_name}: aux cell {aux_id!r} not found in verified store")
    cell = available_cells[aux_id]
    if not isinstance(cell, dict):
        raise ValueError(f"{ctx_name}: aux cell {aux_id!r} metadata must be an object")
    fam = cell.get("lo_fam")
    if not isinstance(fam, str) or fam not in VALID_STABILIZER_FAMILIES:
        raise ValueError(f"{ctx_name}: aux {aux_id} has non-stabilizer family {fam!r}")
    aq = _require_int(cell.get("q"), f"{ctx_name}.q")
    n_aux = _require_int(cell.get("n"), f"{ctx_name}.n")
    k_aux = _require_int(cell.get("k"), f"{ctx_name}.k")
    d_aux = _require_int(cell.get("d_lo"), f"{ctx_name}.d_lo")
    if aux_id != f"q{aq}-n{n_aux}-k{k_aux}":
        raise ValueError(f"{ctx_name}: non-canonical aux cell_id {aux_id!r} for ({aq},{n_aux},{k_aux})")
    if aq != q_out:
        raise ValueError(f"{ctx_name}: aux alphabet q={aq} != q_out={q_out}")
    if q_out not in TARGET_HORIZON_BY_Q or not (1 <= n_aux <= TARGET_HORIZON_BY_Q[q_out]):
        raise ValueError(f"{ctx_name}: aux n={n_aux} outside horizon for q_out={q_out}")
    if not (1 <= k_aux <= n_aux):
        raise ValueError(f"{ctx_name}: invalid aux k={k_aux} for n={n_aux}")
    if k_aux < c_req:
        raise ValueError(f"{ctx_name}: aux k={k_aux} < required c_req={c_req}")
    d_s_aux = _quantum_singleton(n_aux, k_aux)
    if not (1 <= d_aux <= d_s_aux):
        raise ValueError(f"{ctx_name}: aux d_lo={d_aux} outside [1, d_S={d_s_aux}]")
    d_hi_aux = _require_int(cell.get("d_hi"), f"{ctx_name}.d_hi")
    if not (d_aux <= d_hi_aux <= d_s_aux):
        raise ValueError(
            f"{ctx_name}: inconsistent aux interval d_lo={d_aux}, d_hi={d_hi_aux}, d_S={d_s_aux}"
        )
    return n_aux, d_aux, [aux_id]


def _verify_frob_pfaffian_ag_cx(
    wit: dict[str, Any],
    *,
    available_cells: dict[str, dict[str, Any]] | None,
) -> dict[str, Any]:
    """Independently verify one Affine Frobenius-Pfaffian AG Construction X witness."""
    wid = wit["id"]
    if set(wit.keys()) != FROB_PFAFFIAN_AG_CX_KEYS:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")

    q_out = _require_int(wit["q_out"], f"{wid}.q_out")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n_tot = _require_int(wit["n"], f"{wid}.n")
    k_tot = _require_int(wit["k"], f"{wid}.k")
    d_tot = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    eq_type = wit["eq_type"]
    a = _require_int(wit["a"], f"{wid}.a")
    b = _require_int(wit["b"], f"{wid}.b")
    r0 = _require_int(wit["r0"], f"{wid}.r0")
    r1 = _require_int(wit["r1"], f"{wid}.r1")
    d0_claim = _require_int(wit["d0"], f"{wid}.d0")
    d1_claim = _require_int(wit["d1"], f"{wid}.d1")
    e_p_claim = _require_int(wit["e_p"], f"{wid}.e_p")

    # 1. Field & mode invariants (enforce MAX_FIELD_SIZE bounds BEFORE primality or p**m!)
    max_q = math.isqrt(MAX_FIELD_SIZE)
    if not (2 <= p <= max_q) or not (2 <= m <= 12) or not (4 <= q <= max_q):
        raise ValueError(
            f"{wid}: field parameters out of bounds for MAX_FIELD_SIZE={MAX_FIELD_SIZE} "
            f"(got q={q}, p={p}, m={m})"
        )
    if not _is_prime(p) or q != p ** m:
        raise ValueError(f"{wid}: require composite prime power q = p^m with m >= 2 (got q={q}, p={p}, m={m})")
    if q * q > MAX_FIELD_SIZE:
        raise ValueError(f"{wid}: field size q^2 = {q * q} exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}")
    if q_out not in (q, p):
        raise ValueError(f"{wid}: q_out={q_out} must equal q={q} (Mode 1) or p={p} (Mode 2)")
    if q_out not in TARGET_HORIZON_BY_Q:
        raise ValueError(f"{wid}: unsupported output alphabet q_out={q_out}")

    if not (1 <= n_tot <= TARGET_HORIZON_BY_Q[q_out]) or not (1 <= k_tot <= n_tot):
        raise ValueError(f"{wid}: (n,k)=({n_tot},{k_tot}) invalid or outside horizon for q_out={q_out}")
    d_s = _quantum_singleton(n_tot, k_tot)
    if not (1 <= d_tot <= d_s):
        raise ValueError(f"{wid}: d={d_tot} outside [1, d_S={d_s}]")
    if pt_claim != 1 or mode_claim != "degenerate":
        raise ValueError(
            f"{wid}: frob_pfaffian_ag_cx requires pure_to=1 and mode='degenerate' "
            f"(got pure_to={pt_claim}, mode={mode_claim!r})"
        )
    if e_p_claim < 1:
        raise ValueError(f"{wid}: require e_p >= 1 (got {e_p_claim})")
    if not (1 <= r0 < r1):
        raise ValueError(f"{wid}: require 1 <= r0 < r1 (got r0={r0}, r1={r1})")

    # 2. Construct exact F_2 = F_{q^2} = F_{p^{2m}} and validate smooth C_{a,b} curve
    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    deg2 = 2 * m

    g, fc, yt, hc = _validate_cab_equation(
        F2, eq_type, a, b, wit["f_coeffs"], wit["y_terms"], wit["h_coeffs"], wid
    )
    all_pts = enumerate_cab_points_canonical(
        p,
        mod_poly,
        str(eq_type),
        a,
        tuple(fc),
        tuple(yt) if eq_type == "additive" else None,
        tuple(hc) if eq_type == "char2_hyperelliptic" else None,
    )
    n_all = len(all_pts)

    # 3. Validate optional affine puncturing index list supp
    raw_supp = wit["supp"]
    if raw_supp is None:
        pts = list(all_pts)
    else:
        if not isinstance(raw_supp, list) or len(raw_supp) < 3:
            raise ValueError(f"{wid}: supp must be null or a list of length >= 3")
        pts = []
        prev_idx = -1
        for i, s_raw in enumerate(raw_supp):
            sv = _require_int(s_raw, f"{wid}.supp[{i}]")
            if sv <= prev_idx or sv >= n_all:
                raise ValueError(
                    f"{wid}: supp must be strictly increasing in [0, {n_all - 1}] (bad supp[{i}]={sv})"
                )
            prev_idx = sv
            pts.append(all_pts[sv])
    N = len(pts)
    if r1 >= N:
        raise ValueError(f"{wid}: require 1 <= r0 < r1 < N (got r0={r0}, r1={r1}, N={N})")

    is_mode1 = (q_out == q)
    if is_mode1:
        if N >= TARGET_HORIZON_BY_Q[q_out]:
            raise ValueError(f"{wid}: Mode 1 requires N={N} < horizon {TARGET_HORIZON_BY_Q[q_out]}")
    else:
        if m * N >= TARGET_HORIZON_BY_Q[q_out]:
            raise ValueError(f"{wid}: Mode 2 requires m*N={m * N} < horizon {TARGET_HORIZON_BY_Q[q_out]}")

    # 4. Validate coordinate weights c_j in F_2^* with exact full rank_{F_p}(B_{c_j}) == 2*m
    raw_w = wit["weights"]
    if not isinstance(raw_w, list) or len(raw_w) != N:
        raise ValueError(f"{wid}: weights must have length N={N}")
    weights: list[int] = []
    for j, w_raw in enumerate(raw_w):
        cj = _require_int(w_raw, f"{wid}.weights[{j}]")
        if not (1 <= cj < Q):
            raise ValueError(f"{wid}: weights[{j}]={cj} out of [1, {Q})")
        rk_cj = _frob_r1_rank(p, m, mod_poly, cj)
        if rk_cj != deg2:
            raise ValueError(
                f"{wid}: weights[{j}]={cj} fails full F_{p}-rank {deg2} of B_c (got {rk_cj})"
            )
        weights.append(cj)

    # 5. Exact Feng-Rao order bounds d_ORD(r0), d_ORD(r1)
    d0_ord, rho0 = compute_feng_rao_order_bound((a, b), g, r0)
    d1_ord, rho1 = compute_feng_rao_order_bound((a, b), g, r1)
    if not (1 <= d0_claim <= d0_ord):
        raise ValueError(f"{wid}: claimed d0={d0_claim} exceeds Feng-Rao bound d_ORD({r0})={d0_ord}")
    if not (1 <= d1_claim <= d1_ord):
        raise ValueError(f"{wid}: claimed d1={d1_claim} exceeds Feng-Rao bound d_ORD({r1})={d1_ord}")

    # 6. Build exact evaluation matrices H0, H1 on S and verify FULL F_2-ranks r0, r1
    mons, H1 = _eval_cab_rows(F2, a, b, rho1, pts)
    if len(H1) != r1 or mons[r0 - 1][2] != rho0 or mons[r1 - 1][2] != rho1:
        raise ValueError(f"{wid}: internal monomial basis mismatch for (r0={r0}, r1={r1})")
    H0 = H1[:r0]

    rk0 = F2.rank(H0)
    if rk0 != r0:
        raise ValueError(f"{wid}: rank drop on C_0|_S: rank_{Q}(H0)={rk0} != r0={r0}")
    rk1 = F2.rank(H1)
    if rk1 != r1:
        raise ValueError(f"{wid}: rank drop on C_1|_S: rank_{Q}(H1)={rk1} != r1={r1}")

    # 7. First-principles isotropy check:
    #    sum_{j in S} c_j f_u(P_j) f_v(P_j)^p == 0 AND sum_{j in S} c_j f_u(P_j)^p f_v(P_j) == 0
    #    for ALL 0 <= u < r0 and ALL 0 <= v < r1 (no pole-order shortcuts).
    pows_p, b_uv, _, traces = _frob_r1_context(p, m, mod_poly)
    H1_p = [[pows_p[val] for val in row] for row in H1]
    mt = F2.mul_tbl
    at = F2.add_tbl

    if mt is not None and at is not None:
        c_H1 = [[mt[weights[j]][row[j]] for j in range(N)] for row in H1]
        for u in range(r0):
            c_hu = c_H1[u]
            hu_p = H1_p[u]
            for v in range(r1):
                hv_p = H1_p[v]
                acc1 = 0
                for a_v, b_v in zip(c_hu, hv_p):
                    acc1 = at[acc1][mt[a_v][b_v]]
                if acc1 != 0:
                    raise ValueError(
                        f"{wid}: isotropy violation sum c_j f_{u} f_{v}^p = {acc1} != 0"
                    )
                c_hv = c_H1[v]
                acc2 = 0
                for a_v, b_v in zip(c_hv, hu_p):
                    acc2 = at[acc2][mt[a_v][b_v]]
                if acc2 != 0:
                    raise ValueError(
                        f"{wid}: isotropy violation sum c_j f_{u}^p f_{v} = {acc2} != 0"
                    )
    else:
        c_H1 = [[F2.mul(weights[j], row[j]) if row[j] else 0 for j in range(N)] for row in H1]
        for u in range(r0):
            c_hu = c_H1[u]
            hu_p = H1_p[u]
            for v in range(r1):
                hv_p = H1_p[v]
                acc1 = 0
                for a_v, b_v in zip(c_hu, hv_p):
                    if a_v and b_v:
                        acc1 = F2.add(acc1, F2.mul(a_v, b_v))
                if acc1 != 0:
                    raise ValueError(
                        f"{wid}: isotropy violation sum c_j f_{u} f_{v}^p = {acc1} != 0"
                    )
                c_hv = c_H1[v]
                acc2 = 0
                for a_v, b_v in zip(c_hv, hu_p):
                    if a_v and b_v:
                        acc2 = F2.add(acc2, F2.mul(a_v, b_v))
                if acc2 != 0:
                    raise ValueError(
                        f"{wid}: isotropy violation sum c_j f_{u}^p f_{v} = {acc2} != 0"
                    )

    # 8. Exact alternating F_p Gram matrix of C_1 / C_0 (size 2m*(r1-r0)) and Gaussian rank 2*e_p
    r_bad = r1 - r0
    S_bad = [[0] * r_bad for _ in range(r_bad)]
    if mt is not None and at is not None:
        for ia in range(r_bad):
            c_ha = c_H1[r0 + ia]
            for ib in range(r_bad):
                hb_p = H1_p[r0 + ib]
                acc = 0
                for a_v, b_v in zip(c_ha, hb_p):
                    acc = at[acc][mt[a_v][b_v]]
                S_bad[ia][ib] = acc
    else:
        for ia in range(r_bad):
            c_ha = c_H1[r0 + ia]
            for ib in range(r_bad):
                hb_p = H1_p[r0 + ib]
                acc = 0
                for a_v, b_v in zip(c_ha, hb_p):
                    if a_v and b_v:
                        acc = F2.add(acc, F2.mul(a_v, b_v))
                S_bad[ia][ib] = acc

    dim_g = deg2 * r_bad
    G_fp = [[0] * dim_g for _ in range(dim_g)]
    for ia in range(r_bad):
        for ib in range(ia, r_bad):
            sab = S_bad[ia][ib]
            sba = S_bad[ib][ia]
            if sab == 0 and sba == 0:
                continue
            row_base = ia * deg2
            col_base = ib * deg2
            for u in range(deg2):
                ru = row_base + u
                b_u = b_uv[u]
                for v in range(deg2):
                    cv = col_base + v
                    t1 = traces[F2.mul(b_u[v], sab)] if sab else 0
                    t2 = traces[F2.mul(b_uv[v][u], sba)] if sba else 0
                    val = (t1 - t2) % p
                    if val:
                        G_fp[ru][cv] = val
                        if ia != ib:
                            G_fp[cv][ru] = (p - val) % p

    # Explicit alternating sanity check on G_fp (diagonal zero and skew-symmetric)
    for idx_g in range(dim_g):
        if G_fp[idx_g][idx_g] != 0:
            raise RuntimeError(f"{wid}: internal Gram matrix diagonal nonzero at {idx_g}")
        for col_g in range(idx_g + 1, dim_g):
            if (G_fp[idx_g][col_g] + G_fp[col_g][idx_g]) % p != 0:
                raise RuntimeError(
                    f"{wid}: internal Gram matrix skew-symmetry failure at ({idx_g}, {col_g})"
                )

    rk_g = _fp_matrix_rank(G_fp, p)
    if rk_g % 2 != 0 or rk_g < 2:
        raise ValueError(f"{wid}: invalid F_{p} symplectic Gram rank {rk_g}")
    e_p_exact = rk_g // 2
    if e_p_claim != e_p_exact:
        raise ValueError(f"{wid}: claimed e_p={e_p_claim} != exact Gram half-rank {e_p_exact}")

    # 9. Auxiliary code resolution & exact Construction X output bounds (Mode 1 vs Mode 2)
    if is_mode1:
        c_req = (e_p_exact + m - 1) // m
        n_aux, d_aux, parents = _verify_aux_cell(
            wit["aux_cell_id"],
            q_out=q,
            c_req=c_req,
            available_cells=available_cells,
            ctx_name=f"{wid}.aux",
        )
        exp_n = N + n_aux
        exp_k = N - 2 * r1 + (e_p_exact // m)
        out_fam = "additive_stabilizer"
        cx_mode = "mode1_q"
    else:
        c_req = e_p_exact
        n_aux, d_aux, parents = _verify_aux_cell(
            wit["aux_cell_id"],
            q_out=p,
            c_req=c_req,
            available_cells=available_cells,
            ctx_name=f"{wid}.aux",
        )
        exp_n = m * N + n_aux
        exp_k = m * (N - 2 * r1) + e_p_exact
        out_fam = "fq_linear_stabilizer"
        cx_mode = "mode2_p"

    if n_tot != exp_n:
        raise ValueError(f"{wid}: n={n_tot} != expected {exp_n} ({cx_mode}: N={N}, n_aux={n_aux})")
    if exp_k < 1 or k_tot != exp_k:
        raise ValueError(
            f"{wid}: k={k_tot} != expected {exp_k} ({cx_mode}: N={N}, r1={r1}, e_p={e_p_exact}, m={m})"
        )
    d_bound = min(d1_claim, d0_claim + d_aux)
    if d_tot > d_bound:
        raise ValueError(
            f"{wid}: claimed d={d_tot} > min(d1={d1_claim}, d0+d_aux={d0_claim + d_aux}) = {d_bound}"
        )

    return {
        "q": q_out,
        "n": n_tot,
        "k": k_tot,
        "d": d_tot,
        "pure_to": 1,
        "mode": "degenerate",
        "family": out_fam,
        "parents": parents,
        "cx_mode": cx_mode,
        "e_p": e_p_exact,
        "c_req": c_req,
    }


def verify_witness_record(
    wit: Any,
    *,
    available_cells: dict[str, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid witness id: {wid!r}")
    kind = wit.get("kind")
    stage = _require_int(wit.get("stage"), f"{wid}.stage")
    if stage != 1:
        raise ValueError(f"{wid}: frob_pfaffian_ag_cx requires stage=1, got {stage}")
    if kind != "frob_pfaffian_ag_cx":
        raise ValueError(f"{wid}: unsupported witness kind {kind!r}")
    return _verify_frob_pfaffian_ag_cx(wit, available_cells=available_cells)
