"""Exact stabilizer construction checks for w9 track1."""

from __future__ import annotations
import functools
import itertools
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

FQ_LINEAR_FAMILIES: frozenset[str] = frozenset({
    "fq2_hermitian",
    "css",
    "graph_state",
    "fq_linear_stabilizer",
})

SELF_DUAL_FLAG_KEYS: frozenset[str] = frozenset({
    "flag_id",
    "flag_kind",
    "q",
    "p",
    "m",
    "q_mod_poly",
    "n0",
    "r1",
    "d_stab",
    "d1",
    "d0",
    "cert_mode",
    "B0",
    "U",
    "V",
    "hermitian_mds",
})

NON_SD_FLAG_KEYS: frozenset[str] = frozenset({
    "flag_id",
    "flag_kind",
    "q",
    "p",
    "m",
    "q_mod_poly",
    "n0",
    "k0",
    "r1",
    "d_stab",
    "d2",
    "d1",
    "d0",
    "B0",
    "U",
    "V",
    "X",
    "Z",
})

HERMITIAN_MDS_SUBKEYS: frozenset[str] = frozenset({
    "fq2_mod_poly",
    "gamma",
    "s_drop",
    "G1_fq2",
})

CURVE_SPEC_KEYS: frozenset[str] = frozenset({
    "curve_id",
    "p",
    "deg",
    "mod_poly",
    "curve_type",
    "a",
    "b",
    "f_coeffs",
    "y_terms",
    "all_pts",
})

WIT_GRS_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "q",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "flag_id",
    "outer_mode",
    "f_mod_poly",
    "N",
    "t1",
    "t2",
    "eval_pts",
    "P_coeffs",
})

WIT_CAB_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "q",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "flag_id",
    "curve_id",
    "N",
    "t1",
    "t2",
    "pt_indices",
    "v",
})

WIT_NON_SD_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "q",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "flag_id",
    "outer_cell_id",
    "outer_class_kind",
    "outer_class_spec",
})

WIT_BASIS_EXPAND_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "q",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "r_exp",
    "parent_cell_id",
})

WIT_BUNDLED_CONCAT_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "q",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "m_tower",
    "r_bundle",
    "outer_cell_id",
    "inner_cell_id",
})

WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")

MAX_FIELD_SIZE = 4096

MAX_EXHAUSTIVE_STATES = 65536

_POP16: tuple[int, ...] = tuple(bin(i).count("1") for i in range(65536))


def _popcount(x: int) -> int:
    """Python 3.9+ safe bit popcount without int.bit_count()."""
    c = 0
    while x:
        c += _POP16[x & 65535]
        x >>= 16
    return c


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
    if not _is_prime(p):
        return False
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] % p != 1:
        return False
    if deg == 1:
        return True
    mp = [c % p for c in mod_poly]
    x_poly = [0, 1]
    for r in _prime_factors(deg):
        xp = _fp_poly_pow_mod(x_poly, p ** (deg // r), mp, p)
        diff = _fp_poly_sub(xp, x_poly, p)
        if _fp_poly_gcd(diff, mp, p) != [1]:
            return False
    xp_full = _fp_poly_pow_mod(x_poly, p ** deg, mp, p)
    return _fp_poly_sub(xp_full, x_poly, p) == []


def _checked_field_size(p: int, deg: int, ctx: str) -> int:
    if not _is_prime(p) or deg < 1 or p > MAX_FIELD_SIZE:
        raise ValueError(f"{ctx}: invalid field parameters p={p}, deg={deg}")
    size = 1
    for _ in range(deg):
        size *= p
        if size > MAX_FIELD_SIZE:
            raise ValueError(f"{ctx}: field size {p}^{deg} exceeds MAX_FIELD_SIZE={MAX_FIELD_SIZE}")
    return size


def _validate_mod_poly(raw: Any, p: int, deg: int, ctx: str) -> tuple[int, ...] | None:
    _checked_field_size(p, deg, ctx)
    if deg == 1:
        if raw is not None:
            raise ValueError(f"{ctx}: prime-field deg=1 requires mod_poly=null")
        return None
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{ctx}: expected mod_poly of length {deg + 1}")
    coeffs = tuple(_require_int(c, f"{ctx}[{i}]") for i, c in enumerate(raw))
    if any(not (0 <= c < p) for c in coeffs) or coeffs[-1] != 1:
        raise ValueError(f"{ctx}: mod_poly must be monic over F_{p}")
    if not _is_irreducible_fp(coeffs, p):
        raise ValueError(f"{ctx}: mod_poly {list(coeffs)} is reducible over F_{p}")
    return coeffs


class ExactFiniteField:
    """Exact finite field F_{p^d} represented as integers 0..p^d - 1 (base-p poly repr)."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None = None) -> None:
        if mod_poly is None:
            self.deg = 1
            self.size = _checked_field_size(p, 1, "ExactFiniteField")
            self.mod_poly: tuple[int, ...] | None = None
        else:
            deg = len(mod_poly) - 1
            self.size = _checked_field_size(p, deg, "ExactFiniteField")
            if not _is_irreducible_fp(mod_poly, p):
                raise ValueError(f"mod_poly {mod_poly} is not monic irreducible over F_{p}")
            self.deg = deg
            self.mod_poly = mod_poly
        self.p = p

        pows = [p ** i for i in range(self.deg)]
        self._pows = pows
        self._to_vec: list[tuple[int, ...]] = [
            tuple((x // pows[i]) % p for i in range(self.deg)) for x in range(self.size)
        ]

        self._add_tbl: list[list[int]] = []
        self._sub_tbl: list[list[int]] = []
        if self.deg == 1:
            self._add_tbl = [[(a + b) % p for b in range(p)] for a in range(p)]
            self._sub_tbl = [[(a - b) % p for b in range(p)] for a in range(p)]
            self._neg_tbl = [(-a) % p for a in range(p)]
        elif p == 2:
            self._neg_tbl = list(range(self.size))
        else:
            self._neg_tbl = [0] * self.size
            for a in range(self.size):
                va = self._to_vec[a]
                na = 0
                for i in range(self.deg):
                    na += ((-va[i]) % p) * pows[i]
                self._neg_tbl[a] = na
            if self.size <= 256:
                for a in range(self.size):
                    va = self._to_vec[a]
                    arow = [0] * self.size
                    srow = [0] * self.size
                    for b in range(self.size):
                        vb = self._to_vec[b]
                        sa = ss = 0
                        for i in range(self.deg):
                            sa += ((va[i] + vb[i]) % p) * pows[i]
                            ss += ((va[i] - vb[i]) % p) * pows[i]
                        arow[b] = sa
                        srow[b] = ss
                    self._add_tbl.append(arow)
                    self._sub_tbl.append(srow)

        self.order = self.size - 1
        prim = self._find_primitive()
        self.prim = prim
        self.exp_tbl = [0] * (2 * self.order + 2)
        self.log_tbl = [-1] * self.size
        cur = 1
        for i in range(self.order):
            self.exp_tbl[i] = cur
            self.exp_tbl[i + self.order] = cur
            self.log_tbl[cur] = i
            cur = self._mul_raw(cur, prim)
        self.exp_tbl[2 * self.order] = 1
        self.inv_tbl = [0] * self.size
        for x in range(1, self.size):
            self.inv_tbl[x] = self.exp_tbl[(self.order - self.log_tbl[x]) % self.order]

    def _mul_raw(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        if self.deg == 1:
            return (a * b) % self.p
        p = self.p
        d = self.deg
        va = self._to_vec[a]
        vb = self._to_vec[b]
        prod = [0] * (2 * d - 1)
        for i, ai in enumerate(va):
            if ai:
                for j, bj in enumerate(vb):
                    if bj:
                        prod[i + j] = (prod[i + j] + ai * bj) % p
        if not (self.mod_poly is not None):
            raise ValueError("invalid certificate invariant")
        mp = self.mod_poly
        for k in range(2 * d - 2, d - 1, -1):
            c = prod[k]
            if c:
                for j in range(d):
                    if mp[j]:
                        prod[k - d + j] = (prod[k - d + j] - c * mp[j]) % p
        res = 0
        for i in range(d):
            res += prod[i] * self._pows[i]
        return res

    def _pow_raw(self, a: int, e: int) -> int:
        res = 1
        base = a
        while e > 0:
            if e & 1:
                res = self._mul_raw(res, base)
            base = self._mul_raw(base, base)
            e >>= 1
        return res

    def _find_primitive(self) -> int:
        if self.order == 1:
            return 1
        pfs = _prime_factors(self.order)
        for g in range(2, self.size):
            if all(self._pow_raw(g, self.order // pf) != 1 for pf in pfs):
                return g
        raise RuntimeError(f"Failed to find primitive element of F_{self.size}")

    def add(self, a: int, b: int) -> int:
        if self.p == 2:
            return a ^ b
        if self._add_tbl:
            return self._add_tbl[a][b]
        va, vb = self._to_vec[a], self._to_vec[b]
        p = self.p
        res = 0
        for i in range(self.deg):
            res += ((va[i] + vb[i]) % p) * self._pows[i]
        return res

    def sub(self, a: int, b: int) -> int:
        if self.p == 2:
            return a ^ b
        if self._sub_tbl:
            return self._sub_tbl[a][b]
        va, vb = self._to_vec[a], self._to_vec[b]
        p = self.p
        res = 0
        for i in range(self.deg):
            res += ((va[i] - vb[i]) % p) * self._pows[i]
        return res

    def neg(self, a: int) -> int:
        return self._neg_tbl[a]

    def mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Zero has no multiplicative inverse")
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


@functools.lru_cache(maxsize=64)
def _get_field(p: int, mod_poly: tuple[int, ...] | None) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


def _mat_rank(F: ExactFiniteField, rows: list[list[int]]) -> int:
    if not rows:
        return 0
    ncols = len(rows[0])
    M = [list(r) for r in rows]
    rk = 0
    for c in range(ncols):
        piv = -1
        for i in range(rk, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        if piv != rk:
            M[rk], M[piv] = M[piv], M[rk]
        iv = F.inv(M[rk][c])
        if iv != 1:
            M[rk] = [F.mul(x, iv) for x in M[rk]]
        prow = M[rk]
        nz = [j for j in range(c + 1, ncols) if prow[j] != 0]
        for i in range(rk + 1, len(M)):
            fac = M[i][c]
            if fac != 0:
                M[i][c] = 0
                for j in nz:
                    M[i][j] = F.sub(M[i][j], F.mul(fac, prow[j]))
        rk += 1
    return rk


def _mat_rref(F: ExactFiniteField, rows: list[list[int]]) -> tuple[list[list[int]], list[int]]:
    if not rows:
        return [], []
    ncols = len(rows[0])
    M = [list(r) for r in rows]
    pcols: list[int] = []
    rk = 0
    for c in range(ncols):
        piv = -1
        for i in range(rk, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        if piv != rk:
            M[rk], M[piv] = M[piv], M[rk]
        iv = F.inv(M[rk][c])
        if iv != 1:
            M[rk] = [F.mul(x, iv) for x in M[rk]]
        prow = M[rk]
        nz = [j for j in range(c + 1, ncols) if prow[j] != 0]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                fac = M[i][c]
                M[i][c] = 0
                for j in nz:
                    M[i][j] = F.sub(M[i][j], F.mul(fac, prow[j]))
        pcols.append(c)
        rk += 1
    return M[:rk], pcols


def _mat_det_nonzero(F: ExactFiniteField, mat: list[list[int]]) -> bool:
    n = len(mat)
    M = [list(r) for r in mat]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv < 0:
            return False
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        iv = F.inv(M[col][col])
        for r in range(col + 1, n):
            fac = M[r][col]
            if fac != 0:
                mult = F.mul(fac, iv)
                for j in range(col + 1, n):
                    if M[col][j] != 0:
                        M[r][j] = F.sub(M[r][j], F.mul(mult, M[col][j]))
    return True


def _symp_ip(F: ExactFiniteField, u: list[int], v: list[int], n0: int) -> int:
    """Exact F_q-symplectic inner product <u, v>_s = sum_j (u_x[j]*v_z[j] - u_z[j]*v_x[j])."""
    acc = 0
    for j in range(n0):
        t1 = F.mul(u[j], v[n0 + j])
        t2 = F.mul(u[n0 + j], v[j])
        acc = F.add(acc, F.sub(t1, t2))
    return acc


def _symp_wt(row: list[int], n0: int) -> int:
    w = 0
    for j in range(n0):
        if row[j] != 0 or row[n0 + j] != 0:
            w += 1
    return w


def _validate_fq_matrix(raw: Any, n_rows: int, n_cols: int, q: int, ctx: str) -> list[list[int]]:
    if not isinstance(raw, list) or len(raw) != n_rows:
        raise ValueError(f"{ctx}: expected {n_rows} rows")
    out: list[list[int]] = []
    for i, r in enumerate(raw):
        if not isinstance(r, list) or len(r) != n_cols:
            raise ValueError(f"{ctx}[{i}]: expected length {n_cols}")
        clean = [_require_int(x, f"{ctx}[{i}][{j}]") for j, x in enumerate(r)]
        if any(not (0 <= x < q) for x in clean):
            raise ValueError(f"{ctx}[{i}]: entry outside 0..{q - 1}")
        out.append(clean)
    return out


def _f2_rows_to_masks(rows: list[list[int]], n0: int) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    for r in rows:
        a = b = 0
        for j in range(n0):
            if r[j]:
                a |= 1 << j
            if r[n0 + j]:
                b |= 1 << j
        out.append((a, b))
    return out


def _exhaustive_min_wt_coset(
    F: ExactFiniteField,
    sub_rows: list[list[int]],
    rep_rows: list[list[int]],
    n0: int,
) -> int:
    r"""Exact minimum symplectic weight of (span(sub_rows) + span(rep_rows)) \ span(sub_rows).

    If rep_rows is empty, returns min symplectic weight of span(sub_rows) \ {0}.
    """
    q = F.size
    ks = len(sub_rows)
    kr = len(rep_rows)
    if q == 2:
        sub_m = _f2_rows_to_masks(sub_rows, n0)
        rep_m = _f2_rows_to_masks(rep_rows, n0)
        if kr == 0:
            if ks == 0:
                return n0 + 1
            a = b = 0
            best = n0 + 1
            for i in range(1, 1 << ks):
                bit = (i & -i).bit_length() - 1
                a ^= sub_m[bit][0]
                b ^= sub_m[bit][1]
                w = _popcount(a | b)
                if w < best:
                    best = w
                    if best == 1:
                        return 1
            return best
        sub_vecs: list[tuple[int, int]] = [(0, 0)]
        for sa, sb in sub_m:
            sub_vecs += [(va ^ sa, vb ^ sb) for va, vb in sub_vecs]
        ra = rb = 0
        best = n0 + 1
        for i in range(1, 1 << kr):
            bit = (i & -i).bit_length() - 1
            ra ^= rep_m[bit][0]
            rb ^= rep_m[bit][1]
            for sa, sb in sub_vecs:
                w = _popcount((ra ^ sa) | (rb ^ sb))
                if w < best:
                    best = w
                    if best == 1:
                        return 1
        return best

    # General F_q exact enumeration (only called when q^(ks+kr) <= MAX_EXHAUSTIVE_STATES)
    ncols = 2 * n0
    def span_all(basis: list[list[int]]) -> list[list[int]]:
        vecs: list[list[int]] = [[0] * ncols]
        for row in basis:
            nxt: list[list[int]] = []
            for sc in range(q):
                if sc == 0:
                    nxt.extend(vecs)
                else:
                    srow = [F.mul(sc, x) for x in row]
                    for v in vecs:
                        nxt.append([F.add(v[j], srow[j]) for j in range(ncols)])
            vecs = nxt
        return vecs

    if kr == 0:
        if ks == 0:
            return n0 + 1
        best = n0 + 1
        for v in span_all(sub_rows)[1:]:
            w = _symp_wt(v, n0)
            if w < best:
                best = w
                if best == 1:
                    return 1
        return best

    sub_vecs_q = span_all(sub_rows)
    rep_vecs_q = span_all(rep_rows)[1:]
    best = n0 + 1
    for rv in rep_vecs_q:
        for sv in sub_vecs_q:
            w = 0
            for j in range(n0):
                if F.add(rv[j], sv[j]) != 0 or F.add(rv[n0 + j], sv[n0 + j]) != 0:
                    w += 1
            if w < best:
                best = w
                if best == 1:
                    return 1
    return best


def _f2_verify_dual_min_wt_by_blocks(b0_rows: list[list[int]], n0: int, target_d0: int, ctx: str) -> None:
    r"""Exact check proving min_{w in B0^{perp_s} \ {0}} wt_s(w) >= target_d0 over F_2."""
    if target_d0 <= 1:
        return
    m = len(b0_rows)
    if m == 0:
        raise ValueError(f"{ctx}: empty B0 cannot certify d0={target_d0} >= 2")
    b0_m = _f2_rows_to_masks(b0_rows, n0)
    c_x = [0] * n0
    c_z = [0] * n0
    for r_idx, (a, b) in enumerate(b0_m):
        bit = 1 << r_idx
        for j in range(n0):
            if (b >> j) & 1:
                c_x[j] |= bit
            if (a >> j) & 1:
                c_z[j] |= bit
    coord_vals = [(c_x[j], c_z[j], c_x[j] ^ c_z[j]) for j in range(n0)]
    max_bad = target_d0 - 1
    # Weight 1
    for j in range(n0):
        if 0 in coord_vals[j]:
            raise ValueError(f"{ctx}: found weight-1 dual vector in B0^perp at coord {j}")
    if max_bad < 2:
        return
    # Weight 2
    seen1: dict[int, int] = {}
    for j in range(n0):
        for v in coord_vals[j]:
            if v in seen1:
                raise ValueError(f"{ctx}: found weight-2 dual vector in B0^perp at coords ({seen1[v]}, {j})")
            seen1[v] = j
    if max_bad < 3:
        return
    # Weight 3
    for i in range(n0):
        for vi in coord_vals[i]:
            for j in range(i + 1, n0):
                for vj in coord_vals[j]:
                    idx = seen1.get(vi ^ vj)
                    if idx is not None and idx != i and idx != j:
                        raise ValueError(f"{ctx}: found weight-3 dual vector in B0^perp")
    if max_bad < 4:
        return
    # Weight 4 (pairs MITM)
    pairs: dict[int, tuple[int, int]] = {}
    for i in range(n0):
        for j in range(i + 1, n0):
            for vi in coord_vals[i]:
                for vj in coord_vals[j]:
                    s = vi ^ vj
                    prev = pairs.get(s)
                    if prev is not None:
                        if i not in prev and j not in prev:
                            raise ValueError(f"{ctx}: found weight-4 dual vector in B0^perp")
                    else:
                        pairs[s] = (i, j)
    if max_bad < 5:
        return
    # Weight 5 (triples vs pairs MITM)
    for i in range(n0):
        for j in range(i + 1, n0):
            for k in range(j + 1, n0):
                for vi in coord_vals[i]:
                    for vj in coord_vals[j]:
                        s2 = vi ^ vj
                        for vk in coord_vals[k]:
                            prev = pairs.get(s2 ^ vk)
                            if prev is not None and i not in prev and j not in prev and k not in prev:
                                raise ValueError(f"{ctx}: found weight-5 dual vector in B0^perp")
    if max_bad < 6:
        return
    raise ValueError(f"{ctx}: block-dependence verifier supports d0 <= 6 (got {target_d0})")


def _fq_verify_dual_min_wt_by_blocks(
    F: ExactFiniteField, b0_rows: list[list[int]], n0: int, target_d0: int, ctx: str
) -> None:
    """Exact check proving min_{w in B0^{perp_s} \\ {0}} wt_s(w) >= target_d0 over F_q (d0 <= 4)."""
    if target_d0 <= 1:
        return
    m = len(b0_rows)
    if m == 0:
        raise ValueError(f"{ctx}: empty B0 cannot certify d0={target_d0} >= 2")
    q = F.size
    if q == 2:
        _f2_verify_dual_min_wt_by_blocks(b0_rows, n0, target_d0, ctx)
        return
    if target_d0 > 4:
        raise ValueError(f"{ctx}: general-q block-dependence check supports d0 <= 4 (got {target_d0})")
    if n0 * (q * q - 1) > MAX_EXHAUSTIVE_STATES:
        raise ValueError(
            f"{ctx}: block-dependence enumeration cap exceeded for q={q}, n0={n0}"
        )
    # Parity-check columns for B0^{perp_s}: for coord j, pair of columns (h_x[j], h_z[j]) in F_q^m
    # where <w, b_r>_s = sum_j (w_x[j] * b_r[n0+j] - w_z[j] * b_r[j])
    h_x: list[tuple[int, ...]] = [tuple(b0_rows[r][n0 + j] for r in range(m)) for j in range(n0)]
    h_z: list[tuple[int, ...]] = [tuple(F.neg(b0_rows[r][j]) for r in range(m)) for j in range(n0)]

    def vec_add(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(F.add(a, b) for a, b in zip(u, v))

    def vec_scale(u: tuple[int, ...], sc: int) -> tuple[int, ...]:
        return tuple(F.mul(a, sc) for a in u)

    def normalize(u: tuple[int, ...]) -> tuple[int, ...] | None:
        for x in u:
            if x != 0:
                iv = F.inv(x)
                return u if iv == 1 else vec_scale(u, iv)
        return None

    # All projective nonzero 1-block values (at most (q^2 - 1)/(q - 1) = q + 1 per coord)
    zero_v = (0,) * m
    coord_proj: list[list[tuple[int, ...]]] = []
    coord_all: list[list[tuple[int, ...]]] = []
    for j in range(n0):
        hx, hz = h_x[j], h_z[j]
        # Check rank 2 on coord j (weight 1)
        seen_j: set[tuple[int, ...]] = set()
        proj_j: list[tuple[int, ...]] = []
        all_j: list[tuple[int, ...]] = []
        for cx in range(q):
            sx = vec_scale(hx, cx) if cx else zero_v
            for cz in range(q):
                if cx == 0 and cz == 0:
                    continue
                v = vec_add(sx, vec_scale(hz, cz)) if cz else sx
                nv = normalize(v)
                if nv is None:
                    raise ValueError(f"{ctx}: found weight-1 dual vector at coord {j}")
                all_j.append(v)
                if nv not in seen_j:
                    seen_j.add(nv)
                    proj_j.append(nv)
        coord_proj.append(proj_j)
        coord_all.append(all_j)

    if target_d0 == 2:
        return
    # Weight 2: check no two coordinates share a projective vector
    seen1: dict[tuple[int, ...], int] = {}
    for j in range(n0):
        for nv in coord_proj[j]:
            if nv in seen1:
                raise ValueError(f"{ctx}: found weight-2 dual vector at coords ({seen1[nv]}, {j})")
            seen1[nv] = j
    if target_d0 == 3:
        return
    # Weight 3: check for all i < j, proj_i + all_j never hits a projective vector in seen1 (other than i, j)
    for i in range(n0):
        for vi in coord_proj[i]:
            for j in range(i + 1, n0):
                for vj in coord_all[j]:
                    nv = normalize(vec_add(vi, vj))
                    if nv is None:
                        raise ValueError(f"{ctx}: found weight-2 dual vector at ({i}, {j})")
                    idx = seen1.get(nv)
                    if idx is not None and idx != i and idx != j:
                        raise ValueError(f"{ctx}: found weight-3 dual vector at ({i}, {j}, {idx})")


def _fq_verify_dual_min_wt_by_col_rank(
    Fq: ExactFiniteField,
    basis_rows: list[list[int]],
    n0: int,
    target_d: int,
    ctx: str,
) -> None:
    r"""Exact verification proving min_{w in B^{perp_s} \ {0}} wt_s(w) >= target_d over F_q.

    Every nonzero symplectic vector e = (e_x, e_z) in B^{perp_s} of weight <= t = target_d - 1
    supported on S subset {0..n0-1} (|S| = t) obeys
    <b, e>_s = sum_{j in S} (b_{x,j} e_{z,j} - b_{z,j} e_{x,j}) = 0 for every row b of B,
    placing the nonzero 2t-vector (e_{z,j}, -e_{x,j})_{j in S} in the right kernel of the
    m x (2t) submatrix B_{[:, S]} with columns {j, n0 + j : j in S}.
    Hence verifying rank_{F_q}(B_{[:, S]}) == 2t on all C(n0, t) subsets S proves d(B^{perp_s}) >= target_d.
    """
    if target_d <= 1:
        return
    t = target_d - 1
    if t > n0 or 2 * t > len(basis_rows):
        raise ValueError(
            f"{ctx}: col-rank check impossible for target_d={target_d} (n0={n0}, rows={len(basis_rows)})"
        )
    if math.comb(n0, t) > 5000:
        raise ValueError(f"{ctx}: C({n0}, {t}) exceeds col-rank cap 5000")
    for cols in itertools.combinations(range(n0), t):
        sub_cols = list(cols) + [n0 + c for c in cols]
        sub = [[row[c] for c in sub_cols] for row in basis_rows]
        if _mat_rank(Fq, sub) < 2 * t:
            raise ValueError(f"{ctx}: rank-deficient {t}-block subset {cols} (dual weight <= {t})")


def _f2_verify_code_min_wt_half_split(basis_rows: list[list[int]], n0: int, target_d: int, ctx: str) -> None:
    r"""Exact verification proving min_{w in span(basis) \ {0}} wt_s(w) >= target_d over F_2.

    For even n0 = 2m with dim(basis) == n0, splits coordinates into L = {0..m-1} and R = {m..2m-1}.
    If projections to L and R both have exact F_2-rank 2m, any nonzero vector of weight <= max_bad
    has weight <= max_bad // 2 on L or on R, checked exhaustively in both systematic forms.
    """
    F2 = _get_field(2, None)
    dim = len(basis_rows)
    if dim <= 16:
        d_ex = _exhaustive_min_wt_coset(F2, basis_rows, [], n0)
        if d_ex < target_d:
            raise ValueError(f"{ctx}: exact min symplectic weight {d_ex} < claimed {target_d}")
        return
    if n0 % 2 != 0 or dim != n0:
        raise ValueError(f"{ctx}: half-split check requires even n0 == dim (got n0={n0}, dim={dim})")
    m = n0 // 2
    max_bad = target_d - 1
    t_half = max_bad // 2

    def check_side(side_coords: list[int], other_coords: list[int]) -> None:
        # Reorder columns: [side_x, side_z, other_x, other_z] and compute exact F_2 RREF
        perm_cols = (
            side_coords
            + [n0 + c for c in side_coords]
            + other_coords
            + [n0 + c for c in other_coords]
        )
        reordered = [[row[c] for c in perm_cols] for row in basis_rows]
        rref_rows, pcols = _mat_rref(F2, reordered)
        if len(rref_rows) != 2 * m or pcols != list(range(2 * m)):
            raise ValueError(f"{ctx}: half-split projection does not have full rank {2 * m}")
        # For each coordinate j in 0..m-1, store the 3 nonzero combos of (row_x[j], row_z[j]) on other_coords!
        other_pairs: list[tuple[tuple[int, int], tuple[int, int], tuple[int, int]]] = []
        for j in range(m):
            rx = rref_rows[j]
            rz = rref_rows[m + j]
            ax = bx = az = bz = 0
            for idx in range(m):
                if rx[2 * m + idx]:
                    ax |= 1 << idx
                if rx[3 * m + idx]:
                    bx |= 1 << idx
                if rz[2 * m + idx]:
                    az |= 1 << idx
                if rz[3 * m + idx]:
                    bz |= 1 << idx
            other_pairs.append(((ax, bx), (az, bz), (ax ^ az, bx ^ bz)))

        def rec(start: int, chosen: int, oa: int, ob: int) -> None:
            if chosen > 0 and chosen + _popcount(oa | ob) <= max_bad:
                raise ValueError(f"{ctx}: found nonzero codeword of symplectic weight <= {max_bad}")
            if chosen == t_half:
                return
            for j in range(start, m):
                for da, db in other_pairs[j]:
                    rec(j + 1, chosen + 1, oa ^ da, ob ^ db)

        rec(0, 0, 0, 0)

    left_c = list(range(m))
    right_c = list(range(m, n0))
    check_side(left_c, right_c)
    check_side(right_c, left_c)


def _verify_self_dual_flag(spec: dict[str, Any]) -> dict[str, Any]:
    if set(spec.keys()) != SELF_DUAL_FLAG_KEYS:
        raise ValueError(f"self_dual flag keys mismatch: {sorted(spec.keys())}")
    fid = spec["flag_id"]
    if not isinstance(fid, str) or not WITNESS_ID_RE.fullmatch(fid):
        raise ValueError(f"Invalid flag_id: {fid!r}")
    if spec["flag_kind"] != "self_dual":
        raise ValueError(f"{fid}: expected flag_kind='self_dual'")

    q = _require_int(spec["q"], f"{fid}.q")
    p = _require_int(spec["p"], f"{fid}.p")
    m = _require_int(spec["m"], f"{fid}.m")
    n0 = _require_int(spec["n0"], f"{fid}.n0")
    r1 = _require_int(spec["r1"], f"{fid}.r1")
    d1 = _require_int(spec["d1"], f"{fid}.d1")
    d0 = _require_int(spec["d0"], f"{fid}.d0")
    raw_dstab = spec["d_stab"]
    cert_mode = spec["cert_mode"]

    if q != _checked_field_size(p, m, f"{fid}.field"):
        raise ValueError(f"{fid}: invalid field parameters q={q}, p={p}, m={m}")
    if not (1 <= r1 <= n0) or not (1 <= d1 <= n0) or not (1 <= d0 <= n0):
        raise ValueError(f"{fid}: invalid (n0, r1, d1, d0)=({n0}, {r1}, {d1}, {d0})")

    q_mp = _validate_mod_poly(spec["q_mod_poly"], p, m, f"{fid}.q_mod_poly")
    Fq = _get_field(p, q_mp)
    if Fq.size != q:
        raise ValueError(f"{fid}: field size mismatch")

    b0_dim = n0 - r1
    if b0_dim == 0:
        if raw_dstab is not None:
            raise ValueError(f"{fid}: empty B0 (r1 == n0) requires d_stab=null")
        d_stab: int | None = None
    else:
        d_stab = _require_int(raw_dstab, f"{fid}.d_stab")
        if not (1 <= d_stab <= n0):
            raise ValueError(f"{fid}: invalid d_stab={d_stab}")

    B0 = _validate_fq_matrix(spec["B0"], b0_dim, 2 * n0, q, f"{fid}.B0")
    U = _validate_fq_matrix(spec["U"], r1, 2 * n0, q, f"{fid}.U")
    V = _validate_fq_matrix(spec["V"], r1, 2 * n0, q, f"{fid}.V")

    # 1. Exact F_q-ranks
    if _mat_rank(Fq, B0) != b0_dim:
        raise ValueError(f"{fid}: rank(B0) != {b0_dim}")
    B1 = B0 + U
    if _mat_rank(Fq, B1) != n0:
        raise ValueError(f"{fid}: rank(B0 + U) != {n0}")
    if _mat_rank(Fq, B1 + V) != n0 + r1:
        raise ValueError(f"{fid}: rank(B0 + U + V) != {n0 + r1}")

    # 2. Exact isotropy and Darboux pairing over F_q
    for i in range(n0):
        for j in range(i + 1, n0):
            if _symp_ip(Fq, B1[i], B1[j], n0) != 0:
                raise ValueError(f"{fid}: B1 not symplectically self-orthogonal at ({i}, {j})")
    for i in range(b0_dim):
        for j in range(r1):
            if _symp_ip(Fq, B0[i], V[j], n0) != 0:
                raise ValueError(f"{fid}: <B0[{i}], V[{j}]>_s != 0")
    for i in range(r1):
        for j in range(i + 1, r1):
            if _symp_ip(Fq, V[i], V[j], n0) != 0:
                raise ValueError(f"{fid}: V not isotropic at ({i}, {j})")
    for i in range(r1):
        for j in range(r1):
            exp_val = 1 if i == j else 0
            got_val = _symp_ip(Fq, U[i], V[j], n0)
            if got_val != exp_val:
                raise ValueError(f"{fid}: Darboux pairing <U[{i}], V[{j}]>_s = {got_val} != {exp_val}")

    # 3. Exact distance certification
    if cert_mode == "symplectic_exact":
        if spec["hermitian_mds"] is not None:
            raise ValueError(f"{fid}: symplectic_exact requires hermitian_mds=null")
        # 3a. Verify d1 = min wt_s(B1 \ B0)
        if q ** n0 <= MAX_EXHAUSTIVE_STATES:
            d1_ex = _exhaustive_min_wt_coset(Fq, B0, U, n0)
            if d1 > d1_ex:
                raise ValueError(f"{fid}: claimed d1={d1} > exact min wt(B1 \\ B0)={d1_ex}")
            if d_stab is not None:
                ds_ex = _exhaustive_min_wt_coset(Fq, B0, [], n0)
                if d_stab > ds_ex:
                    raise ValueError(f"{fid}: claimed d_stab={d_stab} > exact d(B0)={ds_ex}")
        elif q == 2:
            # Verify d(B1) >= d1 via exact half-split systematic check
            _f2_verify_code_min_wt_half_split(B1, n0, d1, f"{fid}.B1")
            if d_stab is not None:
                if d_stab <= d1:
                    pass  # Since B0 subset B1, d(B0) >= d(B1) >= d1 >= d_stab!
                elif b0_dim <= 16:
                    ds_ex = _exhaustive_min_wt_coset(Fq, B0, [], n0)
                    if d_stab > ds_ex:
                        raise ValueError(f"{fid}: claimed d_stab={d_stab} > exact d(B0)={ds_ex}")
                else:
                    raise ValueError(f"{fid}: cannot certify d_stab={d_stab} > d1={d1} for dim(B0)={b0_dim}")
        elif 2 * (d1 - 1) <= n0 and math.comb(n0, d1 - 1) <= 5000:
            # B1 is self-dual (B1 == B1^{perp_s}), so d(B1) == d(B1^{perp_s}) >= d1!
            _fq_verify_dual_min_wt_by_col_rank(Fq, B1, n0, d1, f"{fid}.B1")
            if d_stab is not None:
                if d_stab <= d1:
                    pass  # Since B0 subset B1, d(B0) >= d(B1) >= d1 >= d_stab!
                elif q ** b0_dim <= MAX_EXHAUSTIVE_STATES:
                    ds_ex = _exhaustive_min_wt_coset(Fq, B0, [], n0)
                    if d_stab > ds_ex:
                        raise ValueError(f"{fid}: claimed d_stab={d_stab} > exact d(B0)={ds_ex}")
                else:
                    raise ValueError(
                        f"{fid}: cannot certify d_stab={d_stab} > d1={d1} for q^b0_dim={q}^{b0_dim}"
                    )
        else:
            raise ValueError(f"{fid}: q^n0={q}^{n0} too large for symplectic_exact")

        # 3b. Verify d0 = min wt_s(B0^{perp_s} \ B1)
        if q ** (n0 + r1) <= MAX_EXHAUSTIVE_STATES:
            d0_ex = _exhaustive_min_wt_coset(Fq, B1, V, n0)
            if d0 > d0_ex:
                raise ValueError(f"{fid}: claimed d0={d0} > exact min wt(B0^perp \\ B1)={d0_ex}")
        elif q == 2:
            _f2_verify_dual_min_wt_by_blocks(B0, n0, d0, f"{fid}.B0^perp")
        elif 2 * (d0 - 1) <= b0_dim and math.comb(n0, d0 - 1) <= 5000:
            _fq_verify_dual_min_wt_by_col_rank(Fq, B0, n0, d0, f"{fid}.B0^perp")
        elif d0 <= 4:
            _fq_verify_dual_min_wt_by_blocks(Fq, B0, n0, d0, f"{fid}.B0^perp")
        else:
            raise ValueError(f"{fid}: q^(n0+r1)={q}^{n0 + r1} too large for symplectic_exact d0 check")

    elif cert_mode == "hermitian_mds_exact":
        hm = spec["hermitian_mds"]
        if not isinstance(hm, dict) or set(hm.keys()) != HERMITIAN_MDS_SUBKEYS:
            raise ValueError(f"{fid}: invalid hermitian_mds sub-object")
        if n0 % 2 != 0:
            raise ValueError(f"{fid}: hermitian_mds_exact requires even n0")
        t = n0 // 2
        s_drop = _require_int(hm["s_drop"], f"{fid}.s_drop")
        if not (1 <= s_drop <= t) or r1 != 2 * s_drop:
            raise ValueError(f"{fid}: s_drop={s_drop} incompatible with t={t}, r1={r1}")
        fq2_mp = _validate_mod_poly(hm["fq2_mod_poly"], p, 2 * m, f"{fid}.fq2_mod_poly")
        K = _get_field(p, fq2_mp)
        if K.size != q * q:
            raise ValueError(f"{fid}: K size {K.size} != q^2 = {q * q}")

        # Build exact field isomorphism iota: Fq -> F_q subset K.
        # Canonical convention for m > 1: select the smallest integer root alpha of q_mp
        # in fq_sub (fail-closed downstream against the explicit B0/B1 RREF rowspace check).
        fq_sub = [x for x in range(K.size) if K.pow(x, q) == x]
        if len(fq_sub) != q:
            raise ValueError(f"{fid}: subfield F_{q} mismatch in F_{q * q}")
        if m == 1:
            iota = list(range(p))
            if set(iota) != set(fq_sub):
                raise ValueError(f"{fid}: prime subfield mismatch")
        else:
            if not (q_mp is not None):
                raise ValueError("invalid certificate invariant")
            alpha = -1
            for cand in fq_sub:
                val = 0
                for c in reversed(q_mp):
                    val = K.add(K.mul(val, cand), c)
                if val == 0:
                    alpha = cand
                    break
            if alpha < 0:
                raise ValueError(f"{fid}: q_mod_poly has no root in F_{q} subset F_{q * q}")
            a_pows = [1]
            for _ in range(1, m):
                a_pows.append(K.mul(a_pows[-1], alpha))
            iota = []
            for x in range(q):
                vx = Fq._to_vec[x]
                acc = 0
                for ci, ap in zip(vx, a_pows):
                    if ci:
                        acc = K.add(acc, K.mul(ci, ap))
                iota.append(acc)
            if len(set(iota)) != q:
                raise ValueError(f"{fid}: field embedding F_{q} -> F_{q * q} not injective")
        inv_iota = {k_el: idx for idx, k_el in enumerate(iota)}

        gamma = _require_int(hm["gamma"], f"{fid}.gamma")
        if not (1 <= gamma < K.size) or gamma in inv_iota:
            raise ValueError(f"{fid}: gamma={gamma} must lie in F_{q * q} \\ F_{q}")
        # Build psi: K -> F_q^2 where u = iota(x) + gamma * iota(z) -> (x, z)
        psi: dict[int, tuple[int, int]] = {}
        for x in range(q):
            ix = iota[x]
            for z in range(q):
                u = K.add(ix, K.mul(gamma, iota[z]))
                psi[u] = (x, z)
        if len(psi) != K.size:
            raise ValueError(f"{fid}: {1, gamma} failed to span F_{q * q} over F_{q}")

        G1 = _validate_fq_matrix(hm["G1_fq2"], t, n0, K.size, f"{fid}.G1_fq2")
        # 1. Hermitian self-orthogonality G1 * G1^dagger == 0
        conj = [K.pow(x, q) for x in range(K.size)]
        for i in range(t):
            for j in range(i, t):
                acc = 0
                for c in range(n0):
                    if G1[i][c] and G1[j][c]:
                        acc = K.add(acc, K.mul(G1[i][c], conj[G1[j][c]]))
                if acc != 0:
                    raise ValueError(f"{fid}: G1_fq2 not Hermitian self-orthogonal at ({i}, {j})")
        # 2. Check ALL (2t choose t) minors of G1 are nonzero (MDS => d(B1) = t + 1)
        if math.comb(n0, t) > 5000:
            raise ValueError(f"{fid}: C({n0}, {t}) exceeds minor cap")
        for cols in itertools.combinations(range(n0), t):
            sub = [[G1[r][c] for c in cols] for r in range(t)]
            if not _mat_det_nonzero(K, sub):
                raise ValueError(f"{fid}: G1_fq2 singular minor at cols {cols} (not MDS)")
        # 3. Check ALL (2t choose t - s_drop) minors of G0 = G1[:t - s_drop] are nonzero
        t0 = t - s_drop
        G0 = G1[:t0]
        if t0 > 0:
            for cols in itertools.combinations(range(n0), t0):
                sub = [[G0[r][c] for c in cols] for r in range(t0)]
                if not _mat_det_nonzero(K, sub):
                    raise ValueError(f"{fid}: G0_fq2 singular minor at cols {cols} (not MDS)")
        # 4. Expand G0 and G1 to F_q^{2*n0} via psi and check exact rowspace match with B0 and B1!
        def expand_k_rows(k_rows: list[list[int]]) -> list[list[int]]:
            out_r: list[list[int]] = []
            for row in k_rows:
                for sc in (1, gamma):
                    xs = [0] * n0
                    zs = [0] * n0
                    for j, el in enumerate(row):
                        xv, zv = psi[K.mul(sc, el)]
                        xs[j] = xv
                        zs[j] = zv
                    out_r.append(xs + zs)
            return out_r

        psi_G0 = expand_k_rows(G0)
        psi_G1 = expand_k_rows(G1)
        if _mat_rref(Fq, psi_G0)[0] != _mat_rref(Fq, B0)[0]:
            raise ValueError(f"{fid}: rowspace(B0) != rowspace(psi(G0_fq2))")
        if _mat_rref(Fq, psi_G1)[0] != _mat_rref(Fq, B1)[0]:
            raise ValueError(f"{fid}: rowspace(B0 + U) != rowspace(psi(G1_fq2))")

        # 5. Check exact MDS distance bounds
        if d1 > t + 1:
            raise ValueError(f"{fid}: claimed d1={d1} > MDS t+1={t + 1}")
        if t0 > 0:
            if not (d_stab is not None):
                raise ValueError("invalid certificate invariant")
            if d_stab > t + s_drop + 1:
                raise ValueError(f"{fid}: claimed d_stab={d_stab} > MDS {t + s_drop + 1}")
            if d0 > t0 + 1:
                raise ValueError(f"{fid}: claimed d0={d0} > MDS dual {t0 + 1}")
        else:
            if d0 > 1:
                raise ValueError(f"{fid}: empty B0 requires d0 == 1")
    else:
        raise ValueError(f"{fid}: unknown cert_mode {cert_mode!r}")

    return {
        "flag_id": fid,
        "flag_kind": "self_dual",
        "q": q,
        "p": p,
        "m": m,
        "q_mod_poly": q_mp,
        "n0": n0,
        "r1": r1,
        "d_stab": d_stab,
        "d1": d1,
        "d0": d0,
    }


def _verify_non_sd_flag(spec: dict[str, Any]) -> dict[str, Any]:
    if set(spec.keys()) != NON_SD_FLAG_KEYS:
        raise ValueError(f"non_sd_2level flag keys mismatch: {sorted(spec.keys())}")
    fid = spec["flag_id"]
    if not isinstance(fid, str) or not WITNESS_ID_RE.fullmatch(fid):
        raise ValueError(f"Invalid flag_id: {fid!r}")
    if spec["flag_kind"] != "non_sd_2level":
        raise ValueError(f"{fid}: expected flag_kind='non_sd_2level'")

    q = _require_int(spec["q"], f"{fid}.q")
    p = _require_int(spec["p"], f"{fid}.p")
    m = _require_int(spec["m"], f"{fid}.m")
    n0 = _require_int(spec["n0"], f"{fid}.n0")
    k0 = _require_int(spec["k0"], f"{fid}.k0")
    r1 = _require_int(spec["r1"], f"{fid}.r1")
    d2 = _require_int(spec["d2"], f"{fid}.d2")
    d1 = _require_int(spec["d1"], f"{fid}.d1")
    d0 = _require_int(spec["d0"], f"{fid}.d0")
    raw_dstab = spec["d_stab"]

    if q != _checked_field_size(p, m, f"{fid}.field"):
        raise ValueError(f"{fid}: invalid field parameters")
    if k0 < 1 or r1 < 1 or k0 + r1 > n0:
        raise ValueError(f"{fid}: invalid (n0, k0, r1)=({n0}, {k0}, {r1})")
    if not (1 <= d2 <= n0 and 1 <= d1 <= n0 and 1 <= d0 <= n0):
        raise ValueError(f"{fid}: invalid distances (d2, d1, d0)=({d2}, {d1}, {d0})")

    q_mp = _validate_mod_poly(spec["q_mod_poly"], p, m, f"{fid}.q_mod_poly")
    Fq = _get_field(p, q_mp)
    b0_dim = n0 - k0 - r1
    if b0_dim == 0:
        if raw_dstab is not None:
            raise ValueError(f"{fid}: empty B0 requires d_stab=null")
        d_stab: int | None = None
    else:
        d_stab = _require_int(raw_dstab, f"{fid}.d_stab")
        if not (1 <= d_stab <= n0):
            raise ValueError(f"{fid}: invalid d_stab={d_stab}")

    B0 = _validate_fq_matrix(spec["B0"], b0_dim, 2 * n0, q, f"{fid}.B0")
    U = _validate_fq_matrix(spec["U"], r1, 2 * n0, q, f"{fid}.U")
    V = _validate_fq_matrix(spec["V"], r1, 2 * n0, q, f"{fid}.V")
    X = _validate_fq_matrix(spec["X"], k0, 2 * n0, q, f"{fid}.X")
    Z = _validate_fq_matrix(spec["Z"], k0, 2 * n0, q, f"{fid}.Z")

    # Exact ranks
    B1 = B0 + U
    B1_perp = B1 + X + Z
    B0_perp = B1_perp + V
    if _mat_rank(Fq, B0) != b0_dim or _mat_rank(Fq, B1) != n0 - k0:
        raise ValueError(f"{fid}: rank mismatch on B0/B1")
    if _mat_rank(Fq, B1_perp) != n0 + k0 or _mat_rank(Fq, B0_perp) != n0 + k0 + r1:
        raise ValueError(f"{fid}: rank mismatch on B1^perp/B0^perp")

    # Exact orthogonality & Darboux pairings
    for i in range(len(B1)):
        for j in range(i + 1, len(B1)):
            if _symp_ip(Fq, B1[i], B1[j], n0) != 0:
                raise ValueError(f"{fid}: B1 not isotropic")
    for b_row in B0:
        for w_row in X + Z + V:
            if _symp_ip(Fq, b_row, w_row, n0) != 0:
                raise ValueError(f"{fid}: B0 not orthogonal to X/Z/V")
    for uv_row in U + V:
        for xz_row in X + Z:
            if _symp_ip(Fq, uv_row, xz_row, n0) != 0:
                raise ValueError(f"{fid}: (U+V) not orthogonal to (X+Z)")
    for i in range(r1):
        for j in range(i + 1, r1):
            if _symp_ip(Fq, V[i], V[j], n0) != 0:
                raise ValueError(f"{fid}: V not isotropic")
        for j in range(r1):
            if _symp_ip(Fq, U[i], V[j], n0) != (1 if i == j else 0):
                raise ValueError(f"{fid}: <U[{i}], V[{j}]>_s != delta_ij")
    for i in range(k0):
        for j in range(i + 1, k0):
            if _symp_ip(Fq, X[i], X[j], n0) != 0 or _symp_ip(Fq, Z[i], Z[j], n0) != 0:
                raise ValueError(f"{fid}: X or Z not isotropic")
        for j in range(k0):
            if _symp_ip(Fq, X[i], Z[j], n0) != (1 if i == j else 0):
                raise ValueError(f"{fid}: <X[{i}], Z[{j}]>_s != delta_ij")

    # Exact distances: d_stab = d(B0), d2 = min wt(B1 \ B0), d1 = min wt(B1^perp \ B1), d0 = min wt(B0^perp \ B1^perp)
    if q ** (n0 - k0) <= MAX_EXHAUSTIVE_STATES:
        d2_ex = _exhaustive_min_wt_coset(Fq, B0, U, n0)
        if d2 > d2_ex:
            raise ValueError(f"{fid}: claimed d2={d2} > exact {d2_ex}")
        if d_stab is not None:
            ds_ex = _exhaustive_min_wt_coset(Fq, B0, [], n0)
            if d_stab > ds_ex:
                raise ValueError(f"{fid}: claimed d_stab={d_stab} > exact {ds_ex}")
    else:
        raise ValueError(f"{fid}: B1 too large for exact non_sd_2level check")

    if q ** (n0 + k0) <= MAX_EXHAUSTIVE_STATES:
        d1_ex = _exhaustive_min_wt_coset(Fq, B1, X + Z, n0)
        if d1 > d1_ex:
            raise ValueError(f"{fid}: claimed d1={d1} > exact {d1_ex}")
    elif q == 2:
        _f2_verify_dual_min_wt_by_blocks(B1, n0, d1, f"{fid}.B1^perp")
    elif 2 * (d1 - 1) <= n0 - k0 and math.comb(n0, d1 - 1) <= 5000:
        _fq_verify_dual_min_wt_by_col_rank(Fq, B1, n0, d1, f"{fid}.B1^perp")
    elif d1 <= 4:
        _fq_verify_dual_min_wt_by_blocks(Fq, B1, n0, d1, f"{fid}.B1^perp")
    else:
        raise ValueError(f"{fid}: B1^perp too large")

    if q ** (n0 + k0 + r1) <= MAX_EXHAUSTIVE_STATES:
        d0_ex = _exhaustive_min_wt_coset(Fq, B1_perp, V, n0)
        if d0 > d0_ex:
            raise ValueError(f"{fid}: claimed d0={d0} > exact {d0_ex}")
    elif q == 2:
        _f2_verify_dual_min_wt_by_blocks(B0, n0, d0, f"{fid}.B0^perp")
    elif 2 * (d0 - 1) <= b0_dim and math.comb(n0, d0 - 1) <= 5000:
        _fq_verify_dual_min_wt_by_col_rank(Fq, B0, n0, d0, f"{fid}.B0^perp")
    elif d0 <= 4:
        _fq_verify_dual_min_wt_by_blocks(Fq, B0, n0, d0, f"{fid}.B0^perp")
    else:
        raise ValueError(f"{fid}: B0^perp too large")

    return {
        "flag_id": fid,
        "flag_kind": "non_sd_2level",
        "q": q,
        "p": p,
        "m": m,
        "q_mod_poly": q_mp,
        "n0": n0,
        "k0": k0,
        "r1": r1,
        "d_stab": d_stab,
        "d2": d2,
        "d1": d1,
        "d0": d0,
    }


def verify_inner_flag(spec: Any) -> dict[str, Any]:
    if not isinstance(spec, dict):
        raise ValueError("Inner flag spec must be a JSON object")
    fk = spec.get("flag_kind")
    if fk == "self_dual":
        return _verify_self_dual_flag(spec)
    if fk == "non_sd_2level":
        return _verify_non_sd_flag(spec)
    raise ValueError(f"Unknown flag_kind: {fk!r}")


def _fq_poly_strip(coeffs: list[int]) -> list[int]:
    out = list(coeffs)
    while out and out[-1] == 0:
        out.pop()
    return out


def _fq_poly_mod(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    r = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    if not b:
        raise ValueError("Division by zero polynomial over F")
    db = len(b) - 1
    inv_lc = F.inv(b[-1])
    while len(r) - 1 >= db and r:
        coef = F.mul(r[-1], inv_lc)
        shift = len(r) - 1 - db
        for i in range(db + 1):
            if b[i]:
                r[shift + i] = F.sub(r[shift + i], F.mul(coef, b[i]))
        while r and r[-1] == 0:
            r.pop()
    return r


def _fq_poly_gcd(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    a = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    while b:
        a, b = b, _fq_poly_mod(F, a, b)
    if a:
        inv_lc = F.inv(a[-1])
        a = [F.mul(c, inv_lc) for c in a]
    return a


def _fq_poly_deriv(F: ExactFiniteField, a: list[int]) -> list[int]:
    p = F.p
    if len(a) <= 1:
        return []
    out = [0] * (len(a) - 1)
    for i in range(1, len(a)):
        mult = i % p
        if mult != 0 and a[i] != 0:
            acc = 0
            for _ in range(mult):
                acc = F.add(acc, a[i])
            out[i - 1] = acc
    return _fq_poly_strip(out)


def _fq_is_squarefree(F: ExactFiniteField, a: list[int]) -> bool:
    a = _fq_poly_strip(a)
    if len(a) <= 1:
        return False
    da = _fq_poly_deriv(F, a)
    if not da:
        return False
    return len(_fq_poly_gcd(F, a, da)) == 1


@functools.lru_cache(maxsize=512)
def compute_feng_rao_order_bound(generators: tuple[int, ...], g: int, t: int) -> tuple[int, int]:
    """Compute exact Feng-Rao order bound d_ORD(t) and t-th pole order rho_{t-1} for <generators>."""
    if t < 1 or g < 0:
        raise ValueError(f"Invalid t={t}, g={g}")
    max_val = max(4 * g + 4 * t + 4 * max(generators) + 20, 64)
    while True:
        in_s = [False] * (max_val + 1)
        in_s[0] = True
        for v in range(max_val + 1):
            if in_s[v]:
                for gen in generators:
                    if v + gen <= max_val:
                        in_s[v + gen] = True
        seq = [v for v in range(max_val + 1) if in_s[v]]
        gaps = [v for v in range(2 * g + 1) if not in_s[v]]
        if len(gaps) != g:
            raise ValueError(f"Semigroup {generators} has {len(gaps)} gaps != expected g={g}")
        if len(seq) >= t + 2 * g + 3:
            rho_tm1 = seq[t - 1]
            limit = max(rho_tm1 + 2 * g + 2, 4 * g)
            if max_val >= limit:
                break
        max_val *= 2

    min_nu = 10 ** 9
    for ell_idx in range(t, len(seq)):
        m_val = seq[ell_idx]
        if m_val > limit:
            break
        nu = 0
        for s_val in seq:
            if s_val > m_val:
                break
            if in_s[m_val - s_val]:
                nu += 1
        if nu < min_nu:
            min_nu = nu
    return min_nu, rho_tm1


def _cab_monomials_up_to(a: int, b: int, max_pole: int) -> list[tuple[int, int, int]]:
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


def _validate_cab_curve(
    K: ExactFiniteField,
    curve_type: Any,
    a: int,
    b: int,
    f_coeffs: Any,
    y_terms: Any,
    cid: str,
) -> tuple[int, list[int], list[tuple[int, int]] | None]:
    p = K.p
    Q = K.size
    if a < 2 or b < 2 or math.gcd(a, b) != 1:
        raise ValueError(f"{cid}: invalid C_{{a,b}} parameters (a={a}, b={b})")
    if not isinstance(f_coeffs, list) or len(f_coeffs) != b + 1:
        raise ValueError(f"{cid}: f_coeffs must have length b+1={b + 1}")
    fc = [_require_int(c, f"{cid}.f_coeffs[{i}]") for i, c in enumerate(f_coeffs)]
    if any(not (0 <= c < Q) for c in fc) or fc[-1] == 0:
        raise ValueError(f"{cid}: f_coeffs invalid or leading coeff zero")
    g = (a - 1) * (b - 1) // 2

    if curve_type == "additive":
        tmp_a = a
        while tmp_a % p == 0:
            tmp_a //= p
        if tmp_a != 1:
            raise ValueError(f"{cid}: additive curve requires a={a} power of p={p}")
        if not isinstance(y_terms, list) or len(y_terms) < 2:
            raise ValueError(f"{cid}: additive curve requires y_terms with >= 2 terms")
        yt: list[tuple[int, int]] = []
        seen_e: set[int] = set()
        has_a = has_1 = False
        for idx, item in enumerate(y_terms):
            if not isinstance(item, list) or len(item) != 2:
                raise ValueError(f"{cid}: y_terms[{idx}] must be [exp, coeff]")
            ex = _require_int(item[0], f"{cid}.y_terms[{idx}][0]")
            co = _require_int(item[1], f"{cid}.y_terms[{idx}][1]")
            if ex < 1 or ex > a or ex in seen_e or not (1 <= co < Q):
                raise ValueError(f"{cid}: invalid y_terms[{idx}]")
            te = ex
            while te % p == 0:
                te //= p
            if te != 1:
                raise ValueError(f"{cid}: additive y-term exponent {ex} not a power of p={p}")
            seen_e.add(ex)
            if ex == a:
                has_a = True
            if ex == 1:
                has_1 = True
            yt.append((ex, co))
        if not (has_a and has_1):
            raise ValueError(f"{cid}: additive y_terms must include y^{a} and y^1 for smoothness")
        return g, fc, yt

    if curve_type == "kummer":
        if y_terms is not None:
            raise ValueError(f"{cid}: kummer curve requires y_terms=null")
        if math.gcd(a, p) != 1:
            raise ValueError(f"{cid}: kummer curve requires gcd(a={a}, p={p}) == 1")
        if not _fq_is_squarefree(K, fc):
            raise ValueError(f"{cid}: kummer curve f(x) is NOT squarefree over F_{Q}")
        return g, fc, None

    raise ValueError(f"{cid}: unsupported curve_type {curve_type!r}")


def _check_point_on_cab(
    K: ExactFiniteField,
    curve_type: str,
    a: int,
    x: int,
    y: int,
    fc: list[int],
    yt: list[tuple[int, int]] | None,
) -> bool:
    if curve_type == "additive":
        if not (yt is not None):
            raise ValueError("invalid certificate invariant")
        lhs = 0
        for ex, co in yt:
            lhs = K.add(lhs, K.mul(co, K.pow(y, ex)))
    else:
        lhs = K.pow(y, a)
    return lhs == K.eval_poly(fc, x)


class VerifiedCurve:
    """Verified smooth affine C_{a,b} curve with lazy cached monomial evaluation rows."""

    def __init__(self, spec: Any) -> None:
        if not isinstance(spec, dict) or set(spec.keys()) != CURVE_SPEC_KEYS:
            raise ValueError(f"Curve spec keys mismatch: {sorted(spec.keys()) if isinstance(spec, dict) else type(spec)}")
        cid = spec["curve_id"]
        if not isinstance(cid, str) or not WITNESS_ID_RE.fullmatch(cid):
            raise ValueError(f"Invalid curve_id: {cid!r}")
        p = _require_int(spec["p"], f"{cid}.p")
        deg = _require_int(spec["deg"], f"{cid}.deg")
        a = _require_int(spec["a"], f"{cid}.a")
        b = _require_int(spec["b"], f"{cid}.b")
        mp = _validate_mod_poly(spec["mod_poly"], p, deg, f"{cid}.mod_poly")
        K = _get_field(p, mp)
        Q = K.size
        curve_type = spec["curve_type"]
        g, fc, yt = _validate_cab_curve(K, curve_type, a, b, spec["f_coeffs"], spec["y_terms"], cid)

        raw_pts = spec["all_pts"]
        if not isinstance(raw_pts, list) or len(raw_pts) < 2:
            raise ValueError(f"{cid}: all_pts must be a list of >= 2 points")
        pts: list[tuple[int, int]] = []
        seen: set[tuple[int, int]] = set()
        for idx, pt in enumerate(raw_pts):
            if not isinstance(pt, list) or len(pt) != 2:
                raise ValueError(f"{cid}: all_pts[{idx}] must be [x, y]")
            xv = _require_int(pt[0], f"{cid}.all_pts[{idx}][0]")
            yv = _require_int(pt[1], f"{cid}.all_pts[{idx}][1]")
            if not (0 <= xv < Q and 0 <= yv < Q):
                raise ValueError(f"{cid}: all_pts[{idx}] outside F_{Q}")
            if not _check_point_on_cab(K, str(curve_type), a, xv, yv, fc, yt):
                raise ValueError(f"{cid}: all_pts[{idx}]=({xv},{yv}) not on curve")
            key = (xv, yv)
            if key in seen:
                raise ValueError(f"{cid}: duplicate point {key}")
            seen.add(key)
            pts.append(key)

        self.curve_id = cid
        self.p = p
        self.deg = deg
        self.K = K
        self.a = a
        self.b = b
        self.g = g
        self.pts = pts
        self._mon_rows: list[list[int]] = []
        self._mon_pole_max = -1

    def get_monomial_rows(self, t: int) -> list[list[int]]:
        if t == 0:
            return []
        if len(self._mon_rows) < t:
            _, rho_tm1 = compute_feng_rao_order_bound((self.a, self.b), self.g, t)
            mons = _cab_monomials_up_to(self.a, self.b, rho_tm1)
            if len(mons) != t:
                raise ValueError(f"{self.curve_id}: monomial count mismatch {len(mons)} != {t}")
            K = self.K
            n_all = len(self.pts)
            max_i = max(ie for ie, _, _ in mons)
            x_pows = [[1] * n_all for _ in range(max_i + 1)]
            for ie in range(1, max_i + 1):
                prev = x_pows[ie - 1]
                x_pows[ie] = [K.mul(prev[c], self.pts[c][0]) for c in range(n_all)]
            y_pows = [[1] * n_all for _ in range(self.a)]
            for je in range(1, self.a):
                prev = y_pows[je - 1]
                y_pows[je] = [K.mul(prev[c], self.pts[c][1]) for c in range(n_all)]
            self._mon_rows = [
                [K.mul(x_pows[ie][c], y_pows[je][c]) for c in range(n_all)]
                for ie, je, _ in mons
            ]
            self._mon_pole_max = rho_tm1
        return self._mon_rows[:t]


def _verify_outer_grs_pair(
    *,
    wid: str,
    p: int,
    ext_deg: int,
    f_mod_poly_raw: Any,
    outer_mode: Any,
    N: int,
    t1: int,
    t2: int,
    eval_pts_raw: Any,
    P_coeffs_raw: Any,
) -> tuple[int, int]:
    """Verify dual-contained GRS outer pair (A_1, A_2) over F = F_{p^ext_deg}; return (D1, D2)."""
    mp = _validate_mod_poly(f_mod_poly_raw, p, ext_deg, f"{wid}.f_mod_poly")
    F = _get_field(p, mp)
    Q = F.size
    if t1 < 0 or t2 < 0 or t1 + t2 > N or N < 1:
        raise ValueError(f"{wid}: invalid (N, t1, t2)=({N}, {t1}, {t2})")

    if outer_mode == "affine":
        if P_coeffs_raw is not None:
            raise ValueError(f"{wid}: affine GRS requires P_coeffs=null")
        if N > Q:
            raise ValueError(f"{wid}: affine GRS N={N} > |F|={Q}")
        if not isinstance(eval_pts_raw, list) or len(eval_pts_raw) != N:
            raise ValueError(f"{wid}: eval_pts must have length N={N}")
        pts = [_require_int(x, f"{wid}.eval_pts[{i}]") for i, x in enumerate(eval_pts_raw)]
        if any(not (0 <= x < Q) for x in pts) or len(set(pts)) != N:
            raise ValueError(f"{wid}: eval_pts must be {N} distinct elements of F_{Q}")
        # Explicitly compute Lagrange dual scaling v_dual[j] = prod_{m != j} (x_j - x_m)^{-1}
        # and explicitly verify H_2 * diag(v_dual) * H_1^T == 0!
        if t1 >= 1 and t2 >= 1:
            v_dual = [0] * N
            for j in range(N):
                xj = pts[j]
                prod = 1
                for m_idx in range(N):
                    if m_idx != j:
                        prod = F.mul(prod, F.sub(xj, pts[m_idx]))
                if prod == 0:
                    raise ValueError(f"{wid}: zero Lagrange denominator")
                v_dual[j] = F.inv(prod)
            # Check sum_j v_dual[j] * x_j^e == 0 for all 0 <= e <= t1 + t2 - 2
            max_e = t1 + t2 - 2
            xpow = [1] * N
            for e in range(max_e + 1):
                acc = 0
                for j in range(N):
                    acc = F.add(acc, F.mul(v_dual[j], xpow[j]))
                if acc != 0:
                    raise ValueError(f"{wid}: affine GRS orthogonality failed at power {e}")
                if e < max_e:
                    xpow = [F.mul(xpow[j], pts[j]) for j in range(N)]
        return t1 + 1, t2 + 1

    if outer_mode == "projective":
        if eval_pts_raw is not None:
            raise ValueError(f"{wid}: projective GRS requires eval_pts=null")
        if N != Q + 1:
            raise ValueError(f"{wid}: projective GRS requires N={Q + 1}, got {N}")
        if t1 == 0 or t2 == 0:
            if P_coeffs_raw is not None:
                raise ValueError(f"{wid}: projective GRS with t1==0 or t2==0 requires P_coeffs=null")
            return t1 + 1, t2 + 1
        deg_P = Q + 1 - t1 - t2
        if deg_P == 1:
            raise ValueError(f"{wid}: projective GRS cannot have t1 + t2 == Q (no root-free deg-1 poly)")
        if not isinstance(P_coeffs_raw, list) or len(P_coeffs_raw) != deg_P + 1:
            raise ValueError(f"{wid}: P_coeffs must have length {deg_P + 1}")
        Pc = [_require_int(c, f"{wid}.P_coeffs[{i}]") for i, c in enumerate(P_coeffs_raw)]
        if any(not (0 <= c < Q) for c in Pc) or Pc[-1] != 1:
            raise ValueError(f"{wid}: P_coeffs must be monic over F_{Q}")
        # Verify P(x) != 0 for ALL x in F_Q AND explicitly verify H_2 * H_1^T == 0!
        p_vals = [F.eval_poly(Pc, x) for x in range(Q)]
        if any(pv == 0 for pv in p_vals):
            raise ValueError(f"{wid}: projective GRS P(x) has a root in F_{Q}")
        # Check sum_{x in F_Q} x^{a+b} * P(x) + delta_{a,t1-1}*delta_{b,t2-1} == 0 for 0 <= e <= t1+t2-2
        max_e = t1 + t2 - 2
        xpow = [1] * Q
        for e in range(max_e + 1):
            acc = 0
            for x in range(Q):
                acc = F.add(acc, F.mul(p_vals[x], xpow[x]))
            if e == max_e:
                acc = F.add(acc, 1)
            if acc != 0:
                raise ValueError(f"{wid}: projective GRS orthogonality failed at power {e}")
            if e < max_e:
                xpow = [F.mul(xpow[x], x) for x in range(Q)]
        return t1 + 1, t2 + 1

    raise ValueError(f"{wid}: invalid outer_mode {outer_mode!r}")


def _verify_outer_cab_pair(
    *,
    wid: str,
    curve: VerifiedCurve,
    N: int,
    t1: int,
    t2: int,
    pt_indices_raw: Any,
    v_raw: Any,
) -> tuple[int, int]:
    """Verify dual-contained smooth affine C_{a,b} AG pair (A_1, A_2); return Feng-Rao (D1, D2)."""
    F = curve.K
    Q = F.size
    n_all = len(curve.pts)
    if t1 < 0 or t2 < 0 or t1 + t2 > N or not (1 <= N <= n_all):
        raise ValueError(f"{wid}: invalid (N, t1, t2)=({N}, {t1}, {t2}) for curve {curve.curve_id}")
    if not isinstance(pt_indices_raw, list) or len(pt_indices_raw) != N:
        raise ValueError(f"{wid}: pt_indices must have length N={N}")
    pt_idx = [_require_int(x, f"{wid}.pt_indices[{i}]") for i, x in enumerate(pt_indices_raw)]
    if any(not (0 <= x < n_all) for x in pt_idx) or len(set(pt_idx)) != N:
        raise ValueError(f"{wid}: pt_indices must be {N} distinct indices in 0..{n_all - 1}")
    if not isinstance(v_raw, list) or len(v_raw) != N:
        raise ValueError(f"{wid}: v must have length N={N}")
    v = [_require_int(x, f"{wid}.v[{i}]") for i, x in enumerate(v_raw)]
    if any(not (1 <= x < Q) for x in v):
        raise ValueError(f"{wid}: v must have full support in F_{Q}^* (all v_i != 0)")

    t_max = max(t1, t2)
    full_rows = curve.get_monomial_rows(t_max)
    H_max = [[row[j] for j in pt_idx] for row in full_rows]

    # Single-pass full-rank check: rank(H_{t_max}) == t_max implies BOTH rank(H_{t1}) == t1 and rank(H_{t2}) == t2!
    if t_max > 0 and _mat_rank(F, H_max) != t_max:
        raise ValueError(f"{wid}: evaluation matrix H_{{max(t1,t2)}} is rank-deficient")

    # Explicit orthogonality H_{t2} * diag(v) * H_{t1}^T == 0 over F!
    if t1 >= 1 and t2 >= 1:
        H1_v = [[F.mul(H_max[r][c], v[c]) for c in range(N)] for r in range(t1)]
        for r2 in range(t2):
            row2 = H_max[r2]
            for r1 in range(t1):
                row1 = H1_v[r1]
                acc = 0
                for c in range(N):
                    a_c = row2[c]
                    b_c = row1[c]
                    if a_c and b_c:
                        acc = F.add(acc, F.mul(a_c, b_c))
                if acc != 0:
                    raise ValueError(
                        f"{wid}: H_2 * diag(v) * H_1^T != 0 at ({r2}, {r1}) over F_{Q} (got {acc})"
                    )

    D1 = 1 if t1 == 0 else compute_feng_rao_order_bound((curve.a, curve.b), curve.g, t1)[0]
    D2 = 1 if t2 == 0 else compute_feng_rao_order_bound((curve.a, curve.b), curve.g, t2)[0]
    return D1, D2


def _check_purity_and_mode(
    wid: str,
    k: int,
    d_claim: int,
    d_bound: int,
    pt_claim: int,
    pt_bound: int,
    mode_claim: Any,
) -> None:
    if d_claim > d_bound:
        raise ValueError(f"{wid}: claimed d={d_claim} > derived bound {d_bound}")
    if not (1 <= pt_claim <= min(pt_bound, d_claim)):
        raise ValueError(f"{wid}: claimed pure_to={pt_claim} > certified {min(pt_bound, d_claim)}")
    if mode_claim not in ("pure", "degenerate"):
        raise ValueError(f"{wid}: invalid mode {mode_claim!r}")
    if k == 0:
        if mode_claim != "pure" or pt_claim != d_claim:
            raise ValueError(f"{wid}: k=0 requires mode='pure' and pure_to == d")
    else:
        expected_mode = "pure" if pt_claim == d_claim else "degenerate"
        if mode_claim != expected_mode:
            raise ValueError(
                f"{wid}: mode={mode_claim!r} inconsistent with pure_to={pt_claim}, d={d_claim} "
                f"(expected {expected_mode!r})"
            )


def _verify_hyperbolic_flag_grs(
    wit: dict[str, Any], verified_flags: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    wid = wit["id"]
    if set(wit.keys()) != WIT_GRS_KEYS:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    fid = wit["flag_id"]
    if not isinstance(fid, str) or fid not in verified_flags:
        raise ValueError(f"{wid}: unknown flag_id {fid!r}")
    fl = verified_flags[fid]
    if fl["flag_kind"] != "self_dual":
        raise ValueError(f"{wid}: flag {fid} is not self_dual")

    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    N = _require_int(wit["N"], f"{wid}.N")
    t1 = _require_int(wit["t1"], f"{wid}.t1")
    t2 = _require_int(wit["t2"], f"{wid}.t2")

    if q != fl["q"] or n != N * fl["n0"] or k != fl["r1"] * (N - t1 - t2):
        raise ValueError(f"{wid}: (q,n,k) mismatch with flag {fid} and (N,t1,t2)=({N},{t1},{t2})")

    D1, D2 = _verify_outer_grs_pair(
        wid=wid,
        p=fl["p"],
        ext_deg=fl["m"] * fl["r1"],
        f_mod_poly_raw=wit["f_mod_poly"],
        outer_mode=wit["outer_mode"],
        N=N,
        t1=t1,
        t2=t2,
        eval_pts_raw=wit["eval_pts"],
        P_coeffs_raw=wit["P_coeffs"],
    )

    d_out = min(fl["d1"] * D1, fl["d0"] * D2)
    d_stab = fl["d_stab"]
    if k == 0 and d_stab is not None:
        d_out = min(d_out, d_stab)
    pt_bound = d_out if d_stab is None else min(d_stab, d_out)
    _check_purity_and_mode(wid, k, d, d_out, pt, pt_bound, wit["mode"])
    return {
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": pt,
        "mode": wit["mode"],
        "family": "fq_linear_stabilizer",
        "parents": [],
    }


def _verify_hyperbolic_flag_cab_ag(
    wit: dict[str, Any],
    verified_flags: dict[str, dict[str, Any]],
    verified_curves: dict[str, VerifiedCurve],
) -> dict[str, Any]:
    wid = wit["id"]
    if set(wit.keys()) != WIT_CAB_KEYS:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    fid = wit["flag_id"]
    if not isinstance(fid, str) or fid not in verified_flags:
        raise ValueError(f"{wid}: unknown flag_id {fid!r}")
    fl = verified_flags[fid]
    if fl["flag_kind"] != "self_dual":
        raise ValueError(f"{wid}: flag {fid} is not self_dual")
    cid = wit["curve_id"]
    if not isinstance(cid, str) or cid not in verified_curves:
        raise ValueError(f"{wid}: unknown curve_id {cid!r}")
    curve = verified_curves[cid]
    if curve.p != fl["p"] or curve.deg != fl["m"] * fl["r1"]:
        raise ValueError(f"{wid}: curve {cid} field F_{curve.K.size} != F_{fl['q'] ** fl['r1']}")

    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    N = _require_int(wit["N"], f"{wid}.N")
    t1 = _require_int(wit["t1"], f"{wid}.t1")
    t2 = _require_int(wit["t2"], f"{wid}.t2")

    if q != fl["q"] or n != N * fl["n0"] or k != fl["r1"] * (N - t1 - t2):
        raise ValueError(f"{wid}: (q,n,k) mismatch with flag {fid} and (N,t1,t2)=({N},{t1},{t2})")

    D1, D2 = _verify_outer_cab_pair(
        wid=wid,
        curve=curve,
        N=N,
        t1=t1,
        t2=t2,
        pt_indices_raw=wit["pt_indices"],
        v_raw=wit["v"],
    )

    d_out = min(fl["d1"] * D1, fl["d0"] * D2)
    d_stab = fl["d_stab"]
    if k == 0 and d_stab is not None:
        d_out = min(d_out, d_stab)
    pt_bound = d_out if d_stab is None else min(d_stab, d_out)
    _check_purity_and_mode(wid, k, d, d_out, pt, pt_bound, wit["mode"])
    return {
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": pt,
        "mode": wit["mode"],
        "family": "fq_linear_stabilizer",
        "parents": [],
    }


def _cell_pure_to_int(cell: dict[str, Any]) -> int:
    d_lo = int(cell["d_lo"])
    pt = cell.get("lo_pure_to")
    if _is_strict_int(pt) and int(pt) >= 1:
        return min(int(pt), d_lo)
    if cell.get("lo_mode") == "pure":
        return d_lo
    return 1


def _verify_parent_cell(
    cid: Any,
    available_cells: dict[str, dict[str, Any]],
    ctx_name: str,
) -> tuple[int, int, int, int, int, str]:
    if not isinstance(cid, str) or cid not in available_cells:
        raise ValueError(f"{ctx_name}: parent cell {cid!r} has no verified premise")
    c = available_cells[cid]
    fam = str(c["lo_fam"])
    if fam not in VALID_STABILIZER_FAMILIES:
        raise ValueError(f"{ctx_name}: parent {cid} has non-stabilizer family {fam!r}")
    return (
        int(c["q"]),
        int(c["n"]),
        int(c["k"]),
        int(c["d_lo"]),
        _cell_pure_to_int(c),
        fam,
    )


def _verify_non_sd_2level_gcqc(
    wit: dict[str, Any],
    verified_flags: dict[str, dict[str, Any]],
    verified_curves: dict[str, VerifiedCurve],
    available_cells: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    wid = wit["id"]
    if set(wit.keys()) != WIT_NON_SD_KEYS:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    fid = wit["flag_id"]
    if not isinstance(fid, str) or fid not in verified_flags:
        raise ValueError(f"{wid}: unknown flag_id {fid!r}")
    fl = verified_flags[fid]
    if fl["flag_kind"] != "non_sd_2level":
        raise ValueError(f"{wid}: flag {fid} is not non_sd_2level")

    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt = _require_int(wit["pure_to"], f"{wid}.pure_to")
    outer_cid = wit["outer_cell_id"]
    oq, on, ok, od, opt, ofam = _verify_parent_cell(outer_cid, available_cells, f"{wid}.outer")

    if q != fl["q"] or oq != q ** fl["k0"]:
        raise ValueError(f"{wid}: alphabet mismatch with flag {fid} and outer {outer_cid}")
    N = on
    spec = wit["outer_class_spec"]
    if not isinstance(spec, dict):
        raise ValueError(f"{wid}: outer_class_spec must be an object")

    ckind = wit["outer_class_kind"]
    if ckind == "grs":
        req_k = {"outer_mode", "f_mod_poly", "t1", "t2", "eval_pts", "P_coeffs"}
        if set(spec.keys()) != req_k:
            raise ValueError(f"{wid}: grs outer_class_spec keys mismatch")
        t1 = _require_int(spec["t1"], f"{wid}.t1")
        t2 = _require_int(spec["t2"], f"{wid}.t2")
        D1, D2 = _verify_outer_grs_pair(
            wid=wid,
            p=fl["p"],
            ext_deg=fl["m"] * fl["r1"],
            f_mod_poly_raw=spec["f_mod_poly"],
            outer_mode=spec["outer_mode"],
            N=N,
            t1=t1,
            t2=t2,
            eval_pts_raw=spec["eval_pts"],
            P_coeffs_raw=spec["P_coeffs"],
        )
    elif ckind == "cab_ag":
        req_k = {"curve_id", "t1", "t2", "pt_indices", "v"}
        if set(spec.keys()) != req_k:
            raise ValueError(f"{wid}: cab_ag outer_class_spec keys mismatch")
        t1 = _require_int(spec["t1"], f"{wid}.t1")
        t2 = _require_int(spec["t2"], f"{wid}.t2")
        cid = spec["curve_id"]
        if not isinstance(cid, str) or cid not in verified_curves:
            raise ValueError(f"{wid}: unknown curve_id {cid!r}")
        curve = verified_curves[cid]
        if curve.p != fl["p"] or curve.deg != fl["m"] * fl["r1"]:
            raise ValueError(f"{wid}: curve {cid} field mismatch")
        D1, D2 = _verify_outer_cab_pair(
            wid=wid,
            curve=curve,
            N=N,
            t1=t1,
            t2=t2,
            pt_indices_raw=spec["pt_indices"],
            v_raw=spec["v"],
        )
    else:
        raise ValueError(f"{wid}: unknown outer_class_kind {ckind!r}")

    if n != N * fl["n0"] or k != fl["r1"] * (N - t1 - t2) + fl["k0"] * ok:
        raise ValueError(f"{wid}: (n, k) mismatch for non_sd_2level_gcqc")

    d0, d1, d2, d_stab = fl["d0"], fl["d1"], fl["d2"], fl["d_stab"]
    if ok == 0:
        opt = od
    if k == 0:
        d_bound = min(d0 * D2, d1 * od, d2 * D1)
        if d_stab is not None:
            d_bound = min(d_bound, d_stab)
        pt_bound = d_bound
    elif t1 + t2 == N:
        d_bound = min(d0 * D2, d1 * od)
        pt_terms = [d_bound, d0 * D2, d2 * D1]
        if d_stab is not None:
            pt_terms.append(d_stab)
        if ok < N:
            pt_terms.append(d1 * opt)
        pt_bound = min(pt_terms)
    elif ok == N:
        d_bound = min(d0 * D2, d1, d2 * D1)
        pt_terms = [d_bound, d0 * D2, d2 * D1]
        if d_stab is not None:
            pt_terms.append(d_stab)
        pt_bound = min(pt_terms)
    else:
        sub2b = max(d1 * opt, min(d1, d2) * D1)
        d_bound = min(d0 * D2, d1 * od, d2 * D1, sub2b)
        pt_terms = [d_bound, d0 * D2, d2 * D1, d1 * opt]
        if d_stab is not None:
            pt_terms.append(d_stab)
        pt_bound = min(pt_terms)

    _check_purity_and_mode(wid, k, d, d_bound, pt, pt_bound, wit["mode"])
    fq_lin = _is_prime(q) or (ofam in FQ_LINEAR_FAMILIES)
    return {
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": pt,
        "mode": wit["mode"],
        "family": "fq_linear_stabilizer" if fq_lin else "additive_stabilizer",
        "parents": [outer_cid],
    }


def _verify_basis_expand(
    wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    wid = wit["id"]
    if set(wit.keys()) != WIT_BASIS_EXPAND_KEYS:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    r_exp = _require_int(wit["r_exp"], f"{wid}.r_exp")
    if r_exp < 2 or r_exp > 16 or q < 2 or q > MAX_FIELD_SIZE:
        raise ValueError(f"{wid}: invalid q={q} or r_exp={r_exp}")
    pcid = wit["parent_cell_id"]
    pq, pn, pk, pd, ppt, pfam = _verify_parent_cell(pcid, available_cells, f"{wid}.parent")
    if pq != q ** r_exp:
        raise ValueError(f"{wid}: parent q={pq} != q^{r_exp}={q ** r_exp}")
    if not _is_prime(q) and pfam not in FQ_LINEAR_FAMILIES:
        raise ValueError(f"{wid}: composite q={q} basis_expand requires F_{{q^r}}-linear parent")
    if n != r_exp * pn or k != r_exp * pk or d > pd:
        raise ValueError(f"{wid}: parameter mismatch for basis_expand")
    _check_purity_and_mode(wid, k, d, pd, pt_claim, ppt, mode_claim)
    if pfam == "css":
        out_fam = "css"
    elif _is_prime(q) or pfam in FQ_LINEAR_FAMILIES:
        out_fam = "fq_linear_stabilizer"
    else:
        out_fam = "additive_stabilizer"
    return {
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": pt_claim,
        "mode": mode_claim,
        "family": out_fam,
        "parents": [pcid],
    }


def _verify_bundled_concat_stage2(
    wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    wid = wit["id"]
    if set(wit.keys()) != WIT_BUNDLED_CONCAT_KEYS:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    m_tower = _require_int(wit["m_tower"], f"{wid}.m_tower")
    r_bundle = _require_int(wit["r_bundle"], f"{wid}.r_bundle")
    if m_tower < 1 or m_tower > 16 or r_bundle < 1 or q < 2 or q > MAX_FIELD_SIZE:
        raise ValueError(f"{wid}: invalid q/m_tower/r_bundle")
    outer_cid = wit["outer_cell_id"]
    inner_cid = wit["inner_cell_id"]
    oq, on, ok, od, _, ofam = _verify_parent_cell(outer_cid, available_cells, f"{wid}.outer")
    iq, in_n, in_k, in_d, in_pt, ifam = _verify_parent_cell(inner_cid, available_cells, f"{wid}.inner")
    if iq != q or oq != q ** m_tower:
        raise ValueError(f"{wid}: alphabet mismatch outer q={oq}, inner q={iq}, m={m_tower}")
    if ok < 1 or on % r_bundle != 0 or in_k != r_bundle * m_tower or in_n <= in_k or in_d < 2:
        raise ValueError(f"{wid}: invalid concat params")
    blocks = on // r_bundle
    d_blk = (od + r_bundle - 1) // r_bundle
    d_bound = d_blk * in_d
    if n != blocks * in_n or k != ok * m_tower or d > d_bound:
        raise ValueError(f"{wid}: derived parameter mismatch")
    pt_max = min(in_pt, d) if r_bundle == 1 else 1
    _check_purity_and_mode(wid, k, d, d_bound, pt_claim, pt_max, mode_claim)
    fq_lin = _is_prime(q) or (
        (ofam in FQ_LINEAR_FAMILIES or _is_prime(oq)) and (ifam in FQ_LINEAR_FAMILIES)
    )
    return {
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "pure_to": pt_claim,
        "mode": mode_claim,
        "family": "fq_linear_stabilizer" if fq_lin else "additive_stabilizer",
        "parents": [outer_cid, inner_cid],
    }


def verify_witness_record(
    wit: Any,
    *,
    verified_flags: dict[str, dict[str, Any]] | None = None,
    verified_curves: dict[str, VerifiedCurve] | None = None,
    available_cells: dict[str, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid witness id: {wid!r}")
    kind = wit.get("kind")
    stage = _require_int(wit.get("stage"), f"{wid}.stage")
    if stage not in (1, 2):
        raise ValueError(f"{wid}: stage must be 1 or 2, got {stage}")

    q = _require_int(wit.get("q"), f"{wid}.q")
    n = _require_int(wit.get("n"), f"{wid}.n")
    k = _require_int(wit.get("k"), f"{wid}.k")
    d = _require_int(wit.get("d"), f"{wid}.d")
    if q not in TARGET_HORIZON_BY_Q:
        raise ValueError(f"{wid}: unsupported alphabet q={q}")
    if not (1 <= n <= TARGET_HORIZON_BY_Q[q]) or not (0 <= k <= n):
        raise ValueError(f"{wid}: (n,k)=({n},{k}) outside horizon for q={q}")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [1, d_S={d_s}]")

    vflags = verified_flags or {}
    vcurves = verified_curves or {}

    if stage == 1:
        if kind == "hyperbolic_flag_grs":
            return _verify_hyperbolic_flag_grs(wit, vflags)
        if kind == "hyperbolic_flag_cab_ag":
            return _verify_hyperbolic_flag_cab_ag(wit, vflags, vcurves)
        raise ValueError(f"{wid}: unknown stage-1 witness kind {kind!r}")

    if available_cells is None:
        raise ValueError(f"{wid}: stage-2 witness requires available_cells")
    if kind == "non_sd_2level_gcqc":
        return _verify_non_sd_2level_gcqc(wit, vflags, vcurves, available_cells)
    if kind == "basis_expand":
        return _verify_basis_expand(wit, available_cells)
    if kind == "bundled_concat_stage2":
        return _verify_bundled_concat_stage2(wit, available_cells)
    raise ValueError(f"{wid}: unknown stage-2 witness kind {kind!r}")
