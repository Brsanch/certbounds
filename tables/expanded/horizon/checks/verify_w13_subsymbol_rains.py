"""Exact lower certificate verification for w13 subsymbol rains."""
from __future__ import annotations

import operator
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
SUBKINDS: frozenset[str] = frozenset({
    "subsymbol_rains_grs_fp",
    "subsymbol_rains_grs_fq",
    "subsymbol_rains_elliptic_fp",
})
_COMMON_WITNESS_KEYS: frozenset[str] = frozenset({
    "id",
    "kind",
    "stage",
    "subkind",
    "q",
    "p",
    "m",
    "n",
    "k",
    "d",
    "pure_to",
    "mode",
    "mod_poly",
    "c",
    "darboux_basis",
    "lambda_entries",
})
GRS_FP_WITNESS_KEYS: frozenset[str] = _COMMON_WITNESS_KEYS | frozenset({
    "t",
    "eval_points",
})
GRS_FQ_WITNESS_KEYS: frozenset[str] = _COMMON_WITNESS_KEYS | frozenset({
    "s",
    "child_mod_poly",
    "subfield_gen",
    "t",
    "eval_points",
})
ELLIPTIC_FP_WITNESS_KEYS: frozenset[str] = _COMMON_WITNESS_KEYS | frozenset({
    "m_pole",
    "curve",
    "points",
})
WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")
MAX_M = 8
MAX_FIELD_ORDER = 65536
MAX_PARENT_N0 = 1024
MAX_STABILIZER_ROWS = 256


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
    # Precompute h_k = x^{p^k} mod f for k = 1..deg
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
    """Exact finite field F_{p^D} with integer polynomial encoding 0..p^D-1."""

    def __init__(self, p: int, mod_poly: tuple[int, ...]) -> None:
        if not _is_prime(p):
            raise ValueError(f"Characteristic p={p} is not prime")
        mp_list = list(mod_poly)
        if not is_irreducible_fp(mp_list, p):
            raise ValueError(f"mod_poly={mp_list} is not monic irreducible over F_{p}")
        self.p = p
        self.mod_poly = mod_poly
        self.deg = len(mod_poly) - 1
        self.order = p ** self.deg
        if self.order > MAX_FIELD_ORDER:
            raise ValueError(f"Field order {self.order} exceeds cap {MAX_FIELD_ORDER}")

        self.is_prime_field = (self.deg == 1)
        if self.is_prime_field:
            self.vecs = tuple((x,) for x in range(p))
            self.vec_to_int = {(x,): x for x in range(p)}
            self.inv_t = [0] + [pow(x, p - 2, p) for x in range(1, p)]
            self.neg_t = [(-x) % p for x in range(p)]
            self.add_t: list[list[int]] | None = [[(i + j) % p for j in range(p)] for i in range(p)]
            self.sub_t: list[list[int]] | None = [[(i - j) % p for j in range(p)] for i in range(p)]
            self.mul_t: list[list[int]] | None = [[(i * j) % p for j in range(p)] for i in range(p)]
            self.exp_t: list[int] = []
            self.log_t: list[int] = []
            return

        # Precompute digit tuples & base-p conversion
        vecs: list[tuple[int, ...]] = []
        v2i: dict[tuple[int, ...], int] = {}
        for x in range(self.order):
            digs = [0] * self.deg
            rem = x
            for j in range(self.deg):
                digs[j] = rem % p
                rem //= p
            t_digs = tuple(digs)
            vecs.append(t_digs)
            v2i[t_digs] = x
        self.vecs = tuple(vecs)
        self.vec_to_int = v2i
        self.neg_t = [v2i[tuple((-c) % p for c in v)] for v in vecs]

        # Small fields (<= 256): precompute full add/sub tables for O(1) ops
        if self.order <= 256:
            add_t = [[0] * self.order for _ in range(self.order)]
            sub_t = [[0] * self.order for _ in range(self.order)]
            for i in range(self.order):
                vi = vecs[i]
                ai = add_t[i]
                si = sub_t[i]
                for j in range(self.order):
                    vj = vecs[j]
                    ai[j] = v2i[tuple((vi[k] + vj[k]) % p for k in range(self.deg))]
                    si[j] = v2i[tuple((vi[k] - vj[k]) % p for k in range(self.deg))]
            self.add_t = add_t
            self.sub_t = sub_t
        else:
            self.add_t = None
            self.sub_t = None

        # Polynomial multiplication helper before log/exp tables are built
        mp_l = list(mod_poly)

        def _raw_mul(a_i: int, b_i: int) -> int:
            if a_i == 0 or b_i == 0:
                return 0
            prod = _poly_mod_fp(_poly_mul_fp(list(vecs[a_i]), list(vecs[b_i]), p), mp_l, p)
            if len(prod) < self.deg:
                prod.extend([0] * (self.deg - len(prod)))
            return v2i[tuple(prod)]

        def _raw_pow(a_i: int, e: int) -> int:
            if e == 0:
                return 1
            if a_i == 0:
                return 0
            res = 1
            b = a_i
            ee = e
            while ee > 0:
                if ee & 1:
                    res = _raw_mul(res, b)
                b = _raw_mul(b, b)
                ee >>= 1
            return res

        # Find a primitive element of F_{p^D}^* for O(1) Zech/log-antilog mul/pow/inv
        qm1 = self.order - 1
        pdivs = _distinct_prime_factors(qm1)
        prim = 0
        for cand in range(2, self.order):
            ok_p = True
            for pd in pdivs:
                if _raw_pow(cand, qm1 // pd) == 1:
                    ok_p = False
                    break
            if ok_p:
                prim = cand
                break
        if prim == 0:
            raise RuntimeError(f"Failed to locate primitive element in F_{{{p}^{self.deg}}}")

        exp_t = [0] * (2 * qm1 + 1)
        log_t = [-1] * self.order
        cur = 1
        for i in range(qm1):
            exp_t[i] = cur
            exp_t[i + qm1] = cur
            if log_t[cur] != -1:
                raise RuntimeError("Primitive element table collision")
            log_t[cur] = i
            cur = _raw_mul(cur, prim)
        exp_t[2 * qm1] = 1
        if cur != 1 or any(log_t[x] == -1 for x in range(1, self.order)):
            raise RuntimeError("Incomplete multiplicative group table")
        self.exp_t = exp_t
        self.log_t = log_t
        self.inv_t = [0] + [exp_t[(qm1 - log_t[x]) % qm1] for x in range(1, self.order)]

        if self.order <= 64:
            self.mul_t = [
                [0 if (i == 0 or j == 0) else exp_t[log_t[i] + log_t[j]] for j in range(self.order)]
                for i in range(self.order)
            ]
        else:
            self.mul_t = None

    def add(self, a: int, b: int) -> int:
        if self.add_t is not None:
            return self.add_t[a][b]
        p = self.p
        va = self.vecs[a]
        vb = self.vecs[b]
        return self.vec_to_int[tuple((va[k] + vb[k]) % p for k in range(self.deg))]

    def sub(self, a: int, b: int) -> int:
        if self.sub_t is not None:
            return self.sub_t[a][b]
        p = self.p
        va = self.vecs[a]
        vb = self.vecs[b]
        return self.vec_to_int[tuple((va[k] - vb[k]) % p for k in range(self.deg))]

    def neg(self, a: int) -> int:
        return self.neg_t[a]

    def mul(self, a: int, b: int) -> int:
        if self.mul_t is not None:
            return self.mul_t[a][b]
        if a == 0 or b == 0:
            return 0
        return self.exp_t[self.log_t[a] + self.log_t[b]]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Zero inversion in FiniteField")
        return self.inv_t[a]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        if self.is_prime_field:
            return pow(a, e, self.p)
        qm1 = self.order - 1
        return self.exp_t[(self.log_t[a] * (e % qm1)) % qm1]


def rank_over_fq(rows: list[list[int]], F: FiniteField) -> int:
    """Compute exact rank of a matrix over F_q (pure Python 3.9+ stdlib)."""
    if not rows:
        return 0
    nrows = len(rows)
    ncols = len(rows[0])

    # Ultra-fast exact bit-sliced rank for F_2
    if F.order == 2:
        pivs: dict[int, int] = {}
        for row in rows:
            mask = 0
            for j, val in enumerate(row):
                if val:
                    mask |= 1 << j
            while mask:
                lsb = mask & -mask
                col = lsb.bit_length() - 1
                if col in pivs:
                    mask ^= pivs[col]
                else:
                    pivs[col] = mask
                    break
        return len(pivs)

    # Fast exact Gaussian elimination for prime F_p
    if F.is_prime_field:
        p = F.p
        inv_t = F.inv_t
        mat = [list(r) for r in rows]
        r = 0
        for c in range(ncols):
            piv = -1
            for i in range(r, nrows):
                if mat[i][c]:
                    piv = i
                    break
            if piv < 0:
                continue
            if piv != r:
                mat[r], mat[piv] = mat[piv], mat[r]
            row_r = mat[r]
            inv_v = inv_t[row_r[c]]
            if inv_v != 1:
                for j in range(c, ncols):
                    row_r[j] = (row_r[j] * inv_v) % p
            for i in range(r + 1, nrows):
                row_i = mat[i]
                fac = row_i[c]
                if fac:
                    for j in range(c, ncols):
                        row_i[j] = (row_i[j] - fac * row_r[j]) % p
            r += 1
            if r == nrows:
                break
        return r

    # Exact Gaussian elimination for prime-power F_q (q = p^s, s >= 2)
    mat = [list(r) for r in rows]
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if mat[i][c]:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            mat[r], mat[piv] = mat[piv], mat[r]
        row_r = mat[r]
        inv_v = F.inv(row_r[c])
        if inv_v != 1:
            for j in range(c, ncols):
                if row_r[j]:
                    row_r[j] = F.mul(row_r[j], inv_v)
        for i in range(r + 1, nrows):
            row_i = mat[i]
            fac = row_i[c]
            if fac:
                for j in range(c, ncols):
                    rj = row_r[j]
                    if rj:
                        row_i[j] = F.sub(row_i[j], F.mul(fac, rj))
        r += 1
        if r == nrows:
            break
    return r


def check_symplectic_so(S_X: list[list[int]], S_Z: list[list[int]], F: FiniteField) -> tuple[bool, tuple[int, int, int] | None]:
    """Verify S * Omega_n * S^T == 0 over F_q explicitly for all row pairs."""
    R = len(S_X)
    if R == 0:
        return True, None
    n = len(S_X[0])

    if F.order == 2:
        xm = [0] * R
        zm = [0] * R
        for u in range(R):
            ux = S_X[u]
            uz = S_Z[u]
            x_bits = 0
            z_bits = 0
            for j in range(n):
                if ux[j]:
                    x_bits |= 1 << j
                if uz[j]:
                    z_bits |= 1 << j
            xm[u] = x_bits
            zm[u] = z_bits
        for u in range(R):
            ux_b = xm[u]
            uz_b = zm[u]
            for v in range(u, R):
                ip = _popcount_py39((ux_b & zm[v]) ^ (uz_b & xm[v])) & 1
                if ip != 0:
                    return False, (u, v, ip)
        return True, None

    if F.is_prime_field:
        p = F.p
        _mul = operator.mul
        for u in range(R):
            ux = S_X[u]
            uz = S_Z[u]
            for v in range(u, R):
                val = (sum(map(_mul, ux, S_Z[v])) - sum(map(_mul, uz, S_X[v]))) % p
                if val != 0:
                    return False, (u, v, val)
        return True, None

    # General prime-power F_q (q = p^s, s >= 2)
    mul_t = F.mul_t
    add_t = F.add_t
    sub_t = F.sub_t
    if mul_t is not None and add_t is not None and sub_t is not None:
        for u in range(R):
            ux = S_X[u]
            uz = S_Z[u]
            for v in range(u, R):
                vx = S_X[v]
                vz = S_Z[v]
                acc = 0
                for j in range(n):
                    term = sub_t[mul_t[ux[j]][vz[j]]][mul_t[uz[j]][vx[j]]]
                    if term:
                        acc = add_t[acc][term]
                if acc != 0:
                    return False, (u, v, acc)
        return True, None

    for u in range(R):
        ux = S_X[u]
        uz = S_Z[u]
        for v in range(u, R):
            vx = S_X[v]
            vz = S_Z[v]
            acc = 0
            for j in range(n):
                term = F.sub(F.mul(ux[j], vz[j]), F.mul(uz[j], vx[j]))
                if term:
                    acc = F.add(acc, term)
            if acc != 0:
                return False, (u, v, acc)
    return True, None


def _validate_mod_poly(raw: Any, p: int, expected_deg: int, ctx: str) -> tuple[int, ...]:
    if not isinstance(raw, list) or len(raw) != expected_deg + 1:
        raise ValueError(f"{ctx}: expected monic polynomial of degree {expected_deg}")
    out: list[int] = []
    for i, coeff in enumerate(raw):
        ci = _require_int(coeff, f"{ctx}[{i}]")
        if not (0 <= ci < p):
            raise ValueError(f"{ctx}[{i}]={ci} out of range [0, {p - 1}]")
        out.append(ci)
    if out[-1] != 1:
        raise ValueError(f"{ctx}: polynomial must be monic")
    if not is_irreducible_fp(out, p):
        raise ValueError(f"{ctx}: polynomial {out} is reducible over F_{p}")
    return tuple(out)


def _solve_coords_in_fq_basis(
    elem: int,
    fq_basis: list[int],
    K: FiniteField,
    F: FiniteField,
    iota: list[int],
) -> list[int]:
    """Express elem in K as F-linear combination of fq_basis (verified F-basis of K)."""
    # Expand each iota[a] * b_r in F_p^D coordinates and solve over F_p.
    # Build cacheable basis matrix lazily inside caller; here we solve directly.
    D = K.deg
    s = F.deg
    m2 = len(fq_basis)
    if not (m2 * s == D):
        raise ValueError("invalid certificate invariant")
    p = K.p
    inv_p = [0] + [pow(x, p - 2, p) for x in range(1, p)]
    # Columns: for r in 0..2m-1, j in 0..s-1 -> basis vec iota[p^j] * fq_basis[r]
    cols: list[tuple[int, ...]] = []
    for br in fq_basis:
        for j in range(s):
            beta_j = iota[p ** j]
            v = K.mul(beta_j, br)
            cols.append(K.vecs[v])
    rhs = list(K.vecs[elem])
    mat = [[cols[c][row] for c in range(D)] + [rhs[row]] for row in range(D)]
    for col in range(D):
        piv = -1
        for r in range(col, D):
            if mat[r][col]:
                piv = r
                break
        if piv < 0:
            raise ValueError("Selected F_q-basis of K is linearly dependent over F_p")
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
        iv = inv_p[mat[col][col]]
        if iv != 1:
            for j in range(col, D + 1):
                mat[col][j] = (mat[col][j] * iv) % p
        for r in range(D):
            if r != col and mat[r][col]:
                fac = mat[r][col]
                for j in range(col, D + 1):
                    mat[r][j] = (mat[r][j] - fac * mat[col][j]) % p
    sol = [mat[r][D] for r in range(D)]
    # Pack each block of s F_p digits into an element of F
    coords: list[int] = []
    for r in range(m2):
        val = 0
        mult = 1
        for j in range(s):
            val += sol[r * s + j] * mult
            mult *= p
        coords.append(val)
    # Verify exact reconstruction
    acc = 0
    for r in range(m2):
        if coords[r]:
            acc = K.add(acc, K.mul(iota[coords[r]], fq_basis[r]))
    if acc != elem:
        raise ValueError("Internal F_q-basis coordinate reconstruction mismatch")
    return coords


def _get_or_build_symplectic_setup(
    *,
    p: int,
    s: int,
    m: int,
    mod_poly: tuple[int, ...],
    child_mod_poly: tuple[int, ...],
    subfield_gen: int,
    c: int,
    darboux_basis: tuple[int, ...],
    cache: dict[str, Any],
    wid: str,
) -> dict[str, Any]:
    setup_key = (
        "setup",
        p,
        s,
        m,
        mod_poly,
        child_mod_poly,
        subfield_gen,
        c,
        darboux_basis,
    )
    cached = cache.get(setup_key)
    if cached is not None:
        return cached

    q = p ** s
    field_key = ("field", p, mod_poly)
    K = cache.get(field_key)
    if K is None:
        K = FiniteField(p, mod_poly)
        cache[field_key] = K

    cfield_key = ("field", p, child_mod_poly)
    F = cache.get(cfield_key)
    if F is None:
        F = FiniteField(p, child_mod_poly)
        cache[cfield_key] = F

    if F.order != q or K.order != q ** (2 * m):
        raise ValueError(f"{wid}: field order mismatch F={F.order}, K={K.order}, q={q}, m={m}")

    # Build and verify exact subfield embedding iota: F_q -> K
    if s == 1:
        iota = list(range(p))
        iota_inv = {i: i for i in range(p)}
    else:
        if not (1 <= subfield_gen < K.order):
            raise ValueError(f"{wid}: subfield_gen={subfield_gen} out of range")
        # Evaluate child_mod_poly(subfield_gen) in K via Horner's rule -> MUST be 0!
        h_val = 0
        for coeff in reversed(child_mod_poly):
            h_val = K.mul(h_val, subfield_gen)
            if coeff:
                h_val = K.add(h_val, coeff)  # prime subfield F_p sits at 0..p-1 in K
        if h_val != 0:
            raise ValueError(
                f"{wid}: child_mod_poly(subfield_gen) = {h_val} != 0 in K; invalid F_q embedding"
            )
        # Precompute powers subfield_gen^0 .. subfield_gen^{s-1}
        b_pows = [1]
        for _ in range(1, s):
            b_pows.append(K.mul(b_pows[-1], subfield_gen))
        iota = [0] * q
        iota_inv = {}
        for a in range(q):
            digs = F.vecs[a]
            acc = 0
            for j, dj in enumerate(digs):
                if dj:
                    acc = K.add(acc, K.mul(dj, b_pows[j]))
            iota[a] = acc
            if acc in iota_inv:
                raise ValueError(f"{wid}: non-injective subfield embedding at {a}")
            iota_inv[acc] = a
        if len(iota_inv) != q or iota[0] != 0 or iota[1] != 1:
            raise ValueError(f"{wid}: invalid subfield embedding F_{q} -> K")

    # Verify c not in F_{q^m} (i.e. c - c^{q^m} != 0)
    if not (1 <= c < K.order):
        raise ValueError(f"{wid}: c={c} out of range [1, {K.order - 1}]")
    qm = q ** m
    frob_qm = [K.pow(x, qm) for x in range(K.order)]
    if K.sub(c, frob_qm[c]) == 0:
        raise ValueError(f"{wid}: c={c} lies in F_{{q^m}}, pairing is degenerate (rank 0)")

    # Relative trace Tr_{K/F_q}(z) = sum_{j=0}^{2m-1} z^{q^j} -> exact element of F_q
    frob_q = [K.pow(x, q) for x in range(K.order)]
    tr_table = [0] * K.order
    for z in range(K.order):
        acc = 0
        cur = z
        for _ in range(2 * m):
            acc = K.add(acc, cur)
            cur = frob_q[cur]
        if acc not in iota_inv:
            raise ValueError(f"{wid}: Tr_{{K/F_q}}({z})={acc} did not land in embedded F_q")
        tr_table[z] = iota_inv[acc]

    def pair_c(x: int, y: int) -> int:
        diff = K.sub(K.mul(x, frob_qm[y]), K.mul(y, frob_qm[x]))
        return tr_table[K.mul(c, diff)]

    # Build an explicit F_q-basis of K to verify Omega_c has full symplectic rank 2m
    # AND B * Omega_c * B^T == J_m over F_q explicitly!
    if s == 1:
        std_basis = [p ** i for i in range(2 * m)]
    else:
        std_basis = []
        span_set = {0}
        for deg_idx in range(K.deg):
            cand = p ** deg_idx
            if cand not in span_set:
                std_basis.append(cand)
                span_set = {K.add(r, K.mul(iota[a], cand)) for r in span_set for a in range(q)}
                if len(std_basis) == 2 * m:
                    break
        if len(std_basis) != 2 * m or len(span_set) != K.order:
            raise ValueError(f"{wid}: failed to construct F_q-basis of K")

    omega_c = [[pair_c(std_basis[i], std_basis[j]) for j in range(2 * m)] for i in range(2 * m)]
    if rank_over_fq(omega_c, F) != 2 * m:
        raise ValueError(f"{wid}: symplectic form Omega_c does not have full rank {2 * m} over F_{q}")

    # Validate darboux_basis length, bounds, F_q-basis coordinates B, and exact B * Omega_c * B^T == J_m
    if len(darboux_basis) != 2 * m:
        raise ValueError(f"{wid}: darboux_basis length {len(darboux_basis)} != {2 * m}")
    for idx_b, b_val in enumerate(darboux_basis):
        if not (1 <= b_val < K.order):
            raise ValueError(f"{wid}: darboux_basis[{idx_b}]={b_val} out of range")

    B_mat = [_solve_coords_in_fq_basis(b_val, std_basis, K, F, iota) for b_val in darboux_basis]
    if rank_over_fq(B_mat, F) != 2 * m:
        raise ValueError(f"{wid}: darboux_basis is not an F_{q}-basis of K")

    # Compute B * Omega_c * B^T and direct Gram <b_r, b_t>_c, verifying BOTH == J_m
    neg1_f = F.neg(1)
    for r in range(2 * m):
        # First row_bo[k] = sum_i B[r][i] * Omega_c[i][k]
        row_bo = [0] * (2 * m)
        for k_idx in range(2 * m):
            acc = 0
            for i in range(2 * m):
                bi = B_mat[r][i]
                oc = omega_c[i][k_idx]
                if bi and oc:
                    acc = F.add(acc, F.mul(bi, oc))
            row_bo[k_idx] = acc
        for t in range(2 * m):
            expected = 1 if (r < m and t == r + m) else (neg1_f if (r >= m and t == r - m) else 0)
            # Check (B * Omega_c * B^T)[r][t]
            got_mat = 0
            for k_idx in range(2 * m):
                rk = row_bo[k_idx]
                bt = B_mat[t][k_idx]
                if rk and bt:
                    got_mat = F.add(got_mat, F.mul(rk, bt))
            got_direct = pair_c(darboux_basis[r], darboux_basis[t])
            if got_mat != expected or got_direct != expected:
                raise ValueError(
                    f"{wid}: Darboux isometry failed at ({r},{t}): "
                    f"B*Omega_c*B^T={got_mat}, direct={got_direct}, expected={expected}"
                )

    us = list(darboux_basis[:m])
    ws = list(darboux_basis[m:])

    # Precompute exact symplectic map Phi: K -> (F_q^m, F_q^m)
    # Since <u_r, w_l>_c = delta_{r,l}, x = sum_l (X_l u_l + Z_l w_l) has
    # X_l = <x, w_l>_c and Z_l = <u_l, x>_c identically!
    phi_x: list[tuple[int, ...]] = []
    phi_z: list[tuple[int, ...]] = []
    for x in range(K.order):
        xs = tuple(pair_c(x, ws[l]) for l in range(m))
        zs = tuple(pair_c(us[l], x) for l in range(m))
        phi_x.append(xs)
        phi_z.append(zs)

    # Sanity-verify Phi inverse on std_basis
    for sb in std_basis:
        acc = 0
        xs = phi_x[sb]
        zs = phi_z[sb]
        for l in range(m):
            if xs[l]:
                acc = K.add(acc, K.mul(iota[xs[l]], us[l]))
            if zs[l]:
                acc = K.add(acc, K.mul(iota[zs[l]], ws[l]))
        if acc != sb:
            raise ValueError(f"{wid}: internal Phi reconstruction check failed on basis element {sb}")

    setup = {
        "setup_key": setup_key,
        "K": K,
        "F": F,
        "iota": iota,
        "iota_inv": iota_inv,
        "phi_x": phi_x,
        "phi_z": phi_z,
        "darboux_basis": darboux_basis,
    }
    cache[setup_key] = setup
    return setup


def _get_or_build_expanded_parent(
    *,
    wit: dict[str, Any],
    setup: dict[str, Any],
    cache: dict[str, Any],
    wid: str,
) -> dict[str, Any]:
    """Validate parent code C subset K^{N_0}, compute d_dual, and build/cache S_exp = Phi(C)."""
    subkind = str(wit["subkind"])
    K: FiniteField = setup["K"]
    m = _require_int(wit["m"], f"{wid}.m")
    db: tuple[int, ...] = setup["darboux_basis"]
    phi_x: list[tuple[int, ...]] = setup["phi_x"]
    phi_z: list[tuple[int, ...]] = setup["phi_z"]

    if subkind in ("subsymbol_rains_grs_fp", "subsymbol_rains_grs_fq"):
        raw_pts = wit["eval_points"]
        if not isinstance(raw_pts, list) or not (2 <= len(raw_pts) <= MAX_PARENT_N0):
            raise ValueError(f"{wid}: eval_points must be a list of length 2..{MAX_PARENT_N0}")
        N0 = len(raw_pts)
        if N0 > K.order + 1:
            raise ValueError(f"{wid}: eval_points length {N0} exceeds |P^1(K)|={K.order + 1}")
        pts_norm: list[int | str] = []
        seen_pts: set[int | str] = set()
        inf_count = 0
        for idx_p, pt in enumerate(raw_pts):
            if pt == "inf":
                inf_count += 1
                if inf_count > 1:
                    raise ValueError(f"{wid}: duplicate 'inf' in eval_points")
                pts_norm.append("inf")
                seen_pts.add("inf")
            else:
                pi = _require_int(pt, f"{wid}.eval_points[{idx_p}]")
                if not (0 <= pi < K.order):
                    raise ValueError(f"{wid}: eval_points[{idx_p}]={pi} out of range [0, {K.order - 1}]")
                if pi in seen_pts:
                    raise ValueError(f"{wid}: duplicate evaluation point {pi}")
                seen_pts.add(pi)
                pts_norm.append(pi)

        t = _require_int(wit["t"], f"{wid}.t")
        if not (1 <= t < N0):
            raise ValueError(f"{wid}: t={t} must satisfy 1 <= t < N_0={N0}")
        R = 2 * m * t
        if R > MAX_STABILIZER_ROWS:
            raise ValueError(f"{wid}: expanded row count R={R} exceeds cap {MAX_STABILIZER_ROWS}")
        d_dual = t + 1

        parent_key = (
            "parent_grs",
            subkind,
            setup["setup_key"],
            t,
            tuple(pts_norm),
        )
        cached = cache.get(parent_key)
        if cached is not None:
            return cached

        # Build G_K (t x N0)
        G_K: list[list[int]] = [[0] * N0 for _ in range(t)]
        for i, pt in enumerate(pts_norm):
            if pt == "inf":
                G_K[t - 1][i] = 1
            else:
                pt_i = int(pt)
                cur = 1
                for a in range(t):
                    G_K[a][i] = cur
                    cur = K.mul(cur, pt_i)

    elif subkind == "subsymbol_rains_elliptic_fp":
        p = K.p
        curve = wit["curve"]
        if not isinstance(curve, dict):
            raise ValueError(f"{wid}: curve must be a JSON object")
        form = curve.get("form")
        if p == 2:
            if set(curve.keys()) != {"form", "c_curve"} or form != "artin_schreier":
                raise ValueError(f"{wid}: char 2 elliptic curve requires form='artin_schreier' and c_curve")
            c_curve = _require_int(curve["c_curve"], f"{wid}.curve.c_curve")
            if not (0 <= c_curve < K.order):
                raise ValueError(f"{wid}: c_curve={c_curve} out of range")
            # Smooth unconditionally in char 2 because d/dy (y^2 + y - x^3 - c_curve) = 1 != 0
            curve_key: tuple[Any, ...] = ("artin_schreier", c_curve)
            a_c, b_c = 0, c_curve
        elif p == 3:
            if set(curve.keys()) != {"form", "a", "b"} or form != "short_weierstrass_char3":
                raise ValueError(f"{wid}: char 3 elliptic curve requires form='short_weierstrass_char3', a, b")
            a_c = _require_int(curve["a"], f"{wid}.curve.a")
            b_c = _require_int(curve["b"], f"{wid}.curve.b")
            if not (1 <= a_c < K.order) or not (0 <= b_c < K.order):
                raise ValueError(f"{wid}: char 3 elliptic curve requires a != 0 and 0 <= a,b < {K.order}")
            curve_key = ("short_weierstrass_char3", a_c, b_c)
        else:
            if set(curve.keys()) != {"form", "a", "b"} or form != "short_weierstrass":
                raise ValueError(f"{wid}: char >= 5 elliptic curve requires form='short_weierstrass', a, b")
            a_c = _require_int(curve["a"], f"{wid}.curve.a")
            b_c = _require_int(curve["b"], f"{wid}.curve.b")
            if not (0 <= a_c < K.order) or not (0 <= b_c < K.order):
                raise ValueError(f"{wid}: curve coefficients out of range")
            # Smoothness check: 4*a^3 + 27*b^2 != 0 in K
            a3 = K.mul(K.mul(a_c, a_c), a_c)
            b2 = K.mul(b_c, b_c)
            disc = K.add(K.mul(4 % p, a3), K.mul(27 % p, b2))
            if disc == 0:
                raise ValueError(f"{wid}: singular elliptic curve (4a^3 + 27b^2 == 0 in K)")
            curve_key = ("short_weierstrass", a_c, b_c)

        raw_pts = wit["points"]
        if not isinstance(raw_pts, list) or not (2 <= len(raw_pts) <= MAX_PARENT_N0):
            raise ValueError(f"{wid}: points must be a list of length 2..{MAX_PARENT_N0}")
        N0 = len(raw_pts)
        pts_ell: list[tuple[int, int]] = []
        seen_ell: set[tuple[int, int]] = set()
        for idx_p, pair in enumerate(raw_pts):
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValueError(f"{wid}: points[{idx_p}] must be [x, y]")
            px = _require_int(pair[0], f"{wid}.points[{idx_p}][0]")
            py = _require_int(pair[1], f"{wid}.points[{idx_p}][1]")
            if not (0 <= px < K.order and 0 <= py < K.order):
                raise ValueError(f"{wid}: points[{idx_p}] out of field range")
            pt_t = (px, py)
            if pt_t in seen_ell:
                raise ValueError(f"{wid}: duplicate curve point {pt_t}")
            seen_ell.add(pt_t)
            # Verify point lies on smooth elliptic curve E(K)
            x3 = K.mul(K.mul(px, px), px)
            y2 = K.mul(py, py)
            if p == 2:
                lhs = K.add(y2, py)
                rhs = K.add(x3, b_c)
            else:
                lhs = y2
                rhs = K.add(K.add(x3, K.mul(a_c, px)), b_c)
            if lhs != rhs:
                raise ValueError(f"{wid}: point ({px}, {py}) is NOT on curve {curve_key}")
            pts_ell.append(pt_t)

        m_pole = _require_int(wit["m_pole"], f"{wid}.m_pole")
        if not (1 <= m_pole < N0):
            raise ValueError(f"{wid}: m_pole={m_pole} must satisfy 1 <= m_pole < N_0={N0}")
        R = 2 * m * m_pole
        if R > MAX_STABILIZER_ROWS:
            raise ValueError(f"{wid}: expanded row count R={R} exceeds cap {MAX_STABILIZER_ROWS}")
        d_dual = m_pole  # Genus g = 1 => 2g - 2 = 0 => d(C_Omega(D, m_pole*P_inf)) >= m_pole

        parent_key = (
            "parent_elliptic",
            setup["setup_key"],
            m_pole,
            curve_key,
            tuple(pts_ell),
        )
        cached = cache.get(parent_key)
        if cached is not None:
            return cached

        # Exact Riemann-Roch basis of L(m_pole * P_inf):
        # x^i (pole order 2i <= m_pole) and x^i * y (pole order 2i+3 <= m_pole)
        G_K = []
        for i_exp in range(m_pole // 2 + 1):
            G_K.append([K.pow(px, i_exp) for px, _py in pts_ell])
        if m_pole >= 3:
            for i_exp in range((m_pole - 3) // 2 + 1):
                G_K.append([K.mul(K.pow(px, i_exp), py) for px, py in pts_ell])
        if len(G_K) != m_pole:
            raise ValueError(f"{wid}: internal Riemann-Roch basis count {len(G_K)} != {m_pole}")
    else:
        raise ValueError(f"{wid}: unsupported subkind {subkind!r}")

    # Expand C into S_exp = Phi(C) subset F_q^{2 * m * N0}
    N_sub = m * N0
    S_X: list[list[int]] = []
    S_Z: list[list[int]] = []
    for row_k in G_K:
        for b_elem in db:
            rx = [0] * N_sub
            rz = [0] * N_sub
            for i in range(N0):
                val = K.mul(b_elem, row_k[i])
                xs = phi_x[val]
                zs = phi_z[val]
                base = m * i
                for l in range(m):
                    rx[base + l] = xs[l]
                    rz[base + l] = zs[l]
            S_X.append(rx)
            S_Z.append(rz)

    parent_info = {
        "N0": N0,
        "N_sub": N_sub,
        "R": len(S_X),
        "d_dual": d_dual,
        "S_X": S_X,
        "S_Z": S_Z,
    }
    cache[parent_key] = parent_info
    return parent_info


def _extract_and_verify_witness(
    wit: dict[str, Any],
    *,
    cache: dict[str, Any] | None = None,
) -> dict[str, Any]:
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid witness id {wid!r}")
    if wit.get("kind") != "subsymbol_rains_tower":
        raise ValueError(f"{wid}: expected kind='subsymbol_rains_tower', got {wit.get('kind')!r}")
    if _require_int(wit.get("stage"), f"{wid}.stage") != 1:
        raise ValueError(f"{wid}: expected stage=1")

    subkind = wit.get("subkind")
    if not isinstance(subkind, str) or subkind not in SUBKINDS:
        raise ValueError(f"{wid}: unsupported subkind {subkind!r}")

    if subkind == "subsymbol_rains_grs_fp":
        exp_keys = GRS_FP_WITNESS_KEYS
    elif subkind == "subsymbol_rains_grs_fq":
        exp_keys = GRS_FQ_WITNESS_KEYS
    else:
        exp_keys = ELLIPTIC_FP_WITNESS_KEYS
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: invalid keys for {subkind}: got {sorted(wit.keys())}")

    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure_to = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode = wit["mode"]

    if q not in TARGET_HORIZON_BY_Q:
        raise ValueError(f"{wid}: unsupported alphabet q={q}")
    if not _is_prime(p):
        raise ValueError(f"{wid}: characteristic p={p} is not prime")
    if not (2 <= m <= MAX_M):
        raise ValueError(f"{wid}: m={m} must be in [2, {MAX_M}]")

    if subkind == "subsymbol_rains_grs_fq":
        s = _require_int(wit["s"], f"{wid}.s")
        if not (2 <= s <= q.bit_length()) or p ** s != q:
            raise ValueError(f"{wid}: grs_fq requires 2 <= s <= q.bit_length() and p^s == q (got p={p}, s={s}, q={q})")
        if q ** (2 * m) > MAX_FIELD_ORDER:
            raise ValueError(f"{wid}: field order {q}^{2 * m} exceeds cap {MAX_FIELD_ORDER}")
        child_mod_poly = _validate_mod_poly(wit["child_mod_poly"], p, s, f"{wid}.child_mod_poly")
        subfield_gen = _require_int(wit["subfield_gen"], f"{wid}.subfield_gen")
    else:
        if q != p:
            raise ValueError(f"{wid}: {subkind} requires prime q == p (got q={q}, p={p})")
        if q ** (2 * m) > MAX_FIELD_ORDER:
            raise ValueError(f"{wid}: field order {q}^{2 * m} exceeds cap {MAX_FIELD_ORDER}")
        s = 1
        child_mod_poly = (0, 1)  # polynomial x (degree 1) -> F_p
        subfield_gen = 0

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m * s, f"{wid}.mod_poly")
    c = _require_int(wit["c"], f"{wid}.c")

    raw_db = wit["darboux_basis"]
    if not isinstance(raw_db, list) or len(raw_db) != 2 * m:
        raise ValueError(f"{wid}: darboux_basis must be a list of length {2 * m}")
    darboux_basis = tuple(_require_int(v, f"{wid}.darboux_basis[{i}]") for i, v in enumerate(raw_db))

    if mode != "pure" or pure_to != d:
        raise ValueError(f"{wid}: Wave 13 witnesses are strictly pure (pure_to == d, mode == 'pure')")
    if not (1 <= n <= TARGET_HORIZON_BY_Q[q]):
        raise ValueError(f"{wid}: n={n} outside horizon [1, {TARGET_HORIZON_BY_Q[q]}] for q={q}")
    if not (0 <= k <= n):
        raise ValueError(f"{wid}: invalid k={k} for n={n}")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} out of range [1, d_S={d_s}]")

    eff_cache = cache if cache is not None else {}
    setup = _get_or_build_symplectic_setup(
        p=p,
        s=s,
        m=m,
        mod_poly=mod_poly,
        child_mod_poly=child_mod_poly,
        subfield_gen=subfield_gen,
        c=c,
        darboux_basis=darboux_basis,
        cache=eff_cache,
        wid=wid,
    )
    F: FiniteField = setup["F"]

    parent = _get_or_build_expanded_parent(
        wit=wit,
        setup=setup,
        cache=eff_cache,
        wid=wid,
    )
    N_sub: int = parent["N_sub"]
    d_dual: int = parent["d_dual"]
    S_X_full: list[list[int]] = parent["S_X"]
    S_Z_full: list[list[int]] = parent["S_Z"]
    R: int = parent["R"]

    if d > d_dual:
        raise ValueError(f"{wid}: claimed d={d} exceeds certified dual distance d_dual={d_dual}")

    raw_lam = wit["lambda_entries"]
    if not isinstance(raw_lam, list) or len(raw_lam) != n:
        raise ValueError(
            f"{wid}: lambda_entries length {len(raw_lam) if isinstance(raw_lam, list) else 'bad'} != n={n}"
        )
    idxs: list[int] = []
    scalars: list[int] = []
    prev_idx = -1
    for pos, entry in enumerate(raw_lam):
        if not isinstance(entry, list) or len(entry) != 2:
            raise ValueError(f"{wid}: lambda_entries[{pos}] must be [idx, scalar]")
        idx = _require_int(entry[0], f"{wid}.lambda_entries[{pos}][0]")
        sc = _require_int(entry[1], f"{wid}.lambda_entries[{pos}][1]")
        if not (0 <= idx < N_sub):
            raise ValueError(f"{wid}: lambda_entries[{pos}] idx={idx} out of range [0, {N_sub - 1}]")
        if idx <= prev_idx:
            raise ValueError(f"{wid}: lambda_entries not strictly sorted at pos={pos} (idx={idx} <= {prev_idx})")
        prev_idx = idx
        if not (1 <= sc < q):
            raise ValueError(f"{wid}: lambda_entries[{pos}] scalar={sc} not in F_{q}^* (1..{q - 1})")
        idxs.append(idx)
        scalars.append(sc)

    # Reconstruct punctured & rescaled stabilizer S': (X_j, Z_j) -> (lambda_j * X_j, Z_j)
    S_X_p: list[list[int]] = []
    S_Z_p: list[list[int]] = []
    if F.is_prime_field:
        for u in range(R):
            ux = S_X_full[u]
            uz = S_Z_full[u]
            S_X_p.append([(scalars[pos] * ux[idxs[pos]]) % p for pos in range(n)])
            S_Z_p.append([uz[idxs[pos]] for pos in range(n)])
    else:
        for u in range(R):
            ux = S_X_full[u]
            uz = S_Z_full[u]
            S_X_p.append([F.mul(scalars[pos], ux[idxs[pos]]) for pos in range(n)])
            S_Z_p.append([uz[idxs[pos]] for pos in range(n)])

    # Explicit symplectic self-orthogonality check S' * Omega_n * (S')^T == 0 over F_q
    ok_so, bad_pair = check_symplectic_so(S_X_p, S_Z_p, F)
    if not ok_so:
        if not (bad_pair is not None):
            raise ValueError("invalid certificate invariant")
        u_b, v_b, ip_b = bad_pair
        raise ValueError(
            f"{wid}: punctured stabilizer S' is NOT symplectic self-orthogonal over F_{q}: "
            f"row pair ({u_b}, {v_b}) has inner product {ip_b} != 0"
        )

    # Exact rank r' = rank_{F_q}(S')
    S_mat = [S_X_p[u] + S_Z_p[u] for u in range(R)]
    r_prime = rank_over_fq(S_mat, F)
    if r_prime < 1 or r_prime > R:
        raise ValueError(f"{wid}: invalid punctured stabilizer rank r'={r_prime} (R={R})")
    if k != n - r_prime:
        raise ValueError(
            f"{wid}: claimed k={k} != n - rank(S') = {n} - {r_prime} = {n - r_prime}"
        )

    return {
        "q": q,
        "p": p,
        "s": s,
        "m": m,
        "n": n,
        "k": k,
        "r_prime": r_prime,
        "R": R,
        "d": d,
        "d_dual": d_dual,
        "pure_to": pure_to,
        "mode": "pure",
        "family": "fq_linear_stabilizer",
        "parents": [],
        "subkind": subkind,
        "F": F,
        "S_X": S_X_p,
        "S_Z": S_Z_p,
    }


def verify_witness_record(
    wit: dict[str, Any],
    *,
    cache: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Verify a single Wave 13 witness record from first principles (returns JSON-safe dict)."""
    res = _extract_and_verify_witness(wit, cache=cache)
    return {
        "q": res["q"],
        "n": res["n"],
        "k": res["k"],
        "r_prime": res["r_prime"],
        "R": res["R"],
        "d": res["d"],
        "d_dual": res["d_dual"],
        "pure_to": res["pure_to"],
        "mode": res["mode"],
        "family": res["family"],
        "parents": res["parents"],
        "subkind": res["subkind"],
    }
