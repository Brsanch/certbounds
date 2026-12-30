"""Exact stabilizer construction checks for w7 track1."""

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

FQ_LINEAR_FAMILIES: frozenset[str] = frozenset({
    "fq2_hermitian",
    "css",
    "graph_state",
    "fq_linear_stabilizer",
})

HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})

ROOS_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "J"})

WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")

MAX_FIELD_SIZE = 4096


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name}: expected strict int, got {type(val).__name__}")
    return int(val)


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name}: expected strict bool, got {type(val).__name__}")
    return val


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


def _prime_power_factors(q: int) -> tuple[int, int]:
    if q < 2:
        raise ValueError(f"Invalid prime power q={q}")
    d = 2
    while d * d <= q:
        if q % d == 0:
            p = d
            r = 0
            rem = q
            while rem % p == 0:
                rem //= p
                r += 1
            if rem != 1:
                raise ValueError(f"q={q} is not a prime power")
            return p, r
        d += 1 if d == 2 else 2
    return q, 1


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _mult_order(a: int, mod: int) -> int:
    if mod == 1:
        return 1
    if math.gcd(a, mod) != 1:
        raise ValueError(f"gcd({a}, {mod}) != 1")
    cur = a % mod
    ord_val = 1
    while cur != 1:
        cur = (cur * a) % mod
        ord_val += 1
    return ord_val


def _fp_strip(poly: list[int], p: int) -> list[int]:
    out = [c % p for c in poly]
    while out and out[-1] == 0:
        out.pop()
    return out


def _fp_poly_add(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] = (out[i] + a[i]) % p
    for i in range(len(b)):
        out[i] = (out[i] + b[i]) % p
    return _fp_strip(out, p)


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


def _is_irreducible_fp(mod_poly: tuple[int, ...], p: int) -> bool:
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] != 1:
        return False
    if deg == 1:
        return True
    mp = list(mod_poly)
    x_poly = [0, 1]
    for r in _prime_factors(deg):
        xp = _fp_poly_pow_mod(x_poly, p ** (deg // r), mp, p)
        diff = _fp_poly_sub(xp, x_poly, p)
        if _fp_poly_gcd(diff, mp, p) != [1]:
            return False
    xp_full = _fp_poly_pow_mod(x_poly, p ** deg, mp, p)
    return _fp_poly_sub(xp_full, x_poly, p) == []


class ExactFiniteField:
    """Exact finite field F_{p^d} with precomputed arithmetic tables."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None) -> None:
        if not _is_prime(p):
            raise ValueError(f"Characteristic p={p} is not prime")
        self.p = p
        if mod_poly is None:
            self.deg = 1
            self.mod_poly: tuple[int, ...] = (0, 1)
        else:
            if not _is_irreducible_fp(mod_poly, p):
                raise ValueError(f"mod_poly {mod_poly} is not monic irreducible over F_{p}")
            self.deg = len(mod_poly) - 1
            self.mod_poly = mod_poly
        self.size = p ** self.deg
        if self.size > MAX_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds cap {MAX_FIELD_SIZE}")

        n = self.size
        d = self.deg
        if d == 1:
            self.add_tbl = [[(a + b) % p for b in range(p)] for a in range(p)]
            self.sub_tbl = [[(a - b) % p for b in range(p)] for a in range(p)]
            self.neg_tbl = [(-a) % p for a in range(p)]
            self.mul_tbl = [[(a * b) % p for b in range(p)] for a in range(p)]
            self.inv_tbl = [0] + [pow(a, p - 2, p) for a in range(1, p)]
        else:
            vec: list[list[int]] = []
            for x in range(n):
                cur = x
                v = [0] * d
                for i in range(d):
                    v[i] = cur % p
                    cur //= p
                vec.append(v)
            self._vec = vec

            def pack(v: list[int]) -> int:
                acc = 0
                for i in range(d - 1, -1, -1):
                    acc = acc * p + v[i]
                return acc

            self.add_tbl = [
                [pack([(vec[a][i] + vec[b][i]) % p for i in range(d)]) for b in range(n)]
                for a in range(n)
            ]
            self.sub_tbl = [
                [pack([(vec[a][i] - vec[b][i]) % p for i in range(d)]) for b in range(n)]
                for a in range(n)
            ]
            self.neg_tbl = [pack([(-vec[a][i]) % p for i in range(d)]) for a in range(n)]

            red = [(-self.mod_poly[i]) % p for i in range(d)]
            mul_x = [0] * n
            for a in range(n):
                va = vec[a]
                top = va[d - 1]
                nv = [0] * d
                for i in range(d - 1, 0, -1):
                    nv[i] = va[i - 1]
                if top:
                    for i in range(d):
                        nv[i] = (nv[i] + top * red[i]) % p
                mul_x[a] = pack(nv)

            mul_tbl = [[0] * n for _ in range(n)]
            for a in range(n):
                if a == 0:
                    continue
                pows = [a]
                for _ in range(1, d):
                    pows.append(mul_x[pows[-1]])
                row = mul_tbl[a]
                add_t = self.add_tbl
                for b in range(1, n):
                    vb = vec[b]
                    acc = 0
                    for i in range(d):
                        ci = vb[i]
                        if ci:
                            term = pows[i]
                            for _ in range(ci):
                                acc = add_t[acc][term]
                    row[b] = acc
            self.mul_tbl = mul_tbl

            inv_tbl = [0] * n
            for a in range(1, n):
                row = mul_tbl[a]
                for b in range(1, n):
                    if row[b] == 1:
                        inv_tbl[a] = b
                        break
                if inv_tbl[a] == 0:
                    raise ValueError(f"Element {a} non-invertible (mod_poly reducible)")
            self.inv_tbl = inv_tbl

        # Precompute power table
        self.pow_tbl: list[list[int]] = [[0] * n for _ in range(n)]
        for a in range(n):
            row = self.pow_tbl[a]
            row[0] = 1
            cur = 1
            mt = self.mul_tbl[a]
            for e in range(1, n):
                cur = mt[cur]
                row[e] = cur

    def add(self, a: int, b: int) -> int:
        return self.add_tbl[a][b]

    def sub(self, a: int, b: int) -> int:
        return self.sub_tbl[a][b]

    def neg(self, a: int) -> int:
        return self.neg_tbl[a]

    def mul(self, a: int, b: int) -> int:
        return self.mul_tbl[a][b]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Inverse of 0")
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.pow_tbl[a][e % (self.size - 1)]

    def eval_poly(self, coeffs: list[int], x: int) -> int:
        acc = 0
        mt = self.mul_tbl
        at = self.add_tbl
        for c in reversed(coeffs):
            acc = at[mt[acc][x]][c]
        return acc

    def trace_fp(self, a: int) -> int:
        acc = 0
        cur = a
        for _ in range(self.deg):
            acc = self.add_tbl[acc][cur]
            cur = self.pow(cur, self.p)
        if not (0 <= acc < self.p):
            raise RuntimeError(f"Trace {acc} not in F_{self.p}")
        return acc

    def rank(self, mat: list[list[int]]) -> int:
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
                m_inv = mt[inv_p]
                for c in range(col, ncols):
                    if row_rk[c]:
                        row_rk[c] = m_inv[row_rk[c]]
            for r in range(rk + 1, nrows):
                fac = A[r][col]
                if fac:
                    row_r = A[r]
                    m_fac = mt[fac]
                    row_r[col] = 0
                    for c in range(col + 1, ncols):
                        if row_rk[c]:
                            row_r[c] = st[row_r[c]][m_fac[row_rk[c]]]
            rk += 1
            if rk == nrows:
                break
        return rk


@functools.lru_cache(maxsize=64)
def _get_field(p: int, mod_poly: tuple[int, ...] | None) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


def _validate_mod_poly(raw: Any, p: int, deg: int, ctx: str) -> tuple[int, ...] | None:
    if deg == 1:
        if raw is not None and raw != [0, 1]:
            raise ValueError(f"{ctx}: degree-1 field requires mod_poly null or [0,1]")
        return None
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{ctx}: expected mod_poly of length {deg + 1}")
    coeffs = tuple(_require_int(c, f"{ctx}[{i}]") for i, c in enumerate(raw))
    if any(not (0 <= c < p) for c in coeffs) or coeffs[-1] != 1:
        raise ValueError(f"{ctx}: mod_poly must be monic over F_{p}")
    if not _is_irreducible_fp(coeffs, p):
        raise ValueError(f"{ctx}: mod_poly {coeffs} is reducible over F_{p}")
    return coeffs


def _fp_matrix_rank(mat: list[list[int]], p: int) -> int:
    if not mat:
        return 0
    nrows = len(mat)
    ncols = len(mat[0])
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
                row_rk[c] = (row_rk[c] * iv) % p
        for r in range(rk + 1, nrows):
            fac = A[r][col]
            if fac:
                row_r = A[r]
                row_r[col] = 0
                for c in range(col + 1, ncols):
                    if row_rk[c]:
                        row_r[c] = (row_r[c] - fac * row_rk[c]) % p
        rk += 1
        if rk == nrows:
            break
    return rk


@functools.lru_cache(maxsize=32)
def _frob_r1_rank_table(p: int, m: int, mod_poly: tuple[int, ...]) -> tuple[int, ...]:
    """Exact F_p-rank of B_c(u, v) = Tr_{F_{p^{2m}}/F_p}(c * (u*v^p - u^p*v)) for each c in F_{p^{2m}}."""
    F2 = _get_field(p, mod_poly)
    d = 2 * m
    Q = F2.size
    basis = [p ** i for i in range(d)]
    pows_p = [F2.pow(e, p) for e in basis]
    pair_diff = [
        [F2.sub(F2.mul(basis[i], pows_p[j]), F2.mul(pows_p[i], basis[j])) for j in range(d)]
        for i in range(d)
    ]
    traces = [F2.trace_fp(x) for x in range(Q)]
    ranks = [0] * Q
    mt = F2.mul_tbl
    for c in range(1, Q):
        mc = mt[c]
        gram = [[traces[mc[pair_diff[i][j]]] for j in range(d)] for i in range(d)]
        ranks[c] = _fp_matrix_rank(gram, p)
    return tuple(ranks)


@functools.lru_cache(maxsize=256)
def compute_feng_rao_order_bound(generators: tuple[int, ...], g: int, t: int) -> tuple[int, int]:
    """Compute exact Feng-Rao order bound d_ORD(t) and t-th pole order rho_{t-1} for semigroup <generators>."""
    if t < 1 or g < 0:
        raise ValueError(f"Invalid t={t}, g={g}")
    max_val = max(4 * g + 4 * t + 20, 64)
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
    rho_tm1 = seq[t - 1]
    limit = rho_tm1 + 2 * g + 2
    if limit > max_val:
        raise ValueError("Semigroup buffer exceeded")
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


def _validate_additive_cab_equation(
    F2: ExactFiniteField,
    a: int,
    b: int,
    f_coeffs: Any,
    y_terms: Any,
    wid: str,
) -> tuple[int, list[int], list[tuple[int, int]]]:
    """Validate smooth additive C_{a,b} curve: sum_k c_k y^{e_k} = f_b(x) over F_{q^2}.

    Requires:
      - gcd(a, b) == 1, a >= 2, b >= 2, a = p^e (p-power).
      - y_terms is a list of [exp, coeff] with exponents distinct powers of p,
        max exp == a with nonzero coeff, and linear term exp == 1 with nonzero coeff
        (ensuring d/dy(LHS) == c_1 != 0 everywhere, hence 0 affine singularities!).
      - f_coeffs has degree exactly b (f_coeffs[b] != 0).
    Returns (g, f_coeffs_clean, y_terms_clean).
    """
    p = F2.p
    Q = F2.size
    if a < 2 or b < 2 or math.gcd(a, b) != 1:
        raise ValueError(f"{wid}: invalid C_{{a,b}} (a={a}, b={b})")
    tmp_a = a
    while tmp_a % p == 0:
        tmp_a //= p
    if tmp_a != 1:
        raise ValueError(f"{wid}: additive C_{{a,b}} requires a={a} to be a power of p={p}")

    if not isinstance(f_coeffs, list) or len(f_coeffs) != b + 1:
        raise ValueError(f"{wid}: f_coeffs must have length b+1={b + 1}")
    fc = [_require_int(c, f"{wid}.f_coeffs[{i}]") for i, c in enumerate(f_coeffs)]
    if any(not (0 <= c < Q) for c in fc) or fc[-1] == 0:
        raise ValueError(f"{wid}: f_coeffs invalid or leading coeff zero")

    if not isinstance(y_terms, list) or len(y_terms) < 2:
        raise ValueError(f"{wid}: y_terms must have >= 2 terms")
    yt: list[tuple[int, int]] = []
    seen_e: set[int] = set()
    has_a = False
    has_1 = False
    for idx, item in enumerate(y_terms):
        if not isinstance(item, list) or len(item) != 2:
            raise ValueError(f"{wid}: y_terms[{idx}] must be [exp, coeff]")
        ex = _require_int(item[0], f"{wid}.y_terms[{idx}][0]")
        co = _require_int(item[1], f"{wid}.y_terms[{idx}][1]")
        if ex < 1 or ex > a or ex in seen_e or not (1 <= co < Q):
            raise ValueError(f"{wid}: invalid y_terms[{idx}]")
        te = ex
        while te % p == 0:
            te //= p
        if te != 1:
            raise ValueError(f"{wid}: additive y-term exponent {ex} not a power of p={p}")
        seen_e.add(ex)
        if ex == a:
            has_a = True
        if ex == 1:
            has_1 = True
        yt.append((ex, co))
    if not (has_a and has_1):
        raise ValueError(f"{wid}: y_terms must contain both y^{a} and y^1 (for smoothness)")

    g = (a - 1) * (b - 1) // 2
    return g, fc, yt


def _check_point_on_additive_cab(
    F2: ExactFiniteField, x: int, y: int, fc: list[int], yt: list[tuple[int, int]]
) -> bool:
    lhs = 0
    for ex, co in yt:
        lhs = F2.add(lhs, F2.mul(co, F2.pow(y, ex)))
    rhs = F2.eval_poly(fc, x)
    return lhs == rhs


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
) -> list[list[int]]:
    mons = _cab_monomials_up_to(a, b, max_pole)
    rows: list[list[int]] = []
    for i, j, _ in mons:
        rows.append([F2.mul(F2.pow(x, i), F2.pow(y, j)) for x, y in pts])
    return rows


def _check_twisted_orthogonality(
    F2: ExactFiniteField,
    eval_rows: list[list[int]],
    c_vec: list[int],
    twist_exp: int,
    wid: str,
    label: str,
) -> None:
    """Directly verify sum_j c_j * row_r[j] * row_s[j]^{twist_exp} == 0 for ALL 0 <= r, s < t."""
    t = len(eval_rows)
    n = len(c_vec)
    mt = F2.mul_tbl
    at = F2.add_tbl
    pt = F2.pow_tbl
    exp_red = twist_exp % (F2.size - 1)
    # Precompute row_s[j]^{twist_exp}
    tw_rows = [[pt[v][exp_red] if v else 0 for v in row] for row in eval_rows]
    for r in range(t):
        rr = eval_rows[r]
        # Pre-multiply c_j * rr[j]
        c_rr = [mt[c_vec[j]][rr[j]] if rr[j] else 0 for j in range(n)]
        for s in range(t):
            rs = tw_rows[s]
            acc = 0
            for j in range(n):
                if c_rr[j] and rs[j]:
                    acc = at[acc][mt[c_rr[j]][rs[j]]]
            if acc != 0:
                raise ValueError(f"{wid}: {label} orthogonality failed at ({r}, {s}) (got {acc})")


def _verify_frob_pfaffian_ag_proj(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify projective smooth C_{a,b} Frobenius-Pfaffian AG code via root-free divisor poly P(x,y)."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "a", "b", "M", "t", "mod_poly", "f_coeffs", "y_terms", "P_coeffs", "pts", "c",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    a = _require_int(wit["a"], f"{wid}.a")
    b = _require_int(wit["b"], f"{wid}.b")
    M = _require_int(wit["M"], f"{wid}.M")
    t = _require_int(wit["t"], f"{wid}.t")
    if not _is_prime(p) or m < 2 or q != p ** m:
        raise ValueError(f"{wid}: frob_pfaffian_ag_proj requires composite q = p^m (m >= 2)")
    if not pure or t < 1 or k != n - 2 * t or k < 0:
        raise ValueError(f"{wid}: invalid (n,k,t,pure)")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    g, fc, yt = _validate_additive_cab_equation(F2, a, b, wit["f_coeffs"], wit["y_terms"], wid)

    # Require M >= 2g and n > M so dim L(D_P) = M + 1 - g = t and Goppa dual distance >= M - 2g + 2!
    if M < 2 * g or n <= M:
        raise ValueError(f"{wid}: require 2g={2 * g} <= M={M} < n={n}")
    if t != M + 1 - g:
        raise ValueError(f"{wid}: t={t} != M + 1 - g = {M + 1 - g}")
    d_gop = M - 2 * g + 2
    if d > d_gop:
        raise ValueError(f"{wid}: claimed d={d} > Goppa bound {d_gop}")

    mons = _cab_monomials_up_to(a, b, M)
    if len(mons) != t or mons[-1][2] != M:
        raise ValueError(f"{wid}: monomial basis mismatch for M={M}, t={t}")

    raw_P = wit["P_coeffs"]
    if not isinstance(raw_P, list) or len(raw_P) != len(mons):
        raise ValueError(f"{wid}: P_coeffs length {len(raw_P) if isinstance(raw_P, list) else -1} != {len(mons)}")
    P_coeffs = [_require_int(c, f"{wid}.P_coeffs[{i}]") for i, c in enumerate(raw_P)]
    if any(not (0 <= c < Q) for c in P_coeffs) or P_coeffs[-1] == 0:
        raise ValueError(f"{wid}: P_coeffs invalid or top pole-order-{M} coeff is zero")
    inv_top_P = F2.inv(P_coeffs[-1])

    raw_pts = wit["pts"]
    if not isinstance(raw_pts, list) or len(raw_pts) != n:
        raise ValueError(f"{wid}: pts must have length n={n}")
    pts_clean: list[tuple[int, int] | str] = []
    seen_pts: set[Any] = set()
    for idx, pt in enumerate(raw_pts):
        if pt == "inf":
            if "inf" in seen_pts:
                raise ValueError(f"{wid}: duplicate 'inf' in pts")
            seen_pts.add("inf")
            pts_clean.append("inf")
        else:
            if not isinstance(pt, list) or len(pt) != 2:
                raise ValueError(f"{wid}: pts[{idx}] must be [x, y] or 'inf'")
            xv = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
            yv = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
            if not (0 <= xv < Q and 0 <= yv < Q):
                raise ValueError(f"{wid}: pts[{idx}] out of F_{Q}")
            if not _check_point_on_additive_cab(F2, xv, yv, fc, yt):
                raise ValueError(f"{wid}: pts[{idx}]=({xv},{yv}) not on curve")
            key = (xv, yv)
            if key in seen_pts:
                raise ValueError(f"{wid}: duplicate point {key}")
            seen_pts.add(key)
            pts_clean.append(key)

    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    raw_c = wit["c"]
    if not isinstance(raw_c, list) or len(raw_c) != n:
        raise ValueError(f"{wid}: c must have length n={n}")
    c_vec: list[int] = []
    for idx, ci_raw in enumerate(raw_c):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q) or rank_tbl[ci] != full_rk:
            raise ValueError(f"{wid}: site {idx} c={ci} fails full rank {full_rk}")
        c_vec.append(ci)

    # Evaluate P(Q) on all affine points in W (must be nonzero so supp(D_P) cap W == empty!)
    inv_P_at_pt: list[int] = []
    for idx, pt in enumerate(pts_clean):
        if pt == "inf":
            inv_P_at_pt.append(0)
        else:
            xv, yv = pt
            pval = 0
            for (i_e, j_e, _), pc in zip(mons, P_coeffs):
                if pc:
                    pval = F2.add(pval, F2.mul(pc, F2.mul(F2.pow(xv, i_e), F2.pow(yv, j_e))))
            if pval == 0:
                raise ValueError(f"{wid}: P vanishes at pts[{idx}]={pt}")
            inv_P_at_pt.append(F2.inv(pval))

    # Build t x n evaluation matrix H of C_L(W, D_P): h_r(Q) = f_r(Q)/P(Q) on affine Q,
    # and h_r(inf) = inv_top_P if pole(f_r) == M else 0.
    eval_rows: list[list[int]] = []
    for i_e, j_e, po in mons:
        row: list[int] = []
        for idx, pt in enumerate(pts_clean):
            if pt == "inf":
                row.append(inv_top_P if po == M else 0)
            else:
                xv, yv = pt
                row.append(F2.mul(F2.mul(F2.pow(xv, i_e), F2.pow(yv, j_e)), inv_P_at_pt[idx]))
        eval_rows.append(row)

    _check_twisted_orthogonality(F2, eval_rows, c_vec, p, wid, "frob_pfaffian_ag_proj")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_frob_ag_common(wit: dict[str, Any], kind: str) -> dict[str, Any]:
    """Verify affine smooth additive C_{a,b} Frobenius-Pfaffian (pure or hybrid)."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "a", "b", "t", "mod_poly", "f_coeffs", "y_terms", "pts", "c",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    a = _require_int(wit["a"], f"{wid}.a")
    b = _require_int(wit["b"], f"{wid}.b")
    t = _require_int(wit["t"], f"{wid}.t")
    if not _is_prime(p) or m < 2 or q != p ** m or t < 1:
        raise ValueError(f"{wid}: invalid {kind} params")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    g, fc, yt = _validate_additive_cab_equation(F2, a, b, wit["f_coeffs"], wit["y_terms"], wid)

    raw_pts = wit["pts"]
    if not isinstance(raw_pts, list) or len(raw_pts) != n:
        raise ValueError(f"{wid}: pts must have length n={n}")
    pts: list[tuple[int, int]] = []
    seen_pts: set[tuple[int, int]] = set()
    for idx, pt in enumerate(raw_pts):
        if not isinstance(pt, list) or len(pt) != 2:
            raise ValueError(f"{wid}: pts[{idx}] must be [x, y]")
        xv = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
        yv = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
        if not (0 <= xv < Q and 0 <= yv < Q):
            raise ValueError(f"{wid}: pts[{idx}] out of F_{Q}")
        if not _check_point_on_additive_cab(F2, xv, yv, fc, yt):
            raise ValueError(f"{wid}: pts[{idx}]=({xv},{yv}) not on curve")
        key = (xv, yv)
        if key in seen_pts:
            raise ValueError(f"{wid}: duplicate point {key}")
        seen_pts.add(key)
        pts.append(key)

    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    raw_c = wit["c"]
    if not isinstance(raw_c, list) or len(raw_c) != n:
        raise ValueError(f"{wid}: c must have length n={n}")
    c_vec: list[int] = []
    for idx, ci_raw in enumerate(raw_c):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q):
            raise ValueError(f"{wid}: c[{idx}]={ci} out of [1, {Q})")
        c_vec.append(ci)

    if kind == "frob_pfaffian_ag":
        if not pure or k != n - 2 * t or k < 0:
            raise ValueError(f"{wid}: frob_pfaffian_ag requires pure=true and k = n - 2t >= 0")
        for idx, ci in enumerate(c_vec):
            if rank_tbl[ci] != full_rk:
                raise ValueError(f"{wid}: site {idx} rank={rank_tbl[ci]} != {full_rk}")
        pt_out = d
        mode_out = "pure"
    else:
        if pure or k != n - 2 * t - 1 or k < 1:
            raise ValueError(f"{wid}: frob_hybrid_ag requires pure=false and k = n - 2t - 1 >= 1")
        defect_sum = 0
        for idx, ci in enumerate(c_vec):
            rk = rank_tbl[ci]
            if rk < 2 or rk > full_rk or rk % 2 != 0:
                raise ValueError(f"{wid}: site {idx} invalid rank={rk}")
            defect_sum += (full_rk - rk) // 2
        if defect_sum != m:
            raise ValueError(f"{wid}: half-rank defect sum={defect_sum} != m={m}")
        pt_out = 1
        mode_out = "degenerate"

    d_ord, rho_tm1 = compute_feng_rao_order_bound((a, b), g, t)
    if d > d_ord:
        raise ValueError(f"{wid}: claimed d={d} > Feng-Rao order bound {d_ord}")
    eval_t = _eval_cab_rows(F2, a, b, rho_tm1, pts)
    if len(eval_t) != t:
        raise ValueError(f"{wid}: internal eval_t len {len(eval_t)} != t={t}")
    if rho_tm1 >= n and F2.rank(eval_t) != t:
        raise ValueError(f"{wid}: evaluation matrix rank != t={t}")
    _check_twisted_orthogonality(F2, eval_t, c_vec, p, wid, kind)
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": pt_out, "mode": mode_out,
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_frob_hybrid_grs(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify half-rank-defect Frobenius-Pfaffian GRS (dsum == m, k = n - 2t - 1 >= 1, d <= t + 1)."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "t", "mod_poly", "S", "c",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    t = _require_int(wit["t"], f"{wid}.t")
    if not _is_prime(p) or m < 2 or q != p ** m:
        raise ValueError(f"{wid}: frob_hybrid_grs requires composite q = p^m (m >= 2)")
    if pure or t < 1 or k != n - 2 * t - 1 or k < 1 or d > t + 1:
        raise ValueError(f"{wid}: invalid frob_hybrid_grs params")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size

    raw_S = wit["S"]
    if not isinstance(raw_S, list) or len(raw_S) != n:
        raise ValueError(f"{wid}: S must have length n={n}")
    S_pts: list[int] = []
    seen_s: set[int] = set()
    for idx, x in enumerate(raw_S):
        xi = _require_int(x, f"{wid}.S[{idx}]")
        if not (0 <= xi < Q) or xi in seen_s:
            raise ValueError(f"{wid}: invalid/duplicate S[{idx}]={xi}")
        seen_s.add(xi)
        S_pts.append(xi)

    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    raw_c = wit["c"]
    if not isinstance(raw_c, list) or len(raw_c) != n:
        raise ValueError(f"{wid}: c must have length n={n}")
    c_vec: list[int] = []
    defect_sum = 0
    for idx, ci_raw in enumerate(raw_c):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q):
            raise ValueError(f"{wid}: c[{idx}]={ci} out of [1, {Q})")
        rk = rank_tbl[ci]
        if rk < 2 or rk > full_rk or rk % 2 != 0:
            raise ValueError(f"{wid}: site {idx} invalid rank={rk}")
        defect_sum += (full_rk - rk) // 2
        c_vec.append(ci)
    if defect_sum != m:
        raise ValueError(f"{wid}: half-rank defect sum={defect_sum} != m={m}")

    exps = sorted({a + p * b for a in range(t) for b in range(t)})
    for mom in exps:
        acc = 0
        for x, ci in zip(S_pts, c_vec):
            pw = F2.pow(x, mom)
            if pw:
                acc = F2.add(acc, F2.mul(ci, pw))
        if acc != 0:
            raise ValueError(f"{wid}: Frobenius GRS moment {mom} != 0 (got {acc})")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_rains_puncture_ag_herm(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify projective or affine Hermitian AG Rains Puncture Code P_H(S) -> pure fq2_hermitian."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "a", "b", "M", "t", "mod_poly", "f_coeffs", "y_terms", "P_coeffs", "pts", "w",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    a = _require_int(wit["a"], f"{wid}.a")
    b = _require_int(wit["b"], f"{wid}.b")
    M = _require_int(wit["M"], f"{wid}.M")
    t = _require_int(wit["t"], f"{wid}.t")
    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid (q,p,m)")
    if not pure or t < 1 or k != n - 2 * t or k < 0:
        raise ValueError(f"{wid}: invalid (n,k,t,pure)")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    g, fc, yt = _validate_additive_cab_equation(F2, a, b, wit["f_coeffs"], wit["y_terms"], wid)

    raw_P = wit["P_coeffs"]
    raw_pts = wit["pts"]
    if not isinstance(raw_pts, list) or len(raw_pts) != n:
        raise ValueError(f"{wid}: pts must have length n={n}")

    # Verify w_j in F_q^* (w_j^q == w_j != 0) -> every w_j has norm preimage v_j^{q+1} = w_j in F_{q^2}^*!
    raw_w = wit["w"]
    if not isinstance(raw_w, list) or len(raw_w) != n:
        raise ValueError(f"{wid}: w must have length n={n}")
    w_vec: list[int] = []
    for idx, wj_raw in enumerate(raw_w):
        wj = _require_int(wj_raw, f"{wid}.w[{idx}]")
        if not (1 <= wj < Q) or F2.pow(wj, q) != wj:
            raise ValueError(f"{wid}: w[{idx}]={wj} is not in F_{q}^*")
        w_vec.append(wj)

    if raw_P is None:
        # Affine mode: no "inf" allowed, exact Feng-Rao order bound!
        pts_aff: list[tuple[int, int]] = []
        seen_aff: set[tuple[int, int]] = set()
        for idx, pt in enumerate(raw_pts):
            if not isinstance(pt, list) or len(pt) != 2:
                raise ValueError(f"{wid}: affine mode forbids 'inf' at pts[{idx}]")
            xv = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
            yv = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
            if not (0 <= xv < Q and 0 <= yv < Q) or not _check_point_on_additive_cab(F2, xv, yv, fc, yt):
                raise ValueError(f"{wid}: pts[{idx}] not on curve")
            key = (xv, yv)
            if key in seen_aff:
                raise ValueError(f"{wid}: duplicate point {key}")
            seen_aff.add(key)
            pts_aff.append(key)
        d_ord, rho_tm1 = compute_feng_rao_order_bound((a, b), g, t)
        if M != rho_tm1 or d > d_ord:
            raise ValueError(f"{wid}: affine M={M}!=rho={rho_tm1} or d={d}>d_ord={d_ord}")
        eval_rows = _eval_cab_rows(F2, a, b, rho_tm1, pts_aff)
        if rho_tm1 >= n and F2.rank(eval_rows) != t:
            raise ValueError(f"{wid}: affine eval rank != t={t}")
    else:
        # Projective mode via root-free pole-order-M divisor poly P(x, y)!
        if M < 2 * g or n <= M or t != M + 1 - g:
            raise ValueError(f"{wid}: projective mode requires 2g={2 * g} <= M={M} < n={n} and t=M+1-g")
        d_gop = M - 2 * g + 2
        if d > d_gop:
            raise ValueError(f"{wid}: claimed d={d} > Goppa bound {d_gop}")
        mons = _cab_monomials_up_to(a, b, M)
        if len(mons) != t or mons[-1][2] != M:
            raise ValueError(f"{wid}: monomial basis mismatch for M={M}")
        if not isinstance(raw_P, list) or len(raw_P) != len(mons):
            raise ValueError(f"{wid}: P_coeffs length mismatch")
        P_coeffs = [_require_int(c, f"{wid}.P_coeffs[{i}]") for i, c in enumerate(raw_P)]
        if any(not (0 <= c < Q) for c in P_coeffs) or P_coeffs[-1] == 0:
            raise ValueError(f"{wid}: P_coeffs invalid or top coeff zero")
        inv_top_P = F2.inv(P_coeffs[-1])

        pts_clean: list[tuple[int, int] | str] = []
        seen_p: set[Any] = set()
        for idx, pt in enumerate(raw_pts):
            if pt == "inf":
                if "inf" in seen_p:
                    raise ValueError(f"{wid}: duplicate 'inf'")
                seen_p.add("inf")
                pts_clean.append("inf")
            else:
                if not isinstance(pt, list) or len(pt) != 2:
                    raise ValueError(f"{wid}: pts[{idx}] invalid")
                xv = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
                yv = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
                if not (0 <= xv < Q and 0 <= yv < Q) or not _check_point_on_additive_cab(F2, xv, yv, fc, yt):
                    raise ValueError(f"{wid}: pts[{idx}] not on curve")
                key = (xv, yv)
                if key in seen_p:
                    raise ValueError(f"{wid}: duplicate point {key}")
                seen_p.add(key)
                pts_clean.append(key)

        inv_P_at_pt: list[int] = []
        for idx, pt in enumerate(pts_clean):
            if pt == "inf":
                inv_P_at_pt.append(0)
            else:
                xv, yv = pt
                pval = 0
                for (i_e, j_e, _), pc in zip(mons, P_coeffs):
                    if pc:
                        pval = F2.add(pval, F2.mul(pc, F2.mul(F2.pow(xv, i_e), F2.pow(yv, j_e))))
                if pval == 0:
                    raise ValueError(f"{wid}: P vanishes at pts[{idx}]={pt}")
                inv_P_at_pt.append(F2.inv(pval))

        eval_rows = []
        for i_e, j_e, po in mons:
            row: list[int] = []
            for idx, pt in enumerate(pts_clean):
                if pt == "inf":
                    row.append(inv_top_P if po == M else 0)
                else:
                    xv, yv = pt
                    row.append(F2.mul(F2.mul(F2.pow(xv, i_e), F2.pow(yv, j_e)), inv_P_at_pt[idx]))
            eval_rows.append(row)

    _check_twisted_orthogonality(F2, eval_rows, w_vec, q, wid, "rains_puncture_ag_herm")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _validate_defining_set(
    raw_Z: Any, ctx: str, *, modulus: int, mult: int, residue_mod: tuple[int, int] | None = None
) -> frozenset[int]:
    if not isinstance(raw_Z, list) or not raw_Z:
        raise ValueError(f"{ctx}: defining set must be a non-empty list")
    Z_set: set[int] = set()
    for idx, z_raw in enumerate(raw_Z):
        z = _require_int(z_raw, f"{ctx}[{idx}]")
        if not (0 <= z < modulus) or z in Z_set:
            raise ValueError(f"{ctx}[{idx}]={z} out of range or duplicate")
        if residue_mod is not None and z % residue_mod[0] != residue_mod[1]:
            raise ValueError(f"{ctx}[{idx}]={z} fails residue {residue_mod}")
        Z_set.add(z)
    for z in Z_set:
        if (z * mult) % modulus not in Z_set:
            raise ValueError(f"{ctx}: not closed under *{mult} mod {modulus} at {z}")
    return frozenset(Z_set)


def verify_distance_cert(
    cert: Any, ctx: str, *, zeros: frozenset[int], n_len: int, step: int
) -> int:
    if not isinstance(cert, dict):
        raise ValueError(f"{ctx}: cert must be a JSON object")
    keys = set(cert.keys())
    modulus = n_len * step
    if keys == HT_CERT_KEYS:
        z0 = _require_int(cert["z0"], f"{ctx}.z0")
        c1 = _require_int(cert["c1"], f"{ctx}.c1")
        c2 = _require_int(cert["c2"], f"{ctx}.c2")
        delta = _require_int(cert["delta"], f"{ctx}.delta")
        s = _require_int(cert["s"], f"{ctx}.s")
        if not (0 <= z0 < modulus) or delta < 2 or s < 0 or delta + s > n_len:
            raise ValueError(f"{ctx}: invalid HT params")
        if not (1 <= c1 < n_len) or math.gcd(c1, n_len) != 1:
            raise ValueError(f"{ctx}: gcd(c1={c1}, n={n_len}) != 1")
        if not (0 <= c2 < n_len):
            raise ValueError(f"{ctx}: c2={c2} out of range [0, {n_len})")
        if s > 0 and (not (1 <= c2 < n_len) or math.gcd(c2, n_len) != 1):
            raise ValueError(f"{ctx}: gcd(c2={c2}, n={n_len}) != 1")
        d1 = (c1 * step) % modulus
        d2 = (c2 * step) % modulus
        for j in range(s + 1):
            for i in range(delta - 1):
                if (z0 + i * d1 + j * d2) % modulus not in zeros:
                    raise ValueError(f"{ctx}: HT missing zero at i={i}, j={j}")
        return delta + s
    if keys == ROOS_CERT_KEYS:
        z0 = _require_int(cert["z0"], f"{ctx}.z0")
        c1 = _require_int(cert["c1"], f"{ctx}.c1")
        c2 = _require_int(cert["c2"], f"{ctx}.c2")
        delta = _require_int(cert["delta"], f"{ctx}.delta")
        J_raw = cert["J"]
        if not isinstance(J_raw, list) or not J_raw:
            raise ValueError(f"{ctx}: Roos J must be non-empty")
        J = sorted(_require_int(x, f"{ctx}.J[{i}]") for i, x in enumerate(J_raw))
        if len(set(J)) != len(J) or J[0] < 0 or J[-1] >= n_len:
            raise ValueError(f"{ctx}: invalid Roos J")
        if not (0 <= z0 < modulus) or delta < 2:
            raise ValueError(f"{ctx}: invalid Roos params")
        if not (1 <= c1 < n_len) or math.gcd(c1, n_len) != 1:
            raise ValueError(f"{ctx}: gcd(c1, n) != 1")
        if not (0 <= c2 < n_len):
            raise ValueError(f"{ctx}: c2={c2} out of range [0, {n_len})")
        if len(J) > 1 and (not (1 <= c2 < n_len) or math.gcd(c2, n_len) != 1):
            raise ValueError(f"{ctx}: gcd(c2, n) != 1")
        holes = (J[-1] - J[0] + 1) - len(J)
        if holes > delta - 2:
            raise ValueError(f"{ctx}: Roos holes={holes} > delta-2={delta - 2}")
        d1 = (c1 * step) % modulus
        d2 = (c2 * step) % modulus
        for j in J:
            for i in range(delta - 1):
                if (z0 + i * d1 + j * d2) % modulus not in zeros:
                    raise ValueError(f"{ctx}: Roos missing zero at i={i}, j={j}")
        return min(n_len, delta + len(J) - 1)
    raise ValueError(f"{ctx}: unrecognized distance cert keys {sorted(keys)}")


def _verify_ext_root_of_order(p: int, mod_poly: tuple[int, ...], zeta: tuple[int, ...], N: int) -> bool:
    if not _is_irreducible_fp(mod_poly, p):
        return False
    mp = list(mod_poly)
    z = _fp_poly_mod(list(zeta), mp, p)
    if not z or z == [1]:
        return N == 1 and z == [1]
    if _fp_poly_pow_mod(z, N, mp, p) != [1]:
        return False
    for pf in _prime_factors(N):
        if _fp_poly_pow_mod(z, N // pf, mp, p) == [1]:
            return False
    return True


def _verify_rains_puncture_qary(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify generalized q-ary constacyclic Rains Puncture Code P(S) = (S * S^q)^perp cap F_q^N."""
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "N", "r_tw", "Z", "cert", "mod_poly_ext", "zeta_ext", "w_nonzero",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    if not _is_prime(p) or m < 1 or p ** m != q:
        raise ValueError(f"{wid}: invalid (q,p,m)")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    N = _require_int(wit["N"], f"{wid}.N")
    r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
    if not pure or N < 2 or math.gcd(N, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
        raise ValueError(f"{wid}: invalid params")
    n_mod = r_tw * N
    Z = _validate_defining_set(
        wit["Z"], f"{wid}.Z", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw)
    )
    t = len(Z)
    if 2 * t > n or n > N or k != n - 2 * t:
        raise ValueError(f"{wid}: invalid (n={n}, k={k}, t={t}, N={N})")
    d_cert = verify_distance_cert(wit["cert"], f"{wid}.cert", zeros=Z, n_len=N, step=r_tw)
    if d > d_cert:
        raise ValueError(f"{wid}: d={d} > cert bound {d_cert}")

    s_ord = _mult_order(q, N)
    exp_deg = m * s_ord
    raw_mp = wit["mod_poly_ext"]
    if not isinstance(raw_mp, list) or len(raw_mp) != exp_deg + 1:
        raise ValueError(f"{wid}: mod_poly_ext must have length {exp_deg + 1}")
    mp_ext = tuple(_require_int(c, f"{wid}.mp[{i}]") for i, c in enumerate(raw_mp))
    if any(not (0 <= c < p) for c in mp_ext) or mp_ext[-1] != 1:
        raise ValueError(f"{wid}: mod_poly_ext must be monic over F_{p}")
    raw_zeta = wit["zeta_ext"]
    if not isinstance(raw_zeta, list) or not (1 <= len(raw_zeta) <= exp_deg):
        raise ValueError(f"{wid}: invalid zeta_ext")
    zeta_ext = tuple(_require_int(c, f"{wid}.zeta[{i}]") for i, c in enumerate(raw_zeta))
    if any(not (0 <= c < p) for c in zeta_ext):
        raise ValueError(f"{wid}: zeta_ext coeff out of F_{p}")
    if not _verify_ext_root_of_order(p, mp_ext, zeta_ext, N):
        raise ValueError(f"{wid}: zeta_ext does not have exact order N={N}")

    mp_list = list(mp_ext)
    zeta_list = list(zeta_ext)
    raw_w = wit["w_nonzero"]
    if not isinstance(raw_w, list) or len(raw_w) != n:
        raise ValueError(f"{wid}: w_nonzero must have length n={n}")
    w_pairs: list[tuple[int, list[int]]] = []
    seen_pos: set[int] = set()
    for idx, item in enumerate(raw_w):
        if not isinstance(item, list) or len(item) != 2:
            raise ValueError(f"{wid}: w_nonzero[{idx}] must be [pos, val]")
        pos = _require_int(item[0], f"{wid}.w[{idx}][0]")
        if not (0 <= pos < N) or pos in seen_pos:
            raise ValueError(f"{wid}: invalid/duplicate pos {pos}")
        seen_pos.add(pos)
        v_raw = item[1]
        if m == 1:
            vi = _require_int(v_raw, f"{wid}.w[{idx}][1]")
            if not (1 <= vi < p):
                raise ValueError(f"{wid}: w val {vi} out of [1, {p})")
            w_poly = [vi]
        else:
            if not isinstance(v_raw, list) or not (1 <= len(v_raw) <= exp_deg):
                raise ValueError(f"{wid}: invalid poly w_val at {idx}")
            vp = [_require_int(c, f"{wid}.w[{idx}][1][{ci}]") for ci, c in enumerate(v_raw)]
            if any(not (0 <= c < p) for c in vp):
                raise ValueError(f"{wid}: poly coeff out of F_{p}")
            w_poly = _fp_strip(vp, p)
            if not w_poly:
                raise ValueError(f"{wid}: zero w_val at {idx}")
            if _fp_poly_pow_mod(w_poly, q, mp_list, p) != w_poly:
                raise ValueError(f"{wid}: w_val at {idx} does not lie in F_{q}")
        w_pairs.append((pos, w_poly))

    # Compute E_P reps (distinct *q-cosets of ((z1 + q*z2) mod n_mod) // r_tw)
    ep_raw: set[int] = set()
    for z1 in Z:
        for z2 in Z:
            s_val = (z1 + q * z2) % n_mod
            if s_val % r_tw != 0:
                raise ValueError(f"{wid}: internal twist residue error")
            ep_raw.add((s_val // r_tw) % N)
    covered: set[int] = set()
    reps: list[int] = []
    for e in sorted(ep_raw):
        if e not in covered:
            reps.append(e)
            cur = e
            while cur not in covered:
                covered.add(cur)
                cur = (cur * q) % N

    # Exact verification: sum_{j in supp(w)} w_j * (zeta_ext^e)^j == 0 in F_p[t]/(mod_poly_ext)
    for e in reps:
        ze = _fp_poly_pow_mod(zeta_list, e, mp_list, p)
        acc: list[int] = []
        for pos, w_poly in w_pairs:
            zp = _fp_poly_pow_mod(ze, pos, mp_list, p)
            term = _fp_poly_mul_mod(w_poly, zp, mp_list, p)
            acc = _fp_poly_add(acc, term, p)
        if acc:
            raise ValueError(f"{wid}: Rains orthogonality failed at exponent e={e}")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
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
    cid: str,
    available_cells: dict[str, dict[str, Any]],
    ctx: str,
) -> tuple[int, int, int, int, int, str]:
    if not isinstance(cid, str) or cid not in available_cells:
        raise ValueError(f"{ctx}: parent cell {cid!r} has no verified premise")
    c = available_cells[cid]
    fam = str(c["lo_fam"])
    if fam not in VALID_STABILIZER_FAMILIES:
        raise ValueError(f"{ctx}: parent {cid} has non-stabilizer family {fam!r}")
    return (
        int(c["q"]),
        int(c["n"]),
        int(c["k"]),
        int(c["d_lo"]),
        _cell_pure_to_int(c),
        fam,
    )


def _verify_basis_expand(
    wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    """Verify exact F_{q^r} -> F_q symplectic basis expansion (valid for all stabilizers when q prime)."""
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode", "r_exp", "parent_cell_id"}
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    r_exp = _require_int(wit["r_exp"], f"{wid}.r_exp")
    if r_exp < 2:
        raise ValueError(f"{wid}: r_exp must be >= 2")
    pcid = wit["parent_cell_id"]
    pq, pn, pk, pd, ppt, pfam = _verify_parent_cell(pcid, available_cells, f"{wid}.parent")
    if pq != q ** r_exp:
        raise ValueError(f"{wid}: parent q={pq} != q^{r_exp}={q ** r_exp}")
    if not _is_prime(q) and pfam not in FQ_LINEAR_FAMILIES:
        raise ValueError(f"{wid}: composite q={q} basis_expand requires F_{{q^r}}-linear parent")
    if n != r_exp * pn or k != r_exp * pk or d > pd:
        raise ValueError(f"{wid}: parameter mismatch for basis_expand")
    if not (1 <= pt_claim <= min(ppt, d)):
        raise ValueError(f"{wid}: pure_to={pt_claim} exceeds parent pure_to={ppt}")
    if mode_claim not in ("pure", "degenerate"):
        raise ValueError(f"{wid}: invalid mode {mode_claim!r}")
    if mode_claim == "pure" and pt_claim < d:
        raise ValueError(f"{wid}: mode='pure' inconsistent with pure_to={pt_claim} < d={d}")
    if k == 0 and (mode_claim != "pure" or pt_claim != d):
        raise ValueError(f"{wid}: k=0 requires mode='pure' and pure_to == d")
    if pfam == "css":
        out_fam = "css"
    elif _is_prime(q) or pfam in FQ_LINEAR_FAMILIES:
        out_fam = "fq_linear_stabilizer"
    else:
        out_fam = "additive_stabilizer"
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": pt_claim, "mode": mode_claim,
        "family": out_fam, "parents": [pcid],
    }


def _verify_bundled_concat_stage2(
    wit: dict[str, Any], available_cells: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    """Verify exact vertical tower or same-q single/bundled concatenation."""
    exp_keys = {
        "id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode",
        "m_tower", "r_bundle", "outer_cell_id", "inner_cell_id",
    }
    wid = wit["id"]
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
    mode_claim = wit["mode"]
    m_tower = _require_int(wit["m_tower"], f"{wid}.m_tower")
    r_bundle = _require_int(wit["r_bundle"], f"{wid}.r_bundle")
    if m_tower < 1 or r_bundle < 1:
        raise ValueError(f"{wid}: invalid m_tower/r_bundle")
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
    if mode_claim != "degenerate":
        raise ValueError(f"{wid}: bundled_concat_stage2 must have mode='degenerate'")
    pt_max = min(in_pt, d) if r_bundle == 1 else 1
    if not (1 <= pt_claim <= pt_max):
        raise ValueError(f"{wid}: pure_to={pt_claim} > {pt_max}")
    fq_lin = _is_prime(q) or (
        (ofam in FQ_LINEAR_FAMILIES or _is_prime(oq)) and (ifam in FQ_LINEAR_FAMILIES)
    )
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": pt_claim, "mode": "degenerate",
        "family": "fq_linear_stabilizer" if fq_lin else "additive_stabilizer",
        "parents": [outer_cid, inner_cid],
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

    if stage == 1:
        if kind == "frob_pfaffian_ag_proj":
            return _verify_frob_pfaffian_ag_proj(wit)
        if kind in ("frob_pfaffian_ag", "frob_hybrid_ag"):
            return _verify_frob_ag_common(wit, str(kind))
        if kind == "frob_hybrid_grs":
            return _verify_frob_hybrid_grs(wit)
        if kind == "rains_puncture_ag_herm":
            return _verify_rains_puncture_ag_herm(wit)
        if kind == "rains_puncture_qary":
            return _verify_rains_puncture_qary(wit)
        raise ValueError(f"{wid}: unknown stage-1 witness kind {kind!r}")

    if available_cells is None:
        raise ValueError(f"{wid}: stage-2 witness requires available_cells")
    if kind == "basis_expand":
        return _verify_basis_expand(wit, available_cells)
    if kind == "bundled_concat_stage2":
        return _verify_bundled_concat_stage2(wit, available_cells)
    raise ValueError(f"{wid}: unknown stage-2 witness kind {kind!r}")
