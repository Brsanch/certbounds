"""Exact stabilizer construction checks for w4 track4."""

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

ALLOWED_RECORD_FAMILIES: dict[str, frozenset[str]] = {
    "fq2_hermitian": frozenset({"fq2_hermitian", "fq_linear_stabilizer", "additive_stabilizer"}),
    "css": frozenset({"css", "fq_linear_stabilizer", "additive_stabilizer"}),
    "fq_linear_stabilizer": frozenset({"fq_linear_stabilizer", "additive_stabilizer"}),
    "additive_stabilizer": frozenset({"additive_stabilizer"}),
}

CAB_EQ_TYPES: frozenset[str] = frozenset({
    "kummer",
    "additive",
    "char2_hyperelliptic",
})

FIBER_TYPES: frozenset[str] = frozenset({
    "kummer_kummer",
    "kummer_additive",
    "char2_bi_as",
    "char2_herm_as",
})

WITNESS_ID_RE = re.compile(r"^[a-z0-9]{1,8}-[0-9]{4,}$")

ELLIPTIC_MDS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "curve", "Q_pt", "g_pt", "h_gens", "pts", "w",
})

ELLIPTIC_AG_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "curve", "Q_pt", "pts", "w",
})

QMDS_GRS_WEIGHTED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "r", "mod_poly", "pts", "w",
})

PURE_SHORTEN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "steps", "parent",
})

GRS_CSS_EXPANDED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "r", "N", "K", "n", "k", "d", "pure",
    "t1", "t2", "mod_poly", "eval_pts", "include_infty", "u", "v",
})

CAB_AG_HERMITIAN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
    "a", "b", "t", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "w",
})

CAB_AG_CSS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
    "a", "b", "t1", "t2", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "w",
})

FIBER_AG_CSS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "fp_type", "q", "p", "m", "n", "k", "d", "pure",
    "a1", "b1", "a2", "b2", "t1", "t2", "mod_poly", "f1_coeffs", "f2_coeffs", "z_terms", "pts", "w",
})

MAX_EXT_FIELD_SIZE = 4096


def _require_int(val: Any, name: str) -> int:
    if not isinstance(val, int) or isinstance(val, bool):
        raise ValueError(f"{name}: expected int (not bool/float), got {type(val).__name__}")
    return int(val)


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name}: expected bool, got {type(val).__name__}")
    return bool(val)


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


def _fp_poly_mul_mod(a: list[int], b: list[int], mod_p: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    prod = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    prod[i + j] = (prod[i + j] + ai * bj) % p
    return _fp_poly_mod(prod, mod_p, p)


def _fp_poly_pow_mod(base: list[int], exp: int, mod_p: list[int], p: int) -> list[int]:
    res = [1]
    cur = _fp_poly_mod(base, mod_p, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _fp_poly_mul_mod(res, cur, mod_p, p)
        e >>= 1
        if e:
            cur = _fp_poly_mul_mod(cur, cur, mod_p, p)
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
    """Exact Rabin irreducibility test for a monic polynomial over F_p."""
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] != 1:
        return False
    if deg == 1:
        return True
    mp = list(mod_poly)
    x_poly = [0, 1]
    for r in _prime_factors(deg):
        xp = _fp_poly_pow_mod(x_poly, p ** (deg // r), mp, p)
        diff = list(xp)
        if len(diff) < 2:
            diff += [0] * (2 - len(diff))
        diff[1] = (diff[1] - 1) % p
        if len(_fp_poly_gcd(diff, mp, p)) != 1:
            return False
    xp_full = _fp_poly_pow_mod(x_poly, p ** deg, mp, p)
    return _fp_strip(xp_full, p) == [0, 1]


class ExactFiniteField:
    """Exact finite field F_{p^d} represented by base-p integer digits in [0, p^d)."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None) -> None:
        self.p = p
        if mod_poly is None:
            self.deg = 1
            self.mod_poly: tuple[int, ...] | None = None
            self.size = p
        else:
            self.deg = len(mod_poly) - 1
            self.mod_poly = mod_poly
            self.size = p ** self.deg
        self.order = self.size - 1

        if self.size > MAX_EXT_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds MAX_EXT_FIELD_SIZE={MAX_EXT_FIELD_SIZE}")

        if self.deg == 1:
            self._is_prime_field = True
            self._char2 = (p == 2)
            facs = _prime_factors(self.order)
            gen = 1
            for g in range(2, p):
                if all(pow(g, self.order // r, p) != 1 for r in facs):
                    gen = g
                    break
            self.exp_tbl = [0] * (2 * self.order + 2)
            self.log_tbl = [-1] * self.size
            cur = 1
            for e in range(self.order):
                self.exp_tbl[e] = cur
                self.exp_tbl[e + self.order] = cur
                self.log_tbl[cur] = e
                cur = (cur * gen) % p
        else:
            self._is_prime_field = False
            self._char2 = (p == 2)
            if not (mod_poly is not None):
                raise ValueError("invalid certificate invariant")
            self._to_vec: list[tuple[int, ...]] = []
            for x in range(self.size):
                v = []
                tmp = x
                for _ in range(self.deg):
                    v.append(tmp % p)
                    tmp //= p
                self._to_vec.append(tuple(v))
            self._pows_p = [p ** i for i in range(self.deg)]

            self.neg_tbl = [0] * self.size
            for x in range(self.size):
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
                if all(self._raw_pow(cand, self.order // r) != 1 for r in facs):
                    gen = cand
                    break
            if gen < 0:
                raise ValueError(f"No primitive element found for F_{self.size}")

            self.exp_tbl = [0] * (2 * self.order + 2)
            self.log_tbl = [-1] * self.size
            cur = 1
            for e in range(self.order):
                self.exp_tbl[e] = cur
                self.exp_tbl[e + self.order] = cur
                self.log_tbl[cur] = e
                cur = self._raw_mul(cur, gen)

    def _raw_mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        p = self.p
        deg = self.deg
        mp = self.mod_poly
        if not (mp is not None):
            raise ValueError("invalid certificate invariant")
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

    def add(self, a: int, b: int) -> int:
        if self._is_prime_field:
            s = a + b
            return s - self.p if s >= self.p else s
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

    def neg(self, a: int) -> int:
        if self._is_prime_field:
            return 0 if a == 0 else self.p - a
        return self.neg_tbl[a]

    def sub(self, a: int, b: int) -> int:
        if self._is_prime_field:
            d = a - b
            return d + self.p if d < 0 else d
        if self._char2:
            return a ^ b
        return self.add(a, self.neg_tbl[b])

    def mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Zero has no multiplicative inverse")
        return self.exp_tbl[self.order - self.log_tbl[a]]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.exp_tbl[(self.log_tbl[a] * (e % self.order)) % self.order]

    def eval_poly(self, coeffs: list[int], x: int) -> int:
        val = coeffs[-1]
        for i in range(len(coeffs) - 2, -1, -1):
            val = self.add(self.mul(val, x), coeffs[i])
        return val

    def trace_to_subfield(self, a: int, q: int, r: int) -> int:
        acc = 0
        cur = a
        for _ in range(r):
            acc = self.add(acc, cur)
            cur = self.pow(cur, q)
        return acc

    def rank(self, mat: list[list[int]]) -> int:
        if not mat:
            return 0
        nrows = len(mat)
        ncols = len(mat[0])
        A = [list(row) for row in mat]
        rk = 0
        for col in range(ncols):
            piv = -1
            for r in range(rk, nrows):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv == -1:
                continue
            if piv != rk:
                A[rk], A[piv] = A[piv], A[rk]
            inv_p = self.inv(A[rk][col])
            row_rk = A[rk]
            if inv_p != 1:
                for c in range(col, ncols):
                    if row_rk[c]:
                        row_rk[c] = self.mul(row_rk[c], inv_p)
            for r in range(rk + 1, nrows):
                fac = A[r][col]
                if fac != 0:
                    row_r = A[r]
                    row_r[col] = 0
                    for c in range(col + 1, ncols):
                        if row_rk[c]:
                            row_r[c] = self.sub(row_r[c], self.mul(fac, row_rk[c]))
            rk += 1
            if rk == nrows:
                break
        return rk


@functools.lru_cache(maxsize=64)
def _get_field(p: int, mod_poly: tuple[int, ...] | None) -> ExactFiniteField:
    return ExactFiniteField(p, mod_poly)


@functools.lru_cache(maxsize=64)
def _verify_trace_dual_basis_exists(
    p: int, mod_poly: tuple[int, ...] | None, q: int, r: int
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Explicitly construct and verify an F_q-basis B and trace-dual basis B* of F_{q^r}/F_q."""
    F = _get_field(p, mod_poly)
    if F.size != q ** r:
        raise ValueError(f"Field size {F.size} != q^r={q ** r}")
    alpha = F.exp_tbl[1]
    B = [F.pow(alpha, j) for j in range(r)]
    M = [[F.trace_to_subfield(F.mul(B[i], B[j]), q, r) for j in range(r)] for i in range(r)]
    for i in range(r):
        for j in range(r):
            if F.pow(M[i][j], q) != M[i][j]:
                raise ValueError("Internal trace Gram entry not in subfield F_q")
    aug = [list(M[i]) + [1 if j == i else 0 for j in range(r)] for i in range(r)]
    for col in range(r):
        piv = -1
        for row in range(col, r):
            if aug[row][col] != 0:
                piv = row
                break
        if piv == -1:
            raise ValueError(f"Trace Gram matrix singular for F_{F.size}/F_{q}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = F.inv(aug[col][col])
        for c in range(2 * r):
            if aug[col][c]:
                aug[col][c] = F.mul(aug[col][c], inv_p)
        for row in range(r):
            if row == col:
                continue
            fac = aug[row][col]
            if fac:
                for c in range(2 * r):
                    if aug[col][c]:
                        aug[row][c] = F.sub(aug[row][c], F.mul(fac, aug[col][c]))
    M_inv = [aug[i][r:] for i in range(r)]
    B_star: list[int] = []
    for i in range(r):
        acc = 0
        for j in range(r):
            if M_inv[i][j]:
                acc = F.add(acc, F.mul(M_inv[i][j], B[j]))
        B_star.append(acc)
    for i in range(r):
        for j in range(r):
            tr_val = F.trace_to_subfield(F.mul(B[i], B_star[j]), q, r)
            expected = 1 if i == j else 0
            if tr_val != expected:
                raise ValueError(f"Trace-dual basis check failed at ({i}, {j}): {tr_val} != {expected}")
    return tuple(B), tuple(B_star)


def _validate_mod_poly(raw: Any, p: int, deg: int, name: str) -> tuple[int, ...] | None:
    if deg == 1:
        if raw is not None:
            raise ValueError(f"{name}: mod_poly must be null for prime field (deg=1)")
        return None
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{name}: mod_poly must be list of length {deg + 1}")
    coeffs = []
    for idx, c in enumerate(raw):
        ci = _require_int(c, f"{name}[{idx}]")
        if not (0 <= ci < p):
            raise ValueError(f"{name}[{idx}]={ci} outside [0, {p})")
        coeffs.append(ci)
    if coeffs[-1] != 1:
        raise ValueError(f"{name}: mod_poly must be monic")
    mp = tuple(coeffs)
    if not _is_irreducible_fp(mp, p):
        raise ValueError(f"{name}: mod_poly {coeffs} is NOT irreducible over F_{p}")
    return mp


def _fq_poly_strip(poly: list[int]) -> list[int]:
    out = list(poly)
    while out and out[-1] == 0:
        out.pop()
    return out


def _fq_poly_add(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    la, lb = len(a), len(b)
    n = max(la, lb)
    out = [0] * n
    for i in range(n):
        va = a[i] if i < la else 0
        vb = b[i] if i < lb else 0
        out[i] = F.add(va, vb)
    return _fq_poly_strip(out)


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
        m_val = i % p
        if m_val == 0 or a[i] == 0:
            out.append(0)
        else:
            acc = 0
            cur = a[i]
            rem = m_val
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
    deriv = _fq_poly_deriv(F, c)
    return len(_fq_poly_gcd(F, c, deriv)) == 1


@functools.lru_cache(maxsize=256)
def _semigroup_data(gens: tuple[int, ...], limit: int) -> tuple[tuple[int, ...], tuple[bool, ...]]:
    in_h = [False] * (limit + 1)
    in_h[0] = True
    for g_val in gens:
        for v in range(g_val, limit + 1):
            if in_h[v - g_val]:
                in_h[v] = True
    H = tuple(v for v in range(limit + 1) if in_h[v])
    return H, tuple(in_h)


@functools.lru_cache(maxsize=4096)
def compute_feng_rao_order_bound(gens: tuple[int, ...], expected_g: int, t: int) -> tuple[int, int]:
    """Return exact (d_ORD(t), rho_{t-1}) for numerical semigroup H = <gens>."""
    if t < 1:
        raise ValueError(f"t must be >= 1, got {t}")
    lim = max(4 * expected_g + 20, t + 4 * expected_g + 24)
    H, in_h = _semigroup_data(gens, lim)
    while len(H) <= t or H[t] + 2 * expected_g > lim:
        lim *= 2
        H, in_h = _semigroup_data(gens, lim)

    gap_count = sum(1 for v in range(2 * expected_g + 1) if not in_h[v])
    if gap_count != expected_g:
        raise ValueError(
            f"Semigroup {gens} has {gap_count} gaps in [0, {2 * expected_g}], expected genus {expected_g}"
        )
    if any(not in_h[v] for v in range(2 * expected_g, min(lim + 1, 2 * expected_g + max(gens) + 1))):
        raise ValueError(f"Semigroup {gens} still has gaps >= 2*g={2 * expected_g}")

    rho_tm1 = H[t - 1]
    rho_t = H[t]
    cutoff = rho_t + 2 * expected_g
    best_nu = cutoff + 1
    for l in range(t, len(H)):
        m_val = H[l]
        if m_val > cutoff:
            break
        nu = 0
        for a_val in H:
            if a_val > m_val:
                break
            if in_h[m_val - a_val]:
                nu += 1
        if nu < best_nu:
            best_nu = nu
    return best_nu, rho_tm1


def _validate_header(
    rec: Any,
    expected_kind: str,
    expected_keys: frozenset[str],
    *,
    allow_embedded_id: bool = False,
) -> tuple[str, int, int, int, int, int, int, bool]:
    if not isinstance(rec, dict):
        raise ValueError(f"{expected_kind}: witness must be a JSON object")
    if rec.get("kind") != expected_kind:
        raise ValueError(f"Expected kind={expected_kind!r}, got {rec.get('kind')!r}")
    keys = set(rec.keys())
    if keys != expected_keys:
        raise ValueError(
            f"{expected_kind}: keys mismatch: missing={sorted(expected_keys - keys)}, extra={sorted(keys - expected_keys)}"
        )
    wid = rec["id"]
    if not isinstance(wid, str) or not (
        WITNESS_ID_RE.fullmatch(wid) or (allow_embedded_id and wid == "parent")
    ):
        raise ValueError(f"Invalid witness id: {wid!r}")

    q = _require_int(rec["q"], f"{wid}.q")
    p = _require_int(rec["p"], f"{wid}.p")
    m = _require_int(rec["m"], f"{wid}.m")
    n = _require_int(rec["n"], f"{wid}.n")
    k = _require_int(rec["k"], f"{wid}.k")
    d = _require_int(rec["d"], f"{wid}.d")
    pure = _require_bool(rec["pure"], f"{wid}.pure")

    if q not in TARGET_HORIZON_BY_Q:
        raise ValueError(f"{wid}: unsupported alphabet q={q}")
    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}, p={p}, m={m}")
    if n < 2 or not (0 <= k <= n):
        raise ValueError(f"{wid}: invalid code parameters n={n}, k={k}")
    d_s = _quantum_singleton(n, k)
    if not (2 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [2, d_S={d_s}]")
    if not pure:
        raise ValueError(f"{wid}: witnesses in w4_track4 must have pure=true")
    return wid, q, p, m, n, k, d, pure


def _ec_discriminant(F: ExactFiniteField, curve: tuple[int, int, int, int, int]) -> int:
    """Exact Weierstrass discriminant Delta in F (valid in all characteristics; exact Silverman b8)."""
    a1, a2, a3, a4, a6 = curve
    p = F.p
    add, sub, mul = F.add, F.sub, F.mul
    c2, c4, c8, c9, c27 = 2 % p, 4 % p, 8 % p, 9 % p, 27 % p
    b2 = add(mul(a1, a1), mul(c4, a2))
    b4 = add(mul(c2, a4), mul(a1, a3))
    b6 = add(mul(a3, a3), mul(c4, a6))
    # Silverman Ch. III §1: b8 = a1^2 a6 + 4 a2 a6 - a1 a3 a4 + a2 a3^2 - a4^2
    b8 = sub(
        add(add(mul(mul(a1, a1), a6), mul(c4, mul(a2, a6))), mul(a2, mul(a3, a3))),
        add(mul(a1, mul(a3, a4)), mul(a4, a4)),
    )
    t1 = mul(mul(b2, b2), b8)
    t2 = mul(c8, mul(b4, mul(b4, b4)))
    t3 = mul(c27, mul(b6, b6))
    t4 = mul(c9, mul(b2, mul(b4, b6)))
    return sub(t4, add(t1, add(t2, t3)))


def _ec_on_curve(F: ExactFiniteField, curve: tuple[int, int, int, int, int], pt: tuple[int, int]) -> bool:
    a1, a2, a3, a4, a6 = curve
    x, y = pt
    lhs = F.add(F.mul(y, y), F.add(F.mul(a1, F.mul(x, y)), F.mul(a3, y)))
    x2 = F.mul(x, x)
    rhs = F.add(F.add(F.mul(x2, x), F.mul(a2, x2)), F.add(F.mul(a4, x), a6))
    return lhs == rhs


def _ec_neg(
    F: ExactFiniteField,
    curve: tuple[int, int, int, int, int],
    P: tuple[int, int] | None,
) -> tuple[int, int] | None:
    if P is None:
        return None
    a1, _, a3, _, _ = curve
    x, y = P
    return (x, F.neg(F.add(y, F.add(F.mul(a1, x), a3))))


def _ec_add(
    F: ExactFiniteField,
    curve: tuple[int, int, int, int, int],
    P: tuple[int, int] | None,
    Q: tuple[int, int] | None,
) -> tuple[int, int] | None:
    if P is None:
        return Q
    if Q is None:
        return P
    a1, a2, a3, a4, _ = curve
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if F.add(F.add(y1, y2), F.add(F.mul(a1, x1), a3)) == 0:
            return None
        den = F.add(F.add(y1, y1), F.add(F.mul(a1, x1), a3))
        if den == 0:
            return None
        p = F.p
        x1_2 = F.mul(x1, x1)
        num = F.sub(
            F.add(F.add(F.mul(3 % p, x1_2), F.mul(2 % p, F.mul(a2, x1))), a4),
            F.mul(a1, y1),
        )
        lam = F.mul(num, F.inv(den))
    else:
        lam = F.mul(F.sub(y2, y1), F.inv(F.sub(x2, x1)))
    x3 = F.sub(F.sub(F.add(F.mul(lam, lam), F.mul(a1, lam)), a2), F.add(x1, x2))
    y3 = F.sub(F.sub(F.mul(lam, F.sub(x1, x3)), y1), F.add(F.mul(a1, x3), a3))
    return (x3, y3)


def _ec_mul(
    F: ExactFiniteField,
    curve: tuple[int, int, int, int, int],
    P: tuple[int, int] | None,
    k: int,
) -> tuple[int, int] | None:
    res: tuple[int, int] | None = None
    cur = P
    e = k
    while e > 0:
        if e & 1:
            res = _ec_add(F, curve, res, cur)
        cur = _ec_add(F, curve, cur, cur)
        e >>= 1
    return res


def _ec_eval_and_check_hermitian(
    F2: ExactFiniteField,
    q: int,
    curve: tuple[int, int, int, int, int],
    Q_pt: tuple[int, int] | None,
    pts: list[tuple[int, int]],
    w_vec: list[int],
    t: int,
    wid: str,
) -> None:
    """Evaluate exact L(t*O) or L((t-1)*O + Q_pt) basis, check rank == t and Hermitian SO."""
    n = len(pts)
    p = F2.p
    n_base = t if Q_pt is None else (t - 1)
    H_ev: list[list[int]] = []
    for idx in range(n_base):
        if idx == 0:
            H_ev.append([1] * n)
        elif idx % 2 == 1:
            pw = (idx + 1) // 2
            H_ev.append([F2.pow(pt[0], pw) for pt in pts])
        else:
            pw = (idx - 2) // 2
            H_ev.append([F2.mul(F2.pow(pt[0], pw), pt[1]) for pt in pts])

    if Q_pt is not None:
        a1, a2, a3, a4, _ = curve
        xQ, yQ = Q_pt
        neg_Q = _ec_neg(F2, curve, Q_pt)
        if not (neg_Q is not None):
            raise ValueError("invalid certificate invariant")
        _, y_negQ = neg_Q
        den_lim = F2.add(F2.add(yQ, yQ), F2.add(F2.mul(a1, xQ), a3))
        if den_lim == 0:
            raise ValueError(f"{wid}: degenerate denominator at Q_pt")
        xQ2 = F2.mul(xQ, xQ)
        num_lim = F2.sub(
            F2.add(F2.add(F2.mul(3 % p, xQ2), F2.mul(2 % p, F2.mul(a2, xQ))), a4),
            F2.mul(a1, y_negQ),
        )
        val_negQ = F2.neg(F2.mul(num_lim, F2.inv(den_lim)))
        row_q: list[int] = []
        for x, y in pts:
            if x == xQ:
                if (x, y) != neg_Q:
                    raise ValueError(f"{wid}: unexpected point with x == xQ")
                row_q.append(val_negQ)
            else:
                row_q.append(F2.mul(F2.sub(y, y_negQ), F2.inv(F2.sub(x, xQ))))
        H_ev.append(row_q)

    if F2.rank(H_ev) != t:
        raise ValueError(f"{wid}: evaluation matrix rank != t={t}")

    H_conj = [[F2.pow(val, q) for val in row] for row in H_ev]
    for a in range(t):
        ha = H_ev[a]
        wha = [F2.mul(w_vec[j], ha[j]) if ha[j] else 0 for j in range(n)]
        for b in range(a, t):
            hb_q = H_conj[b]
            acc = 0
            for j in range(n):
                if wha[j] and hb_q[j]:
                    acc = F2.add(acc, F2.mul(wha[j], hb_q[j]))
            if acc != 0:
                raise ValueError(f"{wid}: elliptic Hermitian orthogonality failed at ({a}, {b})")


def verify_elliptic_hermitian_mds(
    rec: Any, *, _allow_embedded_id: bool = False
) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "elliptic_hermitian_mds", ELLIPTIC_MDS_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    t = _require_int(rec["t"], f"{wid}.t")
    if t < 2 or 2 * t > n or k != n - 2 * t or d > t + 1:
        raise ValueError(f"{wid}: invalid elliptic MDS parameters (n={n}, k={k}, d={d}, t={t})")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field(p, mod_poly)
    Q = F2.size

    raw_curve = rec["curve"]
    if not isinstance(raw_curve, list) or len(raw_curve) != 5:
        raise ValueError(f"{wid}.curve: expected [a1, a2, a3, a4, a6]")
    curve = tuple(_require_int(v, f"{wid}.curve[{i}]") for i, v in enumerate(raw_curve))
    if any(not (0 <= v < Q) for v in curve):
        raise ValueError(f"{wid}.curve: coefficients outside [0, {Q - 1}]")
    if _ec_discriminant(F2, curve) == 0:
        raise ValueError(f"{wid}: elliptic curve is singular (Delta == 0)")

    def _parse_pt(raw: Any, name: str) -> tuple[int, int]:
        if not isinstance(raw, list) or len(raw) != 2:
            raise ValueError(f"{name}: expected [x, y]")
        x = _require_int(raw[0], f"{name}[0]")
        y = _require_int(raw[1], f"{name}[1]")
        if not (0 <= x < Q) or not (0 <= y < Q):
            raise ValueError(f"{name}: coordinates outside [0, {Q - 1}]")
        pt = (x, y)
        if not _ec_on_curve(F2, curve, pt):
            raise ValueError(f"{name}: point {pt} is not on curve")
        return pt

    Q_pt_raw = rec["Q_pt"]
    Q_pt: tuple[int, int] | None = None
    if Q_pt_raw is not None:
        Q_pt = _parse_pt(Q_pt_raw, f"{wid}.Q_pt")
        if _ec_neg(F2, curve, Q_pt) == Q_pt:
            raise ValueError(f"{wid}.Q_pt: 2-torsion Q_pt not supported for simple-pole basis")

    g_pt = _parse_pt(rec["g_pt"], f"{wid}.g_pt")
    raw_gens = rec["h_gens"]
    if not isinstance(raw_gens, list) or len(raw_gens) > 8:
        raise ValueError(f"{wid}.h_gens: expected list of <= 8 subgroup generators")
    h_gens = [_parse_pt(gp, f"{wid}.h_gens[{i}]") for i, gp in enumerate(raw_gens)]

    hasse_max = (q + 1) ** 2
    H_grp: set[tuple[int, int] | None] = {None}
    frontier: list[tuple[int, int] | None] = [None]
    while frontier:
        cur = frontier.pop()
        for gen in h_gens:
            nxt = _ec_add(F2, curve, cur, gen)
            if nxt not in H_grp:
                H_grp.add(nxt)
                if len(H_grp) > hasse_max:
                    raise ValueError(f"{wid}: subgroup exceeded Hasse bound {hasse_max}")
                frontier.append(nxt)

    tg = _ec_mul(F2, curve, g_pt, t)
    target = Q_pt
    diff_tg = _ec_add(F2, curve, tg, _ec_neg(F2, curve, target))
    if diff_tg in H_grp:
        raise ValueError(f"{wid}: coset obstruction failed (t*g - target lies in H)")

    pts_raw, w_raw = rec["pts"], rec["w"]
    if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: pts and w must have length {n}")
    neg_g = _ec_neg(F2, curve, g_pt)
    pts: list[tuple[int, int]] = []
    seen_pts: set[tuple[int, int]] = set()
    for i, pr in enumerate(pts_raw):
        pt = _parse_pt(pr, f"{wid}.pts[{i}]")
        if pt in seen_pts:
            raise ValueError(f"{wid}: duplicate point pts[{i}]={pt}")
        if Q_pt is not None and pt == Q_pt:
            raise ValueError(f"{wid}: evaluation point pts[{i}] equals pole Q_pt")
        if _ec_add(F2, curve, pt, neg_g) not in H_grp:
            raise ValueError(f"{wid}: point pts[{i}]={pt} does not lie in g + H")
        seen_pts.add(pt)
        pts.append(pt)

    w_vec: list[int] = []
    for i, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{i}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}: w[{i}]={wi} is not in F_{q}^*")
        w_vec.append(wi)

    _ec_eval_and_check_hermitian(F2, q, curve, Q_pt, pts, w_vec, t, wid)
    return {
        "id": wid, "kind": "elliptic_hermitian_mds",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "fq2_hermitian",
    }


def verify_elliptic_hermitian_ag(
    rec: Any, *, _allow_embedded_id: bool = False
) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "elliptic_hermitian_ag", ELLIPTIC_AG_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    t = _require_int(rec["t"], f"{wid}.t")
    # Genus-1 Riemann-Roch / Goppa dual bound: d(C^perp) >= deg(G) - (2g - 2) = t (for t >= 2)
    if t < 2 or 2 * t > n or k != n - 2 * t or d > t:
        raise ValueError(f"{wid}: invalid elliptic AG parameters (n={n}, k={k}, d={d}, t={t})")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field(p, mod_poly)
    Q = F2.size

    raw_curve = rec["curve"]
    if not isinstance(raw_curve, list) or len(raw_curve) != 5:
        raise ValueError(f"{wid}.curve: expected [a1, a2, a3, a4, a6]")
    curve = tuple(_require_int(v, f"{wid}.curve[{i}]") for i, v in enumerate(raw_curve))
    if any(not (0 <= v < Q) for v in curve):
        raise ValueError(f"{wid}.curve: coefficients outside [0, {Q - 1}]")
    if _ec_discriminant(F2, curve) == 0:
        raise ValueError(f"{wid}: elliptic curve is singular (Delta == 0)")

    def _parse_pt(raw: Any, name: str) -> tuple[int, int]:
        if not isinstance(raw, list) or len(raw) != 2:
            raise ValueError(f"{name}: expected [x, y]")
        x = _require_int(raw[0], f"{name}[0]")
        y = _require_int(raw[1], f"{name}[1]")
        if not (0 <= x < Q) or not (0 <= y < Q):
            raise ValueError(f"{name}: coordinates outside [0, {Q - 1}]")
        pt = (x, y)
        if not _ec_on_curve(F2, curve, pt):
            raise ValueError(f"{name}: point {pt} is not on curve")
        return pt

    Q_pt_raw = rec["Q_pt"]
    Q_pt: tuple[int, int] | None = None
    if Q_pt_raw is not None:
        Q_pt = _parse_pt(Q_pt_raw, f"{wid}.Q_pt")
        if _ec_neg(F2, curve, Q_pt) == Q_pt:
            raise ValueError(f"{wid}.Q_pt: 2-torsion Q_pt not supported for simple-pole basis")

    pts_raw, w_raw = rec["pts"], rec["w"]
    if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: pts and w must have length {n}")
    pts: list[tuple[int, int]] = []
    seen_pts: set[tuple[int, int]] = set()
    for i, pr in enumerate(pts_raw):
        pt = _parse_pt(pr, f"{wid}.pts[{i}]")
        if pt in seen_pts:
            raise ValueError(f"{wid}: duplicate point pts[{i}]={pt}")
        if Q_pt is not None and pt == Q_pt:
            raise ValueError(f"{wid}: evaluation point pts[{i}] equals pole Q_pt")
        seen_pts.add(pt)
        pts.append(pt)

    w_vec: list[int] = []
    for i, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{i}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}: w[{i}]={wi} is not in F_{q}^*")
        w_vec.append(wi)

    _ec_eval_and_check_hermitian(F2, q, curve, Q_pt, pts, w_vec, t, wid)
    return {
        "id": wid, "kind": "elliptic_hermitian_ag",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "fq2_hermitian",
    }


def verify_quantum_mds_grs_weighted(
    rec: Any, *, _allow_embedded_id: bool = False
) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "quantum_mds_grs_weighted", QMDS_GRS_WEIGHTED_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    r = _require_int(rec["r"], f"{wid}.r")
    if r < 1 or 2 * r > n or n > q * q + 1 or k != n - 2 * r or d > r + 1:
        raise ValueError(f"{wid}: invalid QMDS GRS parameters (q={q}, n={n}, k={k}, d={d}, r={r})")
    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    pts_raw, w_raw = rec["pts"], rec["w"]
    if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: pts and w must be lists of length {n}")

    seen_proj: set[tuple[int, int]] = set()
    cols: list[list[int]] = []
    for idx, pt in enumerate(pts_raw):
        if pt == "inf":
            xi, yi = 1, 0
        elif isinstance(pt, list) and len(pt) == 2:
            xi = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
            yi = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
            if not (0 <= xi < Q) or not (0 <= yi < Q) or (xi == 0 and yi == 0):
                raise ValueError(f"{wid}: invalid projective point pts[{idx}]={pt!r}")
        else:
            xi = _require_int(pt, f"{wid}.pts[{idx}]")
            if not (0 <= xi < Q):
                raise ValueError(f"{wid}: invalid affine point pts[{idx}]={xi}")
            yi = 1
        canon = (F2.mul(xi, F2.inv(yi)), 1) if yi != 0 else (1, 0)
        if canon in seen_proj:
            raise ValueError(f"{wid}: duplicate projective point at index {idx}: {canon}")
        seen_proj.add(canon)

        xp = [1] * r
        yp = [1] * r
        for a in range(1, r):
            xp[a] = F2.mul(xp[a - 1], xi)
            yp[a] = F2.mul(yp[a - 1], yi)
        cols.append([F2.mul(xp[a], yp[r - 1 - a]) for a in range(r)])

    w_vec: list[int] = []
    for idx, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}: w[{idx}]={wi} is not in F_{q}^*")
        w_vec.append(wi)

    H = [[cols[j][a] for j in range(n)] for a in range(r)]
    H_conj = [[F2.pow(val, q) for val in row] for row in H]
    for a in range(r):
        ha = H[a]
        wha = [F2.mul(w_vec[j], ha[j]) if ha[j] else 0 for j in range(n)]
        for b in range(a, r):
            hb_q = H_conj[b]
            acc = 0
            for j in range(n):
                if wha[j] and hb_q[j]:
                    acc = F2.add(acc, F2.mul(wha[j], hb_q[j]))
            if acc != 0:
                raise ValueError(f"{wid}: Hermitian GRS orthogonality failed at ({a}, {b})")

    return {
        "id": wid, "kind": "quantum_mds_grs_weighted",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "fq2_hermitian",
    }


def verify_pure_shorten(rec: Any) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "pure_shorten", PURE_SHORTEN_KEYS)
    steps = _require_int(rec["steps"], f"{wid}.steps")
    if steps < 1:
        raise ValueError(f"{wid}: pure_shorten requires steps >= 1")
    parent = rec["parent"]
    if not isinstance(parent, dict) or parent.get("kind") == "pure_shorten":
        raise ValueError(f"{wid}: pure_shorten parent must be a non-nested witness object")
    pres = _verify_witness_internal(parent, allow_embedded_id=True)
    if not pres["pure_certified"]:
        raise ValueError(f"{wid}: pure_shorten requires a pure-certified parent")
    if pres["q"] != q or pres["p"] != p or pres["m"] != m:
        raise ValueError(f"{wid}: parent alphabet q={pres['q']} != {q}")
    if steps >= pres["d"]:
        raise ValueError(f"{wid}: steps={steps} must be < parent.d={pres['d']}")
    if n != pres["n"] - steps or k != pres["k"] + steps or d > pres["d"] - steps:
        raise ValueError(
            f"{wid}: invalid shorten parameters ({n},{k},{d}) from ({pres['n']},{pres['k']},{pres['d']}) in {steps} steps"
        )
    fam = (
        "fq_linear_stabilizer"
        if pres["family_default"] in ("fq2_hermitian", "css", "fq_linear_stabilizer")
        else "additive_stabilizer"
    )
    return {
        "id": wid, "kind": "pure_shorten",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": fam,
    }


def verify_grs_css_expanded(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "grs_css_expanded", GRS_CSS_EXPANDED_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    r = _require_int(rec["r"], f"{wid}.r")
    N = _require_int(rec["N"], f"{wid}.N")
    K = _require_int(rec["K"], f"{wid}.K")
    t1 = _require_int(rec["t1"], f"{wid}.t1")
    t2 = _require_int(rec["t2"], f"{wid}.t2")
    include_infty = _require_bool(rec["include_infty"], f"{wid}.include_infty")

    if r < 2:
        raise ValueError(f"{wid}: expansion degree r={r} must be >= 2")
    if N < 2 or not (0 <= K <= N) or n != r * N or k != r * K:
        raise ValueError(f"{wid}: invalid expansion dimensions r={r}, N={N}, K={K}, n={n}, k={k}")
    if t1 < 1 or t2 < 1 or t1 + t2 > N or K != N - t1 - t2:
        raise ValueError(f"{wid}: invalid outer CSS dimensions t1={t1}, t2={t2}, N={N}, K={K}")

    d_bound = min(t1 + 1, t2 + 1)
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > GRS dual MDS bound {d_bound}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, m * r, f"{wid}.mod_poly")
    F = _get_field(p, mod_poly)
    _verify_trace_dual_basis_exists(p, mod_poly, q, r)

    fin_len = N - 1 if include_infty else N
    eval_raw = rec["eval_pts"]
    if not isinstance(eval_raw, list) or len(eval_raw) != fin_len:
        raise ValueError(f"{wid}: eval_pts must have length {fin_len}")
    eval_pts: list[int] = []
    seen_pts: set[int] = set()
    for idx, x_raw in enumerate(eval_raw):
        xi = _require_int(x_raw, f"{wid}.eval_pts[{idx}]")
        if not (0 <= xi < F.size) or xi in seen_pts:
            raise ValueError(f"{wid}.eval_pts[{idx}]={xi} invalid/duplicate")
        seen_pts.add(xi)
        eval_pts.append(xi)

    u_raw, v_raw = rec["u"], rec["v"]
    if not isinstance(u_raw, list) or len(u_raw) != N or not isinstance(v_raw, list) or len(v_raw) != N:
        raise ValueError(f"{wid}: u and v must have length {N}")
    u_vec: list[int] = []
    v_vec: list[int] = []
    for idx in range(N):
        ui = _require_int(u_raw[idx], f"{wid}.u[{idx}]")
        vi = _require_int(v_raw[idx], f"{wid}.v[{idx}]")
        if not (1 <= ui < F.size) or not (1 <= vi < F.size):
            raise ValueError(f"{wid}: u[{idx}]={ui}, v[{idx}]={vi} must be nonzero")
        u_vec.append(ui)
        v_vec.append(vi)

    uv_fin = [F.mul(u_vec[j], v_vec[j]) for j in range(fin_len)]
    max_deg = (t1 - 1) + (t2 - 1)
    cur_pows = [1] * fin_len
    pow_sums = [0] * (max_deg + 1)
    for e in range(max_deg + 1):
        acc = 0
        for j in range(fin_len):
            acc = F.add(acc, F.mul(uv_fin[j], cur_pows[j]))
        pow_sums[e] = acc
        if e < max_deg:
            cur_pows = [F.mul(cur_pows[j], eval_pts[j]) for j in range(fin_len)]

    uv_inf = F.mul(u_vec[fin_len], v_vec[fin_len]) if include_infty else 0
    for a_deg in range(t1):
        for b_deg in range(t2):
            val = pow_sums[a_deg + b_deg]
            if include_infty and a_deg == t1 - 1 and b_deg == t2 - 1:
                val = F.add(val, uv_inf)
            if val != 0:
                raise ValueError(f"{wid}: GRS CSS orthogonality failed at ({a_deg}, {b_deg})")

    return {
        "id": wid, "kind": "grs_css_expanded",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "css",
    }


def _validate_poly_coeffs(raw: Any, F: ExactFiniteField, expected_deg: int, name: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != expected_deg + 1:
        raise ValueError(f"{name}: expected polynomial of length {expected_deg + 1}")
    out = []
    for idx, c in enumerate(raw):
        ci = _require_int(c, f"{name}[{idx}]")
        if not (0 <= ci < F.size):
            raise ValueError(f"{name}[{idx}]={ci} outside [0, {F.size})")
        out.append(ci)
    if out[-1] == 0:
        raise ValueError(f"{name}: leading coefficient must be nonzero (exact degree {expected_deg})")
    return out


def _validate_additive_y_terms(raw: Any, F: ExactFiniteField, a: int, name: str) -> list[tuple[int, int]]:
    p = F.p
    if a < p:
        raise ValueError(f"{name}: a={a} must be >= p={p}")
    rem = a
    s = 0
    while rem % p == 0:
        rem //= p
        s += 1
    if rem != 1 or s < 1:
        raise ValueError(f"{name}: a={a} must be a positive power of p={p}")
    if not isinstance(raw, list) or not raw:
        raise ValueError(f"{name}: y_terms must be a non-empty list of [deg, coeff] pairs")
    seen_degs: set[int] = set()
    terms: list[tuple[int, int]] = []
    allowed_degs = {p ** j for j in range(s + 1)}
    for idx, pair in enumerate(raw):
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError(f"{name}[{idx}]: expected [deg, coeff]")
        deg_i = _require_int(pair[0], f"{name}[{idx}][0]")
        coef_i = _require_int(pair[1], f"{name}[{idx}][1]")
        if deg_i not in allowed_degs or deg_i in seen_degs:
            raise ValueError(f"{name}[{idx}]: invalid/duplicate additive degree {deg_i}")
        if not (1 <= coef_i < F.size):
            raise ValueError(f"{name}[{idx}]: coefficient {coef_i} must be in [1, {F.size})")
        seen_degs.add(deg_i)
        terms.append((deg_i, coef_i))
    if 1 not in seen_degs or a not in seen_degs:
        raise ValueError(f"{name}: additive y-polynomial must have nonzero c_0 (deg 1) and c_s (deg {a})")
    return terms


def _eval_additive(F: ExactFiniteField, terms: list[tuple[int, int]], y: int) -> int:
    acc = 0
    for deg_i, coef_i in terms:
        acc = F.add(acc, F.mul(coef_i, F.pow(y, deg_i)))
    return acc


def _validate_cab_equation_and_points(
    F: ExactFiniteField,
    eq_type: str,
    a: int,
    b: int,
    f_raw: Any,
    y_terms_raw: Any,
    h_raw: Any,
    pts_raw: Any,
    num_pts: int,
    wid: str,
) -> tuple[int, list[tuple[int, int]]]:
    if eq_type not in CAB_EQ_TYPES:
        raise ValueError(f"{wid}: unsupported eq_type {eq_type!r}")
    if a < 2 or b < 2 or math.gcd(a, b) != 1:
        raise ValueError(f"{wid}: C_{{a,b}} requires a>=2, b>=2, gcd(a,b)==1; got a={a}, b={b}")
    g = (a - 1) * (b - 1) // 2
    f_coeffs = _validate_poly_coeffs(f_raw, F, b, f"{wid}.f_coeffs")

    y_terms: list[tuple[int, int]] = []
    h_coeffs: list[int] = []

    if eq_type == "kummer":
        if y_terms_raw is not None or h_raw is not None:
            raise ValueError(f"{wid}: kummer requires y_terms=null and h_coeffs=null")
        if a % F.p == 0:
            raise ValueError(f"{wid}: kummer requires p={F.p} not dividing a={a}")
        if not _fq_is_squarefree(F, f_coeffs):
            raise ValueError(f"{wid}: kummer f(x) is NOT squarefree over F_{F.size}")
    elif eq_type == "additive":
        if h_raw is not None:
            raise ValueError(f"{wid}: additive requires h_coeffs=null")
        if b % F.p == 0:
            raise ValueError(f"{wid}: additive requires p={F.p} not dividing b={b}")
        y_terms = _validate_additive_y_terms(y_terms_raw, F, a, f"{wid}.y_terms")
    else:
        if y_terms_raw is not None:
            raise ValueError(f"{wid}: char2_hyperelliptic requires y_terms=null")
        if F.p != 2 or a != 2 or b % 2 != 1 or b < 3:
            raise ValueError(f"{wid}: char2_hyperelliptic requires p=2, a=2, odd b>=3")
        if not isinstance(h_raw, list) or not (1 <= len(h_raw) <= g + 1):
            raise ValueError(f"{wid}: h_coeffs must be non-empty list of length <= g+1={g + 1}")
        h_coeffs = []
        for idx, c in enumerate(h_raw):
            ci = _require_int(c, f"{wid}.h_coeffs[{idx}]")
            if not (0 <= ci < F.size):
                raise ValueError(f"{wid}.h_coeffs[{idx}]={ci} out of range")
            h_coeffs.append(ci)
        h_coeffs = _fq_poly_strip(h_coeffs)
        if not h_coeffs:
            raise ValueError(f"{wid}: char2_hyperelliptic h(x) must be nonzero")
        hp = _fq_poly_deriv(F, h_coeffs)
        fp = _fq_poly_deriv(F, f_coeffs)
        disc_poly = _fq_poly_add(
            F,
            _fq_poly_mul(F, _fq_poly_mul(F, hp, hp), f_coeffs),
            _fq_poly_mul(F, fp, fp),
        )
        if len(_fq_poly_gcd(F, h_coeffs, disc_poly)) != 1:
            raise ValueError(f"{wid}: char2_hyperelliptic curve is SINGULAR")

    if not isinstance(pts_raw, list) or len(pts_raw) != num_pts:
        raise ValueError(f"{wid}: pts must be a list of length {num_pts}")
    pts: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 2:
            raise ValueError(f"{wid}.pts[{idx}]: expected [x, y]")
        x = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
        y = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
        if not (0 <= x < F.size and 0 <= y < F.size):
            raise ValueError(f"{wid}.pts[{idx}]: coordinate out of [0, {F.size})")
        if (x, y) in seen:
            raise ValueError(f"{wid}.pts[{idx}]: duplicate point {(x, y)}")
        seen.add((x, y))
        rhs = F.eval_poly(f_coeffs, x)
        if eq_type == "kummer":
            lhs = F.pow(y, a)
        elif eq_type == "additive":
            lhs = _eval_additive(F, y_terms, y)
        else:
            hx = F.eval_poly(h_coeffs, x)
            lhs = F.add(F.mul(y, y), F.mul(hx, y))
        if lhs != rhs:
            raise ValueError(f"{wid}.pts[{idx}]={(x, y)} NOT on curve ({lhs} != {rhs})")
        pts.append((x, y))
    return g, pts


def _cab_monomials(a: int, b: int, max_pole: int) -> list[tuple[int, int, int]]:
    mons: list[tuple[int, int, int]] = []
    for j in range(a):
        bj = b * j
        if bj > max_pole:
            break
        max_i = (max_pole - bj) // a
        for i in range(max_i + 1):
            mons.append((a * i + bj, i, j))
    mons.sort()
    return mons


def _fiber_monomials(p_x: int, p_y: int, p_z: int, a1: int, a2: int, max_pole: int) -> list[tuple[int, int, int, int]]:
    mons: list[tuple[int, int, int, int]] = []
    for j in range(a1):
        pj = p_y * j
        if pj > max_pole:
            break
        for l in range(a2):
            pjl = pj + p_z * l
            if pjl > max_pole:
                break
            max_i = (max_pole - pjl) // p_x
            for i in range(max_i + 1):
                mons.append((p_x * i + pjl, i, j, l))
    mons.sort()
    return mons


def _verify_css_orthogonality(
    F: ExactFiniteField,
    eval_fn_rows: list[list[int]],
    t1: int,
    t2: int,
    w_vec: list[int],
    num_pts: int,
    wid: str,
    full_basis_rows: list[list[int]] | None = None,
) -> None:
    if full_basis_rows is not None:
        all_zero = True
        for row in full_basis_rows:
            acc = 0
            for j in range(num_pts):
                rj = row[j]
                if rj:
                    acc = F.add(acc, F.mul(w_vec[j], rj))
            if acc != 0:
                all_zero = False
                break
        if all_zero:
            return

    H1 = eval_fn_rows[:t1]
    H2 = eval_fn_rows[:t2]
    for r in range(t1):
        hr = H1[r]
        whr = [F.mul(w_vec[j], hr[j]) if hr[j] else 0 for j in range(num_pts)]
        for s in range(t2):
            hs = H2[s]
            acc = 0
            for j in range(num_pts):
                if whr[j] and hs[j]:
                    acc = F.add(acc, F.mul(whr[j], hs[j]))
            if acc != 0:
                raise ValueError(f"{wid}: CSS Euclidean orthogonality failed at ({r}, {s})")


def verify_cab_ag_hermitian(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "cab_ag_hermitian", CAB_AG_HERMITIAN_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    eq_type = rec["eq_type"]
    a = _require_int(rec["a"], f"{wid}.a")
    b = _require_int(rec["b"], f"{wid}.b")
    t = _require_int(rec["t"], f"{wid}.t")
    if t < 1 or 2 * t > n or k != n - 2 * t:
        raise ValueError(f"{wid}: invalid Hermitian parameters t={t}, n={n}, k={k}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field(p, mod_poly)
    g, pts = _validate_cab_equation_and_points(
        F2, eq_type, a, b, rec["f_coeffs"], rec["y_terms"], rec["h_coeffs"], rec["pts"], n, wid
    )

    w_raw = rec["w"]
    if not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: w must have length {n}")
    w_vec: list[int] = []
    for idx, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
        if not (1 <= wi < F2.size) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}.w[{idx}]={wi} is NOT in F_{q}^*")
        w_vec.append(wi)

    d_ord, rho_tm1 = compute_feng_rao_order_bound((a, b), g, t)
    if d > d_ord:
        raise ValueError(f"{wid}: claimed d={d} > Feng-Rao Hermitian order bound {d_ord}")

    mons = _cab_monomials(a, b, rho_tm1)
    if len(mons) != t:
        raise ValueError(f"{wid}: monomial count {len(mons)} != t={t}")

    H = [
        [F2.mul(F2.pow(x, i), F2.pow(y, j_exp)) for (x, y) in pts]
        for (_, i, j_exp) in mons
    ]
    if rho_tm1 >= n and F2.rank(H) != t:
        raise ValueError(f"{wid}: rank(H) != t={t}")

    H_conj = [[F2.pow(val, q) for val in row] for row in H]
    for r_idx in range(t):
        hr = H[r_idx]
        whr = [F2.mul(w_vec[j], hr[j]) if hr[j] else 0 for j in range(n)]
        for s_idx in range(r_idx, t):
            hs_q = H_conj[s_idx]
            acc = 0
            for j in range(n):
                if whr[j] and hs_q[j]:
                    acc = F2.add(acc, F2.mul(whr[j], hs_q[j]))
            if acc != 0:
                raise ValueError(f"{wid}: weighted Hermitian orthogonality failed at ({r_idx}, {s_idx})")

    return {
        "id": wid, "kind": "cab_ag_hermitian",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "fq2_hermitian",
    }


def verify_cab_ag_css(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "cab_ag_css", CAB_AG_CSS_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    a = _require_int(rec["a"], f"{wid}.a")
    b = _require_int(rec["b"], f"{wid}.b")
    t1 = _require_int(rec["t1"], f"{wid}.t1")
    t2 = _require_int(rec["t2"], f"{wid}.t2")
    if t1 < 1 or t2 < 1 or t1 + t2 > n or k != n - t1 - t2:
        raise ValueError(f"{wid}: invalid CSS dimensions t1={t1}, t2={t2}, n={n}, k={k}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, m, f"{wid}.mod_poly")
    F = _get_field(p, mod_poly)
    g, pts = _validate_cab_equation_and_points(
        F, rec["eq_type"], a, b, rec["f_coeffs"], rec["y_terms"], rec["h_coeffs"], rec["pts"], n, wid
    )

    w_raw = rec["w"]
    if not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: w must have length {n}")
    w_vec: list[int] = []
    for idx, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
        if not (1 <= wi < F.size):
            raise ValueError(f"{wid}.w[{idx}]={wi} must be nonzero in [1, {F.size})")
        w_vec.append(wi)

    d1_ord, rho1 = compute_feng_rao_order_bound((a, b), g, t1)
    d2_ord, rho2 = compute_feng_rao_order_bound((a, b), g, t2)
    d_bound = min(d1_ord, d2_ord)
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > Feng-Rao CSS order bound {d_bound}")

    max_pole = rho1 + rho2
    mons_full = _cab_monomials(a, b, max_pole)
    if len(mons_full) < max(t1, t2) or mons_full[t1 - 1][0] != rho1 or mons_full[t2 - 1][0] != rho2:
        raise ValueError(f"{wid}: internal monomial pole-order alignment mismatch")

    max_i = max(mi for _, mi, _ in mons_full)
    x_pows = [[1] * n for _ in range(max_i + 1)]
    for i in range(1, max_i + 1):
        prev = x_pows[i - 1]
        x_pows[i] = [F.mul(prev[j], pts[j][0]) for j in range(n)]
    y_pows = [[1] * n for _ in range(a)]
    for j_exp in range(1, a):
        prev = y_pows[j_exp - 1]
        y_pows[j_exp] = [F.mul(prev[j], pts[j][1]) for j in range(n)]

    full_rows = [
        [F.mul(x_pows[i][idx], y_pows[j_exp][idx]) for idx in range(n)]
        for (_, i, j_exp) in mons_full
    ]

    if rho1 >= n and F.rank(full_rows[:t1]) != t1:
        raise ValueError(f"{wid}: rank(H_1) != t1={t1}")
    if rho2 >= n and F.rank(full_rows[:t2]) != t2:
        raise ValueError(f"{wid}: rank(H_2) != t2={t2}")

    _verify_css_orthogonality(F, full_rows, t1, t2, w_vec, n, wid, full_basis_rows=full_rows)
    return {
        "id": wid, "kind": "cab_ag_css",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "css",
    }


def _char2_herm_as_basis_rows(
    F: ExactFiniteField,
    pts: list[tuple[int, int, int]],
    d3: int,
    max_pole: int,
) -> list[list[int]]:
    """Evaluate exact L(max_pole * P_infty) basis for y^4 + y = x^5, z^2 + z = d3*x^3 + d0 in char 2.

    Semigroup H(P_infty) = <8, 10, 12, 14, 19, 21, 23> (genus g = 13):
      - v(x) = -8, v(y) = -10, v(z) = -12
      - w      = x*z + d3^{1/2}*y^2                       (v = -14)
      - eta19  = d3^{1/4}*y*z + d3^{1/2}*x*w              (v = -19)
      - eta21  = y*w + d3^{1/4}*x^3                       (v = -21)
      - eta23  = w*z + d3^{3/4}*x^2*y                     (v = -23)
    Every pole order in H(P_infty) is realized uniquely by a monomial product of these 7 functions
    (using canonical minimal representation).
    """
    n = len(pts)
    deg = F.deg
    sqrt_e = 1 << (deg - 1)
    d3_1_2 = F.pow(d3, sqrt_e)
    d3_1_4 = F.pow(d3_1_2, sqrt_e)
    d3_3_4 = F.mul(d3_1_2, d3_1_4)
    if F.mul(d3_1_2, d3_1_2) != d3 or F.mul(d3_1_4, d3_1_4) != d3_1_2:
        raise ValueError("Internal char-2 root check failed for char2_herm_as")

    xs = [pt[0] for pt in pts]
    ys = [pt[1] for pt in pts]
    zs = [pt[2] for pt in pts]
    ws = [F.add(F.mul(xs[i], zs[i]), F.mul(d3_1_2, F.mul(ys[i], ys[i]))) for i in range(n)]
    e19 = [
        F.add(F.mul(d3_1_4, F.mul(ys[i], zs[i])), F.mul(d3_1_2, F.mul(xs[i], ws[i])))
        for i in range(n)
    ]
    e21 = [
        F.add(F.mul(ys[i], ws[i]), F.mul(d3_1_4, F.pow(xs[i], 3)))
        for i in range(n)
    ]
    e23 = [
        F.add(F.mul(ws[i], zs[i]), F.mul(d3_3_4, F.mul(F.mul(xs[i], xs[i]), ys[i])))
        for i in range(n)
    ]

    # Canonical DP: build one exact function vector per pole order v in H(P_infty) <= max_pole
    gen_poles = (8, 10, 12, 14, 19, 21, 23)
    gen_vecs = (xs, ys, zs, ws, e19, e21, e23)
    by_pole: dict[int, list[int]] = {0: [1] * n}
    for v in range(1, max_pole + 1):
        for gp, gv in zip(gen_poles, gen_vecs):
            prev = v - gp
            if prev in by_pole:
                pv = by_pole[prev]
                by_pole[v] = [F.mul(pv[i], gv[i]) for i in range(n)]
                break
    return [by_pole[v] for v in sorted(by_pole.keys())]


def verify_fiber_ag_css(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "fiber_ag_css", FIBER_AG_CSS_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    fp_type = rec["fp_type"]
    if fp_type not in FIBER_TYPES:
        raise ValueError(f"{wid}: unsupported fp_type {fp_type!r}")
    a1 = _require_int(rec["a1"], f"{wid}.a1")
    b1 = _require_int(rec["b1"], f"{wid}.b1")
    a2 = _require_int(rec["a2"], f"{wid}.a2")
    b2 = _require_int(rec["b2"], f"{wid}.b2")
    t1 = _require_int(rec["t1"], f"{wid}.t1")
    t2 = _require_int(rec["t2"], f"{wid}.t2")
    if t1 < 1 or t2 < 1 or t1 + t2 > n or k != n - t1 - t2:
        raise ValueError(f"{wid}: invalid fiber CSS dimensions t1={t1}, t2={t2}, n={n}, k={k}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, m, f"{wid}.mod_poly")
    F = _get_field(p, mod_poly)

    if a1 < 2 or a2 < 2 or b1 < 2 or b2 < 2:
        raise ValueError(f"{wid}: require a1, a2, b1, b2 >= 2")
    f1_coeffs = _validate_poly_coeffs(rec["f1_coeffs"], F, b1, f"{wid}.f1_coeffs")
    f2_coeffs = _validate_poly_coeffs(rec["f2_coeffs"], F, b2, f"{wid}.f2_coeffs")

    z_terms: list[tuple[int, int]] = []
    alpha_bi_as = 0
    gens: tuple[int, ...] = ()

    if fp_type == "kummer_kummer":
        if rec["z_terms"] is not None:
            raise ValueError(f"{wid}: kummer_kummer requires z_terms=null")
        if math.gcd(a1, a2) != 1 or a1 % p == 0 or a2 % p == 0:
            raise ValueError(f"{wid}: kummer_kummer requires gcd(a1,a2)==1 and p not dividing a1*a2")
        if math.gcd(a1, b1) != 1 or math.gcd(a2, b2) != 1:
            raise ValueError(f"{wid}: kummer_kummer requires gcd(a1,b1)==1 and gcd(a2,b2)==1")
        if not _fq_is_squarefree(F, f1_coeffs) or not _fq_is_squarefree(F, f2_coeffs):
            raise ValueError(f"{wid}: kummer_kummer requires both f1, f2 squarefree")
        if len(_fq_poly_gcd(F, f1_coeffs, f2_coeffs)) != 1:
            raise ValueError(f"{wid}: kummer_kummer requires gcd(f1, f2) == 1")
        g = (a2 * (a1 - 1) * (b1 - 1) + (a2 - 1) * (a1 * b2 - 1)) // 2
        gens = (a1 * a2, b1 * a2, a1 * b2)
    elif fp_type == "kummer_additive":
        if a1 % p == 0 or math.gcd(a1, b1) != 1 or b2 % p == 0:
            raise ValueError(f"{wid}: kummer_additive parameter divisibility violated")
        if not _fq_is_squarefree(F, f1_coeffs):
            raise ValueError(f"{wid}: kummer_additive requires f1 squarefree")
        z_terms = _validate_additive_y_terms(rec["z_terms"], F, a2, f"{wid}.z_terms")
        if math.gcd(a1, a2) != 1:
            raise ValueError(f"{wid}: kummer_additive requires gcd(a1, a2) == 1")
        g = (a2 * (a1 - 1) * (b1 - 1) + (a2 - 1) * (a1 * b2 - 1)) // 2
        gens = (a1 * a2, b1 * a2, a1 * b2)
    elif fp_type == "char2_bi_as":
        if rec["z_terms"] is not None:
            raise ValueError(f"{wid}: char2_bi_as requires z_terms=null")
        if p != 2 or a1 != 2 or a2 != 2 or b1 != 3 or b2 < 5 or b2 % 2 != 1:
            raise ValueError(f"{wid}: char2_bi_as requires p=2, a1=a2=2, b1=3, odd b2>=5")
        if f1_coeffs[2] != 0:
            raise ValueError(f"{wid}: char2_bi_as requires f1 even coeff c_2 == 0")
        for deg_even in range(2, b2, 2):
            if f2_coeffs[deg_even] != 0:
                raise ValueError(f"{wid}: char2_bi_as requires f2 even coeff c_{deg_even} == 0")
        g = b2
        gens = (4, 6, 2 * b2 - 3)
        ratio = F.mul(f2_coeffs[b2], F.inv(f1_coeffs[3]))
        alpha_bi_as = F.pow(ratio, 1 << (m - 1))
        if F.mul(alpha_bi_as, alpha_bi_as) != ratio:
            raise ValueError(f"{wid}: internal char-2 sqrt check failed")
    else:  # char2_herm_as: y^4 + y = x^5, z^2 + z = d3*x^3 + d0 over F_{2^m}
        if rec["z_terms"] is not None:
            raise ValueError(f"{wid}: char2_herm_as requires z_terms=null")
        if p != 2 or a1 != 4 or b1 != 5 or a2 != 2 or b2 != 3:
            raise ValueError(f"{wid}: char2_herm_as requires p=2, a1=4, b1=5, a2=2, b2=3")
        if f1_coeffs != [0, 0, 0, 0, 0, 1]:
            raise ValueError(f"{wid}: char2_herm_as requires f1(x) == x^5")
        if f2_coeffs[1] != 0 or f2_coeffs[2] != 0 or f2_coeffs[3] == 0:
            raise ValueError(f"{wid}: char2_herm_as requires f2(x) == d3*x^3 + d0 with d3 != 0")
        g = 13
        gens = (8, 10, 12, 14, 19, 21, 23)

    pts_raw, w_raw = rec["pts"], rec["w"]
    if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: pts and w must have length {n}")

    pts: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 3:
            raise ValueError(f"{wid}.pts[{idx}]: expected [x, y, z]")
        x = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
        y = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
        z = _require_int(pt[2], f"{wid}.pts[{idx}][2]")
        if not (0 <= x < F.size and 0 <= y < F.size and 0 <= z < F.size):
            raise ValueError(f"{wid}.pts[{idx}]: coordinate out of range")
        if (x, y, z) in seen:
            raise ValueError(f"{wid}.pts[{idx}]: duplicate point {(x, y, z)}")
        seen.add((x, y, z))
        rhs1 = F.eval_poly(f1_coeffs, x)
        rhs2 = F.eval_poly(f2_coeffs, x)
        if fp_type == "kummer_kummer":
            if F.pow(y, a1) != rhs1 or F.pow(z, a2) != rhs2:
                raise ValueError(f"{wid}.pts[{idx}]={(x, y, z)} NOT on kummer_kummer curve")
        elif fp_type == "kummer_additive":
            if F.pow(y, a1) != rhs1 or _eval_additive(F, z_terms, z) != rhs2:
                raise ValueError(f"{wid}.pts[{idx}]={(x, y, z)} NOT on kummer_additive curve")
        elif fp_type == "char2_bi_as":
            if F.add(F.mul(y, y), y) != rhs1 or F.add(F.mul(z, z), z) != rhs2:
                raise ValueError(f"{wid}.pts[{idx}]={(x, y, z)} NOT on char2_bi_as curve")
        else:
            if F.add(F.pow(y, 4), y) != rhs1 or F.add(F.mul(z, z), z) != rhs2:
                raise ValueError(f"{wid}.pts[{idx}]={(x, y, z)} NOT on char2_herm_as curve")
        pts.append((x, y, z))

    w_vec: list[int] = []
    for idx, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
        if not (1 <= wi < F.size):
            raise ValueError(f"{wid}.w[{idx}]={wi} must be nonzero in [1, {F.size})")
        w_vec.append(wi)

    d1_ord, rho1 = compute_feng_rao_order_bound(gens, g, t1)
    d2_ord, rho2 = compute_feng_rao_order_bound(gens, g, t2)
    d_bound = min(d1_ord, d2_ord)
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > Feng-Rao CSS order bound {d_bound}")

    max_pole = rho1 + rho2
    if fp_type == "char2_herm_as":
        full_rows = _char2_herm_as_basis_rows(F, pts, f2_coeffs[3], max_pole)
        H_sem, _ = _semigroup_data(gens, max_pole)
        if len(full_rows) < max(t1, t2) or len(full_rows) != len(H_sem) or H_sem[t1 - 1] != rho1 or H_sem[t2 - 1] != rho2:
            raise ValueError(f"{wid}: internal char2_herm_as basis pole-order alignment mismatch")
    else:
        p_x, p_y, p_z = gens
        mons_full = _fiber_monomials(p_x, p_y, p_z, a1, a2, max_pole)
        if len(mons_full) < max(t1, t2) or mons_full[t1 - 1][0] != rho1 or mons_full[t2 - 1][0] != rho2:
            raise ValueError(f"{wid}: internal fiber monomial pole-order alignment mismatch")

        if fp_type == "char2_bi_as":
            shift_exp = (b2 - 3) // 2
            z_eff = [F.add(z, F.mul(alpha_bi_as, F.mul(y, F.pow(x, shift_exp)))) for (x, y, z) in pts]
        else:
            z_eff = [z for (_, _, z) in pts]

        max_i = max(mi for _, mi, _, _ in mons_full)
        x_pows = [[1] * n for _ in range(max_i + 1)]
        for i in range(1, max_i + 1):
            prev = x_pows[i - 1]
            x_pows[i] = [F.mul(prev[idx], pts[idx][0]) for idx in range(n)]
        y_pows = [[1] * n for _ in range(a1)]
        for j_exp in range(1, a1):
            prev = y_pows[j_exp - 1]
            y_pows[j_exp] = [F.mul(prev[idx], pts[idx][1]) for idx in range(n)]
        z_pows = [[1] * n for _ in range(a2)]
        for l_exp in range(1, a2):
            prev = z_pows[l_exp - 1]
            z_pows[l_exp] = [F.mul(prev[idx], z_eff[idx]) for idx in range(n)]

        full_rows = [
            [F.mul(F.mul(x_pows[i][idx], y_pows[j_exp][idx]), z_pows[l_exp][idx]) for idx in range(n)]
            for (_, i, j_exp, l_exp) in mons_full
        ]

    if rho1 >= n and F.rank(full_rows[:t1]) != t1:
        raise ValueError(f"{wid}: rank(H_1) != t1={t1}")
    if rho2 >= n and F.rank(full_rows[:t2]) != t2:
        raise ValueError(f"{wid}: rank(H_2) != t2={t2}")

    _verify_css_orthogonality(F, full_rows, t1, t2, w_vec, n, wid, full_basis_rows=full_rows)
    return {
        "id": wid, "kind": "fiber_ag_css",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "css",
    }


def _verify_witness_internal(rec: Any, *, allow_embedded_id: bool = False) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError(f"Witness must be a JSON object, got {type(rec).__name__}")
    kind = rec.get("kind")
    if kind == "elliptic_hermitian_mds":
        return verify_elliptic_hermitian_mds(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "elliptic_hermitian_ag":
        return verify_elliptic_hermitian_ag(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "quantum_mds_grs_weighted":
        return verify_quantum_mds_grs_weighted(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "pure_shorten":
        if allow_embedded_id:
            raise ValueError("Nested pure_shorten is not allowed")
        return verify_pure_shorten(rec)
    if kind == "grs_css_expanded":
        return verify_grs_css_expanded(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "cab_ag_hermitian":
        return verify_cab_ag_hermitian(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "cab_ag_css":
        return verify_cab_ag_css(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "fiber_ag_css":
        return verify_fiber_ag_css(rec, _allow_embedded_id=allow_embedded_id)
    raise ValueError(f"Unsupported w4_track4 witness kind: {kind!r}")


def verify_witness_record(rec: Any) -> dict[str, Any]:
    """Independently verify any single w4_track4 witness record fail-closed."""
    return _verify_witness_internal(rec, allow_embedded_id=False)
