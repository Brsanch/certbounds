"""Exact stabilizer construction checks for w3 track4."""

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

FIBER_TYPES: frozenset[str] = frozenset({
    "kummer_kummer",
    "kummer_additive",
    "char2_bi_as",
})

WITNESS_ID_RE = re.compile(r"^[a-z0-9]{1,8}-[0-9]{4,}$")

CAB_AG_HERMITIAN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
    "a", "b", "t", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "w",
})

CAB_AG_CSS_EXPANDED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "eq_type", "q", "p", "m", "r", "N", "K", "n", "k", "d", "pure",
    "a", "b", "t1", "t2", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "w",
})

FIBER_AG_CSS_EXPANDED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "fp_type", "q", "p", "m", "r", "N", "K", "n", "k", "d", "pure",
    "a1", "b1", "a2", "b2", "t1", "t2", "mod_poly", "f1_coeffs", "f2_coeffs", "z_terms", "pts", "w",
})

GRS_CSS_EXPANDED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "r", "N", "K", "n", "k", "d", "pure",
    "t1", "t2", "mod_poly", "eval_pts", "include_infty", "u", "v",
})

SUZUKI_AG_CSS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "r", "q0", "N", "K", "n", "k", "d", "pure",
    "t1", "t2", "mod_poly", "pts", "w",
})

MAX_AG_FIELD_SIZE = 4096


def _require_int(val: Any, name: str) -> int:
    if not isinstance(val, int) or isinstance(val, bool):
        raise ValueError(f"{name}: expected int (not bool/float), got {type(val).__name__}")
    return val


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name}: expected bool, got {type(val).__name__}")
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

        if self.size > MAX_AG_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds MAX_AG_FIELD_SIZE={MAX_AG_FIELD_SIZE}")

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
        return self.exp_tbl[(self.log_tbl[a] * e) % self.order]

    def eval_poly(self, coeffs: list[int], x: int) -> int:
        val = coeffs[-1]
        for i in range(len(coeffs) - 2, -1, -1):
            val = self.add(self.mul(val, x), coeffs[i])
        return val

    def trace_to_subfield(self, a: int, q: int, r: int) -> int:
        """Compute Tr_{F_{q^r}/F_q}(a) = sum_{j=0}^{r-1} a^{q^j} inside F_{q^r}."""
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
def _verify_trace_dual_basis_exists(p: int, mod_poly: tuple[int, ...] | None, q: int, r: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Explicitly construct and verify an F_q-basis B and trace-dual basis B* of F_{q^r}/F_q."""
    F = _get_field(p, mod_poly)
    if F.size != q ** r:
        raise ValueError(f"Field size {F.size} != q^r={q ** r}")
    # Primitive element alpha of F_{q^r}: {1, alpha, ..., alpha^{r-1}} is an F_q-basis!
    alpha = F.exp_tbl[1]
    B = [F.pow(alpha, j) for j in range(r)]
    # Build r x r trace Gram matrix M[i][j] = Tr_{F_{q^r}/F_q}(B[i] * B[j]) in F_q <= F_{q^r}
    M = [[F.trace_to_subfield(F.mul(B[i], B[j]), q, r) for j in range(r)] for i in range(r)]
    for i in range(r):
        for j in range(r):
            if F.pow(M[i][j], q) != M[i][j]:
                raise ValueError("Internal trace Gram entry not in subfield F_q")
    # Invert M over F_q (inside F) via Gauss-Jordan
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
    # Explicit dual verification: Tr(B[i] * B_star[j]) == delta_{ij}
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
) -> tuple[str, int, int, int, int, int, int, bool]:
    if not isinstance(rec, dict):
        raise ValueError(f"{expected_kind}: witness must be a JSON object")
    if rec.get("kind") != expected_kind:
        raise ValueError(f"Expected kind={expected_kind!r}, got {rec.get('kind')!r}")
    if set(rec.keys()) != expected_keys:
        raise ValueError(
            f"{expected_kind}: keys mismatch: got {sorted(rec.keys())}, expected {sorted(expected_keys)}"
        )
    wid = rec["id"]
    if not isinstance(wid, str) or not WITNESS_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid witness id: {wid!r}")

    q = _require_int(rec["q"], f"{wid}.q")
    p = _require_int(rec["p"], f"{wid}.p")
    m = _require_int(rec["m"], f"{wid}.m")
    n = _require_int(rec["n"], f"{wid}.n")
    k = _require_int(rec["k"], f"{wid}.k")
    d = _require_int(rec["d"], f"{wid}.d")
    pure = _require_bool(rec["pure"], f"{wid}.pure")

    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}, p={p}, m={m}")
    if n < 2 or not (0 <= k <= n):
        raise ValueError(f"{wid}: invalid code parameters n={n}, k={k}")
    d_s = _quantum_singleton(n, k)
    if not (2 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [2, d_S={d_s}]")
    if not pure:
        raise ValueError(f"{wid}: AG witnesses in w3_track4 must have pure=true")
    return wid, q, p, m, n, k, d, pure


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
    else:  # char2_hyperelliptic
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


def _verify_css_orthogonality_fast_or_full(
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


def verify_cab_ag_hermitian(rec: Any) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "cab_ag_hermitian", CAB_AG_HERMITIAN_KEYS)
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
        "id": wid, "kind": "cab_ag_hermitian", "q": q, "p": p, "m": m,
        "n": n, "k": k, "d": d, "pure": pure,
        "pure_certified": True, "family_default": "fq2_hermitian",
    }


def verify_cab_ag_css_expanded(rec: Any) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "cab_ag_css_expanded", CAB_AG_CSS_EXPANDED_KEYS)
    r = _require_int(rec["r"], f"{wid}.r")
    N = _require_int(rec["N"], f"{wid}.N")
    K = _require_int(rec["K"], f"{wid}.K")
    a = _require_int(rec["a"], f"{wid}.a")
    b = _require_int(rec["b"], f"{wid}.b")
    t1 = _require_int(rec["t1"], f"{wid}.t1")
    t2 = _require_int(rec["t2"], f"{wid}.t2")

    if r < 2:
        raise ValueError(f"{wid}: expansion degree r={r} must be >= 2")
    if N < 2 or not (0 <= K <= N) or n != r * N or k != r * K:
        raise ValueError(f"{wid}: invalid expansion dimensions r={r}, N={N}, K={K}, n={n}, k={k}")
    if t1 < 1 or t2 < 1 or t1 + t2 > N or K != N - t1 - t2:
        raise ValueError(f"{wid}: invalid outer CSS dimensions t1={t1}, t2={t2}, N={N}, K={K}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, m * r, f"{wid}.mod_poly")
    F = _get_field(p, mod_poly)
    _verify_trace_dual_basis_exists(p, mod_poly, q, r)

    g, pts = _validate_cab_equation_and_points(
        F, rec["eq_type"], a, b, rec["f_coeffs"], rec["y_terms"], rec["h_coeffs"], rec["pts"], N, wid
    )

    w_raw = rec["w"]
    if not isinstance(w_raw, list) or len(w_raw) != N:
        raise ValueError(f"{wid}: w must have length {N}")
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
        raise ValueError(f"{wid}: claimed d={d} > Feng-Rao CSS order bound {d_bound} (d1={d1_ord}, d2={d2_ord})")

    max_pole = rho1 + rho2
    mons_full = _cab_monomials(a, b, max_pole)
    if len(mons_full) < max(t1, t2):
        raise ValueError(f"{wid}: internal monomial count mismatch")

    max_i = max(mi for _, mi, _ in mons_full)
    x_pows = [[1] * N for _ in range(max_i + 1)]
    for i in range(1, max_i + 1):
        prev = x_pows[i - 1]
        x_pows[i] = [F.mul(prev[j], pts[j][0]) for j in range(N)]
    y_pows = [[1] * N for _ in range(a)]
    for j_exp in range(1, a):
        prev = y_pows[j_exp - 1]
        y_pows[j_exp] = [F.mul(prev[j], pts[j][1]) for j in range(N)]

    full_rows = [
        [F.mul(x_pows[i][idx], y_pows[j_exp][idx]) for idx in range(N)]
        for (_, i, j_exp) in mons_full
    ]

    if rho1 >= N and F.rank(full_rows[:t1]) != t1:
        raise ValueError(f"{wid}: rank(H_1) != t1={t1}")
    if rho2 >= N and F.rank(full_rows[:t2]) != t2:
        raise ValueError(f"{wid}: rank(H_2) != t2={t2}")

    _verify_css_orthogonality_fast_or_full(F, full_rows, t1, t2, w_vec, N, wid, full_basis_rows=full_rows)

    return {
        "id": wid, "kind": "cab_ag_css_expanded", "q": q, "p": p, "m": m,
        "n": n, "k": k, "d": d, "pure": pure,
        "pure_certified": True, "family_default": "css",
    }


def verify_fiber_ag_css_expanded(rec: Any) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "fiber_ag_css_expanded", FIBER_AG_CSS_EXPANDED_KEYS)
    fp_type = rec["fp_type"]
    if fp_type not in FIBER_TYPES:
        raise ValueError(f"{wid}: unsupported fp_type {fp_type!r}")
    r = _require_int(rec["r"], f"{wid}.r")
    N = _require_int(rec["N"], f"{wid}.N")
    K = _require_int(rec["K"], f"{wid}.K")
    a1 = _require_int(rec["a1"], f"{wid}.a1")
    b1 = _require_int(rec["b1"], f"{wid}.b1")
    a2 = _require_int(rec["a2"], f"{wid}.a2")
    b2 = _require_int(rec["b2"], f"{wid}.b2")
    t1 = _require_int(rec["t1"], f"{wid}.t1")
    t2 = _require_int(rec["t2"], f"{wid}.t2")

    if r < 2:
        raise ValueError(f"{wid}: expansion degree r={r} must be >= 2")
    if N < 2 or not (0 <= K <= N) or n != r * N or k != r * K:
        raise ValueError(f"{wid}: invalid expansion dimensions r={r}, N={N}, K={K}, n={n}, k={k}")
    if t1 < 1 or t2 < 1 or t1 + t2 > N or K != N - t1 - t2:
        raise ValueError(f"{wid}: invalid outer CSS dimensions t1={t1}, t2={t2}, N={N}, K={K}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, m * r, f"{wid}.mod_poly")
    F = _get_field(p, mod_poly)
    _verify_trace_dual_basis_exists(p, mod_poly, q, r)

    if a1 < 2 or a2 < 2 or b1 < 2 or b2 < 2:
        raise ValueError(f"{wid}: require a1, a2, b1, b2 >= 2")
    f1_coeffs = _validate_poly_coeffs(rec["f1_coeffs"], F, b1, f"{wid}.f1_coeffs")
    f2_coeffs = _validate_poly_coeffs(rec["f2_coeffs"], F, b2, f"{wid}.f2_coeffs")

    z_terms: list[tuple[int, int]] = []
    alpha_bi_as = 0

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
        p_x, p_y, p_z = a1 * a2, b1 * a2, a1 * b2
    elif fp_type == "kummer_additive":
        if a1 % p == 0 or math.gcd(a1, b1) != 1 or b2 % p == 0:
            raise ValueError(f"{wid}: kummer_additive parameter divisibility violated")
        if not _fq_is_squarefree(F, f1_coeffs):
            raise ValueError(f"{wid}: kummer_additive requires f1 squarefree")
        z_terms = _validate_additive_y_terms(rec["z_terms"], F, a2, f"{wid}.z_terms")
        if math.gcd(a1, a2) != 1:
            raise ValueError(f"{wid}: kummer_additive requires gcd(a1, a2) == 1")
        g = (a2 * (a1 - 1) * (b1 - 1) + (a2 - 1) * (a1 * b2 - 1)) // 2
        p_x, p_y, p_z = a1 * a2, b1 * a2, a1 * b2
    else:  # char2_bi_as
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
        p_x, p_y, p_z = 4, 6, 2 * b2 - 3
        ratio = F.mul(f2_coeffs[b2], F.inv(f1_coeffs[3]))
        alpha_bi_as = F.pow(ratio, 1 << (m * r - 1))
        if F.mul(alpha_bi_as, alpha_bi_as) != ratio:
            raise ValueError(f"{wid}: internal char-2 sqrt check failed")

    pts_raw = rec["pts"]
    w_raw = rec["w"]
    if not isinstance(pts_raw, list) or len(pts_raw) != N or not isinstance(w_raw, list) or len(w_raw) != N:
        raise ValueError(f"{wid}: pts and w must have length {N}")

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
        else:
            if F.add(F.mul(y, y), y) != rhs1 or F.add(F.mul(z, z), z) != rhs2:
                raise ValueError(f"{wid}.pts[{idx}]={(x, y, z)} NOT on char2_bi_as curve")
        pts.append((x, y, z))

    w_vec: list[int] = []
    for idx, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
        if not (1 <= wi < F.size):
            raise ValueError(f"{wid}.w[{idx}]={wi} must be nonzero in [1, {F.size})")
        w_vec.append(wi)

    gens = (p_x, p_y, p_z)
    d1_ord, rho1 = compute_feng_rao_order_bound(gens, g, t1)
    d2_ord, rho2 = compute_feng_rao_order_bound(gens, g, t2)
    d_bound = min(d1_ord, d2_ord)
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > Feng-Rao CSS order bound {d_bound}")

    max_pole = rho1 + rho2
    mons_full = _fiber_monomials(p_x, p_y, p_z, a1, a2, max_pole)
    if len(mons_full) < max(t1, t2):
        raise ValueError(f"{wid}: internal fiber monomial count mismatch")

    if fp_type == "char2_bi_as":
        shift_exp = (b2 - 3) // 2
        z_eff = [F.add(z, F.mul(alpha_bi_as, F.mul(y, F.pow(x, shift_exp)))) for (x, y, z) in pts]
    else:
        z_eff = [z for (_, _, z) in pts]

    max_i = max(mi for _, mi, _, _ in mons_full)
    x_pows = [[1] * N for _ in range(max_i + 1)]
    for i in range(1, max_i + 1):
        prev = x_pows[i - 1]
        x_pows[i] = [F.mul(prev[idx], pts[idx][0]) for idx in range(N)]
    y_pows = [[1] * N for _ in range(a1)]
    for j_exp in range(1, a1):
        prev = y_pows[j_exp - 1]
        y_pows[j_exp] = [F.mul(prev[idx], pts[idx][1]) for idx in range(N)]
    z_pows = [[1] * N for _ in range(a2)]
    for l_exp in range(1, a2):
        prev = z_pows[l_exp - 1]
        z_pows[l_exp] = [F.mul(prev[idx], z_eff[idx]) for idx in range(N)]

    full_rows = [
        [F.mul(F.mul(x_pows[i][idx], y_pows[j_exp][idx]), z_pows[l_exp][idx]) for idx in range(N)]
        for (_, i, j_exp, l_exp) in mons_full
    ]

    if rho1 >= N and F.rank(full_rows[:t1]) != t1:
        raise ValueError(f"{wid}: rank(H_1) != t1={t1}")
    if rho2 >= N and F.rank(full_rows[:t2]) != t2:
        raise ValueError(f"{wid}: rank(H_2) != t2={t2}")

    _verify_css_orthogonality_fast_or_full(F, full_rows, t1, t2, w_vec, N, wid, full_basis_rows=full_rows)

    return {
        "id": wid, "kind": "fiber_ag_css_expanded", "q": q, "p": p, "m": m,
        "n": n, "k": k, "d": d, "pure": pure,
        "pure_certified": True, "family_default": "css",
    }


def verify_grs_css_expanded(rec: Any) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "grs_css_expanded", GRS_CSS_EXPANDED_KEYS)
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
        if not (0 <= xi < F.size):
            raise ValueError(f"{wid}.eval_pts[{idx}]={xi} outside [0, {F.size})")
        if xi in seen_pts:
            raise ValueError(f"{wid}.eval_pts[{idx}]: duplicate evaluation point {xi}")
        seen_pts.add(xi)
        eval_pts.append(xi)

    u_raw = rec["u"]
    v_raw = rec["v"]
    if not isinstance(u_raw, list) or len(u_raw) != N or not isinstance(v_raw, list) or len(v_raw) != N:
        raise ValueError(f"{wid}: u and v must have length {N}")
    u_vec: list[int] = []
    v_vec: list[int] = []
    for idx in range(N):
        ui = _require_int(u_raw[idx], f"{wid}.u[{idx}]")
        vi = _require_int(v_raw[idx], f"{wid}.v[{idx}]")
        if not (1 <= ui < F.size) or not (1 <= vi < F.size):
            raise ValueError(f"{wid}: u[{idx}]={ui}, v[{idx}]={vi} must be nonzero in [1, {F.size})")
        u_vec.append(ui)
        v_vec.append(vi)

    # Every t_i x t_i minor of a GRS generator matrix on distinct P^1 points with nonzero
    # column scalings is a nonzero Vandermonde determinant -> rank == t_i and d(C_i^perp) == t_i + 1.
    # Verify exact Euclidean CSS orthogonality H1 @ H2^T == 0 over F_{q^r}.
    uv_fin = [F.mul(u_vec[j], v_vec[j]) for j in range(fin_len)]
    max_deg = (t1 - 1) + (t2 - 1)
    # Precompute weighted power sums sum_{j=0}^{fin_len-1} u_j v_j x_j^e for e = 0..max_deg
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
        "id": wid, "kind": "grs_css_expanded", "q": q, "p": p, "m": m,
        "n": n, "k": k, "d": d, "pure": pure,
        "pure_certified": True, "family_default": "css",
    }


def _suzuki_monomials(q_sz: int, q0: int, max_pole: int) -> list[tuple[int, int, int, int, int]]:
    """Basis monomials x^i y^j z^k w^l for Suzuki semigroup <q, q+q0, q+2q0, q+2q0+1>."""
    p_x, p_y, p_z, p_w = q_sz, q_sz + q0, q_sz + 2 * q0, q_sz + 2 * q0 + 1
    by_pole: dict[int, tuple[int, int, int, int]] = {}
    # Represent each semigroup element by a canonical (i, j, k, l) with smallest exponents
    for l_exp in range(q0):
        pl = p_w * l_exp
        if pl > max_pole:
            break
        for k_exp in range(q0):
            pkl = pl + p_z * k_exp
            if pkl > max_pole:
                break
            for j_exp in range(2 * q0):
                pjkl = pkl + p_y * j_exp
                if pjkl > max_pole:
                    break
                max_i = (max_pole - pjkl) // p_x
                for i_exp in range(max_i + 1):
                    pole = pjkl + p_x * i_exp
                    if pole not in by_pole:
                        by_pole[pole] = (i_exp, j_exp, k_exp, l_exp)
    return [(pole, *exps) for pole, exps in sorted(by_pole.items())]


def verify_suzuki_ag_css(rec: Any) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "suzuki_ag_css", SUZUKI_AG_CSS_KEYS)
    r = _require_int(rec["r"], f"{wid}.r")
    q0 = _require_int(rec["q0"], f"{wid}.q0")
    N = _require_int(rec["N"], f"{wid}.N")
    K = _require_int(rec["K"], f"{wid}.K")
    t1 = _require_int(rec["t1"], f"{wid}.t1")
    t2 = _require_int(rec["t2"], f"{wid}.t2")

    if p != 2 or r < 1 or q0 < 2 or (q0 & (q0 - 1)) != 0:
        raise ValueError(f"{wid}: Suzuki curve requires p=2, r>=1, q0=2^s>=2")
    q_sz = 2 * q0 * q0
    if q ** r != q_sz:
        raise ValueError(f"{wid}: q^r={q ** r} != Suzuki field size 2*q0^2={q_sz}")
    if N < 2 or not (0 <= K <= N) or n != r * N or k != r * K:
        raise ValueError(f"{wid}: invalid Suzuki dimensions r={r}, N={N}, K={K}, n={n}, k={k}")
    if t1 < 1 or t2 < 1 or t1 + t2 > N or K != N - t1 - t2:
        raise ValueError(f"{wid}: invalid Suzuki CSS dimensions t1={t1}, t2={t2}, N={N}, K={K}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], 2, m * r, f"{wid}.mod_poly")
    F = _get_field(2, mod_poly)
    if r >= 2:
        _verify_trace_dual_basis_exists(2, mod_poly, q, r)

    g = q0 * (q_sz - 1)
    gens = (q_sz, q_sz + q0, q_sz + 2 * q0, q_sz + 2 * q0 + 1)

    pts_raw = rec["pts"]
    w_raw = rec["w"]
    if not isinstance(pts_raw, list) or len(pts_raw) != N or not isinstance(w_raw, list) or len(w_raw) != N:
        raise ValueError(f"{wid}: pts and w must have length {N}")

    pts: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 2:
            raise ValueError(f"{wid}.pts[{idx}]: expected [x, y]")
        x = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
        y = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
        if not (0 <= x < F.size and 0 <= y < F.size):
            raise ValueError(f"{wid}.pts[{idx}]: coordinate out of range")
        if (x, y) in seen:
            raise ValueError(f"{wid}.pts[{idx}]: duplicate point {(x, y)}")
        seen.add((x, y))
        lhs = F.add(F.pow(y, q_sz), y)
        rhs = F.mul(F.pow(x, q0), F.add(F.pow(x, q_sz), x))
        if lhs != rhs:
            raise ValueError(f"{wid}.pts[{idx}]={(x, y)} NOT on Suzuki curve")
        pts.append((x, y))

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
        raise ValueError(f"{wid}: claimed d={d} > Feng-Rao Suzuki order bound {d_bound}")

    max_pole = rho1 + rho2
    mons_full = _suzuki_monomials(q_sz, q0, max_pole)
    if len(mons_full) < max(t1, t2):
        raise ValueError(f"{wid}: internal Suzuki monomial count mismatch")

    # Evaluate z = y^{2q0} + x^{2q0+1}, w = x*y^{2q0} + z^{2q0} on all N points
    two_q0 = 2 * q0
    z_vals = [F.add(F.pow(y, two_q0), F.pow(x, two_q0 + 1)) for (x, y) in pts]
    w_fn_vals = [F.add(F.mul(pts[idx][0], F.pow(pts[idx][1], two_q0)), F.pow(z_vals[idx], two_q0)) for idx in range(N)]

    full_rows = [
        [
            F.mul(
                F.mul(F.pow(pts[idx][0], i_e), F.pow(pts[idx][1], j_e)),
                F.mul(F.pow(z_vals[idx], k_e), F.pow(w_fn_vals[idx], l_e)),
            )
            for idx in range(N)
        ]
        for (_, i_e, j_e, k_e, l_e) in mons_full
    ]

    if rho1 >= N and F.rank(full_rows[:t1]) != t1:
        raise ValueError(f"{wid}: rank(H_1) != t1={t1}")
    if rho2 >= N and F.rank(full_rows[:t2]) != t2:
        raise ValueError(f"{wid}: rank(H_2) != t2={t2}")

    _verify_css_orthogonality_fast_or_full(F, full_rows, t1, t2, w_vec, N, wid, full_basis_rows=full_rows)

    return {
        "id": wid, "kind": "suzuki_ag_css", "q": q, "p": p, "m": m,
        "n": n, "k": k, "d": d, "pure": pure,
        "pure_certified": True, "family_default": "css",
    }


def verify_witness_record(rec: Any) -> dict[str, Any]:
    """Independently verify any single w3_track4 AG curve witness record fail-closed."""
    if not isinstance(rec, dict):
        raise ValueError(f"Witness must be a JSON object, got {type(rec).__name__}")
    kind = rec.get("kind")
    if kind == "cab_ag_hermitian":
        return verify_cab_ag_hermitian(rec)
    if kind == "cab_ag_css_expanded":
        return verify_cab_ag_css_expanded(rec)
    if kind == "fiber_ag_css_expanded":
        return verify_fiber_ag_css_expanded(rec)
    if kind == "grs_css_expanded":
        return verify_grs_css_expanded(rec)
    if kind == "suzuki_ag_css":
        return verify_suzuki_ag_css(rec)
    raise ValueError(f"Unsupported w3_track4 witness kind {kind!r}")
