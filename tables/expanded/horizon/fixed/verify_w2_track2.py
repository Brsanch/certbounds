"""Exact stabilizer construction checks for w2 track2."""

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

WITNESS_ID_RE = re.compile(r"^[a-z0-9]{1,6}-[0-9]{4,}$")

CAB_AG_CSS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
    "a", "b", "t1", "t2", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "w",
})

FIBER_AG_CSS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "fp_type", "q", "p", "m", "n", "k", "d", "pure",
    "a1", "b1", "a2", "b2", "t1", "t2", "mod_poly", "f1_coeffs", "f2_coeffs", "z_terms", "pts", "w",
})

CAB_AG_HERMITIAN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
    "a", "b", "t", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "w",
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
    # Check gcd(x^{p^{deg/r}} - x, mp) == 1 for each prime divisor r of deg
    for r in _prime_factors(deg):
        xp = _fp_poly_pow_mod(x_poly, p ** (deg // r), mp, p)
        diff = list(xp)
        if len(diff) < 2:
            diff += [0] * (2 - len(diff))
        diff[1] = (diff[1] - 1) % p
        if len(_fp_poly_gcd(diff, mp, p)) != 1:
            return False
    # Check x^{p^deg} == x mod mp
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
            # Find primitive root mod p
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
            if not (mod_poly is not None):
                raise ValueError("invalid certificate invariant")
            # Precompute add/neg tables and raw polynomial multiplication for log/exp construction
            self._to_vec: list[tuple[int, ...]] = []
            for x in range(self.size):
                v = []
                tmp = x
                for _ in range(self.deg):
                    v.append(tmp % p)
                    tmp //= p
                self._to_vec.append(tuple(v))
            self._pows_p = [p ** i for i in range(self.deg)]

            # Fast add and neg
            self.neg_tbl = [0] * self.size
            for x in range(self.size):
                vx = self._to_vec[x]
                nv = 0
                for i in range(self.deg):
                    nv += ((-vx[i]) % p) * self._pows_p[i]
                self.neg_tbl[x] = nv

            if p == 2:
                # Addition in characteristic 2 is bitwise XOR!
                self._char2 = True
            else:
                self._char2 = False

            # Find primitive element via raw polynomial mul
            facs = _prime_factors(self.order)
            gen = -1
            for cand in range(2, self.size):
                if self._raw_pow(cand, self.order) != 1:
                    continue
                if all(self._raw_pow(cand, self.order // r) != 1 for r in facs):
                    gen = cand
                    break
            if gen < 0:
                raise ValueError(f"No primitive element found for F_{self.size} (reducible mod_poly?)")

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
        m = i % p
        if m == 0 or a[i] == 0:
            out.append(0)
        else:
            # Multiply a[i] by integer m mod p via repeated addition (exact in F_Q)
            acc = 0
            cur = a[i]
            rem = m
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


@functools.lru_cache(maxsize=2048)
def compute_feng_rao_order_bound(gens: tuple[int, ...], expected_g: int, t: int) -> tuple[int, int]:
    """Return exact (d_ORD(t), rho_{t-1}) for numerical semigroup H = <gens>.

    Redundantly checks that the number of gaps of H equals expected_g and computes
    d_ORD(t) = min { nu(rho_l) : l >= t, rho_l <= rho_t + 2*g }, which is provably
    equal to inf_{l >= t} nu(rho_l) because nu(m) >= m + 1 - 2g >= rho_t + 1 >= nu(rho_t)
    for all m >= rho_t + 2g.
    """
    if t < 1:
        raise ValueError(f"t must be >= 1, got {t}")
    lim = max(4 * expected_g + 20, t + 4 * expected_g + 24)
    H, in_h = _semigroup_data(gens, lim)
    while len(H) <= t or H[t] + 2 * expected_g > lim:
        lim *= 2
        H, in_h = _semigroup_data(gens, lim)

    # Verify conductor / exact gap count == expected_g
    # All integers >= 2 * expected_g must lie in H (Frobenius number <= 2g - 1)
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
        raise ValueError(f"{wid}: AG witnesses in w2_track2 must have pure=true")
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
    """Validate separable additive p-polynomial sum c_k y^{p^k} of degree a = p^s with c_0 != 0, c_s != 0."""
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
    n: int,
    wid: str,
) -> tuple[int, list[tuple[int, int]]]:
    """Validate smooth C_{a,b} curve equation, exact genus g, and all n distinct affine points."""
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
        # Smoothness over F_{2^m}^bar: gcd(h, h'^2 * f + f'^2) == 1
        hp = _fq_poly_deriv(F, h_coeffs)
        fp = _fq_poly_deriv(F, f_coeffs)
        disc_poly = _fq_poly_add(
            F,
            _fq_poly_mul(F, _fq_poly_mul(F, hp, hp), f_coeffs),
            _fq_poly_mul(F, fp, fp),
        )
        if len(_fq_poly_gcd(F, h_coeffs, disc_poly)) != 1:
            raise ValueError(f"{wid}: char2_hyperelliptic curve is SINGULAR (gcd(h, h'^2 f + f'^2) != 1)")

    if not isinstance(pts_raw, list) or len(pts_raw) != n:
        raise ValueError(f"{wid}: pts must be a list of length {n}")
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
    """All C_{a,b} basis monomials (pole, i, j) with 0 <= j < a and a*i + b*j <= max_pole, sorted by pole."""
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


def _verify_css_orthogonality_fast_or_full(
    F: ExactFiniteField,
    eval_fn_rows: list[list[int]],
    t1: int,
    t2: int,
    w_vec: list[int],
    n: int,
    wid: str,
    full_basis_rows: list[list[int]] | None = None,
) -> None:
    """Verify exact CSS orthogonality H_1 @ diag(w) @ H_2^T == 0.

    Fast path: if full_basis_rows spans L((rho_{t1-1} + rho_{t2-1}) P_infty) and
    sum_j w_j * phi(P_j) == 0 for every basis element phi, then every product f_r * f_s
    (which lies in that Riemann-Roch space) automatically satisfies sum_j w_j f_r(P_j) f_s(P_j) == 0.
    If any single higher basis element has nonzero sum (possible when w only kills the subspace
    span{f_r f_s}), falls back to exact pairwise verification of all (r, s) in [0, t1) x [0, t2).
    """
    if full_basis_rows is not None:
        all_zero = True
        for row in full_basis_rows:
            acc = 0
            for j in range(n):
                rj = row[j]
                if rj:
                    acc = F.add(acc, F.mul(w_vec[j], rj))
            if acc != 0:
                all_zero = False
                break
        if all_zero:
            return

    # Exact fallback: check all t1 * t2 pairs directly
    H1 = eval_fn_rows[:t1]
    H2 = eval_fn_rows[:t2]
    for r in range(t1):
        hr = H1[r]
        # Pre-multiply w_j * hr[j]
        whr = [F.mul(w_vec[j], hr[j]) if hr[j] else 0 for j in range(n)]
        for s in range(t2):
            hs = H2[s]
            acc = 0
            for j in range(n):
                if whr[j] and hs[j]:
                    acc = F.add(acc, F.mul(whr[j], hs[j]))
            if acc != 0:
                raise ValueError(f"{wid}: CSS Euclidean orthogonality failed at ({r}, {s})")


def verify_cab_ag_css(rec: Any) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "cab_ag_css", CAB_AG_CSS_KEYS)
    eq_type = rec["eq_type"]
    a = _require_int(rec["a"], f"{wid}.a")
    b = _require_int(rec["b"], f"{wid}.b")
    t1 = _require_int(rec["t1"], f"{wid}.t1")
    t2 = _require_int(rec["t2"], f"{wid}.t2")
    if t1 < 1 or t2 < 1 or t1 + t2 > n or k != n - t1 - t2:
        raise ValueError(f"{wid}: invalid dimensions t1={t1}, t2={t2}, n={n}, k={k}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, m, f"{wid}.mod_poly")
    F = _get_field(p, mod_poly)
    g, pts = _validate_cab_equation_and_points(
        F, eq_type, a, b, rec["f_coeffs"], rec["y_terms"], rec["h_coeffs"], rec["pts"], n, wid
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
        raise ValueError(f"{wid}: claimed d={d} > Feng-Rao CSS order bound {d_bound} (d1={d1_ord}, d2={d2_ord})")

    max_pole = rho1 + rho2
    mons_full = _cab_monomials(a, b, max_pole)
    t_max = max(t1, t2)
    if len(mons_full) < t_max:
        raise ValueError(f"{wid}: internal monomial count mismatch")

    # Precompute powers of x and y on all n points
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

    # Full rank check: automatic when rho < n (nonzero function has <= rho < n zeros);
    # explicit exact Gaussian elimination when rho >= n.
    if rho1 >= n and F.rank(full_rows[:t1]) != t1:
        raise ValueError(f"{wid}: rank(H_1) != t1={t1}")
    if rho2 >= n and F.rank(full_rows[:t2]) != t2:
        raise ValueError(f"{wid}: rank(H_2) != t2={t2}")

    _verify_css_orthogonality_fast_or_full(F, full_rows, t1, t2, w_vec, n, wid, full_basis_rows=full_rows)

    return {
        "id": wid, "kind": "cab_ag_css", "q": q, "p": p, "m": m,
        "n": n, "k": k, "d": d, "pure": pure,
        "pure_certified": True, "family_default": "css",
    }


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


def verify_fiber_ag_css(rec: Any) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "fiber_ag_css", FIBER_AG_CSS_KEYS)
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
        raise ValueError(f"{wid}: invalid dimensions t1={t1}, t2={t2}, n={n}, k={k}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, m, f"{wid}.mod_poly")
    F = _get_field(p, mod_poly)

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
        alpha_bi_as = F.pow(ratio, 1 << (m - 1))  # exact square root in F_{2^m}
        if F.mul(alpha_bi_as, alpha_bi_as) != ratio:
            raise ValueError(f"{wid}: internal char-2 sqrt check failed")

    pts_raw = rec["pts"]
    w_raw = rec["w"]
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
        raise ValueError(f"{wid}: claimed d={d} > Feng-Rao CSS order bound {d_bound} (d1={d1_ord}, d2={d2_ord})")

    max_pole = rho1 + rho2
    mons_full = _fiber_monomials(p_x, p_y, p_z, a1, a2, max_pole)
    if len(mons_full) < max(t1, t2):
        raise ValueError(f"{wid}: internal fiber monomial count mismatch")

    # Compute effective z coordinate (z_tilde for char2_bi_as, z otherwise)
    if fp_type == "char2_bi_as":
        shift_exp = (b2 - 3) // 2
        z_eff = [
            F.add(z, F.mul(alpha_bi_as, F.mul(y, F.pow(x, shift_exp))))
            for (x, y, z) in pts
        ]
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

    _verify_css_orthogonality_fast_or_full(F, full_rows, t1, t2, w_vec, n, wid, full_basis_rows=full_rows)

    return {
        "id": wid, "kind": "fiber_ag_css", "q": q, "p": p, "m": m,
        "n": n, "k": k, "d": d, "pure": pure,
        "pure_certified": True, "family_default": "css",
    }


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
    for r in range(t):
        hr = H[r]
        whr = [F2.mul(w_vec[j], hr[j]) if hr[j] else 0 for j in range(n)]
        for s in range(r, t):
            hs_q = H_conj[s]
            acc = 0
            for j in range(n):
                if whr[j] and hs_q[j]:
                    acc = F2.add(acc, F2.mul(whr[j], hs_q[j]))
            if acc != 0:
                raise ValueError(f"{wid}: weighted Hermitian orthogonality failed at ({r}, {s})")

    return {
        "id": wid, "kind": "cab_ag_hermitian", "q": q, "p": p, "m": m,
        "n": n, "k": k, "d": d, "pure": pure,
        "pure_certified": True, "family_default": "fq2_hermitian",
    }


def verify_witness_record(rec: Any) -> dict[str, Any]:
    """Independently verify any single w2_track2 AG curve witness record fail-closed."""
    if not isinstance(rec, dict):
        raise ValueError(f"Witness must be a JSON object, got {type(rec).__name__}")
    kind = rec.get("kind")
    if kind == "cab_ag_css":
        return verify_cab_ag_css(rec)
    if kind == "fiber_ag_css":
        return verify_fiber_ag_css(rec)
    if kind == "cab_ag_hermitian":
        return verify_cab_ag_hermitian(rec)
    raise ValueError(f"Unsupported w2_track2 witness kind {kind!r}")
