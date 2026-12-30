"""Exact stabilizer construction checks for w6 track1."""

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

WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")

CELL_ID_RE = re.compile(r"^q([0-9]+)-n([0-9]+)-k([0-9]+)$")

HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})

ROOS_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "J"})

MAX_FIELD_SIZE = 4096

MAX_QT_CX_D = 8

MAX_QT_CX_FIELD = 16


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
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def _prime_power_factors(q: int) -> tuple[int, int]:
    if q < 2:
        raise ValueError(f"q={q} is not a prime power")
    d = 2
    while d * d <= q:
        if q % d == 0:
            m = 0
            cur = q
            while cur % d == 0:
                cur //= d
                m += 1
            if cur != 1:
                raise ValueError(f"q={q} is not a prime power")
            return d, m
        d += 1 if d == 2 else 2
    return q, 1


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _parse_cell_id(cid: Any, name: str) -> tuple[int, int, int]:
    if not isinstance(cid, str):
        raise ValueError(f"{name}: cell_id must be string")
    m = CELL_ID_RE.match(cid)
    if not m:
        raise ValueError(f"{name}: malformed cell_id {cid!r}")
    q, n, k = int(m.group(1)), int(m.group(2)), int(m.group(3))
    if cid != f"q{q}-n{n}-k{k}":
        raise ValueError(f"{name}: non-canonical cell_id {cid!r}")
    _prime_power_factors(q)
    if n < 1 or not (0 <= k <= n):
        raise ValueError(f"{name}: out-of-range cell_id {cid!r}")
    return q, n, k


def _fp_poly_strip(poly: list[int], p: int) -> list[int]:
    out = [c % p for c in poly]
    while out and out[-1] == 0:
        out.pop()
    return out


def _fp_poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = (out[i + j] + ai * bj) % p
    return _fp_poly_strip(out, p)


def _fp_poly_mod(a: list[int], mod_p: list[int], p: int) -> list[int]:
    r = _fp_poly_strip(a, p)
    dm = len(mod_p) - 1
    inv_lead = pow(mod_p[-1], p - 2, p)
    while len(r) - 1 >= dm:
        fac = (r[-1] * inv_lead) % p
        shift = len(r) - 1 - dm
        for i in range(dm + 1):
            r[shift + i] = (r[shift + i] - fac * mod_p[i]) % p
        r = _fp_poly_strip(r, p)
    return r


def _fp_poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = _fp_poly_strip(a, p)
    b = _fp_poly_strip(b, p)
    while b:
        a, b = b, _fp_poly_mod(a, b, p)
    if a:
        inv_l = pow(a[-1], p - 2, p)
        a = [(c * inv_l) % p for c in a]
    return a


def _fp_poly_powmod(base: list[int], exp: int, mod_p: list[int], p: int) -> list[int]:
    res = [1]
    cur = _fp_poly_mod(base, mod_p, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _fp_poly_mod(_fp_poly_mul(res, cur, p), mod_p, p)
        e >>= 1
        if e:
            cur = _fp_poly_mod(_fp_poly_mul(cur, cur, p), mod_p, p)
    return res


def _is_irreducible_fp(mod_poly: tuple[int, ...], p: int) -> bool:
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] % p != 1:
        return False
    if deg == 1:
        return True
    mp = list(mod_poly)
    xp = [0, 1]
    for k in range(1, deg // 2 + 1):
        xp = _fp_poly_powmod(xp, p, mp, p)
        diff = list(xp)
        if len(diff) < 2:
            diff.extend([0] * (2 - len(diff)))
        diff[1] = (diff[1] - 1) % p
        if len(_fp_poly_gcd(diff, mp, p)) > 1:
            return False
    x_full = _fp_poly_powmod([0, 1], p ** deg, mp, p)
    return x_full == [0, 1]


def _rank_fp(mat: list[list[int]], p: int) -> int:
    if not mat:
        return 0
    A = [[x % p for x in row] for row in mat]
    nrows, ncols = len(A), len(A[0])
    rk = 0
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
        inv_p = pow(A[rk][col], p - 2, p)
        row_rk = A[rk]
        for c in range(col, ncols):
            if row_rk[c]:
                row_rk[c] = (row_rk[c] * inv_p) % p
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


class ExactFiniteField:
    """Exact finite field F_{p^deg} indexed by 0 .. p^deg - 1."""

    def __init__(self, p: int, mod_poly: tuple[int, ...] | None) -> None:
        if not _is_prime(p):
            raise ValueError(f"Characteristic p={p} must be prime")
        self.p = p
        if mod_poly is None:
            self.deg = 1
            self.mod_poly: tuple[int, ...] | None = None
        else:
            if not _is_irreducible_fp(mod_poly, p):
                raise ValueError(f"mod_poly {mod_poly} is not irreducible over F_{p}")
            self.deg = len(mod_poly) - 1
            self.mod_poly = mod_poly
        self.size = p ** self.deg
        if self.size > MAX_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds cap {MAX_FIELD_SIZE}")
        self.order = self.size - 1
        self._is_prime_field = (self.deg == 1)
        self._char2 = (p == 2)
        self._pows_p = tuple(p ** i for i in range(self.deg))

        if not self._is_prime_field:
            to_vec: list[tuple[int, ...]] = []
            for x in range(self.size):
                rem = x
                v = []
                for _ in range(self.deg):
                    v.append(rem % p)
                    rem //= p
                to_vec.append(tuple(v))
            self._to_vec = tuple(to_vec)
            neg_tbl = [0] * self.size
            for x in range(1, self.size):
                vx = self._to_vec[x]
                neg_tbl[x] = sum(((-vx[i]) % p) * self._pows_p[i] for i in range(self.deg))
            self.neg_tbl = tuple(neg_tbl)
        else:
            self._to_vec = ()
            self.neg_tbl = tuple(((-x) % p) for x in range(p))

        # Find primitive element and build log/exp/inv tables
        pf = []
        rem = self.order
        d = 2
        while d * d <= rem:
            if rem % d == 0:
                pf.append(d)
                while rem % d == 0:
                    rem //= d
            d += 1 if d == 2 else 2
        if rem > 1:
            pf.append(rem)

        gen = 0
        for cand in range(1, self.size):
            if self.order == 1 or all(self._raw_pow(cand, self.order // f) != 1 for f in pf):
                gen = cand
                break
        if gen == 0:
            raise RuntimeError(f"Failed to find primitive element of F_{self.size}")
        self.gen = gen

        exp_tbl = [0] * (2 * self.order + 2)
        log_tbl = [-1] * self.size
        cur = 1
        for i in range(self.order):
            exp_tbl[i] = cur
            exp_tbl[i + self.order] = cur
            log_tbl[cur] = i
            cur = self._raw_mul(cur, gen)
        self.exp_tbl = tuple(exp_tbl)
        self.log_tbl = tuple(log_tbl)
        inv_tbl = [0] * self.size
        for x in range(1, self.size):
            inv_tbl[x] = exp_tbl[(self.order - log_tbl[x]) % self.order]
        self.inv_tbl = tuple(inv_tbl)

        if self.size <= 128:
            self.add_tbl: tuple[tuple[int, ...], ...] | None = tuple(
                tuple(self.add(a, b) for b in range(self.size)) for a in range(self.size)
            )
            self.sub_tbl: tuple[tuple[int, ...], ...] | None = tuple(
                tuple(self.sub(a, b) for b in range(self.size)) for a in range(self.size)
            )
            self.mul_tbl: tuple[tuple[int, ...], ...] | None = tuple(
                tuple(self.mul(a, b) for b in range(self.size)) for a in range(self.size)
            )
        else:
            self.add_tbl = None
            self.sub_tbl = None
            self.mul_tbl = None

    def _raw_mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        if self._is_prime_field:
            return (a * b) % self.p
        p = self.p
        deg = self.deg
        va = self._to_vec[a]
        vb = self._to_vec[b]
        prod = [0] * (2 * deg - 1)
        for i, ai in enumerate(va):
            if ai:
                for j, bj in enumerate(vb):
                    if bj:
                        prod[i + j] = (prod[i + j] + ai * bj) % p
        mp = self.mod_poly
        if not (mp is not None):
            raise ValueError("invalid certificate invariant")
        for i in range(2 * deg - 2, deg - 1, -1):
            c = prod[i]
            if c:
                sh = i - deg
                for j in range(deg):
                    if mp[j]:
                        prod[sh + j] = (prod[sh + j] - c * mp[j]) % p
        return sum(prod[i] * self._pows_p[i] for i in range(deg))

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
            raise ZeroDivisionError("Zero has no inverse")
        return self.inv_tbl[a]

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
        nrows, ncols = len(mat), len(mat[0])
        A = [list(row) for row in mat]
        rk = 0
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
            inv_p = self.inv(A[rk][col])
            row_rk = A[rk]
            if inv_p != 1:
                for c in range(col, ncols):
                    if row_rk[c]:
                        row_rk[c] = self.mul(row_rk[c], inv_p)
            for r in range(rk + 1, nrows):
                fac = A[r][col]
                if fac:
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


@functools.lru_cache(maxsize=32)
def _frob_r1_rank_table(p: int, m: int, mod_poly: tuple[int, ...]) -> tuple[int, ...]:
    """Exact F_p-rank of B_c(x,y) = Tr(c(x y^p - y x^p)) for every c in F_{q^2}*."""
    F2 = _get_field(p, mod_poly)
    deg = 2 * m
    Q = F2.size
    basis = [p ** i for i in range(deg)]
    tr_tbl = [0] * Q
    for x in range(Q):
        acc = 0
        cur = x
        for _ in range(deg):
            acc = F2.add(acc, cur)
            cur = F2.pow(cur, p)
        tr_tbl[x] = acc
    pair_diff = [[0] * deg for _ in range(deg)]
    for i in range(deg):
        ei = basis[i]
        ei_p = F2.pow(ei, p)
        for j in range(deg):
            ej = basis[j]
            ej_p = F2.pow(ej, p)
            pair_diff[i][j] = F2.sub(F2.mul(ei, ej_p), F2.mul(ej, ei_p))
    out = [0] * Q
    for c in range(1, Q):
        mat = [[tr_tbl[F2.mul(c, pair_diff[i][j])] for j in range(deg)] for i in range(deg)]
        out[c] = _rank_fp(mat, p)
    return tuple(out)


def _validate_mod_poly(raw: Any, p: int, deg: int, name: str) -> tuple[int, ...] | None:
    if deg == 1:
        if raw is not None:
            raise ValueError(f"{name}: mod_poly must be null for deg=1")
        return None
    if not isinstance(raw, list) or len(raw) != deg + 1:
        raise ValueError(f"{name}: mod_poly must have length {deg + 1}")
    coeffs = [_require_int(c, f"{name}[{i}]") for i, c in enumerate(raw)]
    if any(not (0 <= c < p) for c in coeffs) or coeffs[-1] != 1:
        raise ValueError(f"{name}: mod_poly must be monic over F_{p}")
    mp = tuple(coeffs)
    if not _is_irreducible_fp(mp, p):
        raise ValueError(f"{name}: mod_poly {coeffs} is NOT irreducible over F_{p}")
    return mp


def _fq_poly_strip(poly: list[int]) -> list[int]:
    out = list(poly)
    while out and out[-1] == 0:
        out.pop()
    return out


def _fq_poly_mod(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    r = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    if not b:
        raise ZeroDivisionError("Polynomial division by zero")
    db = len(b) - 1
    inv_l = F.inv(b[-1])
    while len(r) - 1 >= db:
        fac = F.mul(r[-1], inv_l)
        sh = len(r) - 1 - db
        for i in range(db + 1):
            if b[i]:
                r[sh + i] = F.sub(r[sh + i], F.mul(fac, b[i]))
        r = _fq_poly_strip(r)
    return r


def _fq_poly_gcd(F: ExactFiniteField, a: list[int], b: list[int]) -> list[int]:
    a = _fq_poly_strip(a)
    b = _fq_poly_strip(b)
    while b:
        a, b = b, _fq_poly_mod(F, a, b)
    if a:
        inv_l = F.inv(a[-1])
        a = [F.mul(c, inv_l) for c in a]
    return a


def _fq_poly_deriv(F: ExactFiniteField, poly: list[int]) -> list[int]:
    out = [F.mul(poly[i], i % F.p) if (i % F.p) else 0 for i in range(1, len(poly))]
    return _fq_poly_strip(out)


def _fq_is_squarefree(F: ExactFiniteField, poly: list[int]) -> bool:
    p_s = _fq_poly_strip(poly)
    if len(p_s) <= 1:
        return False
    dp = _fq_poly_deriv(F, p_s)
    if not dp:
        return False
    return len(_fq_poly_gcd(F, p_s, dp)) == 1


def _validate_poly_coeffs(raw: Any, F: ExactFiniteField, expected_deg: int, name: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != expected_deg + 1:
        raise ValueError(f"{name}: expected {expected_deg + 1} coefficients")
    coeffs = [_require_int(c, f"{name}[{i}]") for i, c in enumerate(raw)]
    if any(not (0 <= c < F.size) for c in coeffs) or coeffs[-1] == 0:
        raise ValueError(f"{name}: invalid polynomial coefficients")
    return coeffs


def _validate_additive_y_terms(raw: Any, F: ExactFiniteField, a: int, name: str) -> list[tuple[int, int]]:
    if not isinstance(raw, list) or not raw:
        raise ValueError(f"{name}: expected non-empty list of [exp, coeff] pairs")
    seen_e: set[int] = set()
    terms: list[tuple[int, int]] = []
    has_lin = False
    has_top = False
    for idx, item in enumerate(raw):
        if not isinstance(item, list) or len(item) != 2:
            raise ValueError(f"{name}[{idx}]: expected [exp, coeff]")
        e = _require_int(item[0], f"{name}[{idx}][0]")
        c = _require_int(item[1], f"{name}[{idx}][1]")
        if e < 1 or e > a or e in seen_e or not (1 <= c < F.size):
            raise ValueError(f"{name}[{idx}]: invalid additive term ({e}, {c})")
        # e must be a power of p
        tmp = e
        while tmp % F.p == 0:
            tmp //= F.p
        if tmp != 1:
            raise ValueError(f"{name}[{idx}]: exponent {e} is not a power of p={F.p}")
        seen_e.add(e)
        terms.append((e, c))
        if e == 1:
            has_lin = True
        if e == a:
            has_top = True
    if not (has_lin and has_top):
        raise ValueError(f"{name}: additive polynomial must include both degree-1 and degree-{a} terms")
    return terms


def _eval_additive(F: ExactFiniteField, terms: list[tuple[int, int]], y: int) -> int:
    acc = 0
    for e, c in terms:
        acc = F.add(acc, F.mul(c, F.pow(y, e)))
    return acc


@functools.lru_cache(maxsize=256)
def compute_feng_rao_order_bound(gens: tuple[int, ...], expected_g: int, t: int) -> tuple[int, int]:
    """Exact Feng-Rao order bound d_ORD(t) and t-th pole order rho_{t-1} for Weierstrass semigroup."""
    if t < 1:
        raise ValueError("t must be >= 1")
    lim = max(gens) * (t + expected_g + 4) + 20
    in_h = [False] * (lim + 1)
    in_h[0] = True
    for s in range(lim + 1):
        if in_h[s]:
            for g_val in gens:
                ns = s + g_val
                if ns <= lim:
                    in_h[ns] = True
    semigroup = [s for s in range(lim + 1) if in_h[s]]
    gaps = [s for s in range(lim + 1) if not in_h[s]]
    if len(gaps) != expected_g:
        raise ValueError(f"Semigroup {gens} has {len(gaps)} gaps != expected genus {expected_g}")
    rho_tm1 = semigroup[t - 1]
    # d_ORD(t) = min_{l >= t} |{(a, b) in H x H : a + b = rho_l}|
    max_check = min(len(semigroup), t + 2 * expected_g + 4)
    best = 10**9
    for l_idx in range(t, max_check):
        target = semigroup[l_idx]
        nu = 0
        for a in semigroup:
            if a > target:
                break
            if in_h[target - a]:
                nu += 1
        if nu < best:
            best = nu
    return best, rho_tm1


def _cab_monomials(a: int, b: int, max_pole: int) -> list[tuple[int, int, int]]:
    out: list[tuple[int, int, int]] = []
    for j in range(a):
        pj = j * b
        if pj > max_pole:
            break
        for i in range((max_pole - pj) // a + 1):
            out.append((i * a + pj, i, j))
    out.sort()
    return out


def _eval_cab_rows(F: ExactFiniteField, a: int, b: int, max_pole: int, pts: list[tuple[int, int]]) -> list[list[int]]:
    n = len(pts)
    mons = _cab_monomials(a, b, max_pole)
    if not mons:
        return []
    max_i = max(mi for _, mi, _ in mons)
    x_pows = [[1] * n for _ in range(max_i + 1)]
    for i in range(1, max_i + 1):
        prev = x_pows[i - 1]
        x_pows[i] = [F.mul(prev[idx], pts[idx][0]) for idx in range(n)]
    y_pows = [[1] * n for _ in range(a)]
    for j in range(1, a):
        prev = y_pows[j - 1]
        y_pows[j] = [F.mul(prev[idx], pts[idx][1]) for idx in range(n)]
    return [
        [F.mul(x_pows[mi][idx], y_pows[mj][idx]) for idx in range(n)]
        for (_, mi, mj) in mons
    ]


def _validate_cab_equation_and_points(
    F2: ExactFiniteField,
    eq_type: Any,
    a: int,
    b: int,
    f_coeffs_raw: Any,
    y_terms_raw: Any,
    h_coeffs_raw: Any,
    pts_raw: Any,
    expected_n: int,
    wid: str,
) -> tuple[int, list[tuple[int, int]]]:
    if eq_type not in CAB_EQ_TYPES:
        raise ValueError(f"{wid}: unsupported eq_type {eq_type!r}")
    if a < 2 or b < 2 or math.gcd(a, b) != 1:
        raise ValueError(f"{wid}: require a, b >= 2 coprime, got ({a}, {b})")
    g = (a - 1) * (b - 1) // 2
    Q = F2.size
    f_coeffs = _validate_poly_coeffs(f_coeffs_raw, F2, b, f"{wid}.f_coeffs")
    y_terms: list[tuple[int, int]] = []
    h_coeffs: list[int] = []
    if eq_type == "kummer":
        if a % F2.p == 0 or y_terms_raw is not None or h_coeffs_raw is not None:
            raise ValueError(f"{wid}: invalid kummer curve parameters")
        if not _fq_is_squarefree(F2, f_coeffs):
            raise ValueError(f"{wid}: kummer f(x) is not squarefree")
    elif eq_type == "additive":
        if b % F2.p == 0 or h_coeffs_raw is not None:
            raise ValueError(f"{wid}: invalid additive curve parameters")
        y_terms = _validate_additive_y_terms(y_terms_raw, F2, a, f"{wid}.y_terms")
    else:  # char2_hyperelliptic: y^2 + h(x)*y = f(x), a=2, odd b=2g+1, deg(h) <= g
        if F2.p != 2 or a != 2 or b % 2 != 1 or y_terms_raw is not None:
            raise ValueError(f"{wid}: invalid char2_hyperelliptic parameters")
        if not isinstance(h_coeffs_raw, list) or not (1 <= len(h_coeffs_raw) <= g + 1):
            raise ValueError(f"{wid}: invalid h_coeffs")
        h_coeffs = [_require_int(c, f"{wid}.h_coeffs[{i}]") for i, c in enumerate(h_coeffs_raw)]
        if any(not (0 <= c < Q) for c in h_coeffs) or not any(h_coeffs):
            raise ValueError(f"{wid}: h_coeffs must be nonzero over F_{Q}")
        # Check smoothness over F_{q^2}-bar: gcd(h, h'*y + f') -> for char 2, singular iff exists x with h(x)=0 and h'(x)^2*f(x) + f'(x)^2 = 0
        # Compute R(x) = h'(x)^2 * f(x) + f'(x)^2 mod h(x)
        h_s = _fq_poly_strip(h_coeffs)
        if len(h_s) > 1:
            hd = _fq_poly_deriv(F2, h_s)
            fd = _fq_poly_deriv(F2, f_coeffs)
            # In char 2, p(x)^2 has even powers with squared coeffs
            def sq_poly(pp: list[int]) -> list[int]:
                if not pp:
                    return []
                res = [0] * (2 * len(pp) - 1)
                for idx, val in enumerate(pp):
                    if val:
                        res[2 * idx] = F2.mul(val, val)
                return res
            hd2 = sq_poly(hd)
            fd2 = sq_poly(fd)
            # hd2 * f_coeffs + fd2
            prod = [0] * (len(hd2) + len(f_coeffs)) if hd2 else []
            for i, ai in enumerate(hd2):
                if ai:
                    for j, bj in enumerate(f_coeffs):
                        if bj:
                            prod[i + j] = F2.add(prod[i + j], F2.mul(ai, bj))
            L = max(len(prod), len(fd2))
            comb = [F2.add(prod[i] if i < len(prod) else 0, fd2[i] if i < len(fd2) else 0) for i in range(L)]
            if len(_fq_poly_gcd(F2, h_s, comb)) > 1:
                raise ValueError(f"{wid}: char2_hyperelliptic curve is singular")

    if not isinstance(pts_raw, list) or len(pts_raw) != expected_n:
        raise ValueError(f"{wid}: pts must have length {expected_n}")
    pts: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()
    for idx, pt in enumerate(pts_raw):
        if not isinstance(pt, list) or len(pt) != 2:
            raise ValueError(f"{wid}.pts[{idx}]: expected [x, y]")
        x = _require_int(pt[0], f"{wid}.pts[{idx}][0]")
        y = _require_int(pt[1], f"{wid}.pts[{idx}][1]")
        if not (0 <= x < Q and 0 <= y < Q) or (x, y) in seen:
            raise ValueError(f"{wid}.pts[{idx}]: invalid/duplicate point")
        seen.add((x, y))
        rhs = F2.eval_poly(f_coeffs, x)
        if eq_type == "kummer":
            if F2.pow(y, a) != rhs:
                raise ValueError(f"{wid}.pts[{idx}] not on kummer curve")
        elif eq_type == "additive":
            if _eval_additive(F2, y_terms, y) != rhs:
                raise ValueError(f"{wid}.pts[{idx}] not on additive curve")
        else:
            lhs = F2.add(F2.mul(y, y), F2.mul(F2.eval_poly(h_coeffs, x), y))
            if lhs != rhs:
                raise ValueError(f"{wid}.pts[{idx}] not on char2_hyperelliptic curve")
        pts.append((x, y))
    return g, pts


def _check_twisted_orthogonality(
    F2: ExactFiniteField,
    eval_rows: list[list[int]],
    weights: list[int],
    twist_pow: int,
    wid: str,
    label: str,
    *,
    full_basis_rows: list[list[int]] | None = None,
) -> None:
    n = len(weights)
    if full_basis_rows is not None:
        for idx, row in enumerate(full_basis_rows):
            acc = 0
            for j in range(n):
                if row[j]:
                    acc = F2.add(acc, F2.mul(weights[j], row[j]))
            if acc != 0:
                raise ValueError(f"{wid}: {label} full-space orthogonality failed at basis {idx}")
        return
    t = len(eval_rows)
    tw_tbl = [F2.pow(x, twist_pow) for x in range(F2.size)]
    tw_rows = [[tw_tbl[v] for v in row] for row in eval_rows]
    for i in range(t):
        ri = eval_rows[i]
        wri = [F2.mul(weights[j], ri[j]) if ri[j] else 0 for j in range(n)]
        for j_idx in range(t):
            rj = tw_rows[j_idx]
            acc = 0
            for c in range(n):
                if wri[c] and rj[c]:
                    acc = F2.add(acc, F2.mul(wri[c], rj[c]))
            if acc != 0:
                raise ValueError(f"{wid}: {label} orthogonality failed at ({i}, {j_idx})")


def _check_euclidean_cross_orthogonality(
    F2: ExactFiniteField,
    rows1: list[list[int]],
    rows2: list[list[int]],
    lam: list[int],
    wid: str,
    *,
    full_basis_rows: list[list[int]] | None = None,
) -> None:
    n = len(lam)
    if full_basis_rows is not None:
        for idx, row in enumerate(full_basis_rows):
            acc = 0
            for j in range(n):
                if row[j]:
                    acc = F2.add(acc, F2.mul(lam[j], row[j]))
            if acc != 0:
                raise ValueError(f"{wid}: cross-orthogonality failed at basis {idx}")
        return
    for i, r1 in enumerate(rows1):
        wr1 = [F2.mul(lam[j], r1[j]) if r1[j] else 0 for j in range(n)]
        for j_idx, r2 in enumerate(rows2):
            acc = 0
            for c in range(n):
                if wr1[c] and r2[c]:
                    acc = F2.add(acc, F2.mul(wr1[c], r2[c]))
            if acc != 0:
                raise ValueError(f"{wid}: cross-orthogonality failed at ({i}, {j_idx})")


def _validate_grs_S_and_p_poly(
    F2: ExactFiniteField,
    S_raw: Any,
    p_poly_raw: Any,
    N: int,
    t1: int,
    t2: int,
    wid: str,
) -> list[int | str]:
    Q = F2.size
    if not isinstance(S_raw, list) or len(S_raw) != N:
        raise ValueError(f"{wid}: S must have length {N}")
    S_pts: list[int | str] = []
    seen: set[int | str] = set()
    has_inf = False
    for idx, x in enumerate(S_raw):
        if x == "inf":
            if has_inf:
                raise ValueError(f"{wid}: duplicate 'inf' in S")
            has_inf = True
            S_pts.append("inf")
        else:
            xi = _require_int(x, f"{wid}.S[{idx}]")
            if not (0 <= xi < Q) or xi in seen:
                raise ValueError(f"{wid}: invalid/duplicate S[{idx}]={xi}")
            seen.add(xi)
            S_pts.append(xi)
    if has_inf:
        if p_poly_raw is None:
            raise ValueError(f"{wid}: p_poly required when 'inf' in S")
        req_deg = N - t1 - t2
        if req_deg == 0:
            if p_poly_raw != [1]:
                raise ValueError(f"{wid}: p_poly must be [1] when t1 + t2 == N")
        else:
            p_coeffs = _validate_poly_coeffs(p_poly_raw, F2, req_deg, f"{wid}.p_poly")
            if p_coeffs[-1] != 1:
                raise ValueError(f"{wid}: p_poly must be monic")
            for x in S_pts:
                if x != "inf" and F2.eval_poly(p_coeffs, x) == 0:
                    raise ValueError(f"{wid}: p_poly vanishes at S point {x}")
    else:
        if p_poly_raw is not None:
            raise ValueError(f"{wid}: p_poly must be null for affine S")
    return S_pts


def _ec_discriminant(F: ExactFiniteField, curve: tuple[int, int, int, int, int]) -> int:
    a1, a2, a3, a4, a6 = curve
    b2 = F.add(F.mul(a1, a1), F.mul(4 % F.p, a2))
    b4 = F.add(F.mul(2 % F.p, a4), F.mul(a1, a3))
    b6 = F.add(F.mul(a3, a3), F.mul(4 % F.p, a6))
    b8 = F.sub(
        F.sub(
            F.add(F.add(F.mul(F.mul(a1, a1), a6), F.mul(4 % F.p, F.mul(a2, a6))), F.mul(a2, F.mul(a3, a3))),
            F.mul(a1, F.mul(a3, a4)),
        ),
        F.mul(a4, a4),
    )
    t1 = F.mul(F.mul(b2, b2), b8)
    t2 = F.mul(8 % F.p, F.pow(b4, 3))
    t3 = F.mul(27 % F.p, F.mul(b6, b6))
    t4 = F.mul(9 % F.p, F.mul(b2, F.mul(b4, b6)))
    return F.sub(F.sub(F.add(F.neg(t1), t4), t2), t3)


def _ec_on_curve(F: ExactFiniteField, curve: tuple[int, int, int, int, int], pt: tuple[int, int]) -> bool:
    a1, a2, a3, a4, a6 = curve
    x, y = pt
    lhs = F.add(F.add(F.mul(y, y), F.mul(F.mul(a1, x), y)), F.mul(a3, y))
    rhs = F.add(F.add(F.add(F.pow(x, 3), F.mul(a2, F.mul(x, x))), F.mul(a4, x)), a6)
    return lhs == rhs


def _ec_neg(F: ExactFiniteField, curve: tuple[int, int, int, int, int], pt: tuple[int, int] | None) -> tuple[int, int] | None:
    if pt is None:
        return None
    a1, _, a3, _, _ = curve
    x, y = pt
    return (x, F.neg(F.add(F.add(y, F.mul(a1, x)), a3)))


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
        if Q == _ec_neg(F, curve, P):
            return None
        num = F.sub(
            F.add(F.add(F.mul(3 % F.p, F.mul(x1, x1)), F.mul(2 % F.p, F.mul(a2, x1))), a4),
            F.mul(a1, y1),
        )
        den = F.add(F.add(F.mul(2 % F.p, y1), F.mul(a1, x1)), a3)
        if den == 0:
            return None
        lam = F.mul(num, F.inv(den))
    else:
        lam = F.mul(F.sub(y2, y1), F.inv(F.sub(x2, x1)))
    x3 = F.sub(F.sub(F.sub(F.add(F.mul(lam, lam), F.mul(a1, lam)), a2), x1), x2)
    y3 = F.neg(F.add(F.add(F.add(F.mul(lam, F.sub(x3, x1)), y1), F.mul(a1, x3)), a3))
    return (x3, y3)


def _ec_mul(
    F: ExactFiniteField,
    curve: tuple[int, int, int, int, int],
    P: tuple[int, int] | None,
    k: int,
) -> tuple[int, int] | None:
    if k < 0:
        P = _ec_neg(F, curve, P)
        k = -k
    res: tuple[int, int] | None = None
    cur = P
    while k > 0:
        if k & 1:
            res = _ec_add(F, curve, res, cur)
        k >>= 1
        if k:
            cur = _ec_add(F, curve, cur, cur)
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
    n = len(pts)
    rows: list[list[int]] = [[1] * n]
    if Q_pt is None:
        for deg_pole in range(2, t + 1):
            if deg_pole % 2 == 0:
                e = deg_pole // 2
                rows.append([F2.pow(x, e) for x, _ in pts])
            else:
                e = (deg_pole - 3) // 2
                rows.append([F2.mul(F2.pow(x, e), y) for x, y in pts])
    else:
        # L((t-1)*O + Q_pt): pole orders at O up to t-1 PLUS simple pole at Q_pt via (y - y_Q)/(x - x_Q)
        # Wait: standard basis of L((t-1)*O + Q_pt) (dim t):
        # 1, (y + a1*x + a3 + y_Q)/(x - x_Q), x, y, x^2, x*y, ...
        a1, _, a3, _, _ = curve
        xq, yq = Q_pt
        neg_q = _ec_neg(F2, curve, Q_pt)
        if not (neg_q is not None):
            raise ValueError("invalid certificate invariant")
        _, y_neg = neg_q
        # Function with simple pole at Q_pt and simple pole at O: (y - y_neg) / (x - xq)
        # Check: vanishes at neg_q (canceling the pole at x = xq!), has simple pole at Q_pt and simple pole at O!
        f_q = []
        for x, y in pts:
            if x == xq:
                # Then (x, y) must be neg_q! Evaluate slope of tangent at neg_q (limiting value)
                # Derivative of y^2 + (a1*x+a3)y = x^3+a2*x^2+a4*x+a6 at neg_q:
                _, a2, _, a4, _ = curve
                num = F2.sub(
                    F2.add(F2.add(F2.mul(3 % F2.p, F2.mul(x, x)), F2.mul(2 % F2.p, F2.mul(a2, x))), a4),
                    F2.mul(a1, y),
                )
                den = F2.add(F2.add(F2.mul(2 % F2.p, y), F2.mul(a1, x)), a3)
                f_q.append(F2.mul(num, F2.inv(den)))
            else:
                f_q.append(F2.mul(F2.sub(y, y_neg), F2.inv(F2.sub(x, xq))))
        rows.append(f_q)
        for deg_pole in range(2, t):
            if deg_pole % 2 == 0:
                e = deg_pole // 2
                rows.append([F2.pow(x, e) for x, _ in pts])
            else:
                e = (deg_pole - 3) // 2
                rows.append([F2.mul(F2.pow(x, e), y) for x, y in pts])
    if len(rows) != t:
        raise ValueError(f"{wid}: elliptic basis size {len(rows)} != t={t}")
    if F2.rank(rows) != t:
        raise ValueError(f"{wid}: elliptic evaluation matrix does not have full rank t={t}")
    _check_twisted_orthogonality(F2, rows, w_vec, q, wid, "elliptic_hermitian_mds")


def _verify_frob_pfaffian_ag(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
        "a", "b", "t", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "c",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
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
    if not _is_prime(p) or m < 2 or q != p ** m:
        raise ValueError(f"{wid}: frob_pfaffian_ag requires composite q=p^m, m>=2")
    if not pure or t < 1 or k != n - 2 * t or k < 0 or d < 1:
        raise ValueError(f"{wid}: invalid frob_pfaffian_ag parameters")
    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    g, pts = _validate_cab_equation_and_points(
        F2, wit["eq_type"], a, b, wit["f_coeffs"], wit["y_terms"], wit["h_coeffs"], wit["pts"], n, wid
    )
    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    c_raw = wit["c"]
    if not isinstance(c_raw, list) or len(c_raw) != n:
        raise ValueError(f"{wid}: c must have length {n}")
    c_vec = []
    for idx, ci_raw in enumerate(c_raw):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q) or rank_tbl[ci] != full_rk:
            raise ValueError(f"{wid}: site {idx} c={ci} rank != {full_rk}")
        c_vec.append(ci)
    d_ord, rho_tm1 = compute_feng_rao_order_bound((a, b), g, t)
    if d > d_ord:
        raise ValueError(f"{wid}: d={d} > Feng-Rao bound {d_ord}")
    max_pole = (p + 1) * rho_tm1
    full_rows = _eval_cab_rows(F2, a, b, max_pole, pts)
    eval_t = full_rows[:t]
    if rho_tm1 >= n and F2.rank(eval_t) != t:
        raise ValueError(f"{wid}: evaluation rank != t={t}")
    _check_twisted_orthogonality(
        F2, eval_t, c_vec, p, wid, "frob_pfaffian_ag",
        full_basis_rows=full_rows if max_pole <= n + 2 * g - 2 else None,
    )
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_frob_plotkin_grs(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "N", "t1", "t2", "mod_poly", "S", "c", "p_poly",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    N = _require_int(wit["N"], f"{wid}.N")
    t1 = _require_int(wit["t1"], f"{wid}.t1")
    t2 = _require_int(wit["t2"], f"{wid}.t2")
    if not _is_prime(p) or m < 2 or q != p ** m:
        raise ValueError(f"{wid}: frob_plotkin_grs requires composite q=p^m, m>=2")
    if not pure or n != 2 * N or t1 < 1 or t2 < 1 or t1 + t2 > N or k != 2 * N - 2 * (t1 + t2) or d < 1:
        raise ValueError(f"{wid}: invalid frob_plotkin_grs parameters")
    d_bound = min(2 * (t1 + 1), t2 + 1)
    if d > d_bound:
        raise ValueError(f"{wid}: d={d} > Plotkin bound {d_bound}")
    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    S_pts = _validate_grs_S_and_p_poly(F2, wit["S"], wit["p_poly"], N, t1, t2, wid)
    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    c_raw = wit["c"]
    if not isinstance(c_raw, list) or len(c_raw) != N:
        raise ValueError(f"{wid}: c must have length {N}")
    c_vec = []
    for idx, ci_raw in enumerate(c_raw):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q) or rank_tbl[ci] != full_rk:
            raise ValueError(f"{wid}: site {idx} rank != {full_rk}")
        c_vec.append(ci)
    exps = sorted({a + p * b for a in range(t1) for b in range(t1)})
    inf_exp = (p + 1) * (t1 - 1)
    for mom in exps:
        acc = 0
        for x, ci in zip(S_pts, c_vec):
            pw = (1 if mom == inf_exp else 0) if x == "inf" else F2.pow(x, mom)
            if pw:
                acc = F2.add(acc, F2.mul(ci, pw))
        if acc != 0:
            raise ValueError(f"{wid}: Frobenius moment {mom} != 0 (got {acc})")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_frob_plotkin_ag(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
        "N", "a", "b", "t1", "t2", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "c", "lam",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    N = _require_int(wit["N"], f"{wid}.N")
    a = _require_int(wit["a"], f"{wid}.a")
    b = _require_int(wit["b"], f"{wid}.b")
    t1 = _require_int(wit["t1"], f"{wid}.t1")
    t2 = _require_int(wit["t2"], f"{wid}.t2")
    if not _is_prime(p) or m < 2 or q != p ** m:
        raise ValueError(f"{wid}: frob_plotkin_ag requires composite q=p^m, m>=2")
    if not pure or n != 2 * N or t1 < 1 or t2 < 1 or t1 + t2 > N or k != 2 * N - 2 * (t1 + t2) or d < 1:
        raise ValueError(f"{wid}: invalid frob_plotkin_ag parameters")
    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    g, pts = _validate_cab_equation_and_points(
        F2, wit["eq_type"], a, b, wit["f_coeffs"], wit["y_terms"], wit["h_coeffs"], wit["pts"], N, wid
    )
    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m
    c_raw, lam_raw = wit["c"], wit["lam"]
    if not isinstance(c_raw, list) or len(c_raw) != N or not isinstance(lam_raw, list) or len(lam_raw) != N:
        raise ValueError(f"{wid}: c and lam must have length {N}")
    c_vec, lam_vec = [], []
    for idx in range(N):
        ci = _require_int(c_raw[idx], f"{wid}.c[{idx}]")
        li = _require_int(lam_raw[idx], f"{wid}.lam[{idx}]")
        if not (1 <= ci < Q) or rank_tbl[ci] != full_rk:
            raise ValueError(f"{wid}: site {idx} c rank != {full_rk}")
        if not (1 <= li < Q):
            raise ValueError(f"{wid}: site {idx} lam={li} out of range")
        c_vec.append(ci)
        lam_vec.append(li)
    d1, rho1 = compute_feng_rao_order_bound((a, b), g, t1)
    d2, rho2 = compute_feng_rao_order_bound((a, b), g, t2)
    if d > min(2 * d1, d2):
        raise ValueError(f"{wid}: d={d} > Plotkin AG bound {min(2 * d1, d2)}")
    max_pole = max((p + 1) * rho1, rho1 + rho2)
    full_rows = _eval_cab_rows(F2, a, b, max_pole, pts)
    rows1, rows2 = full_rows[:t1], full_rows[:t2]
    if rho1 >= N and F2.rank(rows1) != t1:
        raise ValueError(f"{wid}: rank(H1) != t1")
    if rho2 >= N and F2.rank(rows2) != t2:
        raise ValueError(f"{wid}: rank(G2) != t2")
    frob_pole = (p + 1) * rho1
    mons_f = len(_cab_monomials(a, b, frob_pole))
    _check_twisted_orthogonality(
        F2, rows1, c_vec, p, wid, "frob_plotkin_ag H1",
        full_basis_rows=full_rows[:mons_f] if frob_pole <= N + 2 * g - 2 else None,
    )
    cross_pole = rho1 + rho2
    mons_c = len(_cab_monomials(a, b, cross_pole))
    _check_euclidean_cross_orthogonality(
        F2, rows1, rows2, lam_vec, wid,
        full_basis_rows=full_rows[:mons_c] if cross_pole <= N + 2 * g - 2 else None,
    )
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "additive_stabilizer", "parents": [],
    }


def _verify_hermitian_plotkin_grs(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "N", "t1", "t2", "mod_poly", "S", "w", "p_poly",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    N = _require_int(wit["N"], f"{wid}.N")
    t1 = _require_int(wit["t1"], f"{wid}.t1")
    t2 = _require_int(wit["t2"], f"{wid}.t2")
    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    if not pure or n != 2 * N or t1 < 1 or t2 < 1 or t1 + t2 > N or k != 2 * N - 2 * (t1 + t2) or d < 1:
        raise ValueError(f"{wid}: invalid hermitian_plotkin_grs parameters")
    if d > min(2 * (t1 + 1), t2 + 1):
        raise ValueError(f"{wid}: d={d} > Plotkin bound {min(2 * (t1 + 1), t2 + 1)}")
    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    S_pts = _validate_grs_S_and_p_poly(F2, wit["S"], wit["p_poly"], N, t1, t2, wid)
    w_raw = wit["w"]
    if not isinstance(w_raw, list) or len(w_raw) != N:
        raise ValueError(f"{wid}: w must have length {N}")
    w_vec = []
    for idx, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}.w[{idx}]={wi} is not in F_{q}*")
        w_vec.append(wi)
    exps = sorted({a + q * b for a in range(t1) for b in range(t1)})
    inf_exp = (q + 1) * (t1 - 1)
    for mom in exps:
        acc = 0
        for x, wi in zip(S_pts, w_vec):
            pw = (1 if mom == inf_exp else 0) if x == "inf" else F2.pow(x, mom)
            if pw:
                acc = F2.add(acc, F2.mul(wi, pw))
        if acc != 0:
            raise ValueError(f"{wid}: Hermitian GRS moment {mom} != 0 (got {acc})")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_hermitian_plotkin_ag(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "eq_type", "q", "p", "m", "n", "k", "d", "pure",
        "N", "a", "b", "t1", "t2", "mod_poly", "f_coeffs", "y_terms", "h_coeffs", "pts", "w", "lam",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    N = _require_int(wit["N"], f"{wid}.N")
    a = _require_int(wit["a"], f"{wid}.a")
    b = _require_int(wit["b"], f"{wid}.b")
    t1 = _require_int(wit["t1"], f"{wid}.t1")
    t2 = _require_int(wit["t2"], f"{wid}.t2")
    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    if not pure or n != 2 * N or t1 < 1 or t2 < 1 or t1 + t2 > N or k != 2 * N - 2 * (t1 + t2) or d < 1:
        raise ValueError(f"{wid}: invalid hermitian_plotkin_ag parameters")
    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    g, pts = _validate_cab_equation_and_points(
        F2, wit["eq_type"], a, b, wit["f_coeffs"], wit["y_terms"], wit["h_coeffs"], wit["pts"], N, wid
    )
    w_raw, lam_raw = wit["w"], wit["lam"]
    if not isinstance(w_raw, list) or len(w_raw) != N or not isinstance(lam_raw, list) or len(lam_raw) != N:
        raise ValueError(f"{wid}: w and lam must have length {N}")
    w_vec, lam_vec = [], []
    for idx in range(N):
        wi = _require_int(w_raw[idx], f"{wid}.w[{idx}]")
        li = _require_int(lam_raw[idx], f"{wid}.lam[{idx}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}.w[{idx}]={wi} is not in F_{q}*")
        if not (1 <= li < Q):
            raise ValueError(f"{wid}.lam[{idx}]={li} out of range")
        w_vec.append(wi)
        lam_vec.append(li)
    d1, rho1 = compute_feng_rao_order_bound((a, b), g, t1)
    d2, rho2 = compute_feng_rao_order_bound((a, b), g, t2)
    if d > min(2 * d1, d2):
        raise ValueError(f"{wid}: d={d} > Hermitian Plotkin AG bound {min(2 * d1, d2)}")
    max_pole = max((q + 1) * rho1, rho1 + rho2)
    full_rows = _eval_cab_rows(F2, a, b, max_pole, pts)
    rows1, rows2 = full_rows[:t1], full_rows[:t2]
    if rho1 >= N and F2.rank(rows1) != t1:
        raise ValueError(f"{wid}: rank(H1) != t1")
    if rho2 >= N and F2.rank(rows2) != t2:
        raise ValueError(f"{wid}: rank(G2) != t2")
    herm_pole = (q + 1) * rho1
    mons_h = len(_cab_monomials(a, b, herm_pole))
    _check_twisted_orthogonality(
        F2, rows1, w_vec, q, wid, "hermitian_plotkin_ag H1",
        full_basis_rows=full_rows[:mons_h] if herm_pole <= N + 2 * g - 2 else None,
    )
    cross_pole = rho1 + rho2
    mons_c = len(_cab_monomials(a, b, cross_pole))
    _check_euclidean_cross_orthogonality(
        F2, rows1, rows2, lam_vec, wid,
        full_basis_rows=full_rows[:mons_c] if cross_pole <= N + 2 * g - 2 else None,
    )
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_elliptic_hermitian_mds(wit: dict[str, Any], *, allow_embedded_id: bool = False) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "t", "mod_poly", "curve", "Q_pt", "g_pt", "h_gens", "pts", "w",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    if not allow_embedded_id and (not isinstance(wid, str) or not WITNESS_ID_RE.match(wid)):
        raise ValueError(f"Invalid witness id {wid!r}")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    t = _require_int(wit["t"], f"{wid}.t")
    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    if not pure or t < 1 or 2 * t > n or k != n - 2 * t or d < 1 or d > t + 1:
        raise ValueError(f"{wid}: invalid elliptic_hermitian_mds parameters")
    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    Q = F2.size
    raw_curve = wit["curve"]
    if not isinstance(raw_curve, list) or len(raw_curve) != 5:
        raise ValueError(f"{wid}.curve: expected [a1, a2, a3, a4, a6]")
    curve = tuple(_require_int(v, f"{wid}.curve[{i}]") for i, v in enumerate(raw_curve))
    if any(not (0 <= v < Q) for v in curve) or _ec_discriminant(F2, curve) == 0:
        raise ValueError(f"{wid}: singular or invalid elliptic curve")

    def parse_pt(raw: Any, name: str) -> tuple[int, int]:
        if not isinstance(raw, list) or len(raw) != 2:
            raise ValueError(f"{name}: expected [x, y]")
        x = _require_int(raw[0], f"{name}[0]")
        y = _require_int(raw[1], f"{name}[1]")
        if not (0 <= x < Q and 0 <= y < Q) or not _ec_on_curve(F2, curve, (x, y)):
            raise ValueError(f"{name}: point ({x},{y}) not on curve")
        return (x, y)

    Q_pt = None if wit["Q_pt"] is None else parse_pt(wit["Q_pt"], f"{wid}.Q_pt")
    if Q_pt is not None and _ec_neg(F2, curve, Q_pt) == Q_pt:
        raise ValueError(f"{wid}: 2-torsion Q_pt forbidden")
    g_pt = parse_pt(wit["g_pt"], f"{wid}.g_pt")
    raw_hg = wit["h_gens"]
    if not isinstance(raw_hg, list) or not (1 <= len(raw_hg) <= 8):
        raise ValueError(f"{wid}.h_gens: invalid subgroup generator list")
    h_gens = [parse_pt(gp, f"{wid}.h_gens[{i}]") for i, gp in enumerate(raw_hg)]

    # Generate exact subgroup H = <h_gens> with Hasse cap
    max_e = Q + 1 + 2 * int(math.isqrt(Q)) + 2
    H_set: set[tuple[int, int] | None] = {None}
    frontier: list[tuple[int, int] | None] = [None]
    while frontier:
        cur = frontier.pop()
        for gp in h_gens:
            nxt = _ec_add(F2, curve, cur, gp)
            if nxt not in H_set:
                H_set.add(nxt)
                frontier.append(nxt)
                if len(H_set) > max_e:
                    raise ValueError(f"{wid}: subgroup exceeded Hasse bound")

    # Exact MDS obstruction: t * g_pt - Q_pt NOT in H_set!
    tg = _ec_mul(F2, curve, g_pt, t)
    diff = _ec_add(F2, curve, tg, _ec_neg(F2, curve, Q_pt))
    if diff in H_set:
        raise ValueError(f"{wid}: MDS coset obstruction violated (t*g - Q_pt in H)")

    neg_g = _ec_neg(F2, curve, g_pt)
    pts_raw, w_raw = wit["pts"], wit["w"]
    if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: pts and w must have length {n}")
    pts: list[tuple[int, int]] = []
    seen_pts: set[tuple[int, int]] = set()
    for i, pr in enumerate(pts_raw):
        pt = parse_pt(pr, f"{wid}.pts[{i}]")
        if pt in seen_pts or (Q_pt is not None and pt == Q_pt):
            raise ValueError(f"{wid}: duplicate/pole point pts[{i}]")
        if _ec_add(F2, curve, pt, neg_g) not in H_set:
            raise ValueError(f"{wid}: pts[{i}] not in coset g_pt + H")
        seen_pts.add(pt)
        pts.append(pt)
    w_vec = []
    for i, wr in enumerate(w_raw):
        wi = _require_int(wr, f"{wid}.w[{i}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}: w[{i}]={wi} not in F_{q}*")
        w_vec.append(wi)
    _ec_eval_and_check_hermitian(F2, q, curve, Q_pt, pts, w_vec, t, wid)
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_pure_shorten(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure", "steps", "parent"}
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    steps = _require_int(wit["steps"], f"{wid}.steps")
    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    if not pure or steps < 1 or d < 1:
        raise ValueError(f"{wid}: pure_shorten requires pure=True, steps>=1, d>=1")
    parent = wit["parent"]
    if not isinstance(parent, dict) or parent.get("kind") != "elliptic_hermitian_mds":
        raise ValueError(f"{wid}: pure_shorten parent must be elliptic_hermitian_mds")
    pres = _verify_elliptic_hermitian_mds(parent, allow_embedded_id=True)
    if pres["q"] != q or parent.get("p") != p or parent.get("m") != m or steps >= pres["d"]:
        raise ValueError(f"{wid}: invalid parent alphabet or steps")
    if n != pres["n"] - steps or k != pres["k"] + steps or d > pres["d"] - steps:
        raise ValueError(f"{wid}: invalid pure_shorten parameters")
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq_linear_stabilizer", "parents": [],
    }


def _verify_qt_cx_hermitian(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify exact Hermitian-SO lambda-QT Construction X matrix over F_{q^2}.

    Independently verifies from first principles:
      1. Exact irreducible mod_poly & field F_{q^2} (q^2 <= 16)
      2. Exact full row rank t and Hermitian self-orthogonality H H^dagger == 0
      3. Exact unitary monomial automorphism P_sigma (lambda-constacyclic shift on B
         blocks of length m, unitary scalar aux_scales[j] on each of e aux cols)
         preserving rowspace(H): rank([H; H * P_sigma]) == t
      4. Exact MITM syndrome distance proof showing NO nonzero codeword of C^{perp_H}
         has Hamming weight <= d - 1 (exploiting the verified unitary monomial orbit).
    """
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "t", "B", "m_blk", "e", "lam", "aux_scales", "mod_poly", "H",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    t = _require_int(wit["t"], f"{wid}.t")
    B = _require_int(wit["B"], f"{wid}.B")
    m_blk = _require_int(wit["m_blk"], f"{wid}.m_blk")
    e = _require_int(wit["e"], f"{wid}.e")
    lam = _require_int(wit["lam"], f"{wid}.lam")

    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    Q = q * q
    if Q > MAX_QT_CX_FIELD:
        raise ValueError(f"{wid}: qt_cx_hermitian requires q^2 <= {MAX_QT_CX_FIELD}, got {Q}")
    if not pure or B < 1 or m_blk < 2 or e < 0 or n != B * m_blk + e:
        raise ValueError(f"{wid}: invalid block geometry n={n}, B={B}, m_blk={m_blk}, e={e}")
    if t < 1 or 2 * t > n or k != n - 2 * t or not (3 <= d <= MAX_QT_CX_D):
        raise ValueError(f"{wid}: invalid parameters t={t}, k={k}, d={d}")

    mod_poly = _validate_mod_poly(wit["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    if not (mod_poly is not None):
        raise ValueError("invalid certificate invariant")
    F2 = _get_field(p, mod_poly)
    if not (1 <= lam < Q) or F2.pow(lam, q + 1) != 1:
        raise ValueError(f"{wid}: lam={lam} must satisfy lam^(q+1) == 1")

    raw_sc = wit["aux_scales"]
    if not isinstance(raw_sc, list) or len(raw_sc) != e:
        raise ValueError(f"{wid}: aux_scales must have length {e}")
    aux_scales = [_require_int(v, f"{wid}.aux_scales[{i}]") for i, v in enumerate(raw_sc)]
    for idx, sc in enumerate(aux_scales):
        if not (1 <= sc < Q) or F2.pow(sc, q + 1) != 1:
            raise ValueError(f"{wid}.aux_scales[{idx}]={sc} must satisfy sc^(q+1) == 1")

    raw_H = wit["H"]
    if not isinstance(raw_H, list) or len(raw_H) != t:
        raise ValueError(f"{wid}: H must have {t} rows")
    H: list[list[int]] = []
    for r_idx, row in enumerate(raw_H):
        if not isinstance(row, list) or len(row) != n:
            raise ValueError(f"{wid}.H[{r_idx}]: expected length {n}")
        r_vals = [_require_int(v, f"{wid}.H[{r_idx}][{c}]") for c, v in enumerate(row)]
        if any(not (0 <= v < Q) for v in r_vals):
            raise ValueError(f"{wid}.H[{r_idx}]: entry outside [0, {Q})")
        H.append(r_vals)

    # 1. Exact full row rank
    if F2.rank(H) != t:
        raise ValueError(f"{wid}: rank(H) != t={t}")

    # 2. Exact Hermitian self-orthogonality H H^dagger == 0
    conj = [F2.pow(x, q) for x in range(Q)]
    mul_t = F2.mul_tbl
    add_t = F2.add_tbl
    if not (mul_t is not None and add_t is not None):
        raise ValueError("invalid certificate invariant")
    for i in range(t):
        hi = H[i]
        for j in range(i, t):
            hj = H[j]
            acc = 0
            for c in range(n):
                av, bv = hi[c], hj[c]
                if av and bv:
                    acc = add_t[acc][mul_t[av][conj[bv]]]
            if acc != 0:
                raise ValueError(f"{wid}: H H^dagger != 0 at ({i}, {j})")

    # 3. Verify exact unitary monomial automorphism P_sigma preserves rowspace(H)
    shifted_rows: list[list[int]] = []
    bm = B * m_blk
    for i in range(t):
        hi = H[i]
        nr = [0] * n
        for b in range(B):
            base = b * m_blk
            nr[base] = mul_t[hi[base + m_blk - 1]][lam]
            for off in range(1, m_blk):
                nr[base + off] = hi[base + off - 1]
        for j in range(e):
            nr[bm + j] = mul_t[hi[bm + j]][aux_scales[j]]
        shifted_rows.append(nr)
    if F2.rank(H + shifted_rows) != t:
        raise ValueError(f"{wid}: claimed unitary monomial automorphism does NOT preserve rowspace(H)")

    # 4. Exact MITM syndrome distance proof (char 2 fast bitpack for F_4 / F_16; general tuple for odd char)
    w_left = (d - 1) // 2
    w_right = (d - 1) - w_left
    if e > 2 * w_left:
        raise ValueError(f"{wid}: e={e} > 2*w_left={2 * w_left} unsupported by orbit-reduced MITM")
    # Note: since w_left <= (d-1)//2, 2*w_left <= d - 1 ALWAYS holds, so ANY collision in table
    # of sums of 1..w_left cols certifies a nonzero codeword of weight <= 2*w_left <= d - 1!
    # Also any codeword supported purely on aux cols has weight <= e <= 2*w_left, so it is caught!
    if F2.p == 2:
        bits = F2.deg  # 2 for F_4, 4 for F_16
        col_syn: list[list[int]] = []
        for c in range(n):
            mults = []
            for s in range(1, Q):
                mask = 0
                ms = mul_t[s]
                for r in range(t):
                    v = ms[H[r][c]]
                    if v:
                        mask |= (v << (bits * r))
                mults.append(mask)
            col_syn.append(mults)
        # Check wt 1
        table: dict[int, int] = {}
        for i in range(n):
            sup = 1 << i
            for k1 in col_syn[i]:
                if k1 == 0 or k1 in table:
                    raise ValueError(f"{wid}: found codeword of weight <= 2")
                table[k1] = sup
        if w_left >= 2:
            for i in range(n):
                mi = 1 << i
                ci = col_syn[i]
                for j in range(i + 1, n):
                    sup = mi | (1 << j)
                    cj = col_syn[j]
                    for k1 in ci:
                        for k2 in cj:
                            kv = k1 ^ k2
                            if kv == 0 or kv in table:
                                raise ValueError(f"{wid}: found codeword of weight <= 4")
                            table[kv] = sup
        if w_left >= 3:
            for i in range(n):
                mi = 1 << i
                ci = col_syn[i]
                for j in range(i + 1, n):
                    mij = mi | (1 << j)
                    cj = col_syn[j]
                    pairs_ij = [k1 ^ k2 for k1 in ci for k2 in cj]
                    for l_idx in range(j + 1, n):
                        sup = mij | (1 << l_idx)
                        cl = col_syn[l_idx]
                        for k12 in pairs_ij:
                            for k3 in cl:
                                kv = k12 ^ k3
                                if kv == 0 or kv in table:
                                    raise ValueError(f"{wid}: found codeword of weight <= 6")
                                table[kv] = sup
        if w_right > w_left:
            # w_right == w_left + 1 (e.g. d=6 -> 2+3; d=8 -> 3+4)
            # Orbit reps: S0 = {0, m_blk, ..., (B-1)*m_blk} with fixed scalar s=1 (index 0)
            # Since |A| = w_right > w_left >= |B|, ANY hit kv in table has distinct support and gives wt <= d - 1!
            S0 = [b * m_blk for b in range(B)]
            if w_right == 2:
                for i0 in S0:
                    k0 = col_syn[i0][0]
                    for j in range(n):
                        if j == i0:
                            continue
                        for k1 in col_syn[j]:
                            kv = k0 ^ k1
                            if kv == 0 or kv in table:
                                raise ValueError(f"{wid}: found codeword of weight <= {d - 1}")
            elif w_right == 3:
                for i0 in S0:
                    k0 = col_syn[i0][0]
                    for j in range(n):
                        if j == i0:
                            continue
                        for k1 in col_syn[j]:
                            k01 = k0 ^ k1
                            for l_idx in range(j + 1, n):
                                if l_idx == i0:
                                    continue
                                for k2 in col_syn[l_idx]:
                                    kv = k01 ^ k2
                                    if kv == 0 or kv in table:
                                        raise ValueError(f"{wid}: found codeword of weight <= {d - 1}")
            elif w_right == 4:
                for i0 in S0:
                    k0 = col_syn[i0][0]
                    for j in range(n):
                        if j == i0:
                            continue
                        for k1 in col_syn[j]:
                            k01 = k0 ^ k1
                            for l_idx in range(j + 1, n):
                                if l_idx == i0:
                                    continue
                                for k2 in col_syn[l_idx]:
                                    k012 = k01 ^ k2
                                    for r_idx in range(l_idx + 1, n):
                                        if r_idx == i0:
                                            continue
                                        for k3 in col_syn[r_idx]:
                                            kv = k012 ^ k3
                                            if kv == 0 or kv in table:
                                                raise ValueError(f"{wid}: found codeword of weight <= {d - 1}")
            else:
                raise ValueError(f"{wid}: unsupported w_right={w_right}")
    else:
        raise ValueError(f"{wid}: odd-characteristic qt_cx_hermitian not enabled")

    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _validate_defining_set(
    raw: Any,
    name: str,
    *,
    modulus: int,
    mult: int,
    step: int,
) -> set[int]:
    if not isinstance(raw, list) or not raw:
        raise ValueError(f"{name}: defining set must be a non-empty list")
    zset: set[int] = set()
    rem_req = 1 % step
    for idx, val in enumerate(raw):
        z = _require_int(val, f"{name}[{idx}]")
        if not (0 <= z < modulus) or z % step != rem_req or z in zset:
            raise ValueError(f"{name}[{idx}]={z} invalid for modulus={modulus}, step={step}")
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
    step: int,
) -> int:
    if not isinstance(cert, dict):
        raise ValueError(f"{name}: cert must be object")
    if not zeros:
        raise ValueError(f"{name}: empty zeros cannot certify d >= 2")
    keys = set(cert.keys())
    if keys != HT_CERT_KEYS and keys != ROOS_CERT_KEYS:
        raise ValueError(f"{name}: invalid HT/Roos keys {sorted(keys)}")
    n_mod = step * n_len
    z0 = _require_int(cert["z0"], f"{name}.z0")
    c1 = _require_int(cert["c1"], f"{name}.c1")
    c2 = _require_int(cert["c2"], f"{name}.c2")
    delta = _require_int(cert["delta"], f"{name}.delta")
    if not (0 <= z0 < n_mod) or z0 % step != 1 % step:
        raise ValueError(f"{name}.z0={z0} invalid")
    if not (1 <= c1 < n_len) or math.gcd(c1, n_len) != 1:
        raise ValueError(f"{name}.c1={c1} invalid")
    if not (1 <= c2 < n_len) or math.gcd(c2, n_len) != 1:
        raise ValueError(f"{name}.c2={c2} invalid")
    if delta < 2:
        raise ValueError(f"{name}.delta={delta} < 2")
    if keys == HT_CERT_KEYS:
        s = _require_int(cert["s"], f"{name}.s")
        if s < 0:
            raise ValueError(f"{name}.s={s} < 0")
        bound = delta + s
        if bound > n_len or bound > len(zeros) + 1:
            raise ValueError(f"{name}: HT bound {bound} exceeds cap")
        j_list = list(range(s + 1))
    else:
        raw_j = cert["J"]
        if not isinstance(raw_j, list) or len(raw_j) < 2:
            raise ValueError(f"{name}.J invalid")
        j_list = [_require_int(v, f"{name}.J[{i}]") for i, v in enumerate(raw_j)]
        if j_list[0] != 0 or any(j_list[i] <= j_list[i - 1] for i in range(1, len(j_list))) or j_list[-1] >= n_len:
            raise ValueError(f"{name}.J invalid order/bounds")
        gaps = (j_list[-1] + 1) - len(j_list)
        if gaps > delta - 2:
            raise ValueError(f"{name}: Roos gaps {gaps} > delta - 2")
        bound = delta + len(j_list) - 1
        if bound > n_len or bound > len(zeros) + 1:
            raise ValueError(f"{name}: Roos bound {bound} exceeds cap")
    for j in j_list:
        base_j = (z0 + j * c2 * step) % n_mod
        for i in range(delta - 1):
            idx = (base_j + i * c1 * step) % n_mod
            if idx not in zeros:
                raise ValueError(f"{name}: missing root {idx} at (i={i}, j={j})")
    return bound


def _verify_cx_constacyclic(
    wit: dict[str, Any],
    base_lookup: dict[str, tuple[int, int, str]] | None,
) -> dict[str, Any]:
    """Verify Hermitian (twist_mult=q) or Frobenius p-Galois (twist_mult=p) Constacyclic CX.

    For twist_mult == q (Hermitian): exact symplectic rank of C / D is ALWAYS 2*m*e.
    For twist_mult == p (Frobenius r=1, composite q = p^m, m >= 2):
      requires exact full symplectic rank 2*m*e on E = {z in Z : (-p*z in Z) or (-p^{-1}*z in Z)},
      certified when every element z in E is EITHER a size-1 self-mate (-p*z == z mod M and Q*z == z mod M)
      OR part of a disjoint 2-element pair {z, -p*z} with neither (-p^2*z) nor (-p^{-1}*z) in E.
    """
    exp_keys = {
        "id", "kind", "stage", "q", "p", "m", "n", "k", "d", "pure",
        "n0", "r_tw", "twist_mult", "Z", "cert_C", "cert_D",
        "aux_cell_id", "n_a", "d_a",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    stage = _require_int(wit["stage"], f"{wid}.stage")
    q = _require_int(wit["q"], f"{wid}.q")
    p = _require_int(wit["p"], f"{wid}.p")
    m = _require_int(wit["m"], f"{wid}.m")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    n0 = _require_int(wit["n0"], f"{wid}.n0")
    r_tw = _require_int(wit["r_tw"], f"{wid}.r_tw")
    twist_mult = _require_int(wit["twist_mult"], f"{wid}.twist_mult")
    n_a = _require_int(wit["n_a"], f"{wid}.n_a")
    d_a = _require_int(wit["d_a"], f"{wid}.d_a")

    if not _is_prime(p) or m < 1 or q != p ** m:
        raise ValueError(f"{wid}: invalid prime power q={q}")
    Q = q * q
    if twist_mult == q:
        is_frob = False
    elif twist_mult == p and m >= 2:
        is_frob = True
    else:
        raise ValueError(f"{wid}: twist_mult={twist_mult} must be q={q} or (for m>=2) p={p}")
    if n0 < 2 or math.gcd(n0, p) != 1:
        raise ValueError(f"{wid}: n0={n0} must be >= 2 and coprime to p={p}")
    g_lam = math.gcd(twist_mult + 1, Q - 1)
    if r_tw < 1 or g_lam % r_tw != 0:
        raise ValueError(f"{wid}: r_tw={r_tw} must divide gcd(twist_mult+1, q^2-1)={g_lam}")

    M = r_tw * n0
    Z = _validate_defining_set(wit["Z"], f"{wid}.Z", modulus=M, mult=Q, step=r_tw)
    t = len(Z)
    inv_mult = pow(twist_mult, -1, M)
    E = {z for z in Z if ((-twist_mult * z) % M in Z) or ((-inv_mult * z) % M in Z)}
    e = len(E)
    if e < 1:
        raise ValueError(f"{wid}: cx_constacyclic requires hull defect e >= 1 (got 0)")

    # For Frobenius p-Galois, verify exact full symplectic rank 2*m*e on E
    if is_frob:
        for z in E:
            mz = (-twist_mult * z) % M
            iz = (-inv_mult * z) % M
            in_m = mz in E
            in_i = iz in E
            if in_m and in_i:
                # Allowed ONLY when z is a size-1 self-mate (Q*z == z and -p*z == z mod M)
                if not ((Q * z) % M == z and mz == z):
                    raise ValueError(f"{wid}: Frobenius E element {z} is not a size-1 self-mate or isolated pair")
            elif not (in_m or in_i):
                raise ValueError(f"{wid}: internal E membership error at {z}")

    Z_D = Z - E
    d_C = _verify_ht_roos_cert(wit["cert_C"], f"{wid}.cert_C", zeros=Z, n_len=n0, step=r_tw)
    if wit["cert_D"] is None:
        d_D = 1
    else:
        d_D = _verify_ht_roos_cert(wit["cert_D"], f"{wid}.cert_D", zeros=Z_D, n_len=n0, step=r_tw)

    aux_cid = wit["aux_cell_id"]
    parents: list[str] = []
    if aux_cid is None:
        if stage != 1 or n_a != e or d_a != 1:
            raise ValueError(f"{wid}: trivial aux requires stage=1, n_a=e={e}, d_a=1")
        aux_pure_ok = True
        aux_fq_lin = True
    else:
        if stage != 2 or base_lookup is None:
            raise ValueError(f"{wid}: non-trivial aux requires stage=2 with base_lookup")
        aq, an, ak = _parse_cell_id(aux_cid, f"{wid}.aux_cell_id")
        if aq != q or an != n_a or ak != e:
            raise ValueError(f"{wid}: aux_cell_id {aux_cid} mismatch with (q={q}, n_a={n_a}, e={e})")
        if aux_cid not in base_lookup:
            raise ValueError(f"{wid}: aux_cell_id {aux_cid} not found in verified base table")
        b_lo, b_pt, b_fam = base_lookup[aux_cid]
        if d_a < 1 or d_a > b_lo:
            raise ValueError(f"{wid}: claimed d_a={d_a} > verified {b_lo} for {aux_cid}")
        aux_pure_ok = (b_pt >= d_a)
        aux_fq_lin = (b_fam in FQ_LINEAR_FAMILIES)
        parents = [aux_cid]

    exp_n = n0 + n_a
    exp_k = n0 + e - 2 * t
    if n != exp_n or exp_k < 0 or k != exp_k:
        raise ValueError(f"{wid}: (n,k)=({n},{k}) != ({exp_n},{exp_k})")
    if aux_cid is not None and exp_k == 0:
        raise ValueError(f"{wid}: non-trivial aux (n_a > e) is unsound at self-dual k=0 (aux stabilizers cap d)")
    d_bound = min(d_C, d_D + d_a)
    if d < 1 or d > d_bound:
        raise ValueError(f"{wid}: d={d} outside [1, Construction X bound {d_bound}]")

    # Purity: trivial aux [[e,e,1]]_q has 0 stabilizers (pure for all k >= 0);
    # non-trivial aux (k >= 1) introduces aux stabilizers of weight >= aux_pure_to, so degenerate unless aux_pure_to >= d.
    if aux_cid is None:
        pt = d
    else:
        pt = d if (pure and aux_pure_ok and d_a >= d) else 1
    if pure and pt < d:
        raise ValueError(f"{wid}: claimed pure=True not certified")
    mode = "pure" if (k == 0 or pt >= d) else "degenerate"
    if is_frob:
        fam = "additive_stabilizer"
    elif aux_cid is None:
        fam = "fq2_hermitian"
    else:
        fam = "fq_linear_stabilizer" if aux_fq_lin else "additive_stabilizer"
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": pt, "mode": mode,
        "family": fam, "parents": parents,
    }


def _verify_gqcc_rs(
    wit: dict[str, Any],
    base_lookup: dict[str, tuple[int, int, str]],
) -> dict[str, Any]:
    """Verify multi-level RS-GQCC over previously verified cells (pure S_0 = {0}, q >= 3)."""
    exp_keys = {
        "id", "kind", "stage", "q", "n", "k", "d", "pure",
        "n_in", "n_out", "levels",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"{wit.get('id')}: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    _prime_power_factors(q)
    if q < 3:
        raise ValueError(f"{wid}: gqcc_rs requires q >= 3")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    n_in = _require_int(wit["n_in"], f"{wid}.n_in")
    n_out = _require_int(wit["n_out"], f"{wid}.n_out")
    if n_in < 2 or n_in > q - 1 or n_out < 2 or n != n_in * n_out:
        raise ValueError(f"{wid}: invalid gqcc_rs geometry (q={q}, n_in={n_in}, n_out={n_out}, n={n})")
    levels = wit["levels"]
    if not isinstance(levels, list) or len(levels) != n_in:
        raise ValueError(f"{wid}: levels must have length n_in={n_in}")

    parents: list[str] = []
    total_k = 0
    min_prod = 10**9
    all_pure_ok = True
    all_fq_lin = True
    for i, lv in enumerate(levels):
        if not isinstance(lv, dict) or set(lv.keys()) != {"cell_id", "k_i", "d_i"}:
            raise ValueError(f"{wid}.levels[{i}]: expected {{cell_id, k_i, d_i}}")
        pcid = lv["cell_id"]
        pq, pn, pk = _parse_cell_id(pcid, f"{wid}.levels[{i}].cell_id")
        ki = _require_int(lv["k_i"], f"{wid}.levels[{i}].k_i")
        di = _require_int(lv["d_i"], f"{wid}.levels[{i}].d_i")
        if pq != q or pn != n_out or pk != ki:
            raise ValueError(f"{wid}.levels[{i}]: parent cell {pcid} mismatch with (q={q}, n_out={n_out}, k_i={ki})")
        if pcid not in base_lookup:
            raise ValueError(f"{wid}.levels[{i}]: parent {pcid} not in verified Stage-1/base table")
        b_lo, b_pt, b_fam = base_lookup[pcid]
        if di > b_lo or di < 1:
            raise ValueError(f"{wid}.levels[{i}]: claimed d_i={di} > verified d_lo={b_lo} for {pcid}")
        # Inner Vandermonde level i has inner distance n_in - i (pure for S_0 = {0}, i = 0..n_in-1).
        # Soundness for multi-level GQCC requires outer purity (b_pt >= di) at every level i >= 1 so
        # nonzero stabilizers at level i >= 1 cannot combine with lower-level logicals to drop weight.
        d_in_i = n_in - i
        if d_in_i * di < min_prod:
            min_prod = d_in_i * di
        if i >= 1 and b_pt < di:
            raise ValueError(f"{wid}.levels[{i}]: level i>=1 requires pure_to={b_pt} >= d_i={di} for {pcid}")
        if b_pt < di:
            all_pure_ok = False
        if b_fam not in FQ_LINEAR_FAMILIES:
            all_fq_lin = False
        total_k += ki
        parents.append(pcid)

    if d < 1 or k != total_k or d > min_prod:
        raise ValueError(f"{wid}: invalid k={k} (expected {total_k}) or d={d} (max {min_prod})")
    if k == 0 and not all_pure_ok:
        raise ValueError(f"{wid}: self-dual k=0 requires all level parents pure up to d_i")
    if pure and not all_pure_ok:
        raise ValueError(f"{wid}: claimed pure=True but a level parent has pure_to < d_i")
    pt = d if (pure and all_pure_ok) else 1
    if k == 0:
        pt = d
    mode = "pure" if (k == 0 or pt >= d) else "degenerate"
    fam = "fq_linear_stabilizer" if all_fq_lin else "additive_stabilizer"
    return {
        "q": q, "n": n, "k": k, "d": d, "pure_to": pt, "mode": mode,
        "family": fam, "parents": sorted(set(parents)),
    }


def verify_stage1_witness(wit: Any) -> dict[str, Any]:
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.match(wid):
        raise ValueError(f"Invalid witness id {wid!r}")
    kind = wit.get("kind")
    stage = _require_int(wit.get("stage"), f"{wid}.stage")
    if stage != 1:
        raise ValueError(f"{wid}: expected stage=1, got {stage!r}")
    if kind == "frob_pfaffian_ag":
        return _verify_frob_pfaffian_ag(wit)
    if kind == "frob_plotkin_grs":
        return _verify_frob_plotkin_grs(wit)
    if kind == "frob_plotkin_ag":
        return _verify_frob_plotkin_ag(wit)
    if kind == "hermitian_plotkin_grs":
        return _verify_hermitian_plotkin_grs(wit)
    if kind == "hermitian_plotkin_ag":
        return _verify_hermitian_plotkin_ag(wit)
    if kind == "elliptic_hermitian_mds":
        return _verify_elliptic_hermitian_mds(wit)
    if kind == "pure_shorten":
        return _verify_pure_shorten(wit)
    if kind == "qt_cx_hermitian":
        return _verify_qt_cx_hermitian(wit)
    if kind == "cx_constacyclic":
        return _verify_cx_constacyclic(wit, None)
    raise ValueError(f"{wid}: unsupported Stage-1 witness kind {kind!r}")
