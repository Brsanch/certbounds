"""General finite-field arithmetic GF(p^m) parameterized purely by (p, m).

Uses pinned Conway polynomials where standard (matching certbounds conventions),
and falls back to an algorithmic primitive-polynomial search for any arbitrary
prime power (p, m). Optimized O(q^2) table generation via log/exp tables so
GF(121), GF(125), GF(128), GF(256), etc. construct in milliseconds.
"""
from __future__ import annotations

import functools
from typing import Sequence

CONWAY_POLYNOMIALS: dict[tuple[int, int], tuple[int, ...]] = {
    (2, 2): (1, 1, 1),
    (2, 3): (1, 1, 0, 1),
    (2, 4): (1, 1, 0, 0, 1),
    (2, 5): (1, 0, 1, 0, 0, 1),
    (2, 6): (1, 1, 0, 1, 1, 0, 1),
    (2, 7): (1, 1, 0, 0, 0, 0, 0, 1),
    (2, 8): (1, 0, 1, 1, 1, 0, 0, 0, 1),
    (3, 2): (2, 2, 1),
    (3, 3): (1, 2, 0, 1),
    (3, 4): (2, 0, 0, 2, 1),
    (3, 5): (1, 2, 0, 0, 0, 1),
    (5, 2): (2, 4, 1),
    (5, 3): (3, 3, 0, 1),
    (7, 2): (3, 6, 1),
    (11, 2): (2, 7, 1),
    (13, 2): (2, 12, 1),
}


def is_prime(n: int) -> bool:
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


def factor_pp(q: int) -> tuple[int, int]:
    """Factor a prime power q = p^m into (p, m)."""
    if q < 2:
        raise ValueError(f"Not a prime power: {q}")
    d = 2
    tmp = q
    while d * d <= tmp:
        if tmp % d == 0:
            m = 0
            while tmp % d == 0:
                tmp //= d
                m += 1
            if tmp != 1:
                raise ValueError(f"Not a prime power: {q}")
            return d, m
        d += 1 if d == 2 else 2
    return q, 1


def _poly_mul_mod(a: list[int], b: list[int], mod: tuple[int, ...], p: int) -> list[int]:
    m = len(mod) - 1
    prod = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    prod[i + j] = (prod[i + j] + ai * bj) % p
    for deg in range(len(prod) - 1, m - 1, -1):
        coef = prod[deg]
        if coef:
            sh = deg - m
            for j in range(m + 1):
                prod[sh + j] = (prod[sh + j] - coef * mod[j]) % p
    return prod[:m]


def _poly_pow_mod(base: list[int], exp: int, mod: tuple[int, ...], p: int) -> list[int]:
    m = len(mod) - 1
    res = [1] + [0] * (m - 1)
    b = base[:] + [0] * max(0, m - len(base))
    b = b[:m]
    e = exp
    while e > 0:
        if e & 1:
            res = _poly_mul_mod(res, b, mod, p)
        b = _poly_mul_mod(b, b, mod, p)
        e >>= 1
    return res


def _is_primitive_poly(mod: tuple[int, ...], p: int) -> bool:
    m = len(mod) - 1
    order = p**m - 1
    x = [0, 1] + [0] * (m - 2) if m >= 2 else [0]
    one = [1] + [0] * (m - 1)
    if _poly_pow_mod(x, order, mod, p) != one:
        return False
    tmp = order
    primes = []
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            primes.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1 if d == 2 else 2
    if tmp > 1:
        primes.append(tmp)
    for pr in primes:
        if _poly_pow_mod(x, order // pr, mod, p) == one:
            return False
    return True


def find_modulus_poly(p: int, m: int) -> tuple[int, ...]:
    if m == 1:
        return (0, 1)
    if (p, m) in CONWAY_POLYNOMIALS:
        return CONWAY_POLYNOMIALS[(p, m)]
    # Algorithmic search for monic primitive polynomial of degree m over F_p
    for code in range(1, p**m):
        coeffs = [(code // (p**j)) % p for j in range(m)] + [1]
        if coeffs[0] == 0:
            continue
        t = tuple(coeffs)
        if _is_primitive_poly(t, p):
            return t
    raise RuntimeError(f"Failed to find primitive poly for ({p}, {m})")


class FiniteField:
    """Exact GF(p^m) with fast precomputed arithmetic tables (for q <= 2048)."""

    def __init__(self, p: int, m: int) -> None:
        self.p = p
        self.m = m
        self.q = p**m
        self.mod_poly = find_modulus_poly(p, m)
        self._pows = tuple(p**j for j in range(m))
        q = self.q
        self.decode_tbl = [
            tuple((u // pw) % p for pw in self._pows) for u in range(q)
        ]

        # Fast addition / subtraction tables
        if p == 2:
            self.add_tbl = [[a ^ b for b in range(q)] for a in range(q)]
            self.sub_tbl = self.add_tbl
            self.neg_tbl = list(range(q))
        elif m == 1:
            self.add_tbl = [[(a + b) % p for b in range(q)] for a in range(q)]
            self.sub_tbl = [[(a - b) % p for b in range(q)] for a in range(q)]
            self.neg_tbl = [(-a) % p for a in range(q)]
        else:
            add_t = [[0] * q for _ in range(q)]
            sub_t = [[0] * q for _ in range(q)]
            dec = self.decode_tbl
            pows = self._pows
            for a in range(q):
                da = dec[a]
                row_a = add_t[a]
                row_s = sub_t[a]
                for b in range(q):
                    db = dec[b]
                    sa = sb = 0
                    for j in range(m):
                        sa += ((da[j] + db[j]) % p) * pows[j]
                        sb += ((da[j] - db[j]) % p) * pows[j]
                    row_a[b] = sa
                    row_s[b] = sb
            self.add_tbl = add_t
            self.sub_tbl = sub_t
            self.neg_tbl = [sub_t[0][a] for a in range(q)]

        # Fast exp / log tables directly from primitive generator
        order = q - 1
        self.exp_tbl = [1] * order
        self.log_tbl = [-1] * q
        if m == 1:
            if q == 2:
                self.prim = 1
                self.exp_tbl = [1]
                self.log_tbl = [-1, 0]
            else:
                # Find primitive root mod p
                prim = 2
                while True:
                    cur = 1
                    seen = 0
                    for e in range(order):
                        self.exp_tbl[e] = cur
                        self.log_tbl[cur] = e
                        cur = (cur * prim) % p
                        seen += 1
                        if cur == 1:
                            break
                    if seen == order:
                        self.prim = prim
                        break
                    prim += 1
        else:
            # Since mod_poly is primitive, x (integer encoding = p) has exact order q - 1!
            self.prim = p
            mod = self.mod_poly
            pows = self._pows
            cur_vec = [1] + [0] * (m - 1)
            for e in range(order):
                val = sum(cur_vec[j] * pows[j] for j in range(m))
                self.exp_tbl[e] = val
                self.log_tbl[val] = e
                # Multiply cur_vec by x and reduce mod mod_poly
                top = cur_vec[m - 1]
                nxt = [0] + cur_vec[:-1]
                if top:
                    for j in range(m):
                        nxt[j] = (nxt[j] - top * mod[j]) % p
                cur_vec = nxt

        # Fast O(q^2) mul_tbl and inv_tbl via exp/log
        exp2 = self.exp_tbl + self.exp_tbl  # length 2*(q-1) avoids modulo in inner loop!
        log_t = self.log_tbl
        mul_t = [[0] * q for _ in range(q)]
        for a in range(1, q):
            la = log_t[a]
            row = mul_t[a]
            for b in range(1, q):
                row[b] = exp2[la + log_t[b]]
        self.mul_tbl = mul_t

        self.inv_tbl = [0] * q
        for a in range(1, q):
            self.inv_tbl[a] = exp2[order - log_t[a]]

        self.frob_tbl = [0] * q
        for a in range(1, q):
            self.frob_tbl[a] = self.exp_tbl[(log_t[a] * p) % order]

        self.trace_tbl = [0] * q
        for a in range(q):
            acc = 0
            cur = a
            for _ in range(m):
                acc = self.add_tbl[acc][cur]
                cur = self.frob_tbl[cur]
            self.trace_tbl[a] = acc

        # Subfield F_{p^{m/2}} if m is even
        self.sub_frob_tbl: list[int] | None = None
        if m % 2 == 0:
            sub_q = p ** (m // 2)
            sf = [0] * q
            for a in range(1, q):
                sf[a] = self.exp_tbl[(log_t[a] * sub_q) % order]
            self.sub_frob_tbl = sf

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
            raise ZeroDivisionError("0 has no inverse in GF(q)")
        return self.inv_tbl[a]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.exp_tbl[(self.log_tbl[a] * e) % (self.q - 1)]

    def conj(self, a: int) -> int:
        """Quadratic Frobenius a -> a^{sqrt(q)} (requires even m)."""
        if not (self.sub_frob_tbl is not None):
            raise ValueError("invalid certificate invariant")
        return self.sub_frob_tbl[a]

    def subfield_elements(self) -> list[int]:
        """Return elements of F_{sqrt(q)} inside F_q (requires even m)."""
        if not (self.sub_frob_tbl is not None):
            raise ValueError("invalid certificate invariant")
        return [a for a in range(self.q) if self.sub_frob_tbl[a] == a]

    def rref(self, mat: Sequence[Sequence[int]]) -> tuple[list[list[int]], list[int]]:
        A = [list(row) for row in mat]
        if not A:
            return [], []
        nrows, ncols = len(A), len(A[0])
        pivs: list[int] = []
        r = 0
        mul_t = self.mul_tbl
        sub_t = self.sub_tbl
        inv_t = self.inv_tbl
        for c in range(ncols):
            if r >= nrows:
                break
            piv = next((i for i in range(r, nrows) if A[i][c] != 0), None)
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            iv = inv_t[A[r][c]]
            row_r = A[r]
            if iv != 1:
                m_iv = mul_t[iv]
                for cc in range(c, ncols):
                    row_r[cc] = m_iv[row_r[cc]]
            for i in range(nrows):
                if i != r and A[i][c] != 0:
                    m_f = mul_t[A[i][c]]
                    row_i = A[i]
                    for cc in range(c, ncols):
                        v = row_r[cc]
                        if v:
                            row_i[cc] = sub_t[row_i[cc]][m_f[v]]
            pivs.append(c)
            r += 1
        return A, pivs

    def rank(self, mat: Sequence[Sequence[int]]) -> int:
        _, pivs = self.rref(mat)
        return len(pivs)

    def nullspace(self, mat: Sequence[Sequence[int]]) -> list[list[int]]:
        if not mat:
            return []
        ncols = len(mat[0])
        R, pivs = self.rref(mat)
        pset = set(pivs)
        free = [c for c in range(ncols) if c not in pset]
        basis: list[list[int]] = []
        neg_t = self.neg_tbl
        for fc in free:
            v = [0] * ncols
            v[fc] = 1
            for r_i, pc in enumerate(pivs):
                v[pc] = neg_t[R[r_i][fc]]
            basis.append(v)
        return basis

    def mat_inv(self, mat: Sequence[Sequence[int]]) -> list[list[int]] | None:
        m = len(mat)
        aug = [list(mat[i]) + [1 if j == i else 0 for j in range(m)] for i in range(m)]
        R, pivs = self.rref(aug)
        if len(pivs) < m or pivs[m - 1] >= m:
            return None
        return [row[m:] for row in R]

    def verify_hermitian_orth(self, H: Sequence[Sequence[int]]) -> bool:
        """Check H * H^{qT} == 0 over F_{q^2}."""
        if not (self.sub_frob_tbl is not None):
            raise ValueError("invalid certificate invariant")
        t = len(H)
        n = len(H[0]) if t else 0
        add_t = self.add_tbl
        mul_t = self.mul_tbl
        conj_t = self.sub_frob_tbl
        for a in range(t):
            ha = H[a]
            for b in range(a, t):
                hb = H[b]
                acc = 0
                for c in range(n):
                    acc = add_t[acc][mul_t[ha[c]][conj_t[hb[c]]]]
                if acc != 0:
                    return False
        return True


@functools.lru_cache(maxsize=64)
def get_field(p: int, m: int) -> FiniteField:
    return FiniteField(p, m)


def rank_fp(rows: Sequence[Sequence[int]], p: int) -> int:
    """Fast rank over prime field F_p."""
    if not rows:
        return 0
    A = [[x % p for x in row] for row in rows]
    nrows, ncols = len(A), len(A[0])
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = next((i for i in range(r, nrows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        iv = pow(A[r][c], p - 2, p)
        row_r = A[r]
        if iv != 1:
            for cc in range(c, ncols):
                row_r[cc] = (row_r[cc] * iv) % p
        for i in range(r + 1, nrows):
            f = A[i][c]
            if f:
                row_i = A[i]
                for cc in range(c, ncols):
                    row_i[cc] = (row_i[cc] - f * row_r[cc]) % p
        r += 1
    return r


def nullspace_fp(rows: Sequence[Sequence[int]], p: int) -> list[list[int]]:
    if not rows:
        return []
    A = [[x % p for x in row] for row in rows]
    nrows, ncols = len(A), len(A[0])
    pivs: list[int] = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = next((i for i in range(r, nrows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        iv = pow(A[r][c], p - 2, p)
        row_r = A[r]
        for cc in range(c, ncols):
            row_r[cc] = (row_r[cc] * iv) % p
        for i in range(nrows):
            if i != r and A[i][c]:
                f = A[i][c]
                row_i = A[i]
                for cc in range(c, ncols):
                    row_i[cc] = (row_i[cc] - f * row_r[cc]) % p
        pivs.append(c)
        r += 1
    pset = set(pivs)
    free = [c for c in range(ncols) if c not in pset]
    basis: list[list[int]] = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for r_i, pc in enumerate(pivs):
            v[pc] = (-A[r_i][fc]) % p
        basis.append(v)
    return basis
