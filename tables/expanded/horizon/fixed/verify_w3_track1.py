"""Exact stabilizer construction checks for w3 track1."""

from __future__ import annotations
import functools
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

WITNESS_ID_RE = re.compile(r"^[a-z0-9]{1,10}-[0-9]{4,}$")

HERMITIAN_MATRIX_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "H",
})

STEANE_MATRIX_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "r1", "r2", "d1", "d2", "mod_poly", "H1", "H2",
})

SYMPLECTIC_MATRIX_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "r", "mod_poly", "hx", "hz",
})

PURE_SHORTEN_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "steps", "parent",
})

MAX_EXT_FIELD_SIZE = 4096


def _require_int(val: Any, name: str) -> int:
    if not isinstance(val, int) or isinstance(val, bool):
        raise ValueError(f"{name} must be a strict int, got {val!r}")
    return int(val)


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name} must be a strict bool, got {val!r}")
    return bool(val)


def _is_prime(n: int) -> bool:
    if n < 2:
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


def _prime_factors(n: int) -> list[int]:
    out: list[int] = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        out.append(x)
    return out


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _ceil_steane_factor(q: int, d1: int) -> int:
    """Exact integer ceiling ceil(((q + 1) / q) * d1) from Hamada (2008) / Steane (1999)."""
    return ((q + 1) * d1 + q - 1) // q


def _validate_header(
    rec: Any,
    expected_kind: str,
    allowed_keys: frozenset[str],
    *,
    allow_embedded_id: bool = False,
) -> tuple[str, int, int, int, int, int, int, bool]:
    if not isinstance(rec, dict):
        raise ValueError(f"{expected_kind}: witness must be a JSON object")
    keys = set(rec.keys())
    missing = allowed_keys - keys
    extra = keys - allowed_keys
    if missing or extra:
        raise ValueError(
            f"{expected_kind}: key mismatch (missing={sorted(missing)}, extra={sorted(extra)})"
        )
    wid = rec["id"]
    if not isinstance(wid, str) or not (
        WITNESS_ID_RE.match(wid) or (allow_embedded_id and wid == "parent")
    ):
        raise ValueError(f"{expected_kind}: malformed witness id {wid!r}")
    if rec["kind"] != expected_kind:
        raise ValueError(f"{wid}: kind={rec['kind']!r} != {expected_kind!r}")
    q = _require_int(rec["q"], f"{wid}.q")
    p = _require_int(rec["p"], f"{wid}.p")
    m = _require_int(rec["m"], f"{wid}.m")
    n = _require_int(rec["n"], f"{wid}.n")
    k = _require_int(rec["k"], f"{wid}.k")
    d = _require_int(rec["d"], f"{wid}.d")
    pure = _require_bool(rec["pure"], f"{wid}.pure")
    if q not in TARGET_HORIZON_BY_Q:
        raise ValueError(f"{wid}: unsupported alphabet q={q}")
    if not _is_prime(p) or not (1 <= m <= 6) or p ** m != q:
        raise ValueError(f"{wid}: invalid prime power q={q}, p={p}, m={m}")
    if n < 1 or not (0 <= k <= n):
        raise ValueError(f"{wid}: invalid (n={n}, k={k})")
    d_s = _quantum_singleton(n, k)
    if not (1 <= d <= d_s):
        raise ValueError(f"{wid}: d={d} outside [1, d_S={d_s}] for [[{n},{k}]]_{q}")
    if k == 0 and not pure:
        raise ValueError(f"{wid}: k=0 stabilizer code must have pure=true")
    return wid, q, p, m, n, k, d, pure


def _poly_trim(a: list[int], p: int) -> list[int]:
    out = [c % p for c in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def _poly_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        out[i] = (va - vb) % p
    return _poly_trim(out, p)


def _poly_mul_mod(a: list[int], b: list[int], mod_poly: list[int], p: int) -> list[int]:
    deg = len(mod_poly) - 1
    prod = [0] * (len(a) + len(b))
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    prod[i + j] = (prod[i + j] + ai * bj) % p
    for i in range(len(prod) - 1, deg - 1, -1):
        c = prod[i]
        if c:
            shift = i - deg
            for j in range(deg + 1):
                prod[shift + j] = (prod[shift + j] - c * mod_poly[j]) % p
    return _poly_trim(prod[:deg], p)


def _poly_pow_mod(base: list[int], exp: int, mod_poly: list[int], p: int) -> list[int]:
    res = [1]
    b = _poly_trim(base, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _poly_mul_mod(res, b, mod_poly, p)
        b = _poly_mul_mod(b, b, mod_poly, p)
        e >>= 1
    return res


def _poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    x = _poly_trim(a, p)
    y = _poly_trim(b, p)
    while y:
        inv_lc = pow(y[-1], -1, p)
        while len(x) >= len(y):
            coef = (x[-1] * inv_lc) % p
            shift = len(x) - len(y)
            for j in range(len(y)):
                x[shift + j] = (x[shift + j] - coef * y[j]) % p
            x = _poly_trim(x, p)
        x, y = y, x
    if x:
        inv_lc = pow(x[-1], -1, p)
        x = [(c * inv_lc) % p for c in x]
    return x


def _is_irreducible_monic_fp(mod_poly: list[int], p: int) -> bool:
    deg = len(mod_poly) - 1
    if deg < 1 or mod_poly[-1] % p != 1:
        return False
    if deg == 1:
        return True
    x_poly = [0, 1]
    if _poly_pow_mod(x_poly, p ** deg, mod_poly, p) != x_poly:
        return False
    for pf in _prime_factors(deg):
        xp = _poly_pow_mod(x_poly, p ** (deg // pf), mod_poly, p)
        g = _poly_gcd(_poly_sub(xp, x_poly, p), mod_poly, p)
        if len(g) > 1:
            return False
    return True


class FiniteFieldExt:
    """Exact finite field F_{p^deg} = F_p[x]/(mod_poly) with cached tables."""

    def __init__(self, p: int, mod_poly: tuple[int, ...]) -> None:
        self.p = p
        self.deg = len(mod_poly) - 1
        self.mod_poly = mod_poly
        self.size = p ** self.deg
        if self.size > MAX_EXT_FIELD_SIZE:
            raise ValueError(f"Field size {self.size} exceeds {MAX_EXT_FIELD_SIZE}")
        if not _is_irreducible_monic_fp(list(mod_poly), p):
            raise ValueError(f"mod_poly={list(mod_poly)} is not monic irreducible over F_{p}")

        self._pows = [p ** i for i in range(self.deg)]
        self._vec = [self._decode(a) for a in range(self.size)]

        if self.deg == 1:
            self.add_tbl = [[(a + b) % p for b in range(p)] for a in range(p)]
            self.sub_tbl = [[(a - b) % p for b in range(p)] for a in range(p)]
            self.mul_tbl = [[(a * b) % p for b in range(p)] for a in range(p)]
            self.neg_tbl = [(-a) % p for a in range(p)]
            self.inv_tbl = [0] + [pow(a, -1, p) for a in range(1, p)]
        else:
            sz = self.size
            pows = self._pows
            vecs = self._vec
            neg_tbl = [0] * sz
            for a in range(sz):
                va = vecs[a]
                acc = 0
                for i in range(self.deg):
                    if va[i]:
                        acc += ((p - va[i]) % p) * pows[i]
                neg_tbl[a] = acc
            self.neg_tbl = neg_tbl

            add_tbl = [[0] * sz for _ in range(sz)]
            sub_tbl = [[0] * sz for _ in range(sz)]
            for a in range(sz):
                va = vecs[a]
                row_a = add_tbl[a]
                row_s = sub_tbl[a]
                for b in range(a, sz):
                    vb = vecs[b]
                    sa = 0
                    ss = 0
                    for i in range(self.deg):
                        sa += ((va[i] + vb[i]) % p) * pows[i]
                        ss += ((va[i] - vb[i]) % p) * pows[i]
                    row_a[b] = sa
                    add_tbl[b][a] = sa
                    row_s[b] = ss
                    sub_tbl[b][a] = neg_tbl[ss]
            self.add_tbl = add_tbl
            self.sub_tbl = sub_tbl

            order = sz - 1
            order_pfs = _prime_factors(order)
            prim = -1
            for cand in range(2, sz):
                c_poly = list(vecs[cand])
                if _poly_pow_mod(c_poly, order, list(mod_poly), p) != [1]:
                    continue
                ok = True
                for pf in order_pfs:
                    if _poly_pow_mod(c_poly, order // pf, list(mod_poly), p) == [1]:
                        ok = False
                        break
                if ok:
                    prim = cand
                    break
            if prim < 0:
                raise ValueError(f"No primitive element found in F_{sz}")
            exp_tbl = [0] * (2 * order)
            log_tbl = [-1] * sz
            cur = [1]
            prim_poly = list(vecs[prim])
            for e in range(order):
                val = 0
                for i, ci in enumerate(cur):
                    val += ci * pows[i]
                exp_tbl[e] = val
                exp_tbl[e + order] = val
                log_tbl[val] = e
                cur = _poly_mul_mod(cur, prim_poly, list(mod_poly), p)
            self._exp = exp_tbl
            self._log = log_tbl
            inv_tbl = [0] * sz
            for a in range(1, sz):
                inv_tbl[a] = exp_tbl[(order - log_tbl[a]) % order]
            self.inv_tbl = inv_tbl
            mul_tbl = [[0] * sz for _ in range(sz)]
            for a in range(1, sz):
                la = log_tbl[a]
                row_m = mul_tbl[a]
                for b in range(1, sz):
                    row_m[b] = exp_tbl[la + log_tbl[b]]
            self.mul_tbl = mul_tbl

    def _decode(self, a: int) -> tuple[int, ...]:
        p = self.p
        out = [0] * self.deg
        x = a
        for i in range(self.deg):
            out[i] = x % p
            x //= p
        return tuple(out)

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        if self.deg == 1:
            return pow(a, e, self.p)
        order = self.size - 1
        return self._exp[(self._log[a] * (e % order)) % order]

    def rank(self, rows: list[list[int]]) -> int:
        if not rows:
            return 0
        ncols = len(rows[0])
        mat = [list(r) for r in rows]
        mul_t = self.mul_tbl
        sub_t = self.sub_tbl
        inv_t = self.inv_tbl
        rk = 0
        for col in range(ncols):
            piv = -1
            for r in range(rk, len(mat)):
                if mat[r][col] != 0:
                    piv = r
                    break
            if piv < 0:
                continue
            mat[rk], mat[piv] = mat[piv], mat[rk]
            piv_row = mat[rk]
            inv_p = inv_t[piv_row[col]]
            if inv_p != 1:
                for c in range(col, ncols):
                    if piv_row[c]:
                        piv_row[c] = mul_t[piv_row[c]][inv_p]
            for r in range(rk + 1, len(mat)):
                row_r = mat[r]
                fac = row_r[col]
                if fac:
                    for c in range(col, ncols):
                        pv = piv_row[c]
                        if pv:
                            row_r[c] = sub_t[row_r[c]][mul_t[fac][pv]]
            rk += 1
            if rk == len(mat):
                break
        return rk


@functools.lru_cache(maxsize=64)
def _get_field_ext(p: int, mod_poly: tuple[int, ...]) -> FiniteFieldExt:
    return FiniteFieldExt(p, mod_poly)


def _validate_mod_poly(raw_mod: Any, p: int, expected_deg: int, name: str) -> tuple[int, ...]:
    if not isinstance(raw_mod, list) or len(raw_mod) != expected_deg + 1:
        raise ValueError(f"{name}: expected polynomial of degree {expected_deg}, got {raw_mod!r}")
    coeffs = tuple(_require_int(c, f"{name}[{i}]") for i, c in enumerate(raw_mod))
    if any(not (0 <= c < p) for c in coeffs) or coeffs[-1] != 1:
        raise ValueError(f"{name}: polynomial must be monic over F_{p}")
    return coeffs


def _get_fq(p: int, m: int, raw_mod: Any, name: str) -> FiniteFieldExt:
    if m == 1:
        if raw_mod is not None:
            raise ValueError(f"{name}: prime field F_{p} requires mod_poly=null")
        return _get_field_ext(p, (0, 1))
    return _get_field_ext(p, _validate_mod_poly(raw_mod, p, m, name))


def _canon_projective(vec: list[int], F: FiniteFieldExt) -> tuple[int, ...]:
    mul_t = F.mul_tbl
    inv_t = F.inv_tbl
    for v in vec:
        if v != 0:
            iv = inv_t[v]
            return tuple(mul_t[x][iv] for x in vec)
    raise ValueError("Zero vector cannot be projectively canonicalized")


def _validate_matrix(raw: Any, nrows: int, ncols: int, size: int, name: str) -> list[list[int]]:
    if not isinstance(raw, list) or len(raw) != nrows:
        raise ValueError(f"{name}: expected {nrows} rows")
    out: list[list[int]] = []
    for r, row in enumerate(raw):
        if not isinstance(row, list) or len(row) != ncols:
            raise ValueError(f"{name}[{r}]: expected {ncols} entries")
        vals = []
        for c, v in enumerate(row):
            iv = _require_int(v, f"{name}[{r}][{c}]")
            if not (0 <= iv < size):
                raise ValueError(f"{name}[{r}][{c}]={iv} outside [0, {size - 1}]")
            vals.append(iv)
        out.append(vals)
    return out


def _check_binary_columns_distance(H: list[list[int]], d: int, wid: str) -> None:
    """Exact column-independence check over F_2 for d in {3, 4, 5, 6} via integer XOR.

    When d == 6 and H[0] == [1, 1, ..., 1], every codeword in ker(H) has even weight,
    so verifying no <= 4 columns are dependent (exact O(n^2) XOR pair table) rigorously
    certifies d >= 6. Otherwise executes the full exact meet-in-the-middle check.
    """
    if d not in (3, 4, 5, 6):
        raise ValueError(f"{wid}: unsupported binary distance d={d}")
    r = len(H)
    n = len(H[0])
    cols: list[int] = []
    seen1: set[int] = set()
    for j in range(n):
        bm = 0
        for a in range(r):
            if H[a][j]:
                bm |= 1 << a
        if bm == 0:
            raise ValueError(f"{wid}: zero column {j} (weight-1 codeword)")
        if bm in seen1:
            raise ValueError(f"{wid}: duplicate column at {j} (weight-2 codeword)")
        seen1.add(bm)
        cols.append(bm)
    if d == 3:
        return
    if d == 4:
        for i in range(n):
            ci = cols[i]
            for j in range(i + 1, n):
                if (ci ^ cols[j]) in seen1:
                    raise ValueError(f"{wid}: weight-3 binary dependence involving ({i}, {j})")
        return

    # d >= 5: exact O(n^2) pair-XOR table
    seen2: set[int] = set()
    for i in range(n):
        ci = cols[i]
        for j in range(i + 1, n):
            xr = ci ^ cols[j]
            if xr in seen1:
                raise ValueError(f"{wid}: weight-3 binary dependence on ({i}, {j})")
            if xr in seen2:
                raise ValueError(f"{wid}: weight-4 binary dependence involving ({i}, {j})")
            seen2.add(xr)
    if d == 5:
        return

    # d == 6: if row 0 is all-1s, every codeword in ker(H) has even weight,
    # so d >= 5 immediately proves d >= 6!
    if all(v == 1 for v in H[0]):
        return

    # General fallback (no all-1s row 0): exact meet-in-the-middle weight-5 check
    for i in range(n):
        ci = cols[i]
        for j in range(i + 1, n):
            cij = ci ^ cols[j]
            for k in range(j + 1, n):
                x3 = cij ^ cols[k]
                if x3 == 0 or x3 in seen1 or x3 in seen2:
                    raise ValueError(f"{wid}: weight-5 binary dependence involving ({i}, {j}, {k})")


def _check_gf4_columns_distance(H: list[list[int]], d: int, wid: str) -> None:
    """Exact integer-packed GF(4) column-independence check for d in {3, 4, 5, 6}.

    Assumes standard F_4 = F_2[x]/(x^2 + x + 1) encoding: 0=0, 1=1, 2=x, 3=x+1.
    Each t-coordinate column is packed into 2*t bits; addition is bitwise XOR.
    """
    if d not in (3, 4, 5, 6):
        raise ValueError(f"{wid}: unsupported GF(4) distance d={d}")
    t = len(H)
    n = len(H[0])
    lo_mask = 0
    for a in range(t):
        lo_mask |= 1 << (2 * a)

    def mul2(v: int) -> int:
        lo = v & lo_mask
        hi = (v >> 1) & lo_mask
        return ((lo ^ hi) << 1) | hi

    def mul3(v: int) -> int:
        lo = v & lo_mask
        hi = (v >> 1) & lo_mask
        return (lo << 1) | (lo ^ hi)

    def canon(v: int) -> int:
        # Canonicalize by highest-order nonzero coordinate (bijective projective representative!)
        bl = v.bit_length()
        if bl == 0:
            return 0
        # Top pair starts at even bit position 2 * ((bl - 1) // 2)
        shift = (bl - 1) & ~1
        top = (v >> shift) & 3
        if top == 1:
            return v
        if top == 2:
            return mul3(v)
        return mul2(v)

    seen1: set[int] = set()
    c1: list[int] = []
    c2: list[int] = []
    c3: list[int] = []
    for j in range(n):
        v = 0
        for a in range(t):
            v |= H[a][j] << (2 * a)
        if v == 0:
            raise ValueError(f"{wid}: zero column {j} (weight-1 codeword)")
        cv = canon(v)
        if cv in seen1:
            raise ValueError(f"{wid}: proportional columns at {j} (weight-2 codeword)")
        seen1.add(cv)
        c1.append(cv)
        c2.append(mul2(cv))
        c3.append(mul3(cv))

    if d == 3:
        return
    if d == 4:
        for i in range(n):
            ci = c1[i]
            for j in range(i + 1, n):
                for cj in (c1[j], c2[j], c3[j]):
                    cp = canon(ci ^ cj)
                    if cp == 0:
                        raise ValueError(f"{wid}: weight-2 dependence on ({i}, {j})")
                    if cp in seen1:
                        raise ValueError(f"{wid}: weight-3 dependence involving ({i}, {j})")
        return

    seen2: set[int] = set()
    for i in range(n):
        ci = c1[i]
        for j in range(i + 1, n):
            for cj in (c1[j], c2[j], c3[j]):
                cp = canon(ci ^ cj)
                if cp == 0:
                    raise ValueError(f"{wid}: weight-2 dependence on ({i}, {j})")
                if cp in seen1:
                    raise ValueError(f"{wid}: weight-3 dependence on ({i}, {j})")
                if cp in seen2:
                    raise ValueError(f"{wid}: weight-4 dependence involving ({i}, {j})")
                seen2.add(cp)
    if d == 5:
        return

    # d == 6: exact meet-in-the-middle weight-5 check
    for i in range(n):
        ci = c1[i]
        for j in range(i + 1, n):
            for cj in (c1[j], c2[j], c3[j]):
                vij = ci ^ cj
                for k in range(j + 1, n):
                    for ck in (c1[k], c2[k], c3[k]):
                        cp = canon(vij ^ ck)
                        if cp == 0 or cp in seen1 or cp in seen2:
                            raise ValueError(f"{wid}: weight-5 dependence involving ({i}, {j}, {k})")


def _check_columns_distance(F: FiniteFieldExt, H: list[list[int]], d: int, wid: str) -> None:
    """Verify exact distance >= d on ker(H) (no <= d - 1 columns linearly dependent over F)."""
    if d not in (3, 4, 5, 6):
        raise ValueError(f"{wid}: unsupported exact column distance d={d} (expected 3..6)")
    if F.p == 2 and F.deg == 1:
        _check_binary_columns_distance(H, d, wid)
        return
    if F.p == 2 and F.deg == 2 and F.mod_poly == (1, 1, 1):
        _check_gf4_columns_distance(H, d, wid)
        return

    t = len(H)
    n = len(H[0])
    Q = F.size
    mul_t = F.mul_tbl
    add_t = F.add_tbl
    inv_t = F.inv_tbl

    seen1: set[tuple[int, ...]] = set()
    ccols: list[tuple[int, ...]] = []
    for j in range(n):
        col = [H[a][j] for a in range(t)]
        if all(v == 0 for v in col):
            raise ValueError(f"{wid}: zero column {j} (weight-1 codeword)")
        cp = _canon_projective(col, F)
        if cp in seen1:
            raise ValueError(f"{wid}: proportional columns at {j} (weight-2 codeword)")
        seen1.add(cp)
        ccols.append(cp)

    if d == 3:
        return

    if d == 4:
        for i in range(n):
            ci = ccols[i]
            for j in range(i + 1, n):
                cj = ccols[j]
                for a in range(1, Q):
                    vec = [add_t[ci[r]][mul_t[a][cj[r]]] for r in range(t)]
                    nz = next((v for v in vec if v != 0), 0)
                    if nz == 0:
                        raise ValueError(f"{wid}: weight-2 dependency on ({i},{j})")
                    iv = inv_t[nz]
                    cp = tuple(mul_t[v][iv] for v in vec)
                    if cp in seen1:
                        raise ValueError(f"{wid}: weight-3 dependency involving ({i}, {j})")
        return

    seen2: set[tuple[int, ...]] = set()
    for i in range(n):
        ci = ccols[i]
        for j in range(i + 1, n):
            cj = ccols[j]
            for a in range(1, Q):
                vec = [add_t[ci[r]][mul_t[a][cj[r]]] for r in range(t)]
                nz = next((v for v in vec if v != 0), 0)
                if nz == 0:
                    raise ValueError(f"{wid}: weight-2 dependency on ({i},{j})")
                iv = inv_t[nz]
                cp = tuple(mul_t[v][iv] for v in vec)
                if cp in seen1:
                    raise ValueError(f"{wid}: weight-3 dependency on ({i},{j})")
                if cp in seen2:
                    raise ValueError(f"{wid}: weight-4 dependency involving ({i},{j})")
                seen2.add(cp)

    if d == 5:
        return

    for i in range(n):
        ci = ccols[i]
        for j in range(i + 1, n):
            cj = ccols[j]
            for a in range(1, Q):
                vij = [add_t[ci[r]][mul_t[a][cj[r]]] for r in range(t)]
                for k in range(j + 1, n):
                    ck = ccols[k]
                    for b in range(1, Q):
                        vec = [add_t[vij[r]][mul_t[b][ck[r]]] for r in range(t)]
                        nz = next((v for v in vec if v != 0), 0)
                        if nz == 0:
                            raise ValueError(f"{wid}: weight-3 dependency on ({i},{j},{k})")
                        iv = inv_t[nz]
                        cp = tuple(mul_t[v][iv] for v in vec)
                        if cp in seen1 or cp in seen2:
                            raise ValueError(
                                f"{wid}: weight-5 dependency involving ({i},{j},{k})"
                            )


def verify_hermitian_matrix_exact(
    rec: Any, *, _allow_embedded_id: bool = False
) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "hermitian_matrix_exact", HERMITIAN_MATRIX_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    t = _require_int(rec["t"], f"{wid}.t")
    if d not in (3, 4, 5, 6) or not pure:
        raise ValueError(f"{wid}: hermitian_matrix_exact requires d in {{3,4,5,6}} and pure=true")
    if t < 2 or k != n - 2 * t:
        raise ValueError(f"{wid}: invalid t={t} for n={n}, k={k}")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field_ext(p, mod_poly)
    H = _validate_matrix(rec["H"], t, n, F2.size, f"{wid}.H")

    # 1. Exact Hermitian isotropy H * H^{(q)T} == 0
    H_conj = [[F2.pow(v, q) for v in row] for row in H]
    mul_t = F2.mul_tbl
    add_t = F2.add_tbl
    for a in range(t):
        ha = H[a]
        for b in range(a, t):
            hb_q = H_conj[b]
            acc = 0
            for j in range(n):
                prod = mul_t[ha[j]][hb_q[j]]
                if prod:
                    acc = add_t[acc][prod]
            if acc != 0:
                raise ValueError(f"{wid}: Hermitian isotropy failed at rows ({a}, {b})")

    # 2. Exact full row rank
    if F2.rank(H) != t:
        raise ValueError(f"{wid}: rank(H) != t={t}")

    # 3. Exact distance >= d check
    _check_columns_distance(F2, H, d, wid)

    return {
        "id": wid, "kind": "hermitian_matrix_exact",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "fq2_hermitian",
    }


def verify_steane_matrix_exact(
    rec: Any, *, _allow_embedded_id: bool = False
) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "steane_matrix_exact", STEANE_MATRIX_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    if d not in (3, 4, 5, 6) or not pure:
        raise ValueError(f"{wid}: steane_matrix_exact requires d in {{3,4,5,6}} and pure=true")
    r1 = _require_int(rec["r1"], f"{wid}.r1")
    r2 = _require_int(rec["r2"], f"{wid}.r2")
    d1 = _require_int(rec["d1"], f"{wid}.d1")
    d2 = _require_int(rec["d2"], f"{wid}.d2")
    if r1 < 1 or r2 < r1 + 2:
        raise ValueError(f"{wid}: Steane enlargement requires r1 >= 1 and r2 - r1 >= 2 (got r1={r1}, r2={r2})")
    if k != n - r1 - r2:
        raise ValueError(f"{wid}: k={k} != n - r1 - r2 = {n - r1 - r2}")
    if d1 not in (3, 4, 5) or d2 not in (3, 4, 5, 6):
        raise ValueError(f"{wid}: unsupported (d1={d1}, d2={d2})")
    d_bound = min(d2, _ceil_steane_factor(q, d1))
    if d > d_bound:
        raise ValueError(f"{wid}: claimed d={d} > Hamada/Steane bound min({d2}, ceil(({q}+1)/{q}*{d1}))={d_bound}")

    Fq = _get_fq(p, m, rec["mod_poly"], f"{wid}.mod_poly")
    H1 = _validate_matrix(rec["H1"], r1, n, q, f"{wid}.H1")
    H2 = _validate_matrix(rec["H2"], r2, n, q, f"{wid}.H2")

    # 1. Exact full row ranks and strict nesting rowspan(H1) <= rowspan(H2) (i.e. C2 < C1)
    if Fq.rank(H1) != r1:
        raise ValueError(f"{wid}: rank(H1) != r1={r1}")
    if Fq.rank(H2) != r2:
        raise ValueError(f"{wid}: rank(H2) != r2={r2}")
    if Fq.rank(H2 + H1) != r2:
        raise ValueError(f"{wid}: C2 not contained in C1 (rank(H2 + H1) != r2={r2})")

    # 2. Exact Euclidean dual containment C2^perp <= C2 iff H2 * H2^T == 0 over F_q
    mul_t = Fq.mul_tbl
    add_t = Fq.add_tbl
    for a in range(r2):
        ha = H2[a]
        for b in range(a, r2):
            hb = H2[b]
            acc = 0
            for j in range(n):
                prod = mul_t[ha[j]][hb[j]]
                if prod:
                    acc = add_t[acc][prod]
            if acc != 0:
                raise ValueError(f"{wid}: Euclidean dual containment H2*H2^T==0 failed at ({a}, {b})")

    # 3. Exact pure classical minimum distances d(ker(H1)) >= d1 and d(ker(H2)) >= d2
    _check_columns_distance(Fq, H1, d1, f"{wid}.H1")
    _check_columns_distance(Fq, H2, d2, f"{wid}.H2")

    return {
        "id": wid, "kind": "steane_matrix_exact",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "fq_linear_stabilizer",
    }


def verify_symplectic_matrix_exact(
    rec: Any, *, _allow_embedded_id: bool = False
) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "symplectic_matrix_exact", SYMPLECTIC_MATRIX_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    r = _require_int(rec["r"], f"{wid}.r")
    if d not in (3, 4, 5) or not pure:
        raise ValueError(f"{wid}: symplectic_matrix_exact requires d in {{3,4,5}} and pure=true")
    if r < 4 or k != n - r:
        raise ValueError(f"{wid}: invalid r={r} for n={n}, k={k}")

    Fq = _get_fq(p, m, rec["mod_poly"], f"{wid}.mod_poly")
    hx = _validate_matrix(rec["hx"], r, n, q, f"{wid}.hx")
    hz = _validate_matrix(rec["hz"], r, n, q, f"{wid}.hz")
    mul_t = Fq.mul_tbl
    add_t = Fq.add_tbl
    sub_t = Fq.sub_tbl
    inv_t = Fq.inv_tbl

    # 1. Exact symplectic isotropy H_X H_Z^T - H_Z H_X^T == 0
    for a in range(r):
        hxa, hza = hx[a], hz[a]
        for b in range(a + 1, r):
            hxb, hzb = hx[b], hz[b]
            acc = 0
            for j in range(n):
                diff = sub_t[mul_t[hxa[j]][hzb[j]]][mul_t[hza[j]][hxb[j]]]
                if diff:
                    acc = add_t[acc][diff]
            if acc != 0:
                raise ValueError(f"{wid}: symplectic isotropy failed at rows ({a}, {b})")

    # 2. Exact full row rank
    comb = [hx[a] + hz[a] for a in range(r)]
    if Fq.rank(comb) != r:
        raise ValueError(f"{wid}: rank([H_X | H_Z]) != r={r}")

    # 3. Fast exact integer-XOR projective line-cap check for q == 2
    if q == 2:
        seen1_i: set[int] = set()
        lines_i: list[tuple[int, int, int]] = []
        for j in range(n):
            bx = 0
            bz = 0
            for a in range(r):
                if hx[a][j]:
                    bx |= 1 << a
                if hz[a][j]:
                    bz |= 1 << a
            by = bx ^ bz
            if bx == 0 or bz == 0 or by == 0:
                raise ValueError(f"{wid}: dependent/zero columns at qubit {j}")
            for pt in (bx, bz, by):
                if pt in seen1_i:
                    raise ValueError(f"{wid}: projective collision at qubit {j} (weight <= 2 dual)")
                seen1_i.add(pt)
            lines_i.append((bx, bz, by))
        if d >= 4:
            seen2_i: set[int] = set()
            for i in range(n):
                li = lines_i[i]
                for j in range(i + 1, n):
                    lj = lines_i[j]
                    pair_pts: set[int] = set()
                    for pi in li:
                        for pj in lj:
                            xr = pi ^ pj
                            if xr == 0:
                                raise ValueError(f"{wid}: weight-2 dual on ({i},{j})")
                            if xr in seen1_i:
                                raise ValueError(f"{wid}: weight-3 dual involving ({i},{j})")
                            if d == 5:
                                pair_pts.add(xr)
                    if d == 5:
                        for xr in pair_pts:
                            if xr in seen2_i:
                                raise ValueError(f"{wid}: weight-4 dual involving ({i},{j})")
                        seen2_i.update(pair_pts)
        return {
            "id": wid, "kind": "symplectic_matrix_exact",
            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
            "pure": pure, "pure_certified": True,
            "family_default": "fq_linear_stabilizer",
        }

    # General F_q exact projective line-cap check
    lines: list[list[tuple[int, ...]]] = []
    seen1: set[tuple[int, ...]] = set()
    for j in range(n):
        xj = [hx[a][j] for a in range(r)]
        zj = [hz[a][j] for a in range(r)]
        if all(v == 0 for v in xj) or all(v == 0 for v in zj):
            raise ValueError(f"{wid}: qudit {j} has zero x or z column (weight-1 dual)")
        pts_j: list[tuple[int, ...]] = []
        px = _canon_projective(xj, Fq)
        if px in seen1:
            raise ValueError(f"{wid}: projective collision at qudit {j} (x_j)")
        seen1.add(px)
        pts_j.append(px)
        for c in range(q):
            vec = [add_t[zj[a]][mul_t[c][xj[a]]] for a in range(r)]
            if all(v == 0 for v in vec):
                raise ValueError(f"{wid}: qudit {j} columns dependent (weight-1 dual)")
            pv = _canon_projective(vec, Fq)
            if pv in seen1:
                raise ValueError(f"{wid}: lines intersect at qudit {j} (weight-2 dual)")
            seen1.add(pv)
            pts_j.append(pv)
        lines.append(pts_j)

    if len(seen1) != n * (q + 1):
        raise ValueError(f"{wid}: projective line-point count mismatch")

    if d >= 4:
        seen2: set[tuple[int, ...]] = set()
        for i in range(n):
            li = lines[i]
            for j in range(i + 1, n):
                lj = lines[j]
                pair_pts_g: set[tuple[int, ...]] = set()
                for pi in li:
                    for pj in lj:
                        for a in range(1, q):
                            vec = [add_t[pi[row]][mul_t[a][pj[row]]] for row in range(r)]
                            nz = next((v for v in vec if v != 0), 0)
                            if nz == 0:
                                raise ValueError(f"{wid}: weight-2 dual on ({i},{j})")
                            iv = inv_t[nz]
                            cp = tuple(mul_t[v][iv] for v in vec)
                            if cp in seen1:
                                raise ValueError(f"{wid}: weight-3 dual involving ({i},{j})")
                            if d == 5:
                                pair_pts_g.add(cp)
                if d == 5:
                    for cp in pair_pts_g:
                        if cp in seen2:
                            raise ValueError(f"{wid}: weight-4 dual involving ({i},{j})")
                    seen2.update(pair_pts_g)

    return {
        "id": wid, "kind": "symplectic_matrix_exact",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "fq_linear_stabilizer",
    }


def verify_pure_shorten(rec: Any) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(rec, "pure_shorten", PURE_SHORTEN_KEYS)
    steps = _require_int(rec["steps"], f"{wid}.steps")
    if steps < 1 or not pure:
        raise ValueError(f"{wid}: pure_shorten requires steps >= 1 and pure=true")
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
            f"{wid}: invalid shorten parameters ({n},{k},{d}) from "
            f"({pres['n']},{pres['k']},{pres['d']}) in {steps} steps"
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


def _verify_witness_internal(rec: Any, *, allow_embedded_id: bool = False) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("Witness record must be a JSON object")
    kind = rec.get("kind")
    if kind == "hermitian_matrix_exact":
        return verify_hermitian_matrix_exact(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "steane_matrix_exact":
        return verify_steane_matrix_exact(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "symplectic_matrix_exact":
        return verify_symplectic_matrix_exact(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "pure_shorten":
        if allow_embedded_id:
            raise ValueError("Nested pure_shorten is not allowed")
        return verify_pure_shorten(rec)
    raise ValueError(f"Unknown witness kind: {kind!r}")


def verify_witness_record(rec: Any) -> dict[str, Any]:
    return _verify_witness_internal(rec, allow_embedded_id=False)
