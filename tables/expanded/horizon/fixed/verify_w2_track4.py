"""Exact stabilizer construction checks for w2 track4."""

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

WITNESS_ID_RE = re.compile(r"^[a-z0-9]{1,8}-[0-9]{4,}$")

HERMITIAN_MATRIX_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "H",
})

SYMPLECTIC_MATRIX_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "r", "mod_poly", "hx", "hz",
})

CSS_MATRIX_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "mod_poly", "hx", "hz",
})

QMDS_GRS_WEIGHTED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "r", "mod_poly", "pts", "w",
})

FROB_R1_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "S", "c",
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
        deg_y = len(y) - 1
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

            # Build multiplication using primitive element log/exp tables for speed!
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

    def add(self, a: int, b: int) -> int:
        return self.add_tbl[a][b]

    def sub(self, a: int, b: int) -> int:
        return self.sub_tbl[a][b]

    def mul(self, a: int, b: int) -> int:
        return self.mul_tbl[a][b]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Inverse of 0 in finite field")
        return self.inv_tbl[a]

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


def _rank_fp(rows: list[list[int]], p: int) -> int:
    if not rows:
        return 0
    ncols = len(rows[0])
    mat = [[v % p for v in r] for r in rows]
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
        inv_p = pow(mat[rk][col], -1, p)
        piv_row = [(v * inv_p) % p for v in mat[rk]]
        mat[rk] = piv_row
        for r in range(rk + 1, len(mat)):
            fac = mat[r][col]
            if fac:
                row_r = mat[r]
                for c in range(col, ncols):
                    row_r[c] = (row_r[c] - fac * piv_row[c]) % p
        rk += 1
        if rk == len(mat):
            break
    return rk


@functools.lru_cache(maxsize=64)
def _get_field_ext(p: int, mod_poly: tuple[int, ...]) -> FiniteFieldExt:
    return FiniteFieldExt(p, mod_poly)


@functools.lru_cache(maxsize=32)
def _frob_r1_rank_table(p: int, m: int, mod_poly: tuple[int, ...]) -> tuple[int, ...]:
    """Compute exact F_p-rank of the r=1 Frobenius-twist form B_c(x,y) = Tr(c(x y^p - y x^p))."""
    F2 = _get_field_ext(p, mod_poly)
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


def _check_columns_distance(F: FiniteFieldExt, H: list[list[int]], d: int, wid: str) -> None:
    """Verify exact distance >= d on ker(H) (no <= d - 1 columns linearly dependent over F)."""
    if d not in (3, 4, 5, 6):
        raise ValueError(f"{wid}: unsupported exact column distance d={d} (expected 3..6)")
    t = len(H)
    n = len(H[0])
    Q = F.size
    mul_t = F.mul_tbl
    add_t = F.add_tbl
    inv_t = F.inv_tbl

    # Step 1 (d >= 3): no zero column, no 2 proportional columns.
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

    # Step 2 (d == 4): no 3 linearly dependent columns (O(n^2 * Q) exact check).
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
                        raise ValueError(
                            f"{wid}: weight-3 linear dependence involving columns ({i}, {j})"
                        )
        return

    # Step 3 (d >= 5): exact O(n^2 * Q) meet-in-the-middle pair-sum canonical table!
    # Every canonical pair-combo canon(c_i + a*c_j) must avoid seen1 (weight 3)
    # and must avoid all other canonical pair-combos (weight 3 or 4).
    # Note: if (c_i + a*c_j) and (c_u + b*c_v) have the same canonical projective point
    # for distinct unordered pairs {i,j} != {u,v}, their linear combination has support
    # subset {i,j} U {u,v} of size 3 or 4 and is nonzero (since ccols are distinct).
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

    # Step 4 (d == 6): d >= 5 is already proved, so NO <= 4 columns are dependent.
    # Therefore any 3-col combo c_i + a*c_j + b*c_k (i < j < k, a, b in F^*) hitting
    # seen2 happens IFF there is a weight-5 dependency (any overlap of supports with
    # the pair in seen2 would yield a weight <= 4 dependency, already ruled out!).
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
                                f"{wid}: weight-5 linear dependence involving ({i},{j},{k})"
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

    # 2. Full row rank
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

    # 2. Full row rank
    comb = [hx[a] + hz[a] for a in range(r)]
    if Fq.rank(comb) != r:
        raise ValueError(f"{wid}: rank([H_X | H_Z]) != r={r}")

    # 3. Build canonical projective line L_j = {x_j, z_j + c*x_j : c in F_q} for each qudit j
    #    Every line has q + 1 canonical points; all n*(q + 1) points must be distinct (d >= 3).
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
        # Weight-3 check (and weight-4 check if d == 5):
        # Every nonzero combination p_i + a*p_j with p_i in L_i, p_j in L_j (i < j), a in F_q^*
        # must not lie in seen1 (weight 3), and for d == 5 must not collide across distinct pairs (weight 4).
        seen2: set[tuple[int, ...]] = set()
        for i in range(n):
            li = lines[i]
            for j in range(i + 1, n):
                lj = lines[j]
                pair_pts: set[tuple[int, ...]] = set()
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
                                raise ValueError(
                                    f"{wid}: weight-3 dual involving qudits ({i}, {j})"
                                )
                            if d == 5:
                                pair_pts.add(cp)
                if d == 5:
                    for cp in pair_pts:
                        if cp in seen2:
                            raise ValueError(
                                f"{wid}: weight-4 dual involving qudits ({i}, {j})"
                            )
                    seen2.update(pair_pts)

    return {
        "id": wid, "kind": "symplectic_matrix_exact",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "fq_linear_stabilizer",
    }


def verify_css_matrix_exact(
    rec: Any, *, _allow_embedded_id: bool = False
) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "css_matrix_exact", CSS_MATRIX_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    if d not in (3, 4, 5, 6) or not pure:
        raise ValueError(f"{wid}: css_matrix_exact requires d in {{3,4,5,6}} and pure=true")
    Fq = _get_fq(p, m, rec["mod_poly"], f"{wid}.mod_poly")
    raw_hx, raw_hz = rec["hx"], rec["hz"]
    if not isinstance(raw_hx, list) or not isinstance(raw_hz, list) or not raw_hx or not raw_hz:
        raise ValueError(f"{wid}: hx and hz must be non-empty lists")
    rx, rz = len(raw_hx), len(raw_hz)
    if k != n - rx - rz:
        raise ValueError(f"{wid}: k={k} != n - rx - rz = {n - rx - rz}")
    hx = _validate_matrix(raw_hx, rx, n, q, f"{wid}.hx")
    hz = _validate_matrix(raw_hz, rz, n, q, f"{wid}.hz")
    mul_t = Fq.mul_tbl
    add_t = Fq.add_tbl
    for a in range(rx):
        hxa = hx[a]
        for b in range(rz):
            hzb = hz[b]
            acc = 0
            for j in range(n):
                prod = mul_t[hxa[j]][hzb[j]]
                if prod:
                    acc = add_t[acc][prod]
            if acc != 0:
                raise ValueError(f"{wid}: CSS orthogonality failed at ({a}, {b})")
    if Fq.rank(hx) != rx:
        raise ValueError(f"{wid}: rank(H_X) != {rx}")
    if Fq.rank(hz) != rz:
        raise ValueError(f"{wid}: rank(H_Z) != {rz}")
    _check_columns_distance(Fq, hx, d, f"{wid}.hx")
    if hz != hx:
        _check_columns_distance(Fq, hz, d, f"{wid}.hz")
    return {
        "id": wid, "kind": "css_matrix_exact",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "css",
    }


def verify_quantum_mds_grs_weighted(
    rec: Any, *, _allow_embedded_id: bool = False
) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "quantum_mds_grs_weighted", QMDS_GRS_WEIGHTED_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    if not pure:
        raise ValueError(f"{wid}: quantum_mds_grs_weighted requires pure=true")
    r = _require_int(rec["r"], f"{wid}.r")
    if r < 1 or 2 * r > n or n > q * q + 1 or k != n - 2 * r or d > r + 1:
        raise ValueError(f"{wid}: invalid QMDS GRS parameters (q={q}, n={n}, k={k}, d={d}, r={r})")
    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field_ext(p, mod_poly)
    Q = F2.size
    pts_raw, w_raw = rec["pts"], rec["w"]
    if not isinstance(pts_raw, list) or len(pts_raw) != n or not isinstance(w_raw, list) or len(w_raw) != n:
        raise ValueError(f"{wid}: pts and w must be lists of length {n}")

    seen_pts: set[int | str] = set()
    cols: list[list[int]] = []
    for idx, pt in enumerate(pts_raw):
        if pt == "inf":
            if "inf" in seen_pts:
                raise ValueError(f"{wid}: duplicate point 'inf'")
            seen_pts.add("inf")
            cols.append([0] * (r - 1) + [1])
        else:
            x = _require_int(pt, f"{wid}.pts[{idx}]")
            if not (0 <= x < Q) or x in seen_pts:
                raise ValueError(f"{wid}: invalid or duplicate point {x}")
            seen_pts.add(x)
            row_c = [1] * r
            pw = 1
            for a in range(1, r):
                pw = F2.mul(pw, x)
                row_c[a] = pw
            cols.append(row_c)

    w_vec: list[int] = []
    for idx, wi_raw in enumerate(w_raw):
        wi = _require_int(wi_raw, f"{wid}.w[{idx}]")
        if not (1 <= wi < Q) or F2.pow(wi, q) != wi:
            raise ValueError(f"{wid}: w[{idx}]={wi} is not in F_{q}^*")
        w_vec.append(wi)

    H = [[cols[j][a] for j in range(n)] for a in range(r)]
    H_conj = [[F2.pow(val, q) for val in row] for row in H]
    mul_t = F2.mul_tbl
    add_t = F2.add_tbl
    for a in range(r):
        ha = H[a]
        for b in range(a, r):
            hb_q = H_conj[b]
            acc = 0
            for j in range(n):
                prod = mul_t[w_vec[j]][mul_t[ha[j]][hb_q[j]]]
                if prod:
                    acc = add_t[acc][prod]
            if acc != 0:
                raise ValueError(f"{wid}: Hermitian GRS orthogonality failed at ({a}, {b})")

    return {
        "id": wid, "kind": "quantum_mds_grs_weighted",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "fq2_hermitian",
    }


def verify_frob_r1(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("frob_r1: witness must be a JSON object")
    kind = rec.get("kind")
    if kind not in ("frob_pfaffian_r1", "frob_hybrid_r1"):
        raise ValueError(f"Expected frob_pfaffian_r1 or frob_hybrid_r1, got {kind!r}")
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, kind, FROB_R1_KEYS, allow_embedded_id=_allow_embedded_id
    )
    if m < 2:
        raise ValueError(f"{wid}: {kind} requires composite q=p^m with m >= 2")
    t = _require_int(rec["t"], f"{wid}.t")
    if t < 1 or d > t + 1:
        raise ValueError(f"{wid}: invalid t={t}, d={d}")
    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field_ext(p, mod_poly)
    Q = F2.size
    rank_tbl = _frob_r1_rank_table(p, m, mod_poly)
    full_rk = 2 * m

    S_raw, c_raw = rec["S"], rec["c"]
    if not isinstance(S_raw, list) or len(S_raw) != n or not isinstance(c_raw, list) or len(c_raw) != n:
        raise ValueError(f"{wid}: S and c must have length {n}")
    S_pts: list[int | str] = []
    seen_s: set[int | str] = set()
    for idx, x in enumerate(S_raw):
        if x == "inf":
            if "inf" in seen_s:
                raise ValueError(f"{wid}: duplicate 'inf' in S")
            seen_s.add("inf")
            S_pts.append("inf")
        else:
            xi = _require_int(x, f"{wid}.S[{idx}]")
            if not (0 <= xi < Q) or xi in seen_s:
                raise ValueError(f"{wid}: invalid/duplicate S[{idx}]={xi}")
            seen_s.add(xi)
            S_pts.append(xi)

    c_vec: list[int] = []
    for idx, ci_raw in enumerate(c_raw):
        ci = _require_int(ci_raw, f"{wid}.c[{idx}]")
        if not (1 <= ci < Q):
            raise ValueError(f"{wid}: c[{idx}]={ci} outside [1, {Q - 1}]")
        c_vec.append(ci)

    if kind == "frob_pfaffian_r1":
        if k != n - 2 * t or not pure:
            raise ValueError(f"{wid}: frob_pfaffian_r1 requires k = n - 2*t and pure=true")
        for idx, ci in enumerate(c_vec):
            if rank_tbl[ci] != full_rk:
                raise ValueError(f"{wid}: site {idx} rank={rank_tbl[ci]} != {full_rk}")
        pure_cert = True
    else:
        if k != n - 2 * t - 1 or k < 1 or pure:
            raise ValueError(
                f"{wid}: frob_hybrid_r1 strictly requires k = n - 2*t - 1 >= 1 and pure=false"
            )
        defect_sum = 0
        for idx, ci in enumerate(c_vec):
            rk = rank_tbl[ci]
            if rk < 2 or rk > full_rk or rk % 2 != 0:
                raise ValueError(f"{wid}: site {idx} invalid rank={rk}")
            defect_sum += (full_rk - rk) // 2
        if defect_sum != m:
            raise ValueError(f"{wid}: half-rank defect sum={defect_sum} != m={m}")
        pure_cert = False

    exps = sorted({a + p * b for a in range(t) for b in range(t)})
    inf_exp = (p + 1) * (t - 1)
    mul_t = F2.mul_tbl
    add_t = F2.add_tbl
    for mom in exps:
        acc = 0
        for x, ci in zip(S_pts, c_vec):
            if x == "inf":
                pw = 1 if mom == inf_exp else 0
            else:
                pw = F2.pow(x, mom)
            prod = mul_t[ci][pw]
            if prod:
                acc = add_t[acc][prod]
        if acc != 0:
            raise ValueError(f"{wid}: Frobenius moment {mom} != 0 (got {acc})")

    return {
        "id": wid, "kind": kind,
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": pure_cert,
        "family_default": "additive_stabilizer",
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


def _verify_witness_internal(rec: Any, *, allow_embedded_id: bool = False) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("Witness record must be a JSON object")
    kind = rec.get("kind")
    if kind == "hermitian_matrix_exact":
        return verify_hermitian_matrix_exact(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "symplectic_matrix_exact":
        return verify_symplectic_matrix_exact(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "css_matrix_exact":
        return verify_css_matrix_exact(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "quantum_mds_grs_weighted":
        return verify_quantum_mds_grs_weighted(rec, _allow_embedded_id=allow_embedded_id)
    if kind in ("frob_pfaffian_r1", "frob_hybrid_r1"):
        return verify_frob_r1(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "pure_shorten":
        if allow_embedded_id:
            raise ValueError("Nested pure_shorten is not allowed")
        return verify_pure_shorten(rec)
    raise ValueError(f"Unknown witness kind: {kind!r}")


def verify_witness_record(rec: Any) -> dict[str, Any]:
    return _verify_witness_internal(rec, allow_embedded_id=False)
