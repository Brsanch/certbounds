"""Exact stabilizer construction checks for w3 track2."""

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

FROB_R1_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "S", "c",
})

FROB_TWIST_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "twist", "t", "mod_poly", "S", "c",
})

QMDS_GRS_WEIGHTED_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "r", "mod_poly", "pts", "w",
})

ELLIPTIC_MDS_KEYS: frozenset[str] = frozenset({
    "id", "kind", "q", "p", "m", "n", "k", "d", "pure",
    "t", "mod_poly", "curve", "Q_pt", "g_pt", "h_gens", "pts", "w",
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

    def add(self, a: int, b: int) -> int:
        return self.add_tbl[a][b]

    def sub(self, a: int, b: int) -> int:
        return self.sub_tbl[a][b]

    def mul(self, a: int, b: int) -> int:
        return self.mul_tbl[a][b]

    def neg(self, a: int) -> int:
        return self.neg_tbl[a]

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


@functools.lru_cache(maxsize=64)
def _frob_twist_rank_table(p: int, m: int, twist: int, mod_poly: tuple[int, ...]) -> tuple[int, ...]:
    """Exact F_p-rank of B_c^{(twist)}(x,y) = Tr(c(x y^{p^twist} - y x^{p^twist}))."""
    F2 = _get_field_ext(p, mod_poly)
    deg = 2 * m
    Q = F2.size
    pw = p ** twist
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
        ei_pw = F2.pow(ei, pw)
        for j in range(deg):
            ej = basis[j]
            ej_pw = F2.pow(ej, pw)
            pair_diff[i][j] = F2.sub(F2.mul(ei, ej_pw), F2.mul(ej, ei_pw))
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


def _verify_frob_core(
    rec: Any,
    kind: str,
    twist: int,
    wid: str,
    q: int,
    p: int,
    m: int,
    n: int,
    k: int,
    d: int,
    pure: bool,
) -> dict[str, Any]:
    if m < 2:
        raise ValueError(f"{wid}: {kind} requires composite q=p^m with m >= 2")
    if not (1 <= twist < m):
        raise ValueError(f"{wid}: twist={twist} must satisfy 1 <= twist < m={m}")
    t = _require_int(rec["t"], f"{wid}.t")
    if t < 1 or d > t + 1:
        raise ValueError(f"{wid}: invalid t={t}, d={d}")
    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field_ext(p, mod_poly)
    Q = F2.size
    if n > Q + 1:
        raise ValueError(f"{wid}: n={n} > q^2 + 1 = {Q + 1}")
    rank_tbl = _frob_twist_rank_table(p, m, twist, mod_poly)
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

    is_hybrid = (kind == "frob_hybrid_r1")
    if not is_hybrid:
        if k != n - 2 * t or not pure:
            raise ValueError(f"{wid}: {kind} requires k = n - 2*t and pure=true")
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

    pw_t = p ** twist
    exps = sorted({a + pw_t * b for a in range(t) for b in range(t)})
    inf_exp = (pw_t + 1) * (t - 1)
    mul_t = F2.mul_tbl
    add_t = F2.add_tbl
    for mom in exps:
        acc = 0
        for x, ci in zip(S_pts, c_vec):
            if x == "inf":
                pw_v = 1 if mom == inf_exp else 0
            else:
                pw_v = F2.pow(x, mom)
            prod = mul_t[ci][pw_v]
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


def verify_frob_r1(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("frob_r1: witness must be a JSON object")
    kind = rec.get("kind")
    if kind not in ("frob_pfaffian_r1", "frob_hybrid_r1"):
        raise ValueError(f"Expected frob_pfaffian_r1 or frob_hybrid_r1, got {kind!r}")
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, kind, FROB_R1_KEYS, allow_embedded_id=_allow_embedded_id
    )
    return _verify_frob_core(rec, kind, 1, wid, q, p, m, n, k, d, pure)


def verify_frob_twist(rec: Any, *, _allow_embedded_id: bool = False) -> dict[str, Any]:
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "frob_pfaffian_twist", FROB_TWIST_KEYS, allow_embedded_id=_allow_embedded_id
    )
    twist = _require_int(rec["twist"], f"{wid}.twist")
    return _verify_frob_core(rec, "frob_pfaffian_twist", twist, wid, q, p, m, n, k, d, pure)


def verify_quantum_mds_grs_weighted(
    rec: Any, *, _allow_embedded_id: bool = False
) -> dict[str, Any]:
    """Verify exact Hermitian-SO weighted GRS over affine or projective P^1(F_{q^2}).

    Accepts each point in ``pts`` as either:
      - int x in [0, q^2 - 1] (affine point (x : 1)),
      - "inf" (point at infinity (1 : 0)), or
      - [x, y] (explicit nonzero homogeneous coordinates (x : y) in P^1(F_{q^2})).

    Checks exact projective distinctness, nonzero u_i in F_q^*, and exact vanishing
    sum_i u_i (x_i^a y_i^{r-1-a}) (x_i^b y_i^{r-1-b})^q == 0 for all 0 <= a <= b < r.
    """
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

    seen_proj: set[tuple[int, int]] = set()
    cols: list[list[int]] = []
    mul_t = F2.mul_tbl
    add_t = F2.add_tbl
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
        # Canonical projective point in P^1(F_{q^2})
        if yi != 0:
            canon = (mul_t[xi][F2.inv(yi)], 1)
        else:
            canon = (1, 0)
        if canon in seen_proj:
            raise ValueError(f"{wid}: duplicate projective point at index {idx}: {canon}")
        seen_proj.add(canon)

        # Evaluate homogeneous monomials x_i^a * y_i^{r - 1 - a} for a = 0..r-1
        xp = [1] * r
        yp = [1] * r
        for a in range(1, r):
            xp[a] = mul_t[xp[a - 1]][xi]
            yp[a] = mul_t[yp[a - 1]][yi]
        cols.append([mul_t[xp[a]][yp[r - 1 - a]] for a in range(r)])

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


def _ec_discriminant(F: FiniteFieldExt, curve: tuple[int, int, int, int, int]) -> int:
    """Exact Weierstrass discriminant Delta in F (valid in all characteristics)."""
    a1, a2, a3, a4, a6 = curve
    p = F.p
    add, sub, mul = F.add, F.sub, F.mul
    c2, c3, c4, c8, c9, c27 = 2 % p, 3 % p, 4 % p, 8 % p, 9 % p, 27 % p
    b2 = add(mul(a1, a1), mul(c4, a2))
    b4 = add(mul(c2, a4), mul(a1, a3))
    b6 = add(mul(a3, a3), mul(c4, a6))
    b8 = sub(
        add(add(mul(mul(a1, a1), a6), mul(c4, mul(a2, a6))), mul(a2, mul(a3, a3))),
        add(mul(a1, mul(a3, a4)), mul(a4, a4)),
    )
    # Delta = -b2^2 b8 - 8 b4^3 - 27 b6^2 + 9 b2 b4 b6
    t1 = mul(mul(b2, b2), b8)
    t2 = mul(c8, mul(b4, mul(b4, b4)))
    t3 = mul(c27, mul(b6, b6))
    t4 = mul(c9, mul(b2, mul(b4, b6)))
    return sub(t4, add(t1, add(t2, t3)))


def _ec_on_curve(F: FiniteFieldExt, curve: tuple[int, int, int, int, int], pt: tuple[int, int]) -> bool:
    a1, a2, a3, a4, a6 = curve
    x, y = pt
    lhs = F.add(F.mul(y, y), F.add(F.mul(a1, F.mul(x, y)), F.mul(a3, y)))
    x2 = F.mul(x, x)
    rhs = F.add(F.add(F.mul(x2, x), F.mul(a2, x2)), F.add(F.mul(a4, x), a6))
    return lhs == rhs


def _ec_neg(F: FiniteFieldExt, curve: tuple[int, int, int, int, int], P: tuple[int, int] | None) -> tuple[int, int] | None:
    if P is None:
        return None
    a1, _, a3, _, _ = curve
    x, y = P
    return (x, F.neg(F.add(y, F.add(F.mul(a1, x), a3))))


def _ec_add(
    F: FiniteFieldExt,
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
        # Check P == -Q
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
    F: FiniteFieldExt,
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


def verify_elliptic_hermitian_mds(
    rec: Any, *, _allow_embedded_id: bool = False
) -> dict[str, Any]:
    """Verify exact Hermitian-SO elliptic-curve MDS code with group-coset obstruction."""
    wid, q, p, m, n, k, d, pure = _validate_header(
        rec, "elliptic_hermitian_mds", ELLIPTIC_MDS_KEYS,
        allow_embedded_id=_allow_embedded_id,
    )
    if not pure:
        raise ValueError(f"{wid}: elliptic_hermitian_mds requires pure=true")
    t = _require_int(rec["t"], f"{wid}.t")
    if t < 2 or 2 * t > n or k != n - 2 * t or d > t + 1:
        raise ValueError(f"{wid}: invalid elliptic MDS parameters (n={n}, k={k}, d={d}, t={t})")

    mod_poly = _validate_mod_poly(rec["mod_poly"], p, 2 * m, f"{wid}.mod_poly")
    F2 = _get_field_ext(p, mod_poly)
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
        # Require Q_pt not 2-torsion so (y - y_{-Q})/(x - x_Q) has simple pole at Q_pt and removable at -Q_pt
        if _ec_neg(F2, curve, Q_pt) == Q_pt:
            raise ValueError(f"{wid}.Q_pt: 2-torsion Q_pt not supported for simple-pole basis")

    g_pt = _parse_pt(rec["g_pt"], f"{wid}.g_pt")
    raw_gens = rec["h_gens"]
    if not isinstance(raw_gens, list) or len(raw_gens) > 8:
        raise ValueError(f"{wid}.h_gens: expected list of <= 8 subgroup generators")
    h_gens = [_parse_pt(gp, f"{wid}.h_gens[{i}]") for i, gp in enumerate(raw_gens)]

    # Generate exact subgroup H = <h_gens> <= E(F_{q^2}) (bounded by Hasse bound (q+1)^2)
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

    # Check MDS group-coset obstruction: t * g_pt - target not in H
    tg = _ec_mul(F2, curve, g_pt, t)
    target = Q_pt  # None == O when Q_pt is None
    diff_tg = _ec_add(F2, curve, tg, _ec_neg(F2, curve, target))
    if diff_tg in H_grp:
        raise ValueError(f"{wid}: coset obstruction failed (t*g - target lies in H)")

    # Validate evaluation points and coset membership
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

    # Evaluate exact basis of L(t*O) or L((t-1)*O + Q_pt)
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
        row_q: list[int] = []
        # Tangent limit at -Q: -(3 xQ^2 + 2 a2 xQ + a4 - a1 y_{-Q}) / (2 yQ + a1 xQ + a3)
        den_lim = F2.add(F2.add(yQ, yQ), F2.add(F2.mul(a1, xQ), a3))
        if den_lim == 0:
            raise ValueError(f"{wid}: degenerate denominator at Q_pt")
        xQ2 = F2.mul(xQ, xQ)
        num_lim = F2.sub(
            F2.add(F2.add(F2.mul(3 % p, xQ2), F2.mul(2 % p, F2.mul(a2, xQ))), a4),
            F2.mul(a1, y_negQ),
        )
        val_negQ = F2.neg(F2.mul(num_lim, F2.inv(den_lim)))
        for x, y in pts:
            if x == xQ:
                # Must be -Q since pt != Q_pt and on curve
                if (x, y) != neg_Q:
                    raise ValueError(f"{wid}: unexpected point with x == xQ")
                row_q.append(val_negQ)
            else:
                row_q.append(F2.mul(F2.sub(y, y_negQ), F2.inv(F2.sub(x, xQ))))
        H_ev.append(row_q)

    # Full row rank check
    if F2.rank(H_ev) != t:
        raise ValueError(f"{wid}: evaluation matrix rank != t={t}")

    # Exact Hermitian self-orthogonality H_ev * diag(w) * H_ev^{(q)T} == 0
    H_conj = [[F2.pow(val, q) for val in row] for row in H_ev]
    mul_t = F2.mul_tbl
    add_t = F2.add_tbl
    for a in range(t):
        ha = H_ev[a]
        for b in range(a, t):
            hb_q = H_conj[b]
            acc = 0
            for j in range(n):
                prod = mul_t[w_vec[j]][mul_t[ha[j]][hb_q[j]]]
                if prod:
                    acc = add_t[acc][prod]
            if acc != 0:
                raise ValueError(f"{wid}: elliptic Hermitian orthogonality failed at ({a}, {b})")

    return {
        "id": wid, "kind": "elliptic_hermitian_mds",
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "pure": pure, "pure_certified": True,
        "family_default": "fq2_hermitian",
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
    if kind in ("frob_pfaffian_r1", "frob_hybrid_r1"):
        return verify_frob_r1(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "frob_pfaffian_twist":
        return verify_frob_twist(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "quantum_mds_grs_weighted":
        return verify_quantum_mds_grs_weighted(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "elliptic_hermitian_mds":
        return verify_elliptic_hermitian_mds(rec, _allow_embedded_id=allow_embedded_id)
    if kind == "pure_shorten":
        if allow_embedded_id:
            raise ValueError("Nested pure_shorten is not allowed")
        return verify_pure_shorten(rec)
    raise ValueError(f"Unknown witness kind: {kind!r}")


def verify_witness_record(rec: Any) -> dict[str, Any]:
    return _verify_witness_internal(rec, allow_embedded_id=False)
