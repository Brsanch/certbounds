"""Exact upper certificate verification for w2 track1."""
from __future__ import annotations

from fractions import Fraction
import functools
import math
import re
from typing import Any
FARKAS_CERT_KEYS = frozenset({"id", "kind", "q", "n", "k", "d", "pure", "dual"})
DUAL_KEYS = frozenset(
    {
        "y_a0",
        "y_sum",
        "y_pure_zero",
        "y_macwilliams_eq",
        "y_macwilliams_ub",
        "y_shadow_eq",
        "y_shadow_ub",
    }
)
DUAL_SUBDICT_KEYS = (
    "y_pure_zero",
    "y_macwilliams_eq",
    "y_macwilliams_ub",
    "y_shadow_eq",
    "y_shadow_ub",
)
FEW_HOLES_CERT_KEYS = frozenset(
    {
        "id",
        "kind",
        "q",
        "n",
        "k",
        "d",
        "r",
        "h",
        "pure",
        "min_packing_margin",
        "s_range",
        "completions_checked",
    }
)
HERMITIAN_STAB_CERT_KEYS = frozenset(
    {
        "id",
        "kind",
        "q",
        "p",
        "m",
        "n",
        "k",
        "d",
        "pure",
        "mod_poly",
        "symmetry",
        "H",
    }
)
EXACT_RATIONAL_RE = re.compile(r"^[+-]?[0-9]+(?:/[+-]?[0-9]+)?$")
EXACT_INT_KEY_RE = re.compile(r"^[+-]?[0-9]+$")


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name} must be an int (not bool/float), got {type(val).__name__}: {val!r}")
    return val


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name} must be a bool, got {type(val).__name__}: {val!r}")
    return val


def _factor_prime_power(q: int) -> tuple[int, int]:
    if q < 2:
        raise ValueError(f"Prime power q must be >= 2, got {q}")
    d = 2
    while d * d <= q:
        if q % d == 0:
            p = d
            m = 0
            cur = q
            while cur % p == 0:
                cur //= p
                m += 1
            if cur != 1:
                raise ValueError(f"q={q} is not a prime power")
            return p, m
        d += 1 if d == 2 else 2
    return q, 1


def _parse_exact_rational(val: Any, name: str) -> Fraction:
    if isinstance(val, bool) or isinstance(val, float):
        raise ValueError(f"{name}: bool/float forbidden (got {type(val).__name__}: {val!r})")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val)
    if isinstance(val, str):
        s = val.strip()
        if not s or not EXACT_RATIONAL_RE.fullmatch(s):
            raise ValueError(f"{name}: expected integer or 'num/den' string, got {val!r}")
        num_s, sep, den_s = s.partition("/")
        num = int(num_s)
        if not sep:
            return Fraction(num)
        den = int(den_s)
        if den == 0:
            raise ValueError(f"{name}: denominator must be nonzero, got {val!r}")
        return Fraction(num, den)
    raise ValueError(f"{name}: unsupported rational type {type(val).__name__}: {val!r}")


def _parse_index_map(raw: Any, name: str, n: int) -> dict[int, Fraction]:
    if not isinstance(raw, dict):
        raise ValueError(f"{name} must be a dict, got {type(raw).__name__}")
    out: dict[int, Fraction] = {}
    for rk, rv in raw.items():
        if isinstance(rk, bool) or isinstance(rk, float):
            raise ValueError(f"{name}: invalid key type {type(rk).__name__}: {rk!r}")
        if isinstance(rk, int):
            idx = rk
        elif isinstance(rk, str):
            ks = rk.strip()
            if not EXACT_INT_KEY_RE.fullmatch(ks):
                raise ValueError(f"{name}: invalid integer key {rk!r}")
            idx = int(ks)
        else:
            raise ValueError(f"{name}: key must be int or str, got {type(rk).__name__}")
        if idx < 0 or idx > n:
            raise ValueError(f"{name}[{idx}] out of bounds [0, {n}]")
        if idx in out:
            raise ValueError(f"{name}: duplicate index {idx}")
        out[idx] = _parse_exact_rational(rv, f"{name}[{idx}]")
    return out


@functools.lru_cache(maxsize=512)
def krawtchouk_q2_exact(q: int, n: int) -> tuple[tuple[int, ...], ...]:
    """Exact q^2-ary Krawtchouk matrix K_j(r; n, q^2) via integer 3-term recurrence."""
    qm1 = q * q - 1
    q2 = q * q
    rows: list[list[int]] = [[1] * (n + 1)]
    if n >= 1:
        rows.append([(n - r) * qm1 - r for r in range(n + 1)])
    for j in range(1, n):
        prev = rows[j]
        prev2 = rows[j - 1]
        c_const = j + qm1 * (n - j)
        c_prev2 = qm1 * (n - j + 1)
        denom = j + 1
        row_next = []
        for r in range(n + 1):
            num = (c_const - r * q2) * prev[r] - c_prev2 * prev2[r]
            if num % denom != 0:
                raise RuntimeError(f"Non-exact Krawtchouk recurrence at ({q},{n},{j},{r})")
            row_next.append(num // denom)
        rows.append(row_next)
    return tuple(tuple(row) for row in rows)


@functools.lru_cache(maxsize=512)
def shadow_tilde_q_exact(q: int, n: int) -> tuple[tuple[int, ...], ...]:
    """Exact generalized Rains shadow kernel tilde{K}_j(r; n, q-1, q+1)."""
    qm1 = q - 1
    qp1 = q + 1
    pows = [1] * (n + 1)
    for i in range(1, n + 1):
        pows[i] = pows[i - 1] * qm1
    rows: list[list[int]] = [[pows[n - r] for r in range(n + 1)]]
    if n >= 1:
        rows.append(
            [
                (n - r) * qp1 * pows[n - r - 1] - r * pows[n - r] if r < n else -n
                for r in range(n + 1)
            ]
        )
    for j in range(1, n):
        prev = rows[j]
        prev2 = rows[j - 1]
        c_const = n * qp1 - 2 * j
        c_prev2 = qp1 * (n - j + 1)
        denom = qm1 * (j + 1)
        row_next = []
        for r in range(n + 1):
            num = (c_const - 2 * q * r) * prev[r] - c_prev2 * prev2[r]
            if num % denom != 0:
                raise RuntimeError(f"Non-exact shadow recurrence at ({q},{n},{j},{r})")
            row_next.append(num // denom)
        rows.append(row_next)
    return tuple(tuple(row) for row in rows)


def verify_farkas_rains_shadow(cert: Any) -> dict[str, Any]:
    """Independently verify one exact-Q Shor-Laflamme + Rains shadow Farkas certificate."""
    if not isinstance(cert, dict):
        raise ValueError(f"farkas_rains_shadow cert must be a dict, got {type(cert).__name__}")
    if set(cert.keys()) != FARKAS_CERT_KEYS:
        raise ValueError(
            f"farkas_rains_shadow keys mismatch: got {sorted(cert.keys())}, "
            f"expected {sorted(FARKAS_CERT_KEYS)}"
        )
    cid = cert["id"]
    if not isinstance(cid, str) or not cid.strip():
        raise ValueError(f"Invalid certificate id: {cid!r}")
    if cert["kind"] != "farkas_rains_shadow":
        raise ValueError(f"{cid}: expected kind='farkas_rains_shadow', got {cert['kind']!r}")

    q = _require_int(cert["q"], f"{cid}.q")
    n = _require_int(cert["n"], f"{cid}.n")
    k = _require_int(cert["k"], f"{cid}.k")
    d = _require_int(cert["d"], f"{cid}.d")
    pure = _require_bool(cert["pure"], f"{cid}.pure")
    _factor_prime_power(q)

    if n < 1 or not (0 <= k <= n) or not (2 <= d <= n + 1):
        raise ValueError(f"{cid}: invalid parameters q={q}, n={n}, k={k}, d={d}")
    if k >= 1 and pure:
        raise ValueError(f"{cid}: pure=True is forbidden for universal upper bound at k={k} >= 1")
    if k == 0 and not pure:
        raise ValueError(f"{cid}: pure=False is forbidden at self-dual k=0")

    dual = cert["dual"]
    if not isinstance(dual, dict):
        raise ValueError(f"{cid}: dual must be a dict")
    unknown_dual = sorted(set(dual.keys()) - DUAL_KEYS)
    if unknown_dual:
        raise ValueError(f"{cid}: unknown dual keys: {unknown_dual}")

    y_a0 = _parse_exact_rational(dual["y_a0"], f"{cid}.dual.y_a0") if "y_a0" in dual else Fraction(0)
    y_sum = _parse_exact_rational(dual["y_sum"], f"{cid}.dual.y_sum") if "y_sum" in dual else Fraction(0)
    submaps = {
        key: _parse_index_map(dual[key], f"{cid}.dual.{key}", n) if key in dual else {}
        for key in DUAL_SUBDICT_KEYS
    }

    z = d - 1
    y_pure_zero = submaps["y_pure_zero"]
    y_macw_eq = submaps["y_macwilliams_eq"]
    y_macw_ub = submaps["y_macwilliams_ub"]
    y_shad_eq = submaps["y_shadow_eq"]
    y_shad_ub = submaps["y_shadow_ub"]

    for j, val in y_pure_zero.items():
        if val != 0 and ((k >= 1 and not pure) or not (1 <= j <= z)):
            raise ValueError(f"{cid}: illegal nonzero y_pure_zero[{j}]={val}")
    if k >= 1:
        for j, val in y_macw_eq.items():
            if val != 0 and j > z:
                raise ValueError(f"{cid}: illegal nonzero y_macwilliams_eq[{j}]={val} > z={z}")
    for j, val in y_shad_eq.items():
        if val != 0 and not (k == 0 and (n - j) % 2 == 1):
            raise ValueError(f"{cid}: illegal nonzero y_shadow_eq[{j}]={val}")

    for fam, mp in (("y_macwilliams_ub", y_macw_ub), ("y_shadow_ub", y_shad_ub)):
        for j, val in mp.items():
            if val < 0:
                raise ValueError(f"{cid}: negative inequality multiplier {fam}[{j}]={val}")

    all_fracs = [y_a0, y_sum]
    for mp in submaps.values():
        all_fracs.extend(mp.values())
    den_lcm = 1
    for fr in all_fracs:
        if fr.denominator != 1:
            den_lcm = math.lcm(den_lcm, fr.denominator)

    ia0 = int(y_a0 * den_lcm)
    isum = int(y_sum * den_lcm)
    ipure = {j: int(v * den_lcm) for j, v in y_pure_zero.items() if v}
    imwe = {j: int(v * den_lcm) for j, v in y_macw_eq.items() if v}
    imwu = {j: int(v * den_lcm) for j, v in y_macw_ub.items() if v}
    ishe = {j: int(v * den_lcm) for j, v in y_shad_eq.items() if v}
    ishu = {j: int(v * den_lcm) for j, v in y_shad_ub.items() if v}

    q_pow = q ** (n - k)
    rhs_scaled = ia0 + isum * q_pow
    if rhs_scaled >= 0:
        raise ValueError(f"{cid}: strict RHS negativity failed: {rhs_scaled} >= 0")

    need_k = bool(imwe or imwu)
    need_s = bool(ishe or ishu)
    K = krawtchouk_q2_exact(q, n) if need_k else ()
    S = shadow_tilde_q_exact(q, n) if need_s else ()

    cols = [isum] * (n + 1)
    cols[0] += ia0
    for j, val in ipure.items():
        cols[j] += val
    for j, val in imwe.items():
        kj = K[j]
        for r in range(n + 1):
            cols[r] += val * kj[r]
        cols[j] -= val * q_pow
    for j, val in imwu.items():
        kj = K[j]
        for r in range(n + 1):
            cols[r] -= val * kj[r]
        cols[j] += val * q_pow
    for j, val in ishe.items():
        sj = S[j]
        for r in range(n + 1):
            cols[r] += val * (sj[r] if (r & 1) else -sj[r])
    for j, val in ishu.items():
        sj = S[j]
        for r in range(n + 1):
            cols[r] += val * (sj[r] if (r & 1) else -sj[r])

    min_col = min(cols)
    if min_col < 0:
        bad_r = cols.index(min_col)
        raise ValueError(f"{cid}: column feasibility failed at r={bad_r}: {min_col} < 0")

    return {
        "id": cid,
        "kind": "farkas_rains_shadow",
        "q": q,
        "n": n,
        "k": k,
        "direction": "upper",
        "value": d - 1,
        "d_excluded": d,
        "family": "general_quantum",
        "mode": "pure" if k == 0 else "degenerate",
        "pure": pure,
    }


def verify_binary_few_holes(cert: Any) -> dict[str, Any]:
    """Independently verify exact binary few-holes obstruction (q=2, d=3, h in {6, 9, 10}).

    Proof structure:
      1. Degenerate exclusion: for every maximal disjoint collection of m in 1..r
         nonzero stabilizers of weight <= 2, single errors off the union have distinct
         nonzero syndromes in F_2^{r - m}; we verify 1 + 3*max(0, n - 2m) > 2^{r - m}
         for all m in 1..r, forcing m = 0 (purity).
      2. Pure isotropy outer-product sum: for r >= 3, sum_{v != 0 in F_2^r} v v^T = 0 mod 2,
         and each occupied site triple {a_i, b_i, a_i + b_i} contributes a_i b_i^T + b_i a_i^T,
         whose sum vanishes mod 2 by stabilizer commutation H_X H_Z^T + H_Z H_X^T = 0.
         Hence the r x h binary matrix H of h distinct unused nonzero syndromes satisfies
         H H^T = 0 mod 2.
      3. Projective self-orthogonal completion check: row(H) is a projective (distinct
         nonzero columns, so 2^s - 1 >= h) self-orthogonal binary [h, s] code with
         s in [bit_length(h), min(r, h // 2)]. Row reduction + column permutation gives
         [I_s | A] with A A^T = I_s (odd-weight pairwise orthogonal rows). We exhaustively
         enumerate all such A and confirm zero projective completions exist.
    """
    if not isinstance(cert, dict):
        raise ValueError(f"binary_few_holes cert must be a dict, got {type(cert).__name__}")
    if set(cert.keys()) != FEW_HOLES_CERT_KEYS:
        raise ValueError(
            f"binary_few_holes keys mismatch: got {sorted(cert.keys())}, "
            f"expected {sorted(FEW_HOLES_CERT_KEYS)}"
        )
    cid = cert["id"]
    if not isinstance(cid, str) or not cid.strip():
        raise ValueError(f"Invalid certificate id: {cid!r}")
    if cert["kind"] != "binary_few_holes":
        raise ValueError(f"{cid}: expected kind='binary_few_holes', got {cert['kind']!r}")

    q = _require_int(cert["q"], f"{cid}.q")
    n = _require_int(cert["n"], f"{cid}.n")
    k = _require_int(cert["k"], f"{cid}.k")
    d = _require_int(cert["d"], f"{cid}.d")
    r_claimed = _require_int(cert["r"], f"{cid}.r")
    h_claimed = _require_int(cert["h"], f"{cid}.h")
    pure = _require_bool(cert["pure"], f"{cid}.pure")
    margin_claimed = _require_int(cert["min_packing_margin"], f"{cid}.min_packing_margin")

    if q != 2 or d != 3 or pure is not False or not (0 < k < n):
        raise ValueError(f"{cid}: requires q=2, d=3, pure=False, 0<k<n")
    r = n - k
    h = (1 << r) - 1 - 3 * n
    if r != r_claimed or h != h_claimed:
        raise ValueError(f"{cid}: (r, h)=({r_claimed}, {h_claimed}) != exact ({r}, {h})")
    if r < 5 or h not in (6, 9, 10):
        raise ValueError(f"{cid}: requires r >= 5 and h in {{6, 9, 10}}, got r={r}, h={h}")

    margins = [1 + 3 * max(0, n - 2 * m) - (1 << (r - m)) for m in range(1, r + 1)]
    min_margin = min(margins)
    if min_margin <= 0 or min_margin != margin_claimed:
        raise ValueError(
            f"{cid}: degenerate packing exclusion failed: min_margin={min_margin}, "
            f"claimed={margin_claimed}"
        )

    s_lo = h.bit_length()
    s_hi = min(r, h // 2)
    expected_s_range = [s_lo, s_hi]
    if cert["s_range"] != expected_s_range:
        raise ValueError(f"{cid}: s_range={cert['s_range']} != expected {expected_s_range}")

    counts: dict[str, int] = {}
    for s in range(s_lo, s_hi + 1):
        width = h - s
        rows = [v for v in range(1 << width) if v.bit_count() % 2 == 1]
        checked = 0

        def _exists(chosen: list[int], available: list[int]) -> bool:
            nonlocal checked
            if len(chosen) == s:
                checked += 1
                cols = {1 << i for i in range(s)}
                for j in range(width):
                    col_val = 0
                    for i, rv in enumerate(chosen):
                        if (rv >> j) & 1:
                            col_val |= 1 << i
                    if col_val == 0:
                        return False
                    cols.add(col_val)
                return len(cols) == h
            need = s - len(chosen)
            if len(available) < need:
                return False
            for idx, u in enumerate(available):
                if len(available) - idx < need:
                    break
                rest = [v for v in available[idx + 1 :] if (v & u).bit_count() % 2 == 0]
                if _exists(chosen + [u], rest):
                    return True
            return False

        if _exists([], rows):
            raise ValueError(f"{cid}: unexpected projective completion exists at s={s}")
        counts[str(s)] = checked

    if cert["completions_checked"] != counts:
        raise ValueError(
            f"{cid}: completions_checked={cert['completions_checked']} != exact {counts}"
        )

    return {
        "id": cid,
        "kind": "binary_few_holes",
        "q": 2,
        "n": n,
        "k": k,
        "direction": "upper",
        "value": 2,
        "d_excluded": 3,
        "family": "additive_stabilizer",
        "mode": "degenerate",
        "pure": False,
    }


def _poly_trim(a: list[int], p: int) -> list[int]:
    out = [c % p for c in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _poly_mod(a: list[int], f: list[int], p: int) -> list[int]:
    a = _poly_trim(a, p)
    df = len(f) - 1
    inv_lc = pow(f[-1], p - 2, p)
    while len(a) - 1 >= df and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - df
        fac = (a[-1] * inv_lc) % p
        for i in range(df + 1):
            a[shift + i] = (a[shift + i] - fac * f[i]) % p
        a = _poly_trim(a, p)
    return a


def _poly_mul_mod(a: list[int], b: list[int], f: list[int], p: int) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return _poly_mod(res, f, p)


def _poly_pow_mod(base: list[int], exp: int, f: list[int], p: int) -> list[int]:
    res = [1]
    b = _poly_mod(base, f, p)
    e = exp
    while e > 0:
        if e & 1:
            res = _poly_mul_mod(res, b, f, p)
        b = _poly_mul_mod(b, b, f, p)
        e >>= 1
    return res


def _poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = _poly_trim(a, p)
    b = _poly_trim(b, p)
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, _poly_mod(a, b, p)
    inv_lc = pow(a[-1], p - 2, p)
    return [(c * inv_lc) % p for c in a]


def _is_irreducible_mod_poly(mod_poly: list[int], p: int, deg: int) -> bool:
    """Exact Rabin irreducibility test for a monic polynomial of degree deg over F_p."""
    if len(mod_poly) != deg + 1 or mod_poly[-1] != 1:
        return False
    if any(not (0 <= c < p) for c in mod_poly):
        return False
    # Check x^{p^deg} == x (mod f)
    xp = _poly_pow_mod([0, 1], p ** deg, mod_poly, p)
    if xp != [0, 1]:
        return False
    # Check gcd(x^{p^{deg/ell}} - x, f) == 1 for every prime divisor ell of deg
    d = deg
    primes: list[int] = []
    f = 2
    while f * f <= d:
        if d % f == 0:
            primes.append(f)
            while d % f == 0:
                d //= f
        f += 1 if f == 2 else 2
    if d > 1:
        primes.append(d)
    for ell in primes:
        xk = _poly_pow_mod([0, 1], p ** (deg // ell), mod_poly, p)
        # subtract x
        diff = list(xk)
        if len(diff) < 2:
            diff.extend([0] * (2 - len(diff)))
        diff[1] = (diff[1] - 1) % p
        if _poly_gcd(diff, mod_poly, p) != [1]:
            return False
    return True


@functools.lru_cache(maxsize=32)
def _build_fq2_tables(p: int, mod_poly: tuple[int, ...], q: int) -> dict[str, Any]:
    """Build exact arithmetic tables for F_{q^2} = F_p[x] / (mod_poly)."""
    deg = len(mod_poly) - 1
    Q = p ** deg
    if Q != q * q:
        raise ValueError(f"Field size p^deg={Q} != q^2={q * q}")
    if Q > 256:
        raise ValueError(f"Table-based F_{{q^2}} verifier supports q^2 <= 256, got {Q}")

    def to_poly(v: int) -> list[int]:
        out = []
        for _ in range(deg):
            out.append(v % p)
            v //= p
        return out

    def from_poly(poly: list[int]) -> int:
        acc = 0
        pw = 1
        for c in poly:
            acc += (c % p) * pw
            pw *= p
        return acc

    polys = [to_poly(v) for v in range(Q)]
    add = [[0] * Q for _ in range(Q)]
    sub = [[0] * Q for _ in range(Q)]
    mul = [[0] * Q for _ in range(Q)]
    mp_list = list(mod_poly)

    for a in range(Q):
        pa = polys[a]
        for b in range(Q):
            pb = polys[b]
            add[a][b] = from_poly([(pa[i] + pb[i]) % p for i in range(deg)])
            sub[a][b] = from_poly([(pa[i] - pb[i]) % p for i in range(deg)])
            mul[a][b] = from_poly(_poly_mul_mod(pa, pb, mp_list, p))

    inv = [0] * Q
    for a in range(1, Q):
        for b in range(1, Q):
            if mul[a][b] == 1:
                inv[a] = b
                break
        if inv[a] == 0:
            raise RuntimeError(f"Missing multiplicative inverse for {a} in F_{Q}")

    conj = [0] * Q
    for a in range(Q):
        res = 1
        base = a
        e = q
        while e > 0:
            if e & 1:
                res = mul[res][base]
            base = mul[base][base]
            e >>= 1
        conj[a] = res

    return {"Q": Q, "add": add, "sub": sub, "mul": mul, "inv": inv, "conj": conj}


def _fq2_rank(rows: list[list[int]], tbl: dict[str, Any]) -> int:
    sub, mul, inv = tbl["sub"], tbl["mul"], tbl["inv"]
    M = [list(r) for r in rows]
    nr = len(M)
    nc = len(M[0]) if nr else 0
    rk = 0
    for c in range(nc):
        piv = None
        for r in range(rk, nr):
            if M[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        mp = mul[inv[M[rk][c]]]
        M[rk] = [mp[v] for v in M[rk]]
        mrk = M[rk]
        for r in range(nr):
            if r != rk and M[r][c] != 0:
                mpf = mul[M[r][c]]
                mr = M[r]
                for j in range(c, nc):
                    if mrk[j]:
                        mr[j] = sub[mr[j]][mpf[mrk[j]]]
        rk += 1
        if rk == nr:
            break
    return rk


def _canonical_necklaces(length: int, size: int) -> list[tuple[tuple[int, ...], int]]:
    """All lex-minimal cyclic subsets of Z/lengthZ of given size, with orbit period."""
    if size == 0:
        return [((), 1)]
    res: list[tuple[tuple[int, ...], int]] = []

    def _gen(cur: tuple[int, ...], start: int, rem: int) -> None:
        if rem == 0:
            per = length
            for idx in range(1, size):
                sh = cur[idx]
                shifted = tuple(sorted((x - sh) % length for x in cur))
                if shifted < cur:
                    return
                if shifted == cur and sh < per:
                    per = sh
            res.append((cur, per))
            return
        for x in range(start, length - rem + 1):
            _gen(cur + (x,), x + 1, rem - 1)

    _gen((0,), 1, size - 1)
    return res


def verify_hermitian_fq2_stabilizer(
    cert: Any,
    *,
    force_unsymmetrized: bool = False,
) -> dict[str, Any]:
    """Independently verify a pure F_{q^2}-Hermitian stabilizer witness."""
    if not isinstance(cert, dict):
        raise ValueError(f"hermitian_fq2_stabilizer cert must be a dict, got {type(cert).__name__}")
    if set(cert.keys()) != HERMITIAN_STAB_CERT_KEYS:
        raise ValueError(
            f"hermitian_fq2_stabilizer keys mismatch: got {sorted(cert.keys())}, "
            f"expected {sorted(HERMITIAN_STAB_CERT_KEYS)}"
        )
    cid = cert["id"]
    if not isinstance(cid, str) or not cid.strip():
        raise ValueError(f"Invalid certificate id: {cid!r}")
    if cert["kind"] != "hermitian_fq2_stabilizer":
        raise ValueError(f"{cid}: expected kind='hermitian_fq2_stabilizer', got {cert['kind']!r}")

    q = _require_int(cert["q"], f"{cid}.q")
    p = _require_int(cert["p"], f"{cid}.p")
    m = _require_int(cert["m"], f"{cid}.m")
    n = _require_int(cert["n"], f"{cid}.n")
    k = _require_int(cert["k"], f"{cid}.k")
    d = _require_int(cert["d"], f"{cid}.d")
    pure = _require_bool(cert["pure"], f"{cid}.pure")

    p_exp, m_exp = _factor_prime_power(q)
    if (p, m) != (p_exp, m_exp):
        raise ValueError(f"{cid}: (p, m)=({p}, {m}) disagrees with q={q} ({p_exp}^{m_exp})")
    if not pure:
        raise ValueError(f"{cid}: hermitian_fq2_stabilizer requires pure=True")
    if n < 2 or not (0 <= k < n) or (n - k) % 2 != 0:
        raise ValueError(f"{cid}: invalid n={n}, k={k} (need even n-k > 0)")
    t = (n - k) // 2
    if not (2 <= d <= t + 1):
        raise ValueError(f"{cid}: invalid d={d} for t={t}")

    mod_poly_raw = cert["mod_poly"]
    if not isinstance(mod_poly_raw, list) or not all(_is_strict_int(c) for c in mod_poly_raw):
        raise ValueError(f"{cid}: mod_poly must be a list of strict ints")
    if not _is_irreducible_mod_poly(mod_poly_raw, p, 2 * m):
        raise ValueError(f"{cid}: mod_poly {mod_poly_raw} is not monic irreducible of degree {2 * m} over F_{p}")

    symmetry = cert["symmetry"]
    if symmetry not in ("two_block_cyclic", "none"):
        raise ValueError(f"{cid}: unsupported symmetry={symmetry!r}")

    tbl = _build_fq2_tables(p, tuple(mod_poly_raw), q)
    Q, add, sub, mul, inv, conj = (
        tbl["Q"],
        tbl["add"],
        tbl["sub"],
        tbl["mul"],
        tbl["inv"],
        tbl["conj"],
    )

    H_raw = cert["H"]
    if not isinstance(H_raw, list) or len(H_raw) != t:
        raise ValueError(f"{cid}: H must have {t} rows")
    H: list[list[int]] = []
    for r_idx, row in enumerate(H_raw):
        if not isinstance(row, list) or len(row) != n:
            raise ValueError(f"{cid}: H[{r_idx}] must have length {n}")
        r_vals = []
        for c_idx, val in enumerate(row):
            iv = _require_int(val, f"{cid}.H[{r_idx}][{c_idx}]")
            if not (0 <= iv < Q):
                raise ValueError(f"{cid}: H[{r_idx}][{c_idx}]={iv} out of range [0, {Q - 1}]")
            r_vals.append(iv)
        H.append(r_vals)

    # 1. Exact full row rank t
    if _fq2_rank(H, tbl) != t:
        raise ValueError(f"{cid}: rank(H) != t={t}")

    # 2. Exact Hermitian self-orthogonality H * H^dagger == 0
    for i in range(t):
        hi = H[i]
        for j in range(i, t):
            hj = H[j]
            acc = 0
            for c in range(n):
                prod = mul[hi[c]][conj[hj[c]]]
                if prod:
                    acc = add[acc][prod]
            if acc != 0:
                raise ValueError(f"{cid}: Hermitian orthogonality failed at ({i}, {j}): {acc} != 0")

    # 3. Exact pure distance verification: every w = d - 1 columns of H are linearly independent
    w = d - 1
    cols = [[H[r][c] for r in range(t)] for c in range(n)]
    use_char2 = p == 2

    def _add_col_char2(basis: list[tuple[int, list[int]]], col: list[int]) -> list[tuple[int, list[int]]] | None:
        v = list(col)
        for piv, bp in basis:
            c = v[piv]
            if c:
                mp = mul[c]
                for idx in range(piv, t):
                    v[idx] ^= mp[bp[idx]]
        for idx in range(t):
            if v[idx]:
                mp = mul[inv[v[idx]]]
                return basis + [(idx, [0] * idx + [mp[v[j]] for j in range(idx, t)])]
        return None

    def _add_col_gen(basis: list[tuple[int, list[int]]], col: list[int]) -> list[tuple[int, list[int]]] | None:
        v = list(col)
        for piv, bp in basis:
            c = v[piv]
            if c:
                mp = mul[c]
                for idx in range(piv, t):
                    if bp[idx]:
                        v[idx] = sub[v[idx]][mp[bp[idx]]]
        for idx in range(t):
            if v[idx]:
                mp = mul[inv[v[idx]]]
                return basis + [(idx, [0] * idx + [mp[v[j]] for j in range(idx, t)])]
        return None

    add_col = _add_col_char2 if use_char2 else _add_col_gen

    def _leaf_indep(basis: list[tuple[int, list[int]]], col: list[int]) -> bool:
        v = list(col)
        if use_char2:
            for piv, bp in basis:
                c = v[piv]
                if c:
                    mp = mul[c]
                    for idx in range(piv, t):
                        v[idx] ^= mp[bp[idx]]
        else:
            for piv, bp in basis:
                c = v[piv]
                if c:
                    mp = mul[c]
                    for idx in range(piv, t):
                        if bp[idx]:
                            v[idx] = sub[v[idx]][mp[bp[idx]]]
        return any(v)

    expected_subsets = math.comb(n, w)
    covered_subsets = 0
    orbits_checked = 0

    if symmetry == "two_block_cyclic" and not force_unsymmetrized:
        if n % 2 != 0:
            raise ValueError(f"{cid}: two_block_cyclic symmetry requires even n, got {n}")
        half = n // 2
        # Independently prove cyclic block shift sigma preserves rowspan(H) over F_{q^2}!
        H_shift = [
            [row[(c - 1) % half] if c < half else row[half + (c - half - 1) % half] for c in range(n)]
            for row in H
        ]
        if _fq2_rank(H + H_shift, tbl) != t:
            raise ValueError(f"{cid}: claimed two_block_cyclic automorphism is NOT a symmetry of rowspan(H)")

        for a_sz in range(max(0, w - half), min(w, half) + 1):
            b_sz = w - a_sz
            necks = _canonical_necklaces(half, a_sz)
            for A_tup, per in necks:
                bas: list[tuple[int, list[int]]] = []
                for idx in A_tup:
                    nb = add_col(bas, cols[idx])
                    if nb is None:
                        raise ValueError(f"{cid}: linear dependency inside block-A subset {A_tup}")
                    bas = nb
                if b_sz == 0:
                    orbits_checked += 1
                    covered_subsets += per
                    continue
                if per == half:
                    def _dfs_b(cur_bas: list[tuple[int, list[int]]], start: int, rem: int) -> None:
                        nonlocal covered_subsets, orbits_checked
                        if rem == 1:
                            for x in range(start, half):
                                if not _leaf_indep(cur_bas, cols[half + x]):
                                    raise ValueError(f"{cid}: weight <= {w} dual codeword detected")
                                orbits_checked += 1
                                covered_subsets += half
                            return
                        for x in range(start, half - rem + 1):
                            nb = add_col(cur_bas, cols[half + x])
                            if nb is None:
                                raise ValueError(f"{cid}: weight <= {w} dual codeword detected")
                            _dfs_b(nb, x + 1, rem - 1)

                    _dfs_b(bas, 0, b_sz)
                else:
                    def _dfs_b_sym(
                        cur_bas: list[tuple[int, list[int]]],
                        cur_b: tuple[int, ...],
                        start: int,
                        rem: int,
                    ) -> None:
                        nonlocal covered_subsets, orbits_checked
                        if rem == 0:
                            orb_per = half
                            for sh in range(per, half, per):
                                shifted = tuple(sorted((x - sh) % half for x in cur_b))
                                if shifted < cur_b:
                                    return
                                if shifted == cur_b and sh < orb_per:
                                    orb_per = sh
                            orbits_checked += 1
                            covered_subsets += orb_per
                            return
                        hi_lim = per if not cur_b else (half - rem + 1)
                        for x in range(start, min(hi_lim, half - rem + 1)):
                            nb = add_col(cur_bas, cols[half + x])
                            if nb is None:
                                raise ValueError(f"{cid}: weight <= {w} dual codeword detected")
                            _dfs_b_sym(nb, cur_b + (x,), x + 1, rem - 1)

                    _dfs_b_sym(bas, (), 0, b_sz)
    else:
        def _dfs_all(cur_bas: list[tuple[int, list[int]]], start: int, rem: int) -> None:
            nonlocal covered_subsets, orbits_checked
            if rem == 1:
                for x in range(start, n):
                    if not _leaf_indep(cur_bas, cols[x]):
                        raise ValueError(f"{cid}: weight <= {w} dual codeword detected")
                    orbits_checked += 1
                    covered_subsets += 1
                return
            for x in range(start, n - rem + 1):
                nb = add_col(cur_bas, cols[x])
                if nb is None:
                    raise ValueError(f"{cid}: weight <= {w} dual codeword detected")
                _dfs_all(nb, x + 1, rem - 1)

        _dfs_all([], 0, w)

    if covered_subsets != expected_subsets:
        raise RuntimeError(
            f"{cid}: subset coverage mismatch {covered_subsets} != C({n},{w})={expected_subsets}"
        )

    return {
        "id": cid,
        "kind": "hermitian_fq2_stabilizer",
        "q": q,
        "n": n,
        "k": k,
        "direction": "lower",
        "value": d,
        "pure_to": d,
        "family": "fq2_hermitian",
        "mode": "pure",
        "pure": True,
        "orbits_checked": orbits_checked,
        "subsets_covered": covered_subsets,
    }


def verify_single_cert(cert: Any, *, force_unsymmetrized: bool = False) -> dict[str, Any]:
    if not isinstance(cert, dict):
        raise ValueError(f"Certificate must be a dict, got {type(cert).__name__}")
    kind = cert.get("kind")
    if kind == "farkas_rains_shadow":
        return verify_farkas_rains_shadow(cert)
    if kind == "binary_few_holes":
        return verify_binary_few_holes(cert)
    if kind == "hermitian_fq2_stabilizer":
        return verify_hermitian_fq2_stabilizer(cert, force_unsymmetrized=force_unsymmetrized)
    raise ValueError(f"Unsupported certificate kind: {kind!r}")
