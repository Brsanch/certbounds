"""Exact upper certificate verification for w9 track3."""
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
EXACT_RATIONAL_RE = re.compile(r"^[+-]?[0-9]+(?:/[+-]?[0-9]+)?$")
EXACT_INT_KEY_RE = re.compile(r"^[+-]?[0-9]+$")
CERT_ID_RE = re.compile(r"^w9t3-fr-q([0-9]+)-n([0-9]+)-k([0-9]+)-d([0-9]+)$")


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


def _lcm_int(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return abs(a * b) // math.gcd(a, b)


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
            raise ValueError(f"{name}: expected exact integer or 'num/den' string, got {val!r}")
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
        raise ValueError(f"Certificate must be a dict, got {type(cert).__name__}")
    if set(cert.keys()) != FARKAS_CERT_KEYS:
        raise ValueError(
            f"Certificate keys mismatch: got {sorted(cert.keys())}, expected {sorted(FARKAS_CERT_KEYS)}"
        )
    cid = cert["id"]
    if not isinstance(cid, str) or not CERT_ID_RE.fullmatch(cid):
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
    expected_id = f"w9t3-fr-q{q}-n{n}-k{k}-d{d}"
    if cid != expected_id:
        raise ValueError(f"Certificate id {cid!r} disagrees with parameters {expected_id!r}")
    if k >= 1 and pure:
        raise ValueError(f"{cid}: pure=True is forbidden for universal upper bound at k={k} >= 1")
    if k == 0 and not pure:
        raise ValueError(f"{cid}: pure=False is forbidden at self-dual k=0")

    dual = cert["dual"]
    if not isinstance(dual, dict):
        raise ValueError(f"{cid}: dual must be a dict, got {type(dual).__name__}")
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

    # 1. Domain soundness checks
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

    # 2. Nonnegativity of inequality multipliers
    for fam, mp in (("y_macwilliams_ub", y_macw_ub), ("y_shadow_ub", y_shad_ub)):
        for j, val in mp.items():
            if val < 0:
                raise ValueError(f"{cid}: negative inequality multiplier {fam}[{j}]={val}")

    # 3. Clear denominators into exact arbitrary-precision Python integers
    all_fracs = [y_a0, y_sum]
    for mp in submaps.values():
        all_fracs.extend(mp.values())
    den_lcm = 1
    for fr in all_fracs:
        if fr.denominator != 1:
            den_lcm = _lcm_int(den_lcm, fr.denominator)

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
        raise ValueError(f"{cid}: strict RHS negativity failed: {Fraction(rhs_scaled, den_lcm)} >= 0")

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
        raise ValueError(
            f"{cid}: Farkas column feasibility failed at r={bad_r}: {Fraction(min_col, den_lcm)} < 0"
        )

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
        "pure_to": None,
    }
