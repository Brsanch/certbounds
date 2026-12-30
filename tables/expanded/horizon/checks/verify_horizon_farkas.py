"""Exact upper certificate verification for horizon farkas."""
from __future__ import annotations

from fractions import Fraction
import functools
import re
from typing import Any
CERT_KEYS = frozenset({"id", "kind", "q", "n", "k", "d", "pure", "dual"})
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
CERT_ID_RE = re.compile(r"^fb-q([0-9]+)-n([0-9]+)-k([0-9]+)-d([0-9]+)$")


def _require_int(val: Any, name: str) -> int:
    if not isinstance(val, int) or isinstance(val, bool):
        raise ValueError(f"{name} must be an int (not bool/float), got {type(val).__name__}: {val!r}")
    return val


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name} must be a bool, got {type(val).__name__}: {val!r}")
    return val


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
                raise RuntimeError(f"Non-exact Krawtchouk recurrence division at ({q},{n},{j},{r})")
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
                raise RuntimeError(f"Non-exact shadow recurrence division at ({q},{n},{j},{r})")
            row_next.append(num // denom)
        rows.append(row_next)
    return tuple(tuple(row) for row in rows)


def verify_farkas_dual_exact(rec: Any) -> dict[str, Any]:
    """Independently verify one exact-Q Shor-Laflamme + Rains shadow Farkas certificate.

    Raises ValueError on any schema, domain, nonnegativity, column-feasibility,
    or strict RHS negativity failure. Returns normalized metadata dict on success.
    """
    if not isinstance(rec, dict):
        raise ValueError(f"Certificate must be a dict, got {type(rec).__name__}")
    if set(rec.keys()) != CERT_KEYS:
        raise ValueError(
            f"Certificate keys mismatch: got {sorted(rec.keys())}, expected {sorted(CERT_KEYS)}"
        )
    cid = rec["id"]
    if not isinstance(cid, str) or not CERT_ID_RE.fullmatch(cid):
        raise ValueError(f"Invalid certificate id: {cid!r}")
    if rec["kind"] != "farkas_rains_shadow":
        raise ValueError(f"{cid}: expected kind='farkas_rains_shadow', got {rec['kind']!r}")

    q = _require_int(rec["q"], f"{cid}.q")
    n = _require_int(rec["n"], f"{cid}.n")
    k = _require_int(rec["k"], f"{cid}.k")
    d = _require_int(rec["d"], f"{cid}.d")
    pure = _require_bool(rec["pure"], f"{cid}.pure")

    if q < 2 or n < 1 or not (0 <= k <= n) or not (2 <= d <= n + 1):
        raise ValueError(f"{cid}: invalid parameters q={q}, n={n}, k={k}, d={d}")
    expected_id = f"fb-q{q}-n{n}-k{k}-d{d}"
    if cid != expected_id:
        raise ValueError(f"Certificate id {cid!r} does not match parameters {expected_id!r}")
    # Enforce universal upper-bound soundness
    if k >= 1 and pure:
        raise ValueError(f"{cid}: pure=True is forbidden for universal upper bound at k={k} >= 1")
    if k == 0 and not pure:
        raise ValueError(f"{cid}: pure=False is forbidden at self-dual k=0")

    dual = rec["dual"]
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
            raise ValueError(f"{cid}: illegal nonzero y_pure_zero[{j}]={val} for (k={k}, pure={pure}, z={z})")
    if k >= 1:
        for j, val in y_macw_eq.items():
            if val != 0 and j > z:
                raise ValueError(f"{cid}: illegal nonzero y_macwilliams_eq[{j}]={val} > z={z} for k={k}")
    for j, val in y_shad_eq.items():
        if val != 0 and not (k == 0 and (n - j) % 2 == 1):
            raise ValueError(f"{cid}: illegal nonzero y_shadow_eq[{j}]={val} requires k=0 and odd (n - j)")

    # 2. Inequality dual nonnegativity
    for fam, mp in (("y_macwilliams_ub", y_macw_ub), ("y_shadow_ub", y_shad_ub)):
        for j, val in mp.items():
            if val < 0:
                raise ValueError(f"{cid}: negative inequality multiplier {fam}[{j}]={val}")

    # 3. Exact column feasibility (clear denominators once for fast exact integer check!)
    all_fracs = [y_a0, y_sum]
    for mp in submaps.values():
        all_fracs.extend(mp.values())
    den_lcm = 1
    for fr in all_fracs:
        if fr.denominator != 1:
            den_lcm = den_lcm * fr.denominator // _gcd(den_lcm, fr.denominator)

    ia0 = int(y_a0 * den_lcm)
    isum = int(y_sum * den_lcm)
    ipure = {j: int(v * den_lcm) for j, v in y_pure_zero.items() if v}
    imwe = {j: int(v * den_lcm) for j, v in y_macw_eq.items() if v}
    imwu = {j: int(v * den_lcm) for j, v in y_macw_ub.items() if v}
    ishe = {j: int(v * den_lcm) for j, v in y_shad_eq.items() if v}
    ishu = {j: int(v * den_lcm) for j, v in y_shad_ub.items() if v}

    K = krawtchouk_q2_exact(q, n)
    S = shadow_tilde_q_exact(q, n)
    q_pow = q ** (n - k)

    cols = [isum] * (n + 1)
    cols[0] += ia0
    for j, iv in ipure.items():
        cols[j] += iv
    for j, iv in imwe.items():
        kj = K[j]
        for r in range(n + 1):
            cols[r] += iv * kj[r]
        cols[j] -= iv * q_pow
    for j, iv in imwu.items():
        kj = K[j]
        for r in range(n + 1):
            cols[r] -= iv * kj[r]
        cols[j] += iv * q_pow
    for j, iv in ishe.items():
        sj = S[j]
        for r in range(n + 1):
            cols[r] += iv * sj[r] if (r & 1) else -iv * sj[r]
    for j, iv in ishu.items():
        sj = S[j]
        for r in range(n + 1):
            cols[r] += iv * sj[r] if (r & 1) else -iv * sj[r]

    for r, c_r in enumerate(cols):
        if c_r < 0:
            raise ValueError(
                f"{cid}: Farkas column feasibility violated at weight r={r}: {Fraction(c_r, den_lcm)} < 0"
            )

    # 4. Exact strict RHS negativity
    rhs_num = ia0 + isum * q_pow
    if rhs_num >= 0:
        raise ValueError(
            f"{cid}: Farkas RHS must be strictly negative, got {Fraction(rhs_num, den_lcm)}"
        )

    return {
        "id": cid,
        "q": q,
        "n": n,
        "k": k,
        "d": d,
        "d_hi": d - 1,
        "pure": pure,
        "rhs": str(Fraction(rhs_num, den_lcm)),
        "min_col": str(Fraction(min(cols), den_lcm)),
    }


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return abs(a)
