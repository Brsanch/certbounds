"""Exact upper certificate verification for w33 quotient hyperplane upper."""
from __future__ import annotations

from fractions import Fraction
import functools
import math
import re
from typing import Any
MAX_CERT_N = 1024
MAX_CERT_Q = 256
CERT_KIND = "quotient_hyperplane_split_farkas"
CERT_KEYS = frozenset({"id", "kind", "q", "n", "k", "d", "branches"})
BRANCH_KEYS = frozenset({"pure", "impure"})
DUAL_KEYS = frozenset(
    {
        "y_a0",
        "y_sum",
        "y_macwilliams_eq",
        "y_macwilliams_ub",
        "y_shadow_ub",
        "y_tau_plotkin_ub",
        "y_degen_ub",
    }
)
EXACT_RATIONAL_RE = re.compile(r"^[+-]?[0-9]+(?:/[+-]?[0-9]+)?$")
EXACT_INT_KEY_RE = re.compile(r"^[0-9]+$")
CERT_ID_RE = re.compile(r"^w33-qh-q([0-9]+)-n([0-9]+)-k([0-9]+)-d([0-9]+)$")


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(
            f"{name} must be a strict int (not bool/float), got {type(val).__name__}: {val!r}"
        )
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


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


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
        if not isinstance(rk, str) or not EXACT_INT_KEY_RE.fullmatch(rk):
            raise ValueError(f"{name}: invalid integer string key {rk!r}")
        idx = int(rk)
        if idx < 0 or idx > n or rk != str(idx):
            raise ValueError(f"{name}: out-of-range or non-canonical key {rk!r}")
        if idx in out:
            raise ValueError(f"{name}: duplicate index {idx}")
        out[idx] = _parse_exact_rational(rv, f"{name}[{idx}]")
    return out


@functools.lru_cache(maxsize=1)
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
                raise RuntimeError(f"Non-exact Krawtchouk recurrence at (q={q}, n={n}, j={j}, r={r})")
            row_next.append(num // denom)
        rows.append(row_next)
    return tuple(tuple(row) for row in rows)


@functools.lru_cache(maxsize=1)
def shadow_tilde_q_exact(q: int, n: int) -> tuple[tuple[int, ...], ...]:
    """Exact generalized Rains shadow kernel S_tilde[j][r] via integer 3-term recurrence."""
    if q == 2:
        return krawtchouk_q2_exact(2, n)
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
                raise RuntimeError(f"Non-exact shadow recurrence at (q={q}, n={n}, j={j}, r={r})")
            row_next.append(num // denom)
        rows.append(row_next)
    return tuple(tuple(row) for row in rows)


def quotient_hyperplane_interval(q: int, n: int, k: int) -> tuple[int, int, int]:
    """Return exact (H_proj, delta_min, delta_max) for a pure [[n, k, d>=4]]_q F_p-additive code.

    Requires prime power q = p^e and m = n - k >= 4.
    Raises ValueError if H_proj < 0 (meaning the shortened pure code already
    exceeds the quantum Hamming ceiling in PG(e(m - 2) - 1, p)).
    """
    p, _ = _factor_prime_power(q)
    m = n - k
    if m < 4:
        raise ValueError(f"Quotient-hyperplane theorem requires m = n - k >= 4, got m={m}")
    num_pts_num = q ** (m - 2) - 1
    used_pts_num = q * q - 1
    if num_pts_num % (p - 1) != 0 or used_pts_num % (p - 1) != 0:
        raise RuntimeError(f"Internal prime-power divisibility invariant failed for q={q}, p={p}")
    num_pts = num_pts_num // (p - 1)
    used_pts = (n - 1) * (used_pts_num // (p - 1))
    h_proj = num_pts - used_pts
    if h_proj < 0:
        raise ValueError(
            f"Quotient-hyperplane certificate requires H_proj >= 0; got H_proj={h_proj} "
            f"for (q={q}, n={n}, k={k})"
        )
    delta_max = q ** (m - 4)
    delta_min = delta_max - (p * h_proj) // (q * q)
    return h_proj, delta_min, delta_max


def _parse_branch_dual(
    q: int,
    p: int,
    n: int,
    k: int,
    d: int,
    dual: Any,
    *,
    pure: bool,
    ctx: str,
) -> dict[str, Any]:
    """Validate schema, signs, index bounds, and strict RHS negativity BEFORE building K & S."""
    if not isinstance(dual, dict):
        raise ValueError(f"{ctx}: branch dual must be a dict")
    unknown = sorted(set(dual.keys()) - DUAL_KEYS)
    if unknown:
        raise ValueError(f"{ctx}: unknown dual keys {unknown}")

    y_a0 = _parse_exact_rational(dual.get("y_a0", 0), f"{ctx}.y_a0")
    y_sum = _parse_exact_rational(dual.get("y_sum", 0), f"{ctx}.y_sum")
    y_meq = _parse_index_map(dual.get("y_macwilliams_eq", {}), f"{ctx}.y_macwilliams_eq", n)
    y_mub = _parse_index_map(dual.get("y_macwilliams_ub", {}), f"{ctx}.y_macwilliams_ub", n)
    y_sub = _parse_index_map(dual.get("y_shadow_ub", {}), f"{ctx}.y_shadow_ub", n)
    y_tau = _parse_index_map(dual.get("y_tau_plotkin_ub", {}), f"{ctx}.y_tau_plotkin_ub", n)
    y_deg = _parse_exact_rational(dual.get("y_degen_ub", 0), f"{ctx}.y_degen_ub")

    for j, v in y_meq.items():
        if v != 0 and not (1 <= j < d):
            raise ValueError(f"{ctx}: illegal y_macwilliams_eq[{j}]={v} (requires 1 <= j < d={d})")
    for j, v in y_mub.items():
        if v < 0:
            raise ValueError(f"{ctx}: negative y_macwilliams_ub[{j}]={v}")
        if v != 0 and not (d <= j <= n):
            raise ValueError(f"{ctx}: illegal y_macwilliams_ub[{j}]={v} (requires d={d} <= j <= n={n})")
    for j, v in y_sub.items():
        if v < 0:
            raise ValueError(f"{ctx}: negative y_shadow_ub[{j}]={v}")

    if pure:
        if y_deg != 0:
            raise ValueError(f"{ctx}: nonzero y_degen_ub={y_deg} forbidden on pure branch")
        for tau, v in y_tau.items():
            if v < 0:
                raise ValueError(f"{ctx}: negative y_tau_plotkin_ub[{tau}]={v}")
            if v != 0 and not (1 <= tau <= n):
                raise ValueError(f"{ctx}: illegal y_tau_plotkin_ub[{tau}]={v} (requires 1 <= tau <= n={n})")
    else:
        if any(v != 0 for v in y_tau.values()):
            raise ValueError(f"{ctx}: nonzero y_tau_plotkin_ub forbidden on impure branch")
        if y_deg < 0:
            raise ValueError(f"{ctx}: negative y_degen_ub={y_deg}")

    all_fracs: list[Fraction] = [y_a0, y_sum, y_deg]
    for mp in (y_meq, y_mub, y_sub, y_tau):
        all_fracs.extend(mp.values())
    den_lcm = 1
    for fr in all_fracs:
        if fr.denominator != 1:
            den_lcm = _lcm_int(den_lcm, fr.denominator)

    ia0 = int(y_a0 * den_lcm)
    isum = int(y_sum * den_lcm)
    imeq = {j: int(v * den_lcm) for j, v in y_meq.items() if v}
    imub = {j: int(v * den_lcm) for j, v in y_mub.items() if v}
    isub = {j: int(v * den_lcm) for j, v in y_sub.items() if v}
    itau = {tau: int(v * den_lcm) for tau, v in y_tau.items() if v}
    ideg = int(y_deg * den_lcm)

    q_pow = q ** (n - k)
    alpha = q * q - 1
    rhs_scaled = ia0 + isum * q_pow
    for tau, iv in itau.items():
        rhs_scaled += iv * alpha * tau
    if ideg:
        rhs_scaled -= ideg * (p - 1)

    if rhs_scaled >= 0:
        raise ValueError(
            f"{ctx}: strict RHS negativity failed: {Fraction(rhs_scaled, den_lcm)} >= 0"
        )

    return {
        "ia0": ia0,
        "isum": isum,
        "imeq": imeq,
        "imub": imub,
        "isub": isub,
        "itau": itau,
        "ideg": ideg,
        "den_lcm": den_lcm,
        "q_pow": q_pow,
        "alpha": alpha,
        "pure": pure,
        "ctx": ctx,
    }


def _check_branch_dual(
    K: tuple[tuple[int, ...], ...],
    S: tuple[tuple[int, ...], ...],
    n: int,
    d: int,
    active_r: list[int],
    parsed: dict[str, Any],
) -> None:
    ia0 = parsed["ia0"]
    isum = parsed["isum"]
    imeq = parsed["imeq"]
    imub = parsed["imub"]
    isub = parsed["isub"]
    itau = parsed["itau"]
    ideg = parsed["ideg"]
    den_lcm = parsed["den_lcm"]
    q_pow = parsed["q_pow"]
    alpha = parsed["alpha"]
    ctx = parsed["ctx"]

    for r in active_r:
        r_odd = (r & 1) == 1
        col = (ia0 if r == 0 else 0) + isum
        for j, iv in imeq.items():
            col += iv * (K[j][r] - (q_pow if r == j else 0))
        for j, iv in imub.items():
            col += iv * ((q_pow if r == j else 0) - K[j][r])
        for j, iv in isub.items():
            col += iv * (S[j][r] if r_odd else -S[j][r])
        if itau and r >= 1:
            if r == n:
                for tau, iv in itau.items():
                    col += iv * (alpha * tau - (alpha - 1) * n)
            else:
                for tau, iv in itau.items():
                    if r < tau:
                        col -= iv * alpha * (tau - r)
        if ideg and 1 <= r < d:
            col -= ideg
        if col < 0:
            raise ValueError(
                f"{ctx}: Farkas column feasibility failed at r={r}: "
                f"{Fraction(col, den_lcm)} < 0"
            )


def verify_quotient_hyperplane_split_farkas(cert: Any) -> dict[str, Any]:
    """Verify exact universal additive_stabilizer quotient_hyperplane_split_farkas certificate."""
    if not isinstance(cert, dict) or set(cert.keys()) != CERT_KEYS:
        raise ValueError("Invalid schema for quotient_hyperplane_split_farkas certificate")
    if cert["kind"] != CERT_KIND:
        raise ValueError(f"Unexpected kind={cert['kind']!r}")
    cid = cert["id"]
    if not isinstance(cid, str) or not CERT_ID_RE.fullmatch(cid):
        raise ValueError(f"Invalid certificate id: {cid!r}")

    q = _require_int(cert["q"], f"{cid}.q")
    n = _require_int(cert["n"], f"{cid}.n")
    k = _require_int(cert["k"], f"{cid}.k")
    d = _require_int(cert["d"], f"{cid}.d")
    if q < 2 or q > MAX_CERT_Q:
        raise ValueError(f"{cid}: requires 2 <= q <= MAX_CERT_Q={MAX_CERT_Q}; got q={q}")
    p, _ = _factor_prime_power(q)
    if n < 5 or n > MAX_CERT_N:
        raise ValueError(f"{cid}: requires 5 <= n <= MAX_CERT_N={MAX_CERT_N}; got n={n}")
    if not (1 <= k < n) or (n - k) < 4:
        raise ValueError(f"{cid}: requires 1 <= k < n and n - k >= 4; got n={n}, k={k}")
    ds = _quantum_singleton(n, k)
    if not (4 <= d <= ds):
        raise ValueError(f"{cid}: requires 4 <= d <= d_S={ds}; got n={n}, k={k}, d={d}")
    expected_id = f"w33-qh-q{q}-n{n}-k{k}-d{d}"
    if cid != expected_id:
        raise ValueError(f"Certificate id {cid!r} disagrees with expected {expected_id!r}")

    _, delta_min, delta_max = quotient_hyperplane_interval(q, n, k)

    branches = cert["branches"]
    if not isinstance(branches, dict) or set(branches.keys()) != BRANCH_KEYS:
        raise ValueError(
            f"{cid}: branches must be a dict with exact keys {sorted(BRANCH_KEYS)}"
        )

    parsed_pure = _parse_branch_dual(
        q, p, n, k, d, branches["pure"], pure=True, ctx=f"{cid}.branches[pure]"
    )
    parsed_imp = _parse_branch_dual(
        q, p, n, k, d, branches["impure"], pure=False, ctx=f"{cid}.branches[impure]"
    )

    lo_w = d if d >= delta_min else delta_min
    hi_w = (n - 1) if (n - 1) <= delta_max else delta_max
    pure_active_r = [0] + list(range(lo_w, hi_w + 1)) + [n]
    imp_active_r = list(range(0, n + 1))

    K = krawtchouk_q2_exact(q, n)
    S = shadow_tilde_q_exact(q, n)
    _check_branch_dual(K, S, n, d, pure_active_r, parsed_pure)
    _check_branch_dual(K, S, n, d, imp_active_r, parsed_imp)

    return {
        "id": cid,
        "kind": CERT_KIND,
        "expected_method": f"w33:{CERT_KIND}",
        "q": q,
        "n": n,
        "k": k,
        "direction": "upper",
        "value": d - 1,
        "d_excluded": d,
        "family": "additive_stabilizer",
        "mode": "degenerate",
        "pure": False,
        "pure_to": None,
    }


def verify_certificate(cert: Any) -> dict[str, Any]:
    if not isinstance(cert, dict):
        raise ValueError(f"Certificate must be a dict, got {type(cert).__name__}")
    kind = cert.get("kind")
    if kind == CERT_KIND:
        return verify_quotient_hyperplane_split_farkas(cert)
    raise ValueError(f"Unsupported Wave 33 quotient-hyperplane certificate kind: {kind!r}")
