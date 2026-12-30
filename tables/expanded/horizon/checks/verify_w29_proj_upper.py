"""Exact upper certificate verification for w29 proj upper."""
from __future__ import annotations

from fractions import Fraction
import functools
import math
import re
from typing import Any
UNIVERSAL_UPPER_FAMILIES = frozenset({"general_quantum", "additive_stabilizer"})
QMDS_OA_CERT_KEYS = frozenset(
    {
        "id",
        "kind",
        "q",
        "n",
        "k",
        "d",
        "shorten_steps",
        "n_prime",
        "k_prime",
        "Q",
        "puncture_steps",
        "A_Q_plus_1",
        "delta2_G0",
        "modulus",
    }
)
COMPOSITE_KURZ_CERT_KEYS = frozenset(
    {
        "id",
        "kind",
        "q",
        "n",
        "k",
        "d",
        "p",
        "m",
        "t",
        "L0",
        "L_use",
        "m0_holes",
        "descent_trace",
    }
)
SPLIT_FARKAS_CERT_KEYS = frozenset(
    {
        "id",
        "kind",
        "q",
        "n",
        "k",
        "d",
        "split_mode",
        "pure_proof",
        "degen_dual",
    }
)
BRANCH_DUAL_KEYS = frozenset(
    {
        "y_a0",
        "y_sum",
        "y_pure_zero",
        "y_macwilliams_eq",
        "y_macwilliams_ub",
        "y_shadow_ub",
        "y_extra_ub",
    }
)
EXACT_RATIONAL_RE = re.compile(r"^[+-]?[0-9]+(?:/[+-]?[0-9]+)?$")
EXACT_INT_KEY_RE = re.compile(r"^[0-9]+$")
CERT_ID_RE = re.compile(r"^w29-(?:oa3|kurz|split)-q([0-9]+)-n([0-9]+)-k([0-9]+)-d([0-9]+)$")


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name} must be a strict int (not bool/float), got {type(val).__name__}: {val!r}")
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
        if not isinstance(rk, str) or not EXACT_INT_KEY_RE.fullmatch(rk):
            raise ValueError(f"{name}: invalid integer string key {rk!r}")
        idx = int(rk)
        if idx < 0 or idx > n or rk != str(idx):
            raise ValueError(f"{name}: out-of-range or non-canonical key {rk!r}")
        if idx in out:
            raise ValueError(f"{name}: duplicate index {idx}")
        out[idx] = _parse_exact_rational(rv, f"{name}[{idx}]")
    return out


@functools.lru_cache(maxsize=256)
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


@functools.lru_cache(maxsize=256)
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


def _mds_weight_exact(Q: int, n: int, d_min: int, w: int) -> int:
    """Exact unique weight enumerator entry A_w for an (n, Q^{n - d_min + 1}, d_min)_Q MDS code."""
    m = w - d_min
    s = sum(((-1) if (j & 1) else 1) * math.comb(w - 1, j) * (Q ** (m - j)) for j in range(m + 1))
    return math.comb(n, w) * (Q - 1) * s


def _proj_points(p: int, dim: int) -> int:
    """Number of 1D subspaces [dim]_p = (p^dim - 1) / (p - 1)."""
    if dim <= 0:
        return 0
    return (p**dim - 1) // (p - 1)


def verify_qmds_oa_residue_l3(cert: Any) -> dict[str, Any]:
    """Verify exact finite-difference OA residue refutation (mod 3) of QMDS [[n, k, d]]_q."""
    if not isinstance(cert, dict) or set(cert.keys()) != QMDS_OA_CERT_KEYS:
        raise ValueError("Invalid schema for qmds_oa_residue_l3 certificate")
    if cert["kind"] != "qmds_oa_residue_l3":
        raise ValueError(f"Unexpected kind={cert['kind']!r}")
    cid = cert["id"]
    if not isinstance(cid, str) or not CERT_ID_RE.fullmatch(cid):
        raise ValueError(f"Invalid certificate id: {cid!r}")

    q = _require_int(cert["q"], f"{cid}.q")
    n = _require_int(cert["n"], f"{cid}.n")
    k = _require_int(cert["k"], f"{cid}.k")
    d = _require_int(cert["d"], f"{cid}.d")
    shorten_steps = _require_int(cert["shorten_steps"], f"{cid}.shorten_steps")
    n_prime = _require_int(cert["n_prime"], f"{cid}.n_prime")
    k_prime = _require_int(cert["k_prime"], f"{cid}.k_prime")
    Q = _require_int(cert["Q"], f"{cid}.Q")
    puncture_steps = _require_int(cert["puncture_steps"], f"{cid}.puncture_steps")
    a_qp1_claimed = _require_int(cert["A_Q_plus_1"], f"{cid}.A_Q_plus_1")
    delta2_claimed = _require_int(cert["delta2_G0"], f"{cid}.delta2_G0")
    modulus = _require_int(cert["modulus"], f"{cid}.modulus")

    p, _ = _factor_prime_power(q)
    expected_id = f"w29-oa3-q{q}-n{n}-k{k}-d{d}"
    if cid != expected_id:
        raise ValueError(f"Certificate id {cid!r} disagrees with expected {expected_id!r}")
    if modulus != 3 or p == 3 or q % 3 == 0:
        raise ValueError(f"{cid}: requires modulus=3 and 3 nmid q; got q={q}, modulus={modulus}")
    if d < 5 or not (0 <= k <= n) or n - k != 2 * (d - 1):
        raise ValueError(f"{cid}: requires QMDS d>=5, 0<=k<=n, n-k=2(d-1); got ({n},{k},{d})")

    # 1. Independently verify Pless binomial-moment purity forcing (A_1 = ... = A_{n-d+1} = 0)
    if k >= 1:
        for i in range(1, d):
            if math.comb(n - i, d - 1) <= math.comb(n - i, d - 1 - i):
                raise ValueError(f"{cid}: Pless purity positivity failed at i={i}")
        for i in range(d, n - d + 2):
            if math.comb(n - i, d - 1) <= 0:
                raise ValueError(f"{cid}: Pless purity positivity failed at i={i}")

    # 2. Exact pure QMDS shortening (d - 5 steps) to [[n_prime, k_prime, 5]]_q
    if Q != q * q or Q % 3 != 1:
        raise ValueError(f"{cid}: expected Q=q^2={q*q} with Q=1 (mod 3), got {Q}")
    if shorten_steps != d - 5:
        raise ValueError(f"{cid}: shorten_steps={shorten_steps} != d-5={d-5}")
    if n_prime != n - shorten_steps or k_prime != k + shorten_steps or n_prime - k_prime != 8:
        raise ValueError(f"{cid}: shortened QMDS parameters inconsistent")
    if n_prime < Q + 3 or puncture_steps != n_prime - (Q + 3):
        raise ValueError(f"{cid}: need n_prime >= Q+3={Q+3}, got n_prime={n_prime}")
    # Puncturing stabilizer S' (d_H = n_prime - 3) by puncture_steps preserves d_H = Q > 0
    if (n_prime - 3) - puncture_steps != Q:
        raise ValueError(f"{cid}: punctured stabilizer MDS distance != Q")

    # 3. Independently verify exact unique MDS weight distribution of OA(Q^4, Q+3, Q, 4) S''
    n_oa = Q + 3
    a_q = _mds_weight_exact(Q, n_oa, Q, Q)
    a_qp1 = _mds_weight_exact(Q, n_oa, Q, Q + 1)
    a_qp2 = _mds_weight_exact(Q, n_oa, Q, Q + 2)
    a_qp3 = _mds_weight_exact(Q, n_oa, Q, Q + 3)
    if a_qp1 != 0 or a_qp1_claimed != 0:
        raise ValueError(f"{cid}: A_{{Q+1}} must be 0, got exact={a_qp1}, claimed={a_qp1_claimed}")
    if 1 + a_q + a_qp1 + a_qp2 + a_qp3 != Q**4:
        raise ValueError(f"{cid}: MDS weight sum mismatch")
    if a_q < 0 or a_qp2 < 0 or a_qp3 < 0:
        raise ValueError(f"{cid}: unexpected negative MDS weight")

    # 4. Every attainable weight w in {0, Q, Q+2, Q+3} satisfies P(w) = w(w - 1) == 0 (mod 3)
    for w in (0, Q, Q + 2, Q + 3):
        if (w * (w - 1)) % 3 != 0:
            raise ValueError(f"{cid}: polynomial P(w)=w(w-1) does not vanish mod 3 at w={w}")

    # 5. Exact 2-coordinate OA fiber moments (strength 4 - 2 = 2 = deg(P)) and 2nd finite difference
    mu0 = Q * Q
    mu1 = (Q + 1) * Q * (Q - 1)
    mu2 = (Q + 1) * Q * Q * (Q - 1)
    # G(j) = sum_{c in F_j} (j + W)(j + W - 1) = mu0*j^2 + (2*mu1 - mu0)*j + (mu2 - mu1)
    g0 = mu2 - mu1
    g1 = mu0 + (2 * mu1 - mu0) + (mu2 - mu1)
    g2 = 4 * mu0 + 2 * (2 * mu1 - mu0) + (mu2 - mu1)
    delta2 = g2 - 2 * g1 + g0
    if delta2 != 2 * Q * Q or delta2 != delta2_claimed:
        raise ValueError(f"{cid}: delta2_G0 mismatch: exact={delta2}, claimed={delta2_claimed}")
    if delta2 % 3 == 0:
        raise ValueError(f"{cid}: delta2_G0={delta2} is divisible by 3 (no contradiction)")

    return {
        "id": cid,
        "kind": "qmds_oa_residue_l3",
        "q": q,
        "n": n,
        "k": k,
        "direction": "upper",
        "value": d - 1,
        "d_excluded": d,
        "family": "additive_stabilizer",
        "mode": "pure" if k == 0 else "degenerate",
        "pure": k == 0,
        "pure_to": None,
    }


def verify_composite_kurz_r5_quotient(cert: Any) -> dict[str, Any]:
    """Verify composite partial-spread vector-space-partition descent refutation."""
    if not isinstance(cert, dict) or set(cert.keys()) != COMPOSITE_KURZ_CERT_KEYS:
        raise ValueError("Invalid schema for composite_kurz_r5_quotient certificate")
    if cert["kind"] != "composite_kurz_r5_quotient":
        raise ValueError(f"Unexpected kind={cert['kind']!r}")
    cid = cert["id"]
    if not isinstance(cid, str) or not CERT_ID_RE.fullmatch(cid):
        raise ValueError(f"Invalid certificate id: {cid!r}")

    q = _require_int(cert["q"], f"{cid}.q")
    n = _require_int(cert["n"], f"{cid}.n")
    k = _require_int(cert["k"], f"{cid}.k")
    d = _require_int(cert["d"], f"{cid}.d")
    p_c = _require_int(cert["p"], f"{cid}.p")
    m_c = _require_int(cert["m"], f"{cid}.m")
    t = _require_int(cert["t"], f"{cid}.t")
    L0 = _require_int(cert["L0"], f"{cid}.L0")
    L_use = _require_int(cert["L_use"], f"{cid}.L_use")
    m0_claimed = _require_int(cert["m0_holes"], f"{cid}.m0_holes")
    trace_claimed = cert["descent_trace"]

    p, m = _factor_prime_power(q)
    expected_id = f"w29-kurz-q{q}-n{n}-k{k}-d{d}"
    if cid != expected_id:
        raise ValueError(f"Certificate id {cid!r} disagrees with expected {expected_id!r}")
    if p != p_c or m != m_c or m < 2:
        raise ValueError(f"{cid}: requires composite q=p^m (m>=2); got q={q}=({p}^{m}), claimed ({p_c},{m_c})")
    r = n - k
    if d < 3 or not (1 <= k < n) or r != 2 * d - 1:
        raise ValueError(f"{cid}: requires 1<=k<n, d>=3, r=2d-1; got ({n},{k},{d})")
    if t != d - 3 or L0 != n - t or not (1 <= L_use <= L0):
        raise ValueError(f"{cid}: invalid quotient parameters t={t}, L0={L0}, L_use={L_use}")

    v = m * r
    t_sub = 2 * m
    v0 = 5 * m
    pts_sub = _proj_points(p, t_sub)

    # 1. Exhaustive F_p-degenerate branch elimination for every s_p in 1..v
    for sp in range(1, v + 1):
        rem_sites = n - sp * (d - 1)
        rem_dim = v - sp
        dim_excluded = rem_sites >= 1 and (t_sub * min(rem_sites, d - 1) > rem_dim)
        pack_excluded = False
        if not dim_excluded and rem_sites > t:
            l_sp = rem_sites - t
            dim_q = rem_dim - t_sub * t
            if dim_q < t_sub:
                pack_excluded = l_sp >= 1
            else:
                max_pack = _proj_points(p, dim_q) // pts_sub
                pack_excluded = l_sp > max_pack
        if not (dim_excluded or pack_excluded):
            raise ValueError(
                f"{cid}: degenerate branch s_p={sp} not excluded (rem_sites={rem_sites}, rem_dim={rem_dim})"
            )

    # 2. Pure branch (s_p = 0): L_use pairwise-disjoint (2m)-spaces in F_p^{5m}
    m0 = _proj_points(p, v0) - L_use * pts_sub
    if m0 != m0_claimed:
        raise ValueError(f"{cid}: m0_holes mismatch: exact={m0}, claimed={m0_claimed}")
    if not isinstance(trace_claimed, list):
        raise ValueError(f"{cid}: descent_trace must be a list")
    trace_keys = {"dim", "s", "in_holes", "out_holes"}
    for t_idx, entry in enumerate(trace_claimed):
        if not isinstance(entry, dict) or set(entry.keys()) != trace_keys:
            raise ValueError(f"{cid}: descent_trace[{t_idx}] invalid schema")
        _require_int(entry["dim"], f"{cid}.descent_trace[{t_idx}].dim")
        _require_int(entry["s"], f"{cid}.descent_trace[{t_idx}].s")
        for list_fld in ("in_holes", "out_holes"):
            vals = entry[list_fld]
            if not isinstance(vals, list) or not all(_is_strict_int(x) for x in vals):
                raise ValueError(
                    f"{cid}: descent_trace[{t_idx}].{list_fld} must be a list of strict ints"
                )

    computed_trace: list[dict[str, Any]] = []
    if m0 >= 0:
        states = {m0}
        cur_dim = v0
        cur_s = t_sub
        while cur_s >= 2 and states:
            if cur_dim < 2:
                raise ValueError(f"{cid}: descent reached invalid dimension cur_dim={cur_dim}")
            p_pow = p**cur_s
            pts_cur = _proj_points(p, cur_dim)
            pts_hyp = _proj_points(p, cur_dim - 1)
            next_states: set[int] = set()
            for m_cur in sorted(states):
                # Average holes per hyperplane is m_cur * [cur_dim - 1]_p / [cur_dim]_p
                ub = (m_cur * pts_hyp) // pts_cur
                rhs_mod = (m_cur + L_use - 1) % p_pow
                for m_next in range(0, ub + 1):
                    if (p * m_next) % p_pow == rhs_mod:
                        next_states.add(m_next)
            computed_trace.append(
                {
                    "dim": cur_dim,
                    "s": cur_s,
                    "in_holes": sorted(states),
                    "out_holes": sorted(next_states),
                }
            )
            states = next_states
            cur_dim -= 1
            cur_s -= 1
        if states:
            raise ValueError(f"{cid}: hyperplane hole descent did not reach contradiction; remaining={sorted(states)}")

    if trace_claimed != computed_trace:
        raise ValueError(f"{cid}: descent_trace mismatch against independently recomputed trace")

    return {
        "id": cid,
        "kind": "composite_kurz_r5_quotient",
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


def _verify_rains_lp_branch_dual(
    q: int,
    n: int,
    k: int,
    d: int,
    dual: Any,
    *,
    pure_branch: bool,
    extra_ub_coeffs: list[int] | None = None,
    extra_ub_rhs: int | None = None,
) -> None:
    """Verify exact-Q Shor-Laflamme + generalized Rains shadow Farkas dual (+ optional 1 extra ub row)."""
    if not isinstance(dual, dict):
        raise ValueError("branch dual must be a dict")
    unknown = sorted(set(dual.keys()) - BRANCH_DUAL_KEYS)
    if unknown:
        raise ValueError(f"unknown branch dual keys: {unknown}")

    y_a0 = _parse_exact_rational(dual.get("y_a0", 0), "y_a0")
    y_sum = _parse_exact_rational(dual.get("y_sum", 0), "y_sum")
    y_extra = _parse_exact_rational(dual.get("y_extra_ub", 0), "y_extra_ub")
    if y_extra < 0:
        raise ValueError(f"negative y_extra_ub={y_extra}")
    if extra_ub_coeffs is None and y_extra != 0:
        raise ValueError("nonzero y_extra_ub without extra row")

    y_pz = _parse_index_map(dual.get("y_pure_zero", {}), "y_pure_zero", n)
    y_meq = _parse_index_map(dual.get("y_macwilliams_eq", {}), "y_macwilliams_eq", n)
    y_mub = _parse_index_map(dual.get("y_macwilliams_ub", {}), "y_macwilliams_ub", n)
    y_sub = _parse_index_map(dual.get("y_shadow_ub", {}), "y_shadow_ub", n)

    z = d - 1
    for j, v in y_pz.items():
        if v != 0 and ((not pure_branch) or not (1 <= j <= z)):
            raise ValueError(f"illegal y_pure_zero[{j}]={v}")
    for j, v in y_meq.items():
        if v != 0 and not (1 <= j <= z):
            raise ValueError(f"illegal y_macwilliams_eq[{j}]={v}")
    for j, v in y_mub.items():
        if v < 0:
            raise ValueError(f"negative y_macwilliams_ub[{j}]={v}")
    for j, v in y_sub.items():
        if v < 0:
            raise ValueError(f"negative y_shadow_ub[{j}]={v}")

    # Clear denominators to exact arbitrary-precision Python ints
    all_fracs = [y_a0, y_sum, y_extra]
    for mp in (y_pz, y_meq, y_mub, y_sub):
        all_fracs.extend(mp.values())
    den_lcm = 1
    for fr in all_fracs:
        if fr.denominator != 1:
            den_lcm = _lcm_int(den_lcm, fr.denominator)

    ia0 = int(y_a0 * den_lcm)
    isum = int(y_sum * den_lcm)
    iext = int(y_extra * den_lcm)
    ipz = {j: int(v * den_lcm) for j, v in y_pz.items() if v}
    imeq = {j: int(v * den_lcm) for j, v in y_meq.items() if v}
    imub = {j: int(v * den_lcm) for j, v in y_mub.items() if v}
    isub = {j: int(v * den_lcm) for j, v in y_sub.items() if v}

    q_pow = q ** (n - k)
    rhs_scaled = ia0 + isum * q_pow + (iext * extra_ub_rhs if (extra_ub_rhs is not None and iext) else 0)
    if rhs_scaled >= 0:
        raise ValueError(f"strict RHS negativity failed: {Fraction(rhs_scaled, den_lcm)} >= 0")

    need_k = bool(imeq or imub)
    need_s = bool(isub)
    K = krawtchouk_q2_exact(q, n) if need_k else ()
    S = shadow_tilde_q_exact(q, n) if need_s else ()

    cols = [isum] * (n + 1)
    cols[0] += ia0
    for j, val in ipz.items():
        cols[j] += val
    for j, val in imeq.items():
        kj = K[j]
        for r in range(n + 1):
            cols[r] += val * kj[r]
        cols[j] -= val * q_pow
    for j, val in imub.items():
        kj = K[j]
        for r in range(n + 1):
            cols[r] -= val * kj[r]
        cols[j] += val * q_pow
    for j, val in isub.items():
        sj = S[j]
        for r in range(n + 1):
            cols[r] += val * (sj[r] if (r & 1) else -sj[r])
    if extra_ub_coeffs is not None and iext:
        for r, c in enumerate(extra_ub_coeffs):
            if c:
                cols[r] += iext * c

    min_col = min(cols)
    if min_col < 0:
        bad_r = cols.index(min_col)
        raise ValueError(f"Farkas column feasibility failed at r={bad_r}: {Fraction(min_col, den_lcm)} < 0")


def verify_pure_degen_split_farkas(
    cert: Any,
    *,
    verified_uppers: dict[str, tuple[int, str, str]] | None = None,
) -> dict[str, Any]:
    """Verify exact 2-branch Q-Farkas pure/degenerate split certificate at k >= 1."""
    if not isinstance(cert, dict) or set(cert.keys()) != SPLIT_FARKAS_CERT_KEYS:
        raise ValueError("Invalid schema for pure_degen_split_farkas certificate")
    if cert["kind"] != "pure_degen_split_farkas":
        raise ValueError(f"Unexpected kind={cert['kind']!r}")
    cid = cert["id"]
    if not isinstance(cid, str) or not CERT_ID_RE.fullmatch(cid):
        raise ValueError(f"Invalid certificate id: {cid!r}")

    q = _require_int(cert["q"], f"{cid}.q")
    n = _require_int(cert["n"], f"{cid}.n")
    k = _require_int(cert["k"], f"{cid}.k")
    d = _require_int(cert["d"], f"{cid}.d")
    p, _ = _factor_prime_power(q)

    expected_id = f"w29-split-q{q}-n{n}-k{k}-d{d}"
    if cid != expected_id:
        raise ValueError(f"Certificate id {cid!r} disagrees with expected {expected_id!r}")
    if k < 1 or k >= n or d < 2:
        raise ValueError(f"{cid}: requires 1<=k<n, d>=2; got ({n},{k},{d})")

    split_mode = cert["split_mode"]
    pure_proof = cert["pure_proof"]
    degen_dual = cert["degen_dual"]

    if split_mode == "direct_fp_multiplicity":
        _verify_rains_lp_branch_dual(q, n, k, d, pure_proof, pure_branch=True)
        extra_row = [-1 if 1 <= r < d else 0 for r in range(n + 1)]
        extra_rhs = -(p - 1)
        _verify_rains_lp_branch_dual(
            q, n, k, d, degen_dual, pure_branch=False, extra_ub_coeffs=extra_row, extra_ub_rhs=extra_rhs
        )
    elif split_mode == "untouched_shorten":
        if k + 1 > n - 1:
            raise ValueError(f"{cid}: untouched_shorten requires k+1 <= n-1, got ({n},{k})")
        if not isinstance(pure_proof, dict) or set(pure_proof.keys()) != {"parent_cell", "parent_d_hi"}:
            raise ValueError(f"{cid}: untouched_shorten requires parent_cell & parent_d_hi")
        exp_parent = f"q{q}-n{n - 1}-k{k + 1}"
        if pure_proof["parent_cell"] != exp_parent:
            raise ValueError(f"{cid}: expected parent_cell={exp_parent!r}, got {pure_proof['parent_cell']!r}")
        p_hi = _require_int(pure_proof["parent_d_hi"], f"{cid}.pure_proof.parent_d_hi")
        if p_hi >= d - 1 or p_hi < 1:
            raise ValueError(f"{cid}: need 1 <= parent_d_hi <= d-2 ({d - 2}), got {p_hi}")
        if verified_uppers is None or exp_parent not in verified_uppers:
            raise ValueError(
                f"{cid}: premise {exp_parent} is not in verified universal uppers (fail-closed)"
            )
        pv, pf, pm = verified_uppers[exp_parent]
        if pf not in UNIVERSAL_UPPER_FAMILIES or pm == "pure" or pv > p_hi:
            raise ValueError(f"{cid}: premise {exp_parent} failed universal check: {(pv, pf, pm)}")
        extra_row = [-r if 1 <= r < d else 0 for r in range(n + 1)]
        extra_rhs = -(p - 1) * n
        _verify_rains_lp_branch_dual(
            q, n, k, d, degen_dual, pure_branch=False, extra_ub_coeffs=extra_row, extra_ub_rhs=extra_rhs
        )
    else:
        raise ValueError(f"{cid}: unknown split_mode={split_mode!r}")

    return {
        "id": cid,
        "kind": "pure_degen_split_farkas",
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


def verify_certificate(
    cert: Any,
    *,
    verified_uppers: dict[str, tuple[int, str, str]] | None = None,
) -> dict[str, Any]:
    if not isinstance(cert, dict):
        raise ValueError(f"Certificate must be a dict, got {type(cert).__name__}")
    kind = cert.get("kind")
    if kind == "qmds_oa_residue_l3":
        return verify_qmds_oa_residue_l3(cert)
    if kind == "composite_kurz_r5_quotient":
        return verify_composite_kurz_r5_quotient(cert)
    if kind == "pure_degen_split_farkas":
        return verify_pure_degen_split_farkas(cert, verified_uppers=verified_uppers)
    raise ValueError(f"Unsupported Wave 29 projective-upper certificate kind: {kind!r}")
