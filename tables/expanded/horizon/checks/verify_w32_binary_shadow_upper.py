"""Exact upper certificate verification for w32 binary shadow upper."""
from __future__ import annotations

from fractions import Fraction
import functools
import math
import re
from typing import Any
MAX_CERT_N = 1024
K0_TRIANGLE_CERT_KEYS = frozenset({"id", "kind", "q", "n", "k", "d", "proof_mode", "dual"})
K0_SBRANCH_CERT_KEYS = frozenset({"id", "kind", "q", "n", "k", "d", "proof_mode", "branches"})
K0_DUAL_KEYS = frozenset({"y_eq", "y_A", "y_tri", "y_jp"})
KPOS_CERT_KEYS = frozenset({"id", "kind", "q", "n", "k", "d", "split_mode", "branches"})
KPOS_DUAL_KEYS = frozenset(
    {
        "y_a0",
        "y_sum",
        "y_s0_eq",
        "y_macwilliams_eq",
        "y_macwilliams_ub",
        "y_shadow_eq",
        "y_shadow_ub",
        "y_shadow_pack_ub",
        "y_shadow_jp_ub",
        "y_degen_ub",
        "y_impure_shadow_pack_ub",
        "y_impure_shadow_bp_ub",
        "y_impure_s_lb",
        "y_impure_sw_ub",
        "y_impure_st_ub",
        "y_impure_sds_ub",
    }
)


def _build_kpos_split_modes() -> dict[str, tuple[str, str, str, frozenset[str]]]:
    """Enumerate all valid Wave 32 split modes -> (even_part, mp_part, mi_part, expected_branch_keys)."""
    modes: dict[str, tuple[str, str, str, frozenset[str]]] = {
        "two_branch_parity": ("even", "combined", "combined", frozenset({"even", "mixed"})),
        "even_split__mixed": (
            "even_split",
            "combined",
            "combined",
            frozenset({"even_pure", "even_impure", "mixed"}),
        ),
    }
    even_opts = {
        "even": frozenset({"even"}),
        "even_split": frozenset({"even_pure", "even_impure"}),
    }
    mp_opts = {
        "mp_sp": frozenset({"mixed_pure"}),
        "mp_jp": frozenset({"mixed_pure"}),
        "mp_sbranch": frozenset({"mixed_pure_sbranch"}),
    }
    mi_opts = {
        "mi_plain": frozenset({"mixed_impure"}),
        "mi_ip": frozenset({"mixed_impure"}),
        "mi_sbranch": frozenset({"mixed_impure_sbranch"}),
    }
    for ek, ekeys in even_opts.items():
        for mpk, mpkeys in mp_opts.items():
            for mik, mikeys in mi_opts.items():
                modes[f"{ek}__{mpk}__{mik}"] = (ek, mpk, mik, ekeys | mpkeys | mikeys)
    return modes
KPOS_SPLIT_MODES: dict[str, tuple[str, str, str, frozenset[str]]] = _build_kpos_split_modes()
EXACT_RATIONAL_RE = re.compile(r"^[+-]?[0-9]+(?:/[+-]?[0-9]+)?$")
EXACT_INT_KEY_RE = re.compile(r"^[0-9]+$")
CERT_ID_RE = re.compile(r"^w32-(?:k0sh|kpos)-q2-n([0-9]+)-k([0-9]+)-d([0-9]+)$")


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(
            f"{name} must be a strict int (not bool/float), got {type(val).__name__}: {val!r}"
        )
    return val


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


def _f_coord_4ary(M: int, m0: int) -> int:
    """Exact minimum of sum_{P in F_4} m_P^2 given m_0 = m0 and sum_{P != 0} m_P = M - m0."""
    r = M - m0
    q3, rem3 = divmod(r, 3)
    return m0 * m0 + (3 - rem3) * q3 * q3 + rem3 * (q3 + 1) * (q3 + 1)


def _int_plotkin_4ary_feasible(n: int, d: int, w: int, M: int) -> bool:
    """Exact discrete Cauchy-Schwarz / convex-Jensen Plotkin feasibility test for A_4(n, d, w) >= M."""
    if M <= 1:
        return True
    q0, rem0 = divmod(M * (n - w), n)
    min_ss = (n - rem0) * _f_coord_4ary(M, q0) + rem0 * _f_coord_4ary(M, q0 + 1)
    return M * (M - 1) * d <= n * M * M - min_ss


@functools.lru_cache(maxsize=None)
def a4_cw_ub_exact(n: int, d: int, w: int) -> int:
    """100% exact pure-integer universal upper bound on 4-ary constant-weight codes A_4(n, d, w).

    Computed via iterative bottom-up dynamic programming (zero recursion) so all
    supported lengths up to MAX_CERT_N evaluate safely without hitting Python's
    recursion limit.
    """
    if w < 0 or w > n or d < 1:
        return 0
    if w == 0 or 2 * w < d or n < d:
        return 1
    if 2 * w == d:
        return n // w
    # Base row at n_c = d - 1: a4_cw_ub_exact(d - 1, d, wc) == 1 for 0 <= wc <= d - 1 else 0.
    dp = [1 if wc <= d - 1 else 0 for wc in range(w + 1)]
    for n_c in range(d, n + 1):
        w_lo = max(0, w - (n - n_c))
        w_hi = min(w, n_c)
        cur = [0] * (w + 1)
        for wc in range(w_lo, w_hi + 1):
            if wc == 0 or 2 * wc < d:
                cur[wc] = 1
            elif 2 * wc == d:
                cur[wc] = n_c // wc
            else:
                best = (3 * n_c * dp[wc - 1]) // wc
                if wc < n_c:
                    j0 = (n_c * dp[wc]) // (n_c - wc)
                    if j0 < best:
                        best = j0
                den = 3 * n_c * d - 6 * n_c * wc + 4 * wc * wc
                if den > 0:
                    p_ub = (3 * n_c * d) // den
                    while p_ub > 1 and not _int_plotkin_4ary_feasible(n_c, d, wc, p_ub):
                        p_ub -= 1
                    if p_ub < best:
                        best = p_ub
                if best <= 10000:
                    while best > 1 and not _int_plotkin_4ary_feasible(n_c, d, wc, best):
                        best -= 1
                cur[wc] = best
        dp = cur
    return dp[w]


def _jp_ub_for_branch(n: int, d: int, w: int, s_forced: int | None) -> int:
    """Universal 4-ary constant-weight shadow cap S_w <= A_4^{UB}(n_eff, d, w)."""
    if s_forced is not None and s_forced >= 1 and w == d - s_forced:
        return a4_cw_ub_exact(n - s_forced, d, w)
    return a4_cw_ub_exact(n, d, w)


@functools.lru_cache(maxsize=64)
def rains_shadow_basis_p_exact(n: int) -> tuple[tuple[int, ...], ...]:
    """Exact integer matrix P_{n,j}[r] = [y^r] (1 + y)^{n - 2j} (1 - 3y)^{2j} for j = 0..n//2."""
    m = n // 2 + 1
    rows: list[tuple[int, ...]] = []
    for j in range(m):
        a = n - 2 * j
        b = 2 * j
        row = [0] * (n + 1)
        ca = [math.comb(a, u) for u in range(a + 1)]
        cb = [math.comb(b, v) * ((-3) ** v) for v in range(b + 1)]
        for u in range(a + 1):
            cu = ca[u]
            for v in range(b + 1):
                row[u + v] += cu * cb[v]
        rows.append(tuple(row))
    return tuple(rows)


@functools.lru_cache(maxsize=128)
def krawtchouk_q2_exact(n: int) -> tuple[tuple[int, ...], ...]:
    """Exact 4-ary Krawtchouk matrix K_j(r; n, 4) via integer 3-term recurrence."""
    rows: list[list[int]] = [[1] * (n + 1)]
    if n >= 1:
        rows.append([3 * (n - r) - r for r in range(n + 1)])
    for j in range(1, n):
        prev = rows[j]
        prev2 = rows[j - 1]
        c_const = j + 3 * (n - j)
        c_prev2 = 3 * (n - j + 1)
        denom = j + 1
        row_next = []
        for r in range(n + 1):
            num = (c_const - 4 * r) * prev[r] - c_prev2 * prev2[r]
            if num % denom != 0:
                raise RuntimeError(f"Non-exact Krawtchouk recurrence at (n={n}, j={j}, r={r})")
            row_next.append(num // denom)
        rows.append(row_next)
    return tuple(tuple(row) for row in rows)


def _parse_k0_shadow_branch_dual(
    n: int,
    d: int,
    dual: Any,
    *,
    s_forced: int | None,
    allow_jp: bool,
    ctx: str,
) -> tuple[dict[int, int], dict[int, int], int, dict[int, int], dict[int, int], int]:
    """Validate schema, index bounds, signs, and exact rationals BEFORE building matrix P."""
    if not isinstance(dual, dict):
        raise ValueError(f"{ctx}: branch dual must be a dict")
    unknown = sorted(set(dual.keys()) - K0_DUAL_KEYS)
    if unknown:
        raise ValueError(f"{ctx}: unknown dual keys {unknown}")

    y_eq = _parse_index_map(dual.get("y_eq", {}), f"{ctx}.y_eq", n)
    y_A = _parse_index_map(dual.get("y_A", {}), f"{ctx}.y_A", n)
    y_tri = _parse_exact_rational(dual.get("y_tri", 0), f"{ctx}.y_tri")
    y_jp = _parse_index_map(dual.get("y_jp", {}), f"{ctx}.y_jp", n)

    for r, v in y_eq.items():
        if v != 0 and not (0 <= r < d):
            raise ValueError(f"{ctx}: illegal y_eq[{r}]={v} (must satisfy 0 <= r < d={d})")
    for r, v in y_A.items():
        if v < 0:
            raise ValueError(f"{ctx}: negative y_A[{r}]={v}")
        if v != 0 and not (d <= r <= n):
            raise ValueError(f"{ctx}: illegal y_A[{r}]={v} (must satisfy d={d} <= r <= n={n})")
    if y_tri < 0:
        raise ValueError(f"{ctx}: negative y_tri={y_tri}")
    if s_forced is not None and y_tri != 0:
        raise ValueError(f"{ctx}: nonzero y_tri forbidden in s_branch mode")
    if (not allow_jp) and any(v != 0 for v in y_jp.values()):
        raise ValueError(f"{ctx}: y_jp forbidden in non-JP proof_mode")

    jp_ubs: dict[int, int] = {}
    for w, v in y_jp.items():
        if v < 0:
            raise ValueError(f"{ctx}: negative y_jp[{w}]={v}")
        if v == 0:
            continue
        if w < 0 or w > n or (n - w) % 2 != 0 or 2 * w < d:
            raise ValueError(f"{ctx}: illegal y_jp weight w={w} for (n={n}, d={d})")
        if s_forced is not None and s_forced >= 0 and w < d - s_forced:
            raise ValueError(
                f"{ctx}: illegal y_jp weight w={w} < d-s={d - s_forced} in branch s={s_forced}"
            )
        jp_ubs[w] = _jp_ub_for_branch(n, d, w, s_forced)

    all_fracs: list[Fraction] = [y_tri]
    all_fracs.extend(y_eq.values())
    all_fracs.extend(y_A.values())
    all_fracs.extend(y_jp.values())
    den_lcm = 1
    for fr in all_fracs:
        if fr.denominator != 1:
            den_lcm = _lcm_int(den_lcm, fr.denominator)

    ieq = {r: int(v * den_lcm) for r, v in y_eq.items() if v}
    iA = {r: int(v * den_lcm) for r, v in y_A.items() if v}
    itri = int(y_tri * den_lcm)
    ijp = {w: int(v * den_lcm) for w, v in y_jp.items() if v}
    return ieq, iA, itri, ijp, jp_ubs, den_lcm


def _check_k0_shadow_branch_dual(
    P: tuple[tuple[int, ...], ...],
    n: int,
    d: int,
    parsed: tuple[dict[int, int], dict[int, int], int, dict[int, int], dict[int, int], int],
    *,
    s_forced: int | None,
    ctx: str,
) -> None:
    ieq, iA, itri, ijp, jp_ubs, den_lcm = parsed

    m = n // 2 + 1
    j_s: int | None = None
    if s_forced is None:
        active_js = list(range(m))
    elif s_forced == -1:
        active_js = [j for j in range(m) if 2 * (n - 2 * j) >= d]
    else:
        j_s = (n - s_forced) // 2
        active_js = [j for j in range(m) if j != j_s and (n - 2 * j) >= d - s_forced]

    def col_val(j: int) -> int:
        pj = P[j]
        acc = 0
        for r, iv in ieq.items():
            acc += iv * pj[r]
        for r, iv in iA.items():
            acc -= iv * pj[r]
        w = n - 2 * j
        if s_forced is None and 2 * w < d:
            acc += itri
        if w in ijp:
            acc += ijp[w]
        return acc

    for j in active_js:
        cv = col_val(j)
        if cv < 0:
            raise ValueError(
                f"{ctx}: Farkas column feasibility failed at j={j} (w={n - 2 * j}): "
                f"{Fraction(cv, den_lcm)} < 0"
            )

    pow2n = 1 << n
    rhs_scaled = pow2n * ieq.get(0, 0)
    if s_forced is None:
        rhs_scaled += itri
    elif s_forced >= 0:
        if not (j_s is not None):
            raise ValueError("invalid certificate invariant")
        rhs_scaled -= col_val(j_s)
    for w, iv in ijp.items():
        rhs_scaled += iv * jp_ubs[w]

    if rhs_scaled >= 0:
        raise ValueError(
            f"{ctx}: strict RHS negativity failed: {Fraction(rhs_scaled, den_lcm)} >= 0"
        )


def verify_binary_k0_shadow_coset_farkas(cert: Any) -> dict[str, Any]:
    """Verify exact binary k=0 additive shadow-coset Farkas certificate."""
    if not isinstance(cert, dict):
        raise ValueError("binary_k0_shadow_coset_farkas certificate must be a dict")
    if cert.get("kind") != "binary_k0_shadow_coset_farkas":
        raise ValueError(f"Unexpected kind={cert.get('kind')!r}")
    proof_mode = cert.get("proof_mode")
    if proof_mode in ("triangle", "jp_triangle"):
        if set(cert.keys()) != K0_TRIANGLE_CERT_KEYS:
            raise ValueError(f"Invalid schema for binary_k0_shadow_coset_farkas ({proof_mode})")
    elif proof_mode in ("s_branch", "jp_s_branch"):
        if set(cert.keys()) != K0_SBRANCH_CERT_KEYS:
            raise ValueError(f"Invalid schema for binary_k0_shadow_coset_farkas ({proof_mode})")
    else:
        raise ValueError(f"Unknown proof_mode={proof_mode!r}")

    cid = cert["id"]
    if not isinstance(cid, str) or not CERT_ID_RE.fullmatch(cid):
        raise ValueError(f"Invalid certificate id: {cid!r}")

    q = _require_int(cert["q"], f"{cid}.q")
    n = _require_int(cert["n"], f"{cid}.n")
    k = _require_int(cert["k"], f"{cid}.k")
    d = _require_int(cert["d"], f"{cid}.d")
    if q != 2 or k != 0:
        raise ValueError(f"{cid}: requires q=2, k=0; got q={q}, k={k}")
    if n < 2 or n > MAX_CERT_N:
        raise ValueError(f"{cid}: requires 2 <= n <= MAX_CERT_N={MAX_CERT_N}; got n={n}")
    ds = _quantum_singleton(n, 0)
    if not (2 <= d <= ds):
        raise ValueError(f"{cid}: requires 2<=d<=d_S={ds}; got n={n}, d={d}")
    expected_id = f"w32-k0sh-q2-n{n}-k0-d{d}"
    if cid != expected_id:
        raise ValueError(f"Certificate id {cid!r} disagrees with expected {expected_id!r}")

    allow_jp = proof_mode in ("jp_triangle", "jp_s_branch")

    if proof_mode in ("triangle", "jp_triangle"):
        parsed_tri = _parse_k0_shadow_branch_dual(
            n, d, cert["dual"], s_forced=None, allow_jp=allow_jp, ctx=cid
        )
        P = rains_shadow_basis_p_exact(n)
        _check_k0_shadow_branch_dual(P, n, d, parsed_tri, s_forced=None, ctx=cid)
    else:
        branches = cert["branches"]
        if not isinstance(branches, dict):
            raise ValueError(f"{cid}: branches must be a dict")
        expected_s = [-1] + [
            s for s in range(0, (d + 1) // 2) if 2 * s < d and (n - s) % 2 == 0
        ]
        expected_keys = {str(s) for s in expected_s}
        if set(branches.keys()) != expected_keys:
            raise ValueError(
                f"{cid}: s_branch keys mismatch: got {sorted(branches.keys())}, "
                f"expected {sorted(expected_keys)}"
            )
        parsed_branches = [
            (
                s_val,
                _parse_k0_shadow_branch_dual(
                    n,
                    d,
                    branches[str(s_val)],
                    s_forced=s_val,
                    allow_jp=allow_jp,
                    ctx=f"{cid}.branches[{s_val}]",
                ),
            )
            for s_val in expected_s
        ]
        P = rains_shadow_basis_p_exact(n)
        for s_val, parsed_b in parsed_branches:
            _check_k0_shadow_branch_dual(
                P, n, d, parsed_b, s_forced=s_val, ctx=f"{cid}.branches[{s_val}]"
            )

    return {
        "id": cid,
        "kind": "binary_k0_shadow_coset_farkas",
        "expected_method": f"w32:binary_k0_shadow_coset_farkas:{proof_mode}",
        "q": 2,
        "n": n,
        "k": 0,
        "direction": "upper",
        "value": d - 1,
        "d_excluded": d,
        "family": "additive_stabilizer",
        "mode": "pure",
        "pure": True,
        "pure_to": None,
    }


def _parse_kpos_branch_dual(
    n: int,
    k: int,
    d: int,
    dual: Any,
    *,
    even_only: bool,
    mixed_s0_zero: bool,
    pure: bool,
    allow_shadow_pack: bool,
    allow_jp: bool,
    allow_imp_pack: bool,
    min_degen: int,
    s_branch_val: int | None,
    impure_s_val: int | None,
    ctx: str,
) -> dict[str, Any]:
    """Validate schema, signs, index bounds, and RHS negativity BEFORE building Krawtchouk matrix K."""
    if not isinstance(dual, dict):
        raise ValueError(f"{ctx}: branch dual must be a dict")
    unknown = sorted(set(dual.keys()) - KPOS_DUAL_KEYS)
    if unknown:
        raise ValueError(f"{ctx}: unknown dual keys {unknown}")

    if s_branch_val is not None and impure_s_val is not None:
        raise ValueError(f"{ctx}: cannot set both pure s_branch_val and impure_s_val")

    y_a0 = _parse_exact_rational(dual.get("y_a0", 0), f"{ctx}.y_a0")
    y_sum = _parse_exact_rational(dual.get("y_sum", 0), f"{ctx}.y_sum")
    y_s0_eq = _parse_exact_rational(dual.get("y_s0_eq", 0), f"{ctx}.y_s0_eq")
    y_meq = _parse_index_map(dual.get("y_macwilliams_eq", {}), f"{ctx}.y_macwilliams_eq", n)
    y_mub = _parse_index_map(dual.get("y_macwilliams_ub", {}), f"{ctx}.y_macwilliams_ub", n)
    y_seq = _parse_index_map(dual.get("y_shadow_eq", {}), f"{ctx}.y_shadow_eq", n)
    y_sub = _parse_index_map(dual.get("y_shadow_ub", {}), f"{ctx}.y_shadow_ub", n)
    y_sp = _parse_exact_rational(dual.get("y_shadow_pack_ub", 0), f"{ctx}.y_shadow_pack_ub")
    y_jp = _parse_index_map(dual.get("y_shadow_jp_ub", {}), f"{ctx}.y_shadow_jp_ub", n)
    y_deg = _parse_exact_rational(dual.get("y_degen_ub", 0), f"{ctx}.y_degen_ub")

    # Wave 32 universal impure shadow-packing, ball-packing & impure s-branch duals
    y_ip_sp = _parse_index_map(
        dual.get("y_impure_shadow_pack_ub", {}), f"{ctx}.y_impure_shadow_pack_ub", n
    )
    y_ip_bp = _parse_index_map(
        dual.get("y_impure_shadow_bp_ub", {}), f"{ctx}.y_impure_shadow_bp_ub", n
    )
    y_is_lb = _parse_exact_rational(dual.get("y_impure_s_lb", 0), f"{ctx}.y_impure_s_lb")
    y_isw = _parse_index_map(dual.get("y_impure_sw_ub", {}), f"{ctx}.y_impure_sw_ub", n)
    y_ist = _parse_index_map(dual.get("y_impure_st_ub", {}), f"{ctx}.y_impure_st_ub", n)
    y_isds = _parse_exact_rational(dual.get("y_impure_sds_ub", 0), f"{ctx}.y_impure_sds_ub")

    if (not mixed_s0_zero) and y_s0_eq != 0:
        raise ValueError(f"{ctx}: nonzero y_s0_eq forbidden on non-MIXED branch")
    for j, v in y_meq.items():
        if v != 0 and not (1 <= j < d):
            raise ValueError(f"{ctx}: illegal y_macwilliams_eq[{j}]={v}")
    for j, v in y_mub.items():
        if v < 0:
            raise ValueError(f"{ctx}: negative y_macwilliams_ub[{j}]={v}")
        if v != 0 and not (d <= j <= n):
            raise ValueError(f"{ctx}: illegal y_macwilliams_ub[{j}]={v}")
    for j, v in y_sub.items():
        if v < 0:
            raise ValueError(f"{ctx}: negative y_shadow_ub[{j}]={v}")
    if y_sp < 0:
        raise ValueError(f"{ctx}: negative y_shadow_pack_ub={y_sp}")
    if y_sp > 0 and not (pure and allow_shadow_pack and s_branch_val is None and d >= 3):
        raise ValueError(f"{ctx}: y_shadow_pack_ub forbidden on this branch")
    if y_deg < 0:
        raise ValueError(f"{ctx}: negative y_degen_ub={y_deg}")
    if y_deg > 0 and (pure or min_degen <= 0):
        raise ValueError(f"{ctx}: y_degen_ub forbidden on non-impure branch")

    # Validate y_shadow_eq under pure s_branch vs impure s_branch
    if s_branch_val is None and impure_s_val is None:
        if any(v != 0 for v in y_seq.values()):
            raise ValueError(f"{ctx}: y_shadow_eq forbidden outside s_branch")
    elif s_branch_val is not None:
        if not (pure and mixed_s0_zero):
            raise ValueError(f"{ctx}: pure s_branch requires mixed+pure")
        for j, v in y_seq.items():
            if v == 0:
                continue
            if s_branch_val == -1:
                if not (1 <= j and 2 * j < d):
                    raise ValueError(f"{ctx}: illegal y_shadow_eq[{j}] in pure s=-1 branch")
            else:
                if not (1 <= j < d - s_branch_val):
                    raise ValueError(
                        f"{ctx}: illegal y_shadow_eq[{j}] in pure s={s_branch_val} branch"
                    )
    else:
        if not (impure_s_val is not None):
            raise ValueError("invalid certificate invariant")
        if not ((not pure) and mixed_s0_zero):
            raise ValueError(f"{ctx}: impure s_branch requires mixed+impure")
        for j, v in y_seq.items():
            if v == 0:
                continue
            if impure_s_val == -1:
                if not (1 <= j and 2 * j < d):
                    raise ValueError(f"{ctx}: illegal y_shadow_eq[{j}] in impure s=-1 branch")
            else:
                if not (1 <= j < impure_s_val):
                    raise ValueError(
                        f"{ctx}: illegal y_shadow_eq[{j}] in impure s={impure_s_val} branch "
                        "(only 1 <= j < s are forced zero)"
                    )

    # Pure shadow JP caps
    if (not (pure and allow_jp)) and any(v != 0 for v in y_jp.values()):
        raise ValueError(f"{ctx}: y_shadow_jp_ub forbidden on this branch")
    jp_ubs: dict[int, int] = {}
    for j, v in y_jp.items():
        if v < 0:
            raise ValueError(f"{ctx}: negative y_shadow_jp_ub[{j}]={v}")
        if v == 0:
            continue
        if j < 0 or j > n or 2 * j < d:
            raise ValueError(f"{ctx}: illegal y_shadow_jp_ub[{j}] for (n={n}, d={d})")
        if s_branch_val is not None and s_branch_val >= 1 and j < d - s_branch_val:
            raise ValueError(
                f"{ctx}: illegal y_shadow_jp_ub[{j}] < d-s={d - s_branch_val} in s={s_branch_val}"
            )
        jp_ubs[j] = _jp_ub_for_branch(n, d, j, s_branch_val)

    # Universal impure shadow-packing & ball-packing caps
    if (not (allow_imp_pack and (not pure) and mixed_s0_zero)) and (
        any(v != 0 for v in y_ip_sp.values()) or any(v != 0 for v in y_ip_bp.values())
    ):
        raise ValueError(f"{ctx}: impure shadow-packing/ball-packing forbidden on this branch")
    for j, v in y_ip_sp.items():
        if v < 0:
            raise ValueError(f"{ctx}: negative y_impure_shadow_pack_ub[{j}]={v}")
        if v != 0 and not (1 <= j and 2 * j < d):
            raise ValueError(f"{ctx}: illegal y_impure_shadow_pack_ub[{j}] for d={d}")
    ip_bp_ubs: dict[int, int] = {}
    for w, v in y_ip_bp.items():
        if v < 0:
            raise ValueError(f"{ctx}: negative y_impure_shadow_bp_ub[{w}]={v}")
        if v == 0:
            continue
        if w < 0 or w > n or 2 * w < d:
            raise ValueError(f"{ctx}: illegal y_impure_shadow_bp_ub[{w}] for (n={n}, d={d})")
        ip_bp_ubs[w] = a4_cw_ub_exact(n, d, w)

    # Impure s-branch (1 <= s < d/2) injective-translation & disjoint-support caps
    if y_is_lb < 0:
        raise ValueError(f"{ctx}: negative y_impure_s_lb={y_is_lb}")
    if y_isds < 0:
        raise ValueError(f"{ctx}: negative y_impure_sds_ub={y_isds}")
    for w, v in y_isw.items():
        if v < 0:
            raise ValueError(f"{ctx}: negative y_impure_sw_ub[{w}]={v}")
    for t, v in y_ist.items():
        if v < 0:
            raise ValueError(f"{ctx}: negative y_impure_st_ub[{t}]={v}")

    if impure_s_val is None or impure_s_val < 1:
        if (
            y_is_lb != 0
            or y_isds != 0
            or any(v != 0 for v in y_isw.values())
            or any(v != 0 for v in y_ist.values())
        ):
            raise ValueError(f"{ctx}: impure s>=1 dual fields forbidden outside impure s>=1 branch")
        isds_ub = 0
    else:
        sv = impure_s_val
        for w, v in y_isw.items():
            if v != 0 and not (sv < w < d - sv):
                raise ValueError(
                    f"{ctx}: illegal y_impure_sw_ub[{w}] for impure s={sv}, d={d} "
                    f"(requires {sv} < w < {d - sv})"
                )
        for t, v in y_ist.items():
            if v != 0 and not (sv <= t < d - sv):
                raise ValueError(
                    f"{ctx}: illegal y_impure_st_ub[{t}] for impure s={sv}, d={d} "
                    f"(requires {sv} <= t < {d - sv})"
                )
        if y_isds != 0:
            if d - sv > n - sv or d - 2 * sv < 1:
                raise ValueError(
                    f"{ctx}: illegal y_impure_sds_ub for n={n}, d={d}, s={sv}"
                )
            isds_ub = a4_cw_ub_exact(n - sv, d, d - sv)
        else:
            isds_ub = 0

    # Clear all denominators to exact arbitrary-precision Python ints
    all_fracs: list[Fraction] = [y_a0, y_sum, y_s0_eq, y_sp, y_deg, y_is_lb, y_isds]
    for mp in (y_meq, y_mub, y_seq, y_sub, y_jp, y_ip_sp, y_ip_bp, y_isw, y_ist):
        all_fracs.extend(mp.values())
    den_lcm = 1
    for fr in all_fracs:
        if fr.denominator != 1:
            den_lcm = _lcm_int(den_lcm, fr.denominator)

    ia0 = int(y_a0 * den_lcm)
    isum = int(y_sum * den_lcm)
    is0 = int(y_s0_eq * den_lcm)
    imeq = {j: int(v * den_lcm) for j, v in y_meq.items() if v}
    imub = {j: int(v * den_lcm) for j, v in y_mub.items() if v}
    iseq = {j: int(v * den_lcm) for j, v in y_seq.items() if v}
    isub = {j: int(v * den_lcm) for j, v in y_sub.items() if v}
    isp = int(y_sp * den_lcm)
    ijp = {j: int(v * den_lcm) for j, v in y_jp.items() if v}
    ideg = int(y_deg * den_lcm)
    iip_sp = {j: int(v * den_lcm) for j, v in y_ip_sp.items() if v}
    iip_bp = {w: int(v * den_lcm) for w, v in y_ip_bp.items() if v}
    iis_lb = int(y_is_lb * den_lcm)
    iisw = {w: int(v * den_lcm) for w, v in y_isw.items() if v}
    iist = {t: int(v * den_lcm) for t, v in y_ist.items() if v}
    iisds = int(y_isds * den_lcm)

    q_pow = 1 << (n - k)
    rhs_scaled = ia0 + isum * q_pow
    if s_branch_val is not None and s_branch_val >= 1 and s_branch_val in iseq:
        rhs_scaled += iseq[s_branch_val] * q_pow
    if isp:
        rhs_scaled += isp * q_pow
    for j, iv in ijp.items():
        rhs_scaled += iv * jp_ubs[j] * q_pow
    if ideg:
        rhs_scaled -= ideg * min_degen
    for j, iv in iip_sp.items():
        rhs_scaled += iv * q_pow
    for w, iv in iip_bp.items():
        rhs_scaled += iv * ip_bp_ubs[w] * q_pow
    if iis_lb:
        rhs_scaled -= iis_lb * q_pow
    for t, iv in iist.items():
        rhs_scaled += iv * q_pow
    if iisds:
        rhs_scaled += iisds * isds_ub * q_pow

    if rhs_scaled >= 0:
        raise ValueError(
            f"{ctx}: strict RHS negativity failed: {Fraction(rhs_scaled, den_lcm)} >= 0"
        )

    return {
        "ia0": ia0,
        "isum": isum,
        "is0": is0,
        "imeq": imeq,
        "imub": imub,
        "iseq": iseq,
        "isub": isub,
        "isp": isp,
        "ijp": ijp,
        "ideg": ideg,
        "iip_sp": iip_sp,
        "iip_bp": iip_bp,
        "ip_bp_ubs": ip_bp_ubs,
        "iis_lb": iis_lb,
        "iisw": iisw,
        "iist": iist,
        "iisds": iisds,
        "isds_ub": isds_ub,
        "impure_s_val": impure_s_val,
        "den_lcm": den_lcm,
        "q_pow": q_pow,
        "even_only": even_only,
        "pure": pure,
        "ctx": ctx,
    }


def _check_kpos_branch_dual(
    K: tuple[tuple[int, ...], ...],
    n: int,
    d: int,
    parsed: dict[str, Any],
) -> None:
    ia0 = parsed["ia0"]
    isum = parsed["isum"]
    is0 = parsed["is0"]
    imeq = parsed["imeq"]
    imub = parsed["imub"]
    iseq = parsed["iseq"]
    isub = parsed["isub"]
    isp = parsed["isp"]
    ijp = parsed["ijp"]
    ideg = parsed["ideg"]
    iip_sp = parsed["iip_sp"]
    iip_bp = parsed["iip_bp"]
    ip_bp_ubs = parsed["ip_bp_ubs"]
    iis_lb = parsed["iis_lb"]
    iisw = parsed["iisw"]
    iist = parsed["iist"]
    iisds = parsed["iisds"]
    isds_ub = parsed["isds_ub"]
    impure_s_val = parsed["impure_s_val"]
    den_lcm = parsed["den_lcm"]
    q_pow = parsed["q_pow"]
    even_only = parsed["even_only"]
    pure = parsed["pure"]
    ctx = parsed["ctx"]

    active_r = [0] + [
        r for r in range(1, n + 1)
        if not ((even_only and (r & 1) == 1) or (pure and r < d))
    ]
    j_sp_max = (d - 1) // 2

    for r in active_r:
        r_odd = (r & 1) == 1
        col = (ia0 if r == 0 else 0) + isum
        if is0:
            col += -is0 if r_odd else is0
        for j, iv in imeq.items():
            col += iv * (K[j][r] - (q_pow if r == j else 0))
        for j, iv in imub.items():
            col += iv * ((q_pow if r == j else 0) - K[j][r])
        for j, iv in iseq.items():
            col += iv * ((-K[j][r]) if r_odd else K[j][r])
        for j, iv in isub.items():
            col += iv * (K[j][r] if r_odd else -K[j][r])
        if isp:
            c_sp = 0
            for j in range(j_sp_max + 1):
                c_sp += (-K[j][r]) if r_odd else K[j][r]
            col += isp * c_sp
        for j, iv in ijp.items():
            col += iv * ((-K[j][r]) if r_odd else K[j][r])
        if ideg and 1 <= r < d and not (even_only and r_odd):
            col -= ideg
        for j, iv in iip_sp.items():
            c_ip = 0
            for t in range(1, j + 1):
                c_ip += (-K[t][r]) if r_odd else K[t][r]
            if 1 <= r <= 2 * j:
                c_ip -= q_pow
            col += iv * c_ip
        for w, iv in iip_bp.items():
            c_bp = (-K[w][r]) if r_odd else K[w][r]
            if 1 <= r <= min(d - 1, 2 * w):
                c_bp -= ip_bp_ubs[w] * q_pow
            col += iv * c_bp
        if iis_lb:
            if not (impure_s_val is not None and impure_s_val >= 1):
                raise ValueError("invalid certificate invariant")
            col += iis_lb * (K[impure_s_val][r] if r_odd else -K[impure_s_val][r])
        if impure_s_val is not None and impure_s_val >= 1:
            sv = impure_s_val
            for w, iv in iisw.items():
                c_sw = (-K[w][r]) if r_odd else K[w][r]
                if w - sv <= r <= w + sv:
                    c_sw -= q_pow
                col += iv * c_sw
            for t, iv in iist.items():
                c_st = 0
                for w in range(sv, t + 1):
                    c_st += (-K[w][r]) if r_odd else K[w][r]
                if 1 <= r <= t + sv:
                    c_st -= q_pow
                col += iv * c_st
            if iisds:
                w_ds = d - sv
                c_ds = (-K[w_ds][r]) if r_odd else K[w_ds][r]
                if d - 2 * sv <= r <= d - 1:
                    c_ds -= q_pow
                if 1 <= r <= d - 1:
                    c_ds -= isds_ub * q_pow
                col += iisds * c_ds
        if col < 0:
            raise ValueError(
                f"{ctx}: Farkas column feasibility failed at r={r}: "
                f"{Fraction(col, den_lcm)} < 0"
            )


def verify_binary_even_mixed_split_farkas(cert: Any) -> dict[str, Any]:
    """Verify exact binary k>=1 EVEN/MIXED parity (+ pure/impure shadow-packing & s-branch) Farkas cert."""
    if not isinstance(cert, dict) or set(cert.keys()) != KPOS_CERT_KEYS:
        raise ValueError("Invalid schema for binary_even_mixed_split_farkas certificate")
    if cert["kind"] != "binary_even_mixed_split_farkas":
        raise ValueError(f"Unexpected kind={cert['kind']!r}")
    cid = cert["id"]
    if not isinstance(cid, str) or not CERT_ID_RE.fullmatch(cid):
        raise ValueError(f"Invalid certificate id: {cid!r}")

    q = _require_int(cert["q"], f"{cid}.q")
    n = _require_int(cert["n"], f"{cid}.n")
    k = _require_int(cert["k"], f"{cid}.k")
    d = _require_int(cert["d"], f"{cid}.d")
    if q != 2 or not (1 <= k < n):
        raise ValueError(f"{cid}: requires q=2 and 1<=k<n; got q={q}, n={n}, k={k}")
    if n > MAX_CERT_N:
        raise ValueError(f"{cid}: requires n <= MAX_CERT_N={MAX_CERT_N}; got n={n}")
    ds = _quantum_singleton(n, k)
    if not (2 <= d <= ds):
        raise ValueError(f"{cid}: requires 2<=d<=d_S={ds}; got d={d}")
    expected_id = f"w32-kpos-q2-n{n}-k{k}-d{d}"
    if cid != expected_id:
        raise ValueError(f"Certificate id {cid!r} disagrees with expected {expected_id!r}")

    split_mode = cert["split_mode"]
    if not isinstance(split_mode, str) or split_mode not in KPOS_SPLIT_MODES:
        raise ValueError(f"{cid}: unknown split_mode={split_mode!r}")
    even_part, mp_part, mi_part, exp_keys = KPOS_SPLIT_MODES[split_mode]

    branches = cert["branches"]
    if not isinstance(branches, dict):
        raise ValueError(f"{cid}: branches must be a dict")
    if set(branches.keys()) != exp_keys:
        raise ValueError(
            f"{cid}: branches keys mismatch for {split_mode}: "
            f"got {sorted(branches.keys())}, expected {sorted(exp_keys)}"
        )

    parsed_list: list[dict[str, Any]] = []

    # 1. EVEN branch(es)
    if even_part == "even":
        parsed_list.append(
            _parse_kpos_branch_dual(
                n, k, d, branches["even"],
                even_only=True, mixed_s0_zero=False, pure=False,
                allow_shadow_pack=False, allow_jp=False, allow_imp_pack=False,
                min_degen=0, s_branch_val=None, impure_s_val=None,
                ctx=f"{cid}.branches[even]",
            )
        )
    else:
        parsed_list.append(
            _parse_kpos_branch_dual(
                n, k, d, branches["even_pure"],
                even_only=True, mixed_s0_zero=False, pure=True,
                allow_shadow_pack=True, allow_jp=True, allow_imp_pack=False,
                min_degen=0, s_branch_val=None, impure_s_val=None,
                ctx=f"{cid}.branches[even_pure]",
            )
        )
        parsed_list.append(
            _parse_kpos_branch_dual(
                n, k, d, branches["even_impure"],
                even_only=True, mixed_s0_zero=False, pure=False,
                allow_shadow_pack=False, allow_jp=False, allow_imp_pack=False,
                min_degen=1, s_branch_val=None, impure_s_val=None,
                ctx=f"{cid}.branches[even_impure]",
            )
        )

    # 2. MIXED branch(es)
    if mp_part == "combined":
        parsed_list.append(
            _parse_kpos_branch_dual(
                n, k, d, branches["mixed"],
                even_only=False, mixed_s0_zero=True, pure=False,
                allow_shadow_pack=False, allow_jp=False, allow_imp_pack=False,
                min_degen=0, s_branch_val=None, impure_s_val=None,
                ctx=f"{cid}.branches[mixed]",
            )
        )
    else:
        exp_s = [-1] + [s for s in range(1, (d + 1) // 2) if 2 * s < d]
        exp_s_keys = {str(s) for s in exp_s}

        # 2a. MIXED_PURE
        if mp_part in ("mp_sp", "mp_jp"):
            parsed_list.append(
                _parse_kpos_branch_dual(
                    n, k, d, branches["mixed_pure"],
                    even_only=False, mixed_s0_zero=True, pure=True,
                    allow_shadow_pack=True, allow_jp=(mp_part == "mp_jp"), allow_imp_pack=False,
                    min_degen=0, s_branch_val=None, impure_s_val=None,
                    ctx=f"{cid}.branches[mixed_pure]",
                )
            )
        else:
            sb_map = branches["mixed_pure_sbranch"]
            if not isinstance(sb_map, dict):
                raise ValueError(f"{cid}: mixed_pure_sbranch must be a dict")
            if set(sb_map.keys()) != exp_s_keys:
                raise ValueError(
                    f"{cid}: mixed_pure_sbranch keys mismatch: "
                    f"got {sorted(sb_map.keys())}, expected {sorted(exp_s_keys)}"
                )
            for s_val in exp_s:
                parsed_list.append(
                    _parse_kpos_branch_dual(
                        n, k, d, sb_map[str(s_val)],
                        even_only=False, mixed_s0_zero=True, pure=True,
                        allow_shadow_pack=False, allow_jp=True, allow_imp_pack=False,
                        min_degen=0, s_branch_val=s_val, impure_s_val=None,
                        ctx=f"{cid}.branches[mixed_pure_sbranch][{s_val}]",
                    )
                )

        # 2b. MIXED_IMPURE
        if mi_part in ("mi_plain", "mi_ip"):
            parsed_list.append(
                _parse_kpos_branch_dual(
                    n, k, d, branches["mixed_impure"],
                    even_only=False, mixed_s0_zero=True, pure=False,
                    allow_shadow_pack=False, allow_jp=False, allow_imp_pack=(mi_part == "mi_ip"),
                    min_degen=1, s_branch_val=None, impure_s_val=None,
                    ctx=f"{cid}.branches[mixed_impure]",
                )
            )
        else:
            isb_map = branches["mixed_impure_sbranch"]
            if not isinstance(isb_map, dict):
                raise ValueError(f"{cid}: mixed_impure_sbranch must be a dict")
            if set(isb_map.keys()) != exp_s_keys:
                raise ValueError(
                    f"{cid}: mixed_impure_sbranch keys mismatch: "
                    f"got {sorted(isb_map.keys())}, expected {sorted(exp_s_keys)}"
                )
            for s_val in exp_s:
                parsed_list.append(
                    _parse_kpos_branch_dual(
                        n, k, d, isb_map[str(s_val)],
                        even_only=False, mixed_s0_zero=True, pure=False,
                        allow_shadow_pack=False, allow_jp=False, allow_imp_pack=True,
                        min_degen=1, s_branch_val=None, impure_s_val=s_val,
                        ctx=f"{cid}.branches[mixed_impure_sbranch][{s_val}]",
                    )
                )

    K = krawtchouk_q2_exact(n)
    for parsed in parsed_list:
        _check_kpos_branch_dual(K, n, d, parsed)

    return {
        "id": cid,
        "kind": "binary_even_mixed_split_farkas",
        "expected_method": f"w32:binary_even_mixed_split_farkas:{split_mode}",
        "q": 2,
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
    if kind == "binary_k0_shadow_coset_farkas":
        return verify_binary_k0_shadow_coset_farkas(cert)
    if kind == "binary_even_mixed_split_farkas":
        return verify_binary_even_mixed_split_farkas(cert)
    raise ValueError(f"Unsupported Wave 32 binary-shadow certificate kind: {kind!r}")
