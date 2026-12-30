"""Exact upper certificate verification for w31 binary shadow upper."""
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
    }
)
KPOS_SPLIT_BRANCH_KEYS: dict[str, frozenset[str]] = {
    "two_branch_parity": frozenset({"even", "mixed"}),
    "even__mixed_sp": frozenset({"even", "mixed_pure", "mixed_impure"}),
    "even__mixed_jp": frozenset({"even", "mixed_pure", "mixed_impure"}),
    "even__mixed_sbranch": frozenset({"even", "mixed_impure", "mixed_pure_sbranch"}),
    "even_split__mixed": frozenset({"even_pure", "even_impure", "mixed"}),
    "even_split__mixed_sp": frozenset({"even_pure", "even_impure", "mixed_pure", "mixed_impure"}),
    "even_split__mixed_jp": frozenset({"even_pure", "even_impure", "mixed_pure", "mixed_impure"}),
    "even_split__mixed_sbranch": frozenset(
        {"even_pure", "even_impure", "mixed_impure", "mixed_pure_sbranch"}
    ),
}
EXACT_RATIONAL_RE = re.compile(r"^[+-]?[0-9]+(?:/[+-]?[0-9]+)?$")
EXACT_INT_KEY_RE = re.compile(r"^[0-9]+$")
CERT_ID_RE = re.compile(r"^w31-(?:k0sh|kpos)-q2-n([0-9]+)-k([0-9]+)-d([0-9]+)$")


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
    """Exact discrete Cauchy-Schwarz / convex-Jensen Plotkin feasibility test for A_4(n, d, w) >= M.

    Because f(M, m0) = m0^2 + g(M - m0) is strictly convex in integer m0, the global minimum of
    sum_{i=1}^n sum_{P=0}^3 m_{i,P}^2 subject to sum_i m_{i,0} = M(n - w) is attained when m_{i,0}
    takes only values q0 and q0 + 1 where M(n - w) = n*q0 + rem0. Any code of size >= M contains a
    subcode of size M, so failure at M unconditionally proves A_4(n, d, w) <= M - 1.
    """
    if M <= 1:
        return True
    q0, rem0 = divmod(M * (n - w), n)
    min_ss = (n - rem0) * _f_coord_4ary(M, q0) + rem0 * _f_coord_4ary(M, q0 + 1)
    return M * (M - 1) * d <= n * M * M - min_ss


@functools.lru_cache(maxsize=None)
def a4_cw_ub_exact(n: int, d: int, w: int) -> int:
    """100% exact pure-integer universal upper bound on 4-ary constant-weight codes A_4(n, d, w).

    Combines four elementary, self-contained pure-integer bounds valid for ANY 4-ary code
    of length n, constant Hamming weight w, and minimum pairwise Hamming distance >= d:
      1. 2*w < d  =>  <= 1 (triangle inequality);  2*w == d  =>  <= n // w (disjoint supports).
      2. Continuous + discrete-convex Plotkin bound (exact integer Cauchy-Schwarz).
      3. Nonzero-coordinate Johnson recursion: w * A_4(n, d, w) <= 3*n * A_4(n - 1, d, w - 1).
      4. Zero-coordinate Johnson recursion: (n - w) * A_4(n, d, w) <= n * A_4(n - 1, d, w).
    """
    if w < 0 or w > n or d < 1:
        return 0
    if w == 0 or 2 * w < d:
        return 1
    if 2 * w == d:
        return n // w
    best = math.comb(n, w) * (3**w)
    den = 3 * n * d - 6 * n * w + 4 * w * w
    if den > 0:
        p_ub = (3 * n * d) // den
        while p_ub > 1 and not _int_plotkin_4ary_feasible(n, d, w, p_ub):
            p_ub -= 1
        if p_ub < best:
            best = p_ub
    j1 = (3 * n * a4_cw_ub_exact(n - 1, d, w - 1)) // w
    if j1 < best:
        best = j1
    if w < n:
        j0 = (n * a4_cw_ub_exact(n - 1, d, w)) // (n - w)
        if j0 < best:
            best = j0
    if best <= 10000:
        while best > 1 and not _int_plotkin_4ary_feasible(n, d, w, best):
            best -= 1
    return best


def _jp_ub_for_branch(n: int, d: int, w: int, s_forced: int | None) -> int:
    """Universal 4-ary constant-weight shadow cap S_w <= A_4^{UB}(n_eff, d, w).

    When a branch pins a unique weight-s element v_0 in Sh(S) with 1 <= s < d/2, any v in Sh(S)
    of weight w = d - s satisfies d <= wt(v + v_0) <= (d - s) + s - |supp(v) cap supp(v_0)|,
    forcing supp(v) cap supp(v_0) = empty, so S_{d - s} <= A_4^{UB}(n - s, d, d - s).
    """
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

    # Clear all denominators to exact arbitrary-precision Python ints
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
        # Note y_jp is strictly forbidden on 2*w < d, so col_val(j_s) has only y_eq and y_A terms.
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
    expected_id = f"w31-k0sh-q2-n{n}-k0-d{d}"
    if cid != expected_id:
        raise ValueError(f"Certificate id {cid!r} disagrees with expected {expected_id!r}")

    allow_jp = proof_mode in ("jp_triangle", "jp_s_branch")

    # Validate all dual schemas, signs, indices, and exact rationals BEFORE building matrix P.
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
        "expected_method": f"w31:binary_k0_shadow_coset_farkas:{proof_mode}",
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
    min_degen: int,
    s_branch_val: int | None,
    ctx: str,
) -> dict[str, Any]:
    """Validate schema, signs, index bounds, and RHS negativity BEFORE building Krawtchouk matrix K."""
    if not isinstance(dual, dict):
        raise ValueError(f"{ctx}: branch dual must be a dict")
    unknown = sorted(set(dual.keys()) - KPOS_DUAL_KEYS)
    if unknown:
        raise ValueError(f"{ctx}: unknown dual keys {unknown}")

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

    if s_branch_val is None:
        if any(v != 0 for v in y_seq.values()):
            raise ValueError(f"{ctx}: y_shadow_eq forbidden outside s_branch")
    else:
        if not (pure and mixed_s0_zero):
            raise ValueError(f"{ctx}: s_branch requires mixed+pure")
        for j, v in y_seq.items():
            if v == 0:
                continue
            if s_branch_val == -1:
                if not (1 <= j and 2 * j < d):
                    raise ValueError(f"{ctx}: illegal y_shadow_eq[{j}] in s=-1 branch")
            else:
                if not (1 <= j < d - s_branch_val):
                    raise ValueError(
                        f"{ctx}: illegal y_shadow_eq[{j}] in s={s_branch_val} branch"
                    )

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

    # Clear all denominators to exact arbitrary-precision Python ints
    all_fracs: list[Fraction] = [y_a0, y_sum, y_s0_eq, y_sp, y_deg]
    for mp in (y_meq, y_mub, y_seq, y_sub, y_jp):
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
        col = (ia0 if r == 0 else 0) + isum
        if is0:
            col += -is0 if (r & 1) else is0
        for j, iv in imeq.items():
            col += iv * (K[j][r] - (q_pow if r == j else 0))
        for j, iv in imub.items():
            col += iv * ((q_pow if r == j else 0) - K[j][r])
        for j, iv in iseq.items():
            col += iv * ((-K[j][r]) if (r & 1) else K[j][r])
        for j, iv in isub.items():
            col += iv * (K[j][r] if (r & 1) else -K[j][r])
        if isp:
            c_sp = 0
            for j in range(j_sp_max + 1):
                c_sp += (-K[j][r]) if (r & 1) else K[j][r]
            col += isp * c_sp
        for j, iv in ijp.items():
            col += iv * ((-K[j][r]) if (r & 1) else K[j][r])
        if ideg and 1 <= r < d and not (even_only and (r & 1) == 1):
            col -= ideg
        if col < 0:
            raise ValueError(
                f"{ctx}: Farkas column feasibility failed at r={r}: "
                f"{Fraction(col, den_lcm)} < 0"
            )


def verify_binary_even_mixed_split_farkas(cert: Any) -> dict[str, Any]:
    """Verify exact binary k>=1 EVEN/MIXED parity (+ optional PURE/IMPURE & shadow-packing) Farkas cert."""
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
    expected_id = f"w31-kpos-q2-n{n}-k{k}-d{d}"
    if cid != expected_id:
        raise ValueError(f"Certificate id {cid!r} disagrees with expected {expected_id!r}")

    split_mode = cert["split_mode"]
    if not isinstance(split_mode, str) or split_mode not in KPOS_SPLIT_BRANCH_KEYS:
        raise ValueError(f"{cid}: unknown split_mode={split_mode!r}")
    branches = cert["branches"]
    if not isinstance(branches, dict):
        raise ValueError(f"{cid}: branches must be a dict")
    exp_keys = KPOS_SPLIT_BRANCH_KEYS[split_mode]
    if set(branches.keys()) != exp_keys:
        raise ValueError(
            f"{cid}: branches keys mismatch for {split_mode}: "
            f"got {sorted(branches.keys())}, expected {sorted(exp_keys)}"
        )

    allow_jp_mode = split_mode.endswith("_jp") or split_mode.endswith("_sbranch")

    # Validate ALL branch schemas, signs, indices, and RHS negativity BEFORE building matrix K.
    parsed_list: list[dict[str, Any]] = []

    if "even" in branches:
        parsed_list.append(
            _parse_kpos_branch_dual(
                n, k, d, branches["even"],
                even_only=True, mixed_s0_zero=False, pure=False,
                allow_shadow_pack=False, allow_jp=False, min_degen=0, s_branch_val=None,
                ctx=f"{cid}.branches[even]",
            )
        )
    else:
        parsed_list.append(
            _parse_kpos_branch_dual(
                n, k, d, branches["even_pure"],
                even_only=True, mixed_s0_zero=False, pure=True,
                allow_shadow_pack=True, allow_jp=allow_jp_mode, min_degen=0, s_branch_val=None,
                ctx=f"{cid}.branches[even_pure]",
            )
        )
        parsed_list.append(
            _parse_kpos_branch_dual(
                n, k, d, branches["even_impure"],
                even_only=True, mixed_s0_zero=False, pure=False,
                allow_shadow_pack=False, allow_jp=False, min_degen=1, s_branch_val=None,
                ctx=f"{cid}.branches[even_impure]",
            )
        )

    if "mixed" in branches:
        parsed_list.append(
            _parse_kpos_branch_dual(
                n, k, d, branches["mixed"],
                even_only=False, mixed_s0_zero=True, pure=False,
                allow_shadow_pack=False, allow_jp=False, min_degen=0, s_branch_val=None,
                ctx=f"{cid}.branches[mixed]",
            )
        )
    else:
        parsed_list.append(
            _parse_kpos_branch_dual(
                n, k, d, branches["mixed_impure"],
                even_only=False, mixed_s0_zero=True, pure=False,
                allow_shadow_pack=False, allow_jp=False, min_degen=1, s_branch_val=None,
                ctx=f"{cid}.branches[mixed_impure]",
            )
        )
        if "mixed_pure" in branches:
            parsed_list.append(
                _parse_kpos_branch_dual(
                    n, k, d, branches["mixed_pure"],
                    even_only=False, mixed_s0_zero=True, pure=True,
                    allow_shadow_pack=True, allow_jp=allow_jp_mode, min_degen=0, s_branch_val=None,
                    ctx=f"{cid}.branches[mixed_pure]",
                )
            )
        else:
            sb_map = branches["mixed_pure_sbranch"]
            if not isinstance(sb_map, dict):
                raise ValueError(f"{cid}: mixed_pure_sbranch must be a dict")
            exp_s = [-1] + [s for s in range(1, (d + 1) // 2) if 2 * s < d]
            exp_s_keys = {str(s) for s in exp_s}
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
                        allow_shadow_pack=False, allow_jp=True, min_degen=0, s_branch_val=s_val,
                        ctx=f"{cid}.branches[mixed_pure_sbranch][{s_val}]",
                    )
                )

    K = krawtchouk_q2_exact(n)
    for parsed in parsed_list:
        _check_kpos_branch_dual(K, n, d, parsed)

    return {
        "id": cid,
        "kind": "binary_even_mixed_split_farkas",
        "expected_method": f"w31:binary_even_mixed_split_farkas:{split_mode}",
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
    raise ValueError(f"Unsupported Wave 31 binary-shadow certificate kind: {kind!r}")
