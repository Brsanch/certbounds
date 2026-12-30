"""Finite-field and structural checks for six atlas witnesses."""
from __future__ import annotations

from typing import Any
from .hz_antipodal import verify_hz_antipodal_witness, verify_hz_shortened
from .math_utils import is_prime, prime_power_factors, quantum_singleton
from .fields import get_field, rank_fp


def _is_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_int(val):
        raise ValueError(f"{name} must be an int (not bool), got {val!r}")
    return val


def _intrinsic_theorem_flags_for_name(thm: str, q: int) -> tuple[bool, bool] | None:
    """Return intrinsic ``(is_pure, fq_linear)`` for a closed-form theorem name."""
    if not _is_int(q) or q < 2:
        return None
    prime_q = is_prime(q)
    if thm in ("S4_trace_quotient_lagrange", "S4_trace_quotient_norm_coset_save"):
        return True, prime_q
    if thm in ("trivial", "S4_css_d2", "S4_graph_d2", "S4_css_grs"):
        return True, True
    return None


def _validate_closed_form_theorem(
    thm: str,
    q: int,
    p: int,
    m: int,
    n: int,
    k: int,
    d: int,
    lo_mode: str | None = None,
    lo_fam: str | None = None,
    *,
    check_mode_fam: bool = True,
) -> str | None:
    """Return an error string if a closed-form theorem parameter tuple is invalid, else None."""
    if thm == "trivial":
        if not (
            (k in (n, n - 1) or (q == 2 and n % 2 == 1 and k == n - 2))
            and d == 1
            and n >= 1
            and k >= 0
            and (not check_mode_fam or lo_mode == "pure")
        ):
            return f"(trivial): invalid (n={n}, k={k}, d={d}, mode={lo_mode})"
    elif thm == "S4_css_d2":
        if not (
            d == 2
            and k == n - 2
            and n >= 2
            and k >= 0
            and (q > 2 or n % 2 == 0)
            and (not check_mode_fam or (lo_mode == "pure" and lo_fam == "css"))
        ):
            return f"(S4_css_d2): invalid (q={q}, n={n}, k={k}, d={d}, mode={lo_mode}, fam={lo_fam})"
    elif thm == "S4_graph_d2":
        if not (
            d == 2
            and k == 0
            and n >= 2
            and (not check_mode_fam or (lo_mode == "pure" and lo_fam == "graph_state"))
        ):
            return f"(S4_graph_d2): invalid (q={q}, n={n}, k={k}, d={d}, mode={lo_mode}, fam={lo_fam})"
    elif thm == "S4_css_grs":
        t = d - 1
        if not (
            t >= 1
            and k == n - 2 * t
            and k >= 0
            and 2 * t <= n <= q
            and (not check_mode_fam or (lo_mode == "pure" and lo_fam == "css"))
        ):
            return f"(S4_css_grs): invalid (q={q}, n={n}, k={k}, d={d}, mode={lo_mode}, fam={lo_fam})"
    elif thm == "S4_trace_quotient_lagrange":
        r0 = d - 1
        deg_K = 2 * m + 1
        K_size = p**deg_K
        n_min = (p + 1) * (r0 - 1) + 2
        h = (deg_K * r0 + m - 1) // m
        if not (
            r0 >= 2
            and max(n_min, h) <= n <= K_size
            and k == n - h
            and k >= 0
            and (not check_mode_fam or lo_mode == "pure")
        ):
            return f"(S4_trace_quotient_lagrange): invalid (q={q}, n={n}, k={k}, d={d}, n_min={n_min}, h={h}, K={K_size})"
    elif thm == "S4_trace_quotient_norm_coset_save":
        deg_K = 2 * m + 1
        M_p1 = 2**deg_K + 1
        L = n // 2
        t_val = (L - 1) // 3
        r0 = 2 * t_val + 1
        h_sav = (deg_K * r0 + m - 2) // m
        if not (
            p == 2
            and n % 2 == 0
            and 3 <= L < M_p1
            and M_p1 % L == 0
            and r0 >= 2
            and h_sav <= n
            and k == n - h_sav
            and d == r0 + 1
            and (not check_mode_fam or lo_mode == "pure")
        ):
            return f"(S4_trace_quotient_norm_coset_save): invalid (q={q}, n={n}, k={k}, d={d})"
    else:
        return f"unknown closed_form_theorem method {thm!r}"
    return None


def validate(witnesses):
    errors = []
    # Caches keyed by (p, m) for symplectic rank B_c and Hermitian norm roots
    rank_tbl_cache: dict[tuple[int, int], list[int]] = {}
    norm_root_cache: dict[tuple[int, int], dict[int, int]] = {}
    frob_diff_cache: dict[tuple[int, int], list[list[int]]] = {}

    def site_rank(p: int, m: int, c_val: int) -> int:
        key = (p, m)
        F2 = get_field(p, 2 * m)
        if key not in frob_diff_cache:
            two_m = 2 * m
            basis = [p**j for j in range(two_m)]
            xp = [F2.frob_tbl[x] for x in basis]
            diff = [
                [
                    F2.sub_tbl[F2.mul_tbl[basis[i]][xp[j]]][
                        F2.mul_tbl[xp[i]][basis[j]]
                    ]
                    for j in range(two_m)
                ]
                for i in range(two_m)
            ]
            frob_diff_cache[key] = diff
            rank_tbl_cache[key] = [-1] * F2.q
        rt = rank_tbl_cache[key]
        if rt[c_val] < 0:
            diff = frob_diff_cache[key]
            two_m = 2 * m
            mat = [
                [F2.trace_tbl[F2.mul_tbl[c_val][diff[i][j]]] % p for j in range(two_m)]
                for i in range(two_m)
            ]
            rt[c_val] = rank_fp(mat, p)
        return rt[c_val]

    def norm_roots(p: int, m: int) -> dict[int, int]:
        key = (p, m)
        if key not in norm_root_cache:
            F2 = get_field(p, 2 * m)
            nm: dict[int, int] = {}
            for v in range(1, F2.q):
                val = F2.mul_tbl[v][F2.conj(v)]
                if val not in nm:
                    nm[val] = v
            norm_root_cache[key] = nm
        return norm_root_cache[key]

    verified_info: dict[str, dict[str, Any]] = {}
    for wid, w in sorted(witnesses.items()):
        if not isinstance(w, dict):
            errors.append(f"witness {wid}: entry must be a dict")
            continue
        kind = w.get("kind")
        try:
            p = _require_int(w["p"], "p")
            m = _require_int(w["m"], "m")
            if not is_prime(p) or m < 1:
                raise ValueError(f"invalid prime power (p={p}, m={m})")
            q = p**m
        except Exception as exc:
            errors.append(f"witness {wid}: bad header ({exc})")
            continue

        if kind in ("frob_pfaffian_r1", "frob_hybrid_r1"):
            try:
                n = _require_int(w["n"], "n")
                t = _require_int(w["t"], "t")
                S = w["S"]
                c_vec = w["c"]
                F2 = get_field(p, 2 * m)
                Q = F2.q
                if m < 2:
                    raise ValueError(f"composite m >= 2 required, got m={m}")
                if t < 1 or n < 1:
                    raise ValueError(f"invalid (n={n}, t={t})")
                if not isinstance(S, list) or not isinstance(c_vec, list):
                    raise ValueError("S and c must be lists")
                if len(S) != n or len(c_vec) != n:
                    raise ValueError(f"length mismatch len(S)={len(S)} len(c)={len(c_vec)} n={n}")
                if any(not (_is_int(x) and 0 <= x <= Q) for x in S):
                    raise ValueError("S contains out-of-range point")
                if len(set(S)) != n:
                    raise ValueError("S contains duplicate points")
                if any(not (_is_int(ci) and 1 <= ci < Q) for ci in c_vec):
                    raise ValueError("c contains zero or out-of-range multiplier")

                full_rk = 2 * m
                if kind == "frob_pfaffian_r1":
                    k = n - 2 * t
                    if k < 0:
                        raise ValueError(f"frob_pfaffian_r1 requires k = n - 2t >= 0, got {k}")
                    for i, ci in enumerate(c_vec):
                        rk = site_rank(p, m, ci)
                        if rk != full_rk:
                            raise ValueError(f"site {i} rank={rk} != {full_rk}")
                    is_pure = True
                else:
                    k = n - 2 * t - 1
                    if k < 1:
                        raise ValueError(f"frob_hybrid_r1 strictly requires k = n - 2t - 1 >= 1, got {k}")
                    defect_sum = 0
                    for i, ci in enumerate(c_vec):
                        rk = site_rank(p, m, ci)
                        if rk < 2 or rk > full_rk or rk % 2 != 0:
                            raise ValueError(f"site {i} invalid rank={rk} (must be even in [2, {full_rk}])")
                        defect_sum += (full_rk - rk) // 2
                    if defect_sum != m:
                        raise ValueError(f"half-rank defect sum={defect_sum} != m={m}")
                    is_pure = False

                d = t + 1
                exps = sorted({a + p * b for a in range(t) for b in range(t)})
                inf_exp = (p + 1) * (t - 1)
                add_t, mul_t = F2.add_tbl, F2.mul_tbl
                for mom in exps:
                    acc = 0
                    for x, ci in zip(S, c_vec):
                        if x == Q:
                            pw = 1 if mom == inf_exp else 0
                        else:
                            pw = F2.pow(x, mom)
                        acc = add_t[acc][mul_t[ci][pw]]
                    if acc != 0:
                        raise ValueError(f"moment {mom} != 0 (got {acc})")

                info_entry = {
                    "kind": kind, "q": q, "n": n, "k": k, "d": d,
                    "is_pure": is_pure, "fq_linear": False,
                }
                verified_info[wid] = info_entry
            except Exception as exc:
                errors.append(f"witness {wid} ({kind}): {exc}")

        elif kind == "closed_form_theorem":
            try:
                wq = _require_int(w["q"], "q")
                n = _require_int(w["n"], "n")
                k = _require_int(w["k"], "k")
                d = _require_int(w["d"], "d")
                thm = str(w["theorem"])
                if wq != q:
                    raise ValueError(f"q={wq} != p^m={q}")
                err_thm = _validate_closed_form_theorem(thm, q, p, m, n, k, d, check_mode_fam=False)
                if err_thm is not None:
                    raise ValueError(err_thm)
                flags = _intrinsic_theorem_flags_for_name(thm, q)
                if flags is None:
                    raise ValueError(f"unknown theorem flags for {thm!r}")
                is_pure_thm, is_fq_thm = flags
                info_entry = {
                    "kind": kind, "q": q, "n": n, "k": k, "d": d,
                    "is_pure": is_pure_thm, "fq_linear": is_fq_thm,
                }
                verified_info[wid] = info_entry
            except Exception as exc:
                errors.append(f"witness {wid} ({kind}): {exc}")

        elif kind in ("hz_antipodal", "hz_shortened"):
            try:
                check = verify_hz_shortened if kind == "hz_shortened" else verify_hz_antipodal_witness
                wres = check(w, get_field=get_field)
                if not wres.get("ok"):
                    fail = wres.get("failure") or {}
                    raise ValueError(f"{fail.get('stage')}: {fail.get('message')}")
                der = wres["derived"]
                info_entry = {
                    "kind": kind,
                    "q": der["q"],
                    "n": der["n"],
                    "k": der["k"],
                    "d": der["d"],
                    "is_pure": bool(der["is_pure"]),
                    "fq_linear": bool(der["fq_linear"]),
                }
                verified_info[wid] = info_entry
            except Exception as exc:
                errors.append(f"witness {wid} ({kind}): {exc}")

        else:
            errors.append(f"witness {wid}: unknown kind {kind!r}")


    if errors or set(verified_info) != set(witnesses):
        raise ValueError(errors[:12] or "incomplete seed verification")
    for wid, result in verified_info.items():
        for name, derived in result.items():
            advertised = witnesses[wid].get(name, derived)
            if type(advertised) is not type(derived) or advertised != derived:
                raise ValueError(f"{wid}: metadata mismatch in {name}")
    return verified_info
