"""Finite spread pairing obstruction."""
from __future__ import annotations

from typing import Any, Callable


def _is_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _fail_result(
    kind: str | None,
    stage: str,
    message: str,
    *,
    checks_passed: list[str] | None = None,
    detail: dict[str, Any] | None = None,
) -> dict[str, Any]:
    return {
        "ok": False,
        "kind": kind,
        "category": "certificate",
        "checks_passed": list(checks_passed or []),
        "derived": None,
        "failure": {
            "stage": stage,
            "message": message,
            "detail": detail if detail is not None else {},
        },
    }


def verify_odd_spread_pairing(cert: dict[str, Any]) -> dict[str, Any]:
    """Exclude the Singleton endpoint by pairing planes, including degeneracy.

    Write t=d-1 and s(A)=dim S_A for stabilizers supported inside A. If
    n-k=2t then correctability gives s(A)=s(A^c) for every t-set A.
    For a partition A,B,C of sizes t,t,k, the two nonnegative slacks
    s(A)-s(B)-s(C) and s(B)-s(A)-s(C) add to -2s(C). Thus s(C)=0.
    With k>=t, any t sites have full check rank 2t. This argument uses
    prime alphabets so an additive stabilizer is field-linear.

    Quotient by t-3 site planes. Any three remaining planes are independent.
    A vector outside their union pairs each plane with a unique other one
    when the quotient by that plane is a full spread. An odd set cannot
    be partitioned into pairs.
    """
    kind = "odd_spread_pairing"
    numbers = ("q", "n", "k", "d", "removed", "planes", "plane_nonzero",
               "quotient_nonzero", "outside_nonzero")
    if (set(cert) != {"kind", "pure", *numbers} or cert["kind"] != kind
            or cert["pure"] is not False or not all(_is_int(cert[x]) for x in numbers)):
        return _fail_result(kind, "schema", "Expected an unconditional integer pairing certificate")
    q, n, k, d = (cert[x] for x in ("q", "n", "k", "d"))
    t = d-1
    # All odd primes for which q^2+2 fits in the 60-site range.
    if q not in (3, 5, 7) or not 3 <= t <= k < n <= 60 or n-k != 2*t:
        return _fail_result(kind, "partition", "Need an odd prime and a valid (t,t,k) partition")
    removed = t-3
    dimension = n-k-2*removed
    planes = n-removed
    plane_size = q**2-1
    quotient_size = q**(dimension-2)-1
    outside = q**dimension-1-planes*plane_size
    if (cert["removed"], cert["planes"], cert["plane_nonzero"],
            cert["quotient_nonzero"], cert["outside_nonzero"]) != (
            removed, planes, plane_size, quotient_size, outside):
        return _fail_result(kind, "counts", "Incorrect projected dimensions or vector counts")
    if dimension != 6 or outside <= 0 or (planes-1)*plane_size != quotient_size or planes%2 != 1:
        return _fail_result(kind, "pairing", "No full spread with an odd number of original planes")
    return {"ok": True, "kind": kind, "category": "certificate", "failure": None,
            "checks_passed": ["complementary_ranks", "purity", "outside_vector",
                              "full_quotient_spread", "odd_involution"],
            "derived": {"q": q, "n": n, "k": k, "d_excluded": d, "d_hi_proved": t,
                        "pure": False, "universal_upper": True, "mode": "degenerate",
                        "direction": "upper", "value": t, "family": "additive_stabilizer"}}
