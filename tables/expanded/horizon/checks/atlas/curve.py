"""Finite curve arithmetic."""
from __future__ import annotations

from typing import Any, Sequence


def _is_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_int(val):
        raise ValueError(f"{name} must be an int (not bool), got {val!r}")
    return val


def _norm_coeffs(coeffs_2: Sequence[int], F2: Any) -> tuple[int, int, int, int, int]:
    if not isinstance(coeffs_2, Sequence) or isinstance(coeffs_2, (str, bytes)) or len(coeffs_2) != 5:
        raise ValueError(f"coeffs_2 must have length 5, got {coeffs_2!r}")
    out: list[int] = []
    for idx, val in enumerate(coeffs_2):
        v = _require_int(val, f"coeffs_2[{idx}]")
        if not (0 <= v < F2.q):
            raise ValueError(f"coeffs_2[{idx}]={v} out of range [0, {F2.q})")
        out.append(v)
    return out[0], out[1], out[2], out[3], out[4]


def _norm_pt(P: Any, F2: Any) -> tuple[int, int] | None:
    if P is None:
        return None
    if not isinstance(P, (tuple, list)) or len(P) != 2:
        raise ValueError(f"Point must be None or [x, y], got {P!r}")
    x = _require_int(P[0], "point.x")
    y = _require_int(P[1], "point.y")
    if not (0 <= x < F2.q and 0 <= y < F2.q):
        raise ValueError(f"Point coordinates out of range [0, {F2.q}): {(x, y)}")
    return (x, y)


def ec_neg(
    P: tuple[int, int] | Sequence[int] | None,
    coeffs_2: Sequence[int],
    F2: Any,
) -> tuple[int, int] | None:
    """Negate a Weierstrass point over F_{q^2}."""
    a1, _a2, a3, _a4, _a6 = _norm_coeffs(coeffs_2, F2)
    pt = _norm_pt(P, F2)
    if pt is None:
        return None
    x1, y1 = pt
    return (x1, F2.sub_tbl[F2.neg_tbl[y1]][F2.add_tbl[F2.mul_tbl[a1][x1]][a3]])


def ec_add(
    P: tuple[int, int] | Sequence[int] | None,
    Q: tuple[int, int] | Sequence[int] | None,
    coeffs_2: Sequence[int],
    F2: Any,
) -> tuple[int, int] | None:
    """Add two Weierstrass points over F_{q^2}."""
    a1, a2, a3, a4, _a6 = _norm_coeffs(coeffs_2, F2)
    p1 = _norm_pt(P, F2)
    p2 = _norm_pt(Q, F2)
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    add_t, sub_t, mul_t, inv_t = F2.add_tbl, F2.sub_tbl, F2.mul_tbl, F2.inv_tbl
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if add_t[add_t[y1][y2]][add_t[mul_t[a1][x1]][a3]] == 0:
            return None
        den = add_t[add_t[y1][y1]][add_t[mul_t[a1][x1]][a3]]
        xx = mul_t[x1][x1]
        num = sub_t[
            add_t[
                add_t[add_t[add_t[xx][xx]][xx]][
                    add_t[mul_t[a2][x1]][mul_t[a2][x1]]
                ]
            ][a4]
        ][mul_t[a1][y1]]
        lam = mul_t[num][inv_t[den]]
    else:
        lam = mul_t[sub_t[y2][y1]][inv_t[sub_t[x2][x1]]]
    x3 = sub_t[sub_t[add_t[mul_t[lam][lam]][mul_t[a1][lam]]][a2]][add_t[x1][x2]]
    y3 = sub_t[sub_t[mul_t[lam][sub_t[x1][x3]]][y1]][add_t[mul_t[a1][x3]][a3]]
    return (x3, y3)


def ec_mul(
    k: int,
    P: tuple[int, int] | Sequence[int] | None,
    coeffs_2: Sequence[int],
    F2: Any,
) -> tuple[int, int] | None:
    """Scalar multiply a Weierstrass point over F_{q^2}."""
    k_val = _require_int(k, "k")
    coeffs = _norm_coeffs(coeffs_2, F2)
    pt = _norm_pt(P, F2)
    if k_val == 0 or pt is None:
        return None
    if k_val < 0:
        pt = ec_neg(pt, coeffs, F2)
        k_val = -k_val
    res: tuple[int, int] | None = None
    acc: tuple[int, int] | None = pt
    m_val = k_val
    while m_val > 0:
        if m_val & 1:
            res = ec_add(res, acc, coeffs, F2)
        m_val >>= 1
        if m_val:
            acc = ec_add(acc, acc, coeffs, F2)
    return res
