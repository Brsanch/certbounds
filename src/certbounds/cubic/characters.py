"""Coefficient targets, including the hypotheses allowed at each stage."""

from fractions import Fraction as F

from .duals import Column, multipliers, require
from .twelve import length25


def _n25k11(c: Column) -> None:
    size = c.size
    a, b, u, v = c.a, c.b, c.u, c.v
    even = {"even": sum(a[1::2])}
    mixed = {"C0": c.c[0]}
    g, h = u[0] + v[0], u[1] - v[1]
    pack = {"pack": 8 * (a[0] - c.c[1] - c.c[2]) - c.c[3]}
    test = c.check
    test("even/L", -c.low, -1, equal=even)
    test("mixed/L", -c.low, -1, equal=mixed)
    test("even/G0", u[0], 5 * size // 8, equal=even)
    test("even/-G0", -u[0], -size, equal=even)
    test("even/-G1", -u[1], size, equal=even | {"level": u[0] - 3 * size // 4 * a[0]})
    test("mixed/G0", g, 9 * size // 16, equal=mixed)
    for tag, level in (("4", size), ("3", 3 * size // 4)):
        test(
            "mixed/-H1_" + tag,
            -h,
            3 * size,
            positive=pack,
            equal=mixed | {"level": g - level * a[0]},
        )
    fixed = mixed | {"level": g - 5 * size // 8 * a[0]}
    test("mixed/G1", g * b[1], size // 8, equal=fixed)
    test("mixed/-G1", -g * b[1], -size // 4, equal=fixed)


def _n26k12(c: Column) -> None:
    i = c.i
    # In the even case a degree-five polynomial forces the weight support.
    poly = (i - 16) * (i - 18) * (i - 20) * (i - 22) * (26 - i)
    coeff = (3294720, 817920, 304128, 66432, 14592, 1920)
    require(poly * c.size == sum(x * c.b[j] for j, x in enumerate(coeff)), "even polynomial")
    if i % 2 == 0:
        slack = poly - (coeff[i] if i < 6 else 0)
        require(slack >= 0 and (slack == 0) == (i in (0, 16, 18, 20, 22, 26)), "support")

    mixed = {"C0": c.c[0]}
    pack = {"pack": 8 * (c.a[0] - c.c[1] - c.c[2]) - c.c[3]}
    w = c.size * ((i // 2) % 2)
    c.check("L", -c.low, -1, equal=mixed)
    c.check("-W", -w, -3837, equal=mixed, positive=pack)
    c.check("first", c.v[1] - 4 * w - F(25728, 17) * c.c[1], 15616, equal=mixed, strict=False)
    c.check(
        "second", c.v[1] - F(68 * w + 37504 * c.c[1], 5), -F(58624, 5), equal=mixed, strict=False
    )


def _n26k14(c: Column) -> None:
    c.check("L", -c.low, -1)
    c.check("-V0", -c.v[0], 2144, strict=False)
    c.check("U1", c.u[1], F(32448, 5), strict=False)
    c.check("special", c.u[1], 10880, equal={"level": c.v[0] + 2304 * c.a[0]}, strict=False)


def _n26k9(c: Column) -> None:
    size = c.size
    mixed = {"C0": c.c[0]}
    c.check("C0", -c.c[0], -1)
    c.check("L", -c.low, -2, equal=mixed)
    c.check("J", -sum(c.a[1:6]), -1, equal=mixed)
    # Projection parity now excludes the last possible short check.
    shadow = c.a[0] - sum(c.c[1:4])
    pack = {"shadow": shadow, "pack": 19 * shadow + 17 * c.c[3] - c.c[4]}
    c.check("A7", -c.a[7], -3, equal=mixed)
    c.check("A11", -c.a[11], -27, equal=mixed)
    c.check("G0", c.v[0] - c.u[0], F(47 * size, 100), equal=mixed, positive=pack)
    c.check("-G3", c.u[3] - c.v[3], 40 * size, equal=mixed, positive=pack)


def _n27k10(c: Column) -> None:
    size = c.size
    even = {"even": sum(c.a[1::2])}
    mixed = {"C0": c.c[0]}
    c.check("even/L", -c.low, -4, equal=even)
    for j, cap in ((2, 0), (4, 1), (8, 9), (12, 120)):
        c.check(f"even/A{j}", -c.a[j], -cap - 1, equal=even)
    c.check("even/U0", c.u[0], F(414 * size, 1000), equal=even)
    c.check(
        "even/U0four", c.u[0], F(55 * size, 100), equal=even, positive={"A4pos": c.a[4] - c.a[0]}
    )
    c.check("even/-U3", -c.u[3], 35 * size, equal=even)
    c.check("mixed/L", -c.low, -1, equal=mixed)
    c.check("mixed/G0", c.u[0] + c.v[0], F(59 * size, 100), equal=mixed)
    c.check("mixed/-G3", -c.u[3] - c.v[3], 36 * size, equal=mixed)


def _n28k11(c: Column) -> None:
    c.check("L", -c.low, -1)
    c.check("-U3", -c.u[3], 3542016, strict=False)
    # Includes the zero syndrome. No packing assumption at weight four.
    c.check("U0", c.u[0], 72448, strict=False, positive={"pack": c.a[0] - sum(c.c[:4])})


CASES = {
    (25, 11, 6): (_n25k11, 10),
    (25, 13, 5): (length25, 40),
    (26, 9, 7): (_n26k9, 7),
    (26, 12, 6): (_n26k12, 4),
    (26, 14, 5): (_n26k14, 4),
    (27, 10, 7): (_n27k10, 11),
    (28, 11, 7): (_n28k11, 3),
}


def replay(n: int, k: int, d: int, raw: bytes) -> tuple[dict, list[dict]]:
    check, count = CASES[n, k, d]
    data = multipliers(raw)
    require(len(data) == count, "case count")
    columns = []
    for i in range(n + 1):
        column = Column(n, k, d, i, data)
        check(column)
        require(column.residuals.keys() == data.keys(), "case coverage")
        columns.append(column.residuals)
    return data, columns
