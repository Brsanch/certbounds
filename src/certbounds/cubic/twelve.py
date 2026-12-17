"""Forty exact contradictions and the remaining finite cases at (25,13)."""

from itertools import product
from math import comb

from .common import pair_cap, shortening
from .duals import Column, require

# Required lower bound on e for the cases left by the product cuts.
_PRODUCT = {(0, 3): 5440, (2, 3): 5440, (2, 4): 5440, (1, 2): 5904, (1, 3): 5984}
_EXCEPTION = (("small", 3584, 11008), ("large", 3328, 12544))


def length25(c: Column) -> None:
    """All rows are scaled by 4096. Each call refutes its extra hypotheses."""
    a, b, z = c.a, c.b, c.a[0]
    bad = sum(a[j] for j in range(2, 26, 2) if j not in (16, 18, 20, 22))
    c.check("degenerate", positive={"short": c.low - z})
    c.check("even", equal={"short": c.low, "all_even": sum(a[1::2])}, positive={"bad": bad - z})
    even = c.u[0] if c.i % 2 == 0 else 0
    odd = c.u[0] - even
    e, o, y = even * b[1], odd * b[1], odd * (b[1] + b[2])
    for mode in range(3):
        c1, c2 = int(mode == 1), int(mode == 2)
        fixed = dict(short=c.low, mix=c.c[0], one=c.c[1] - c1 * z, two=c.c[2] - c2 * z)
        pack = dict(packing=(25 - 25 * c1 - 2 * c2) * z - c.c[3])
        c.check(f"bias/{mode}", equal=fixed, positive=dict(pack, small=1023 * z - odd))
        c.check(
            f"boundary/{mode}",
            equal=dict(fixed, level=odd - 1024 * z),
            positive=dict(pack, bad=bad - z) if c1 else pack,
        )

        for t in range(6):
            name = f"product/{mode}/{t}"
            m = 1024 >> t
            eq = dict(fixed, level=odd - (1024 + m) * z)
            cap = dict(pack, E1=6144 * z - e)
            if t:
                h = min(75, pair_cap(2 * t + 2))
                cap["O1"] = o + (h * m + 1024 - 2 * m + 1024 * c1) * z
                cap["O12"] = (
                    y + ((2 ** (2 * t + 1) - 2) * m + 1024 - m + (c1 + c2) * (1024 + m)) * z
                )
            minimum = _PRODUCT.get((mode, t))
            if minimum is None:
                c.check(name, equal=eq, positive=cap)
            else:
                c.check(
                    name + "/E", equal=eq, positive=dict(cap, small=(768 if c1 else 640) * z - even)
                )
                c.check(name + "/e", equal=eq, positive=dict(cap, small=(minimum - 1) * z - e))

        eq = dict(fixed, level=odd - 1152 * z)
        cap = dict(pack, O12=y + (14 * 384 + 49 * 128 + (c1 + c2) * 1152) * z)
        if mode == 0:
            c.check("exception/0", equal=eq, positive=cap)
            continue
        c.check(f"exception/{mode}/max", equal=eq, positive=dict(cap, big=even - 1152 * z))
        if mode == 1:
            c.check("exception/1/min", equal=eq, positive=dict(cap, small=768 * z - even))
            c.check(
                "exception/1/e",
                equal=dict(eq, ev=even - 896 * z),
                positive=dict(cap, small=6143 * z - e),
            )
        else:
            for tag, lo, ly in _EXCEPTION:
                hyp = 768 * z - even if tag == "small" else even - 896 * z
                name = "exception/2/" + tag
                c.check(name + "/o", equal=eq, positive=dict(cap, H=hyp, big=o + (lo - 1) * z))
                c.check(name + "/y", equal=eq, positive=dict(cap, H=hyp, big=y + (ly - 1) * z))


def _products() -> list:
    def cap(a: int) -> int:
        # The residual distance argument sharpens dimension six.
        return 9 if a == 2 else min(75, pair_cap(2 * a + 2))

    require(all(cap(a) <= 3 * (1 << a) for a in range(6)), "slice packing")
    require(comb(23, 2) > 255 - 3 and pair_cap(8) == 23, "three reserved sums")
    trials = []
    for (mode, t), minimum in _PRODUCT.items():
        for a in range(6):
            for b in range(a, 6):
                if not b - a <= t <= b + a:
                    continue
                x, y = 1024 >> a, 1024 >> b
                if x + y <= (768 if mode == 1 else 640):
                    continue
                upper = cap(a) * x + cap(b) * y
                if a == 0:
                    # Three positive singles on the affine slice force mode 1.
                    # At t=3 a full site, or its three reserved pair sums,
                    # removes at least one of the 23 possible contributions.
                    if mode != 1:
                        upper = 2 * x + cap(b) * y
                    elif t == 3:
                        upper = 3 * x + 22 * y
                if a == b == 1:
                    require(mode == 1 and t == 2 and cap(1) == 6, "two four-spaces")
                    upper = 11 * x
                require(upper < minimum, "product first moment")
                trials.append((mode, t, a, b, upper))
    return trials


def _spectra() -> list:
    # Walsh transform on two independent three-bit blocks. The mixed
    # quadratic has been reduced to its first r paired positions.
    spectra = []
    for r in range(4):
        mask = (1 << r) - 1
        spectrum = []
        for s, t in product(range(8), repeat=2):
            total = 0
            for u, v in product(range(8), repeat=2):
                bit = (u == 0) + (v == 0) + (u & v & mask).bit_count()
                bit += (s & u).bit_count() + (t & v).bit_count()
                total += (-1) ** bit
            w = abs(32 * total)
            if 768 < w < 1152:
                require((r, s, t, w) == (1, 1, 1, 896), "exceptional bias")
            if r == 1 and (s, t) != (1, 1):
                require((w in (384, 640)) == ((s == 0) != (t == 0)), "shifted spaces")
                require(w in (128, 384, 640), "exceptional spectrum")
            spectrum.append(w)
        spectra.append(spectrum)
    require(spectra[1].count(640) == 2 and spectra[1].count(896) == 1, "exceptional counts")
    return spectra


def finish() -> list:
    # Residual dimension bounds and the length-eight sphere count.
    require(5 + 3 + 2 > 9 and 6 + 3 + 2 + 1 + 1 + 1 > 13, "residual bounds")
    require((1 << 5) * 9 > 1 << 8, "residual balls")
    spectra = _spectra()
    require(pair_cap(4) == 6 and comb(6, 2) == 15, "full four-space")
    require(896 + 3 * 640 + 8 * 384 + 128 < 6144, "exceptional first moment")
    crosses = []
    for a, b in product(range(pair_cap(3) + 1), repeat=2):
        cap_o, cap_y = 128 * (13 + 2 * (a + b)), 12800 - 128 * a * b
        for _, lo, ly in _EXCEPTION:
            require(cap_o < lo or cap_y < ly, "exceptional cross sums")
        crosses.append((cap_o, cap_y))
    return [shortening(), _products(), spectra, crosses]
