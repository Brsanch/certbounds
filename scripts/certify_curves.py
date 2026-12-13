#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Regenerate ququart curve and ternary quadric stabilizers."""

from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds.propagation_backfill import apply_derived_lower_bounds, compute_derived_lower_bounds
from scripts import certify_cut_ranks
from scripts.certify_frobenius import binary_tableau, extend, local_bases, mul
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-13T15:28:00Z"
# Keys are (distance, support size). Hex digits are GF(16) multipliers in
# lexicographic affine point order followed by infinity. Omit zero entries.
ELLIPTIC = {
    (5, 20): "602d942256046b04b779300b3",
    (5, 21): "42233002b539ee9704d099274",
    (5, 22): "b0d769d29505703935e375e29",
    (5, 23): "4e25b5d995beebe70d6604e57",
    (5, 24): "26b5956e32b294593dd0b9244",
    (5, 25): "533e794be32d499977377d926",
    (6, 20): "09ed90473330e5465e6400659",
    (6, 21): "9b23b3920b02032b3933d5670",
    (6, 22): "dd446600dd225555662266220",
    (6, 23): "ee65edbb9bd6657ed4030b9b9",
    (6, 24): "d759debe46749592d2b33b09e",
    (6, 25): "775dd324473d9e75eb33b4b9b",
    (7, 21): "22ee22ee2200dd33dd332200e",
    (7, 23): "09966553399ee225566bb443",
}
DOUBLE_COVER = {
    (8, 30): "004b94462bbd375e67d3e2655de972930",
    (7, 25): "d02db2b072072303d3b77d3bdb7320000",
    (7, 26): "022064644646466420462064206446200",
    (7, 27): "434bdb4e043b23b6e2990927b052e0200",
    (7, 28): "244bd776324e4b73bb0b0e63729792000",
    (7, 29): "e0d290392245470e073334e2b35475252",
    (7, 30): "5e60d324649364d7ddd533b3e26295400",
    (6, 26): "e7d7760e636e07246e4790e00b0e33092",
    (6, 27): "2726304b69060b4b07670d069777bd635",
    (6, 28): "0ebb02327bd7462b53b4db02433505095",
    (6, 29): "456bd9e994bed4b5605536e2573300d0b",
    (6, 30): "059d5ee5e669d3d5904346945d440bb97",
}


def power(x, e):
    z = 1
    for _ in range(e):
        z = mul(z, x)
    return z


def trace(x):
    return x ^ power(x, 2) ^ power(x, 4) ^ power(x, 8)


def mask(c):
    # Trace dual to the polynomial basis. The form acts on binary row labels.
    return sum(trace(mul(c, mul(u ^ v, mul(u, v)))) << j
               for j, (u, v) in enumerate(combinations([9, 4, 2, 1], 2)))


def evaluation(d, n, genus):
    special = genus == 1 and (d, n) == (7, 23)
    extra = genus == 2 and (d == 8 or (d == 7 and n != 25))
    m = d + 2 * genus - 2 - int(extra)
    poles = [k for k in range(m + 1) if k % 2 == 0 or k >= 2 * genus + 1]
    for x in range(16):
        for y in range(16):
            if special:
                valid = mul(y, y) ^ mul(x, y) == power(x, 3) ^ 6
            elif genus == 1:
                valid = mul(y, y) ^ y == power(x, 3) ^ 8
            else:
                valid = mul(y, y) ^ y == power(x, 5)
            if not valid:
                continue
            p = [power(x, k // 2) if k % 2 == 0 else mul(y, power(x, k // 2 - genus))
                 for k in poles]
            if extra:
                # Extra simple pole at P=(0,0). At its conjugate (y+1)/x vanishes.
                if x == y == 0:
                    p = [0] * len(p) + [1]
                else:
                    p.append(mul(y ^ 1, power(x, 14)))
            yield p
    yield [int(k == m) for k in poles] + [0] * int(extra)


def ququart():
    bases = local_bases()
    for genus, table in [(1, ELLIPTIC), (2, DOUBLE_COVER)]:
        for (d, n), weights in table.items():
            pairs = [(p, int(c, 16)) for p, c in zip(evaluation(d, n, genus), weights, strict=True)
                     if c != "0"]
            r = d + genus - 1
            if len(pairs) != n or any(len(p) != r for p, _ in pairs):
                raise ValueError("wrong evaluation size")
            for i in range(r):
                for j in range(r):
                    s = 0
                    for p, c in pairs:
                        s ^= mul(c, mul(p[i], mul(p[j], p[j])))
                    if s:
                        raise ValueError("Frobenius moment failed")
            rows = binary_tableau([p for p, _ in pairs], [mask(c) for _, c in pairs], bases)
            k = n - 2 * r
            yield 4, n, k, d, dict(linearity="fp_additive", generators=rows)
            # Explicit additive subcodes. A stronger code at k-1 takes priority.
            low = {
                5: {21: 10, 22: 11, 23: 12, 24: 13, 25: 14},
                6: {20: 7, 21: 8, 22: 7, 23: 10, 24: 7, 25: 10,
                    26: 11, 27: 12, 28: 13, 29: 14, 30: 15},
                7: {21: 6, 23: 6, 25: 6, 26: 9, 27: 10, 28: 11, 29: 12, 30: 13},
            }.get(d, {}).get(n, k)
            while k > low:
                rows = extend(extend(rows))
                k -= 1
                yield 4, n, k, d, dict(linearity="fp_additive", generators=rows)


# GF(9) elements a + b*i are encoded by a + 3b with i^2 = -1.
POINTS = "880022827325505508424767783835121030616031412437657602214572201462661623"
SIGNS = {
    20: "211001210001001112210210020001001102",
    21: "022101200011021110210100221002201100",
    22: "100220102010101202212020000112202111",
    23: "001100122211102012102022110011012002",
    24: "102122021121201100012111020120002022",
    25: "120002221001112210012201001211021112",
    26: "012122210012021221122022201001101011",
    27: "210112111210121000100221202122021211",
    28: "010211110020020212112101121222212221",
    29: "002021212112112111011222210221012101",
    30: "221102201012111111220021122111121201",
}


def product9(x, y):
    a, b = x % 3, x // 3
    c, e = y % 3, y // 3
    return (a*c - b*e) % 3 + 3 * ((a*e + b*c) % 3)


def ternary():
    for n, weights in SIGNS.items():
        rows = [dict(x=[], z=[]) for _ in range(8)]
        for x, y, w in zip(map(int, POINTS[::2]), map(int, POINTS[1::2]), map(int, weights), strict=True):
            if not w:
                continue
            a, b = product9(x, x), product9(4, product9(y, y))
            z = (a + b) % 3 + 3 * ((a // 3 + b // 3) % 3)
            for j, h in enumerate((1, x, y, z)):
                for i, t in enumerate((h, product9(3, h))):
                    rows[2*j+i]["x"].append(t % 3)
                    rows[2*j+i]["z"].append(w * (t // 3) % 3)
        yield 3, n, n - 8, 4, dict(linearity="fq_linear", generators=rows)


def main():
    seeds = list(ternary()) + list(ququart())
    count = certify_cut_ranks.install(seeds, STAMP, source_label="Weighted finite-field evaluation")
    derived = compute_derived_lower_bounds(ROOT, q_values={3, 4})
    apply_derived_lower_bounds(ROOT, derived, verified_at=STAMP)
    sync = sync_literature_claims(ROOT)
    print(f"{count} direct, {len(derived)} derived, {len(sync['changed_files'])} claims")


if __name__ == "__main__":
    main()
