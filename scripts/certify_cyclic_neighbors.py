#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Rebuild the cyclic and symplectic-neighbor witnesses after certify_short_codes.py."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds.propagation_backfill import apply_derived_lower_bounds, compute_derived_lower_bounds
from scripts.certify_cut_ranks import install
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-11T22:15:00Z"

# q, n, k, d and the two halves of the first row of the cyclic tableau.
CYCLIC = (
    (2, 14, 2, 5, "10100000000000", "10111100000111"),
    (3, 13, 3, 5, "2201000000000", "0220111200212"),
    (3, 13, 6, 4, "1100101000000", "2010122222021"),
    (3, 14, 2, 6, "20100000000000", "00002110002210"),
    (3, 16, 6, 5, "2010001000000000", "1102002012202200"),
    (4, 15, 3, 6, "210100000000000", "210201110002310"),
)

# X then Z for each row. The transvections need not preserve any shift.
NEIGHBORS = (
    (3, 14, 3, 5, (
        "1102220211201101010101021012",
        "1111022101021202102111121121",
        "1120210112221001022221000022",
        "1202002112120121111022100221",
        "0101201001221212020202012100",
        "1222102100021210020212102110",
        "0010220111002202221212020120",
        "1012120001101100122111121211",
        "2200100212220101110100200211",
        "1100100202102022111212012110",
        "2002102202201021022110000001",
    )),
    (4, 14, 4, 5, (
        "2331030110120123312313230233",
        "1013120113211011131113133102",
        "1012231310001100331132311021",
        "0221221300001111330110222111",
        "3331013020003033110100202312",
        "3013222232000311110332333001",
        "3110120332010112233121120200",
        "1001200102101003320100303213",
        "3303130323222313300103133230",
        "3330031023223213033100002330",
    )),
)


def seeds():
    for q, n, k, d, x, z in CYCLIC:
        rows = [{"x": list(map(int, x[-i:] + x[:-i])), "z": list(map(int, z[-i:] + z[:-i]))}
                for i in range(n - k)]
        yield q, n, k, d, {"linearity": "fq_linear", "generators": rows}
    for q, n, k, d, words in NEIGHBORS:
        rows = [{"x": list(map(int, word[:n])), "z": list(map(int, word[n:]))} for word in words]
        yield q, n, k, d, {"linearity": "fq_linear", "generators": rows}


def main() -> None:
    witnesses = list(seeds())
    count = install(witnesses[:len(CYCLIC)], STAMP, source_label="Cyclic linear stabilizer")
    count += install(witnesses[len(CYCLIC):], STAMP, source_label="Symplectic neighbor of a linear stabilizer")
    steps = compute_derived_lower_bounds(ROOT)
    apply_derived_lower_bounds(ROOT, steps, verified_at=STAMP)
    sync = sync_literature_claims(ROOT)
    print(f"{count} seeds, {len(steps)} derived, {len(sync['changed_files'])} claims")


if __name__ == "__main__":
    main()
