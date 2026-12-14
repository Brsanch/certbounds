#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Cross-check three published matrices without changing the registry.

Pass one or more original HTML files. With --fetch, read all three public
pages. The digest pins the row-major entries (one byte per trit, X then Z)
so a change to page formatting alone does not invalidate the comparison.
"""

import argparse
import hashlib
from itertools import combinations
from pathlib import Path
import re
import sys
from urllib.request import urlopen

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from certbounds.stabilizer import rref_fp  # noqa: E402

# These are cross-checks of matrices, never evidence of a paper's authorship.
URL = "https://www.codetables.de/QECC.php?q=9&n={}&k={}"
PINNED = {
    (18, 8): "08912fdaee127eb17b477682a5d8177763eb4f92c7fdb27b62b7e14c165fafef",
    (22, 11): "aaa40410249a349ac6125880f7021fdb8b24a6a81e7e0797c815364ffee00758",
    (23, 12): "26a72f83a9cccfc53de574788298a32be4c5d15f1ebdc0711162adc125e1598a",
}


def parse(page: str) -> tuple[int, int, list[list[int]]]:
    match = re.search(r"Construction of a \[\[(\d+),(\d+),5\]\] quantum code:", page)
    if not match or "GF(3^2)" not in page or page.count("stabilizer matrix:") != 1:
        raise ValueError("Missing ternary distance-five construction")
    n, k = map(int, match.groups())
    if (n, k) not in PINNED:
        raise ValueError("Unknown matrix")
    block = page.split("stabilizer matrix:")[-1].split("</PRE>")[0]
    rows = []
    for line in block.splitlines():
        if not line.strip().startswith("["):
            continue
        pair = re.fullmatch(r"\[([012 ]+)\|([012 ]+)\]", line.strip())
        if not pair or any(len(half.split()) != n for half in pair.groups()):
            raise ValueError("Invalid X|Z row")
        rows.append([int(v) for half in pair.groups() for v in half.split()])
    digest = hashlib.sha256(bytes(v for row in rows for v in row)).hexdigest()
    if digest != PINNED[n, k]:
        raise ValueError(f"Unrecognized matrix for ({n},{k})")
    return n, k, rows


def check(n: int, k: int, rows: list[list[int]]) -> int:
    if len(rows) != n - k or len(rref_fp(rows, 3)[1]) != n - k:
        raise ValueError("Wrong stabilizer rank")
    for x, y in combinations(rows, 2):
        if sum(x[i] * y[i + n] - x[i + n] * y[i] for i in range(n)) % 3:
            raise ValueError("Noncommuting rows")
    # The syndrome map swaps X and Z with one sign change. This preserves
    # rank on each support. Every smaller support lies in a four-set.
    cols = list(zip(*rows))
    count = 0
    for support in combinations(range(n), 4):
        four = [cols[j] for i in support for j in (i, i + n)]
        if len(rref_fp(four, 3)[1]) != 8:
            raise ValueError(f"Dependent columns on {support}")
        count += 1
    return count


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", type=Path)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    if args.fetch == bool(args.files):
        parser.error("supply local files or --fetch")
    for source in PINNED if args.fetch else args.files:
        if args.fetch:
            with urlopen(URL.format(*source), timeout=30) as response:
                page = response.read().decode("ascii", errors="replace")
        else:
            page = source.read_text(encoding="ascii", errors="replace")
        n, k, rows = parse(page)
        if args.fetch and source != (n, k):
            raise ValueError("Wrong construction page")
        count = check(n, k, rows)
        print(f"q3-n{n}-k{k} rank {n-k}, commuting, {count} full-rank four-sets, pure d >= 5")


if __name__ == "__main__":
    main()
