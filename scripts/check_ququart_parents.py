#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay alternative constructions from two local codetables_url snapshots."""

from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from scripts.certify_cut_ranks import certificate, verify_cut_rank

# Pin the matrix entries in row order, X then Z, one byte per GF(4) symbol.
DIGESTS = {
    47: "9cc3eda4f3502ef3415b19d1ad5d21bd9c7cce45e63530a0378d09809d3f93b7",
    50: "fc6b7a555401b63da43921abf21e40c11caa005967d4d5bcd65dda8abfe2ebd9",
}
# The weights use polynomial-basis digits in GF(4), unlike GF(16) in certify_arcs.
WORDS = {
    (47, 27): "2300000000200013000130200120001012001020020000030103221333030010",
    (47, 29): "0100000000003003000101103122002110210302200302130100220022100003",
    (47, 30): "0102000000020100000001303303002331310311030000220103102101110001",
    (50, 25): "0000000310023020020100000020100000103000310001130300210101022013",
}
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def parse(path, k):
    text = path.read_text().split("stabilizer matrix:")[-1]
    symbols = {"0": 0, "1": 1, "a": 2, "a^2": 3}
    rows = [tuple([symbols[c] for c in block.split()] for block in pair)
            for pair in re.findall(r"\[([ a012\^]+)\|([ a012\^]+)\]", text)]
    raw = bytes(x for row in rows for block in row for x in block)
    if (len(rows) != 2*(64-k) or any(len(b) != 64 for row in rows for b in row)
            or sha256(raw).hexdigest() != DIGESTS[k]):
        raise ValueError(f"unexpected matrix for k={k}")
    return rows


def replay(path, k):
    parent = parse(path, k)
    for (key, n), word in WORDS.items():
        if key != k:
            continue
        d = 7 if k == 47 else 6
        weights = list(map(int, word))
        rows = [dict(x=[a for a, w in zip(x, weights, strict=True) if w],
                     z=[MUL[b][w] for b, w in zip(z, weights, strict=True) if w])
                for x, z in parent]
        tab = dict(linearity="fp_additive", generators=rows)
        cert = certificate(4, n, n-64+k, d, tab)
        errors = verify_cut_rank(cert, str(path))
        if errors:
            raise ValueError([e.format() for e in errors])
        print(f"Checked [[{n},{n-64+k},>={d}]]_4 from k={k}")


if __name__ == "__main__":
    for k, path in zip((47, 50), sys.argv[1:], strict=True):
        replay(Path(path), k)
