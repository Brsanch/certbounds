#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay scalar punctures and binary changes from a local codetables_url snapshot."""

from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from scripts.certify_binary_quotients import tableau
from scripts.certify_cut_ranks import certificate, verify_cut_rank
from scripts.check_ququart_parents import MUL

DIGEST = "1a1385fc772b2962840a40405d717121fdd1b2b81f2d704470200710de880dfe"
SCALARS = (
    "3332121223121133313233",
    "13213113232323221122333223",
    "3132123322312311131333322231",
    "311322312333221322312131212311",
)
BINARY = (
    (18, 23, 44, 13, 12, 27, 63, 19, 27, 54, 22, 63, 33, 26, 18, 50, 41, 19, 58, 12, 12),
    (63, 28, 23, 14, 53, 63, 57, 18, 26, 18, 60, 19, 15, 43, 54, 60, 44, 44, 49, 37, 53, 29, 46),
    (18, 14, 54, 35, 53, 44, 33, 33, 19, 50, 60, 27, 12, 18, 23, 15, 44, 60, 46, 54, 37, 33, 50, 53, 27),
    (57, 23, 28, 53, 37, 14, 35, 18, 12, 18, 28, 18, 14, 22, 26, 23, 39, 28, 29, 18, 50, 27, 14, 44, 22, 39, 22),
    (60, 33, 53, 57, 37, 53, 13, 35, 28, 22, 49, 54, 19, 44, 19, 60, 43, 22, 54, 53, 15, 41, 18, 39, 54, 50, 23, 23, 27),
)


def parse(path):
    text = path.read_text().split("stabilizer matrix:")[-1]
    symbols = {"0": 0, "1": 1, "a": 2, "a^2": 3}
    rows = [tuple([symbols[c] for c in block.split()] for block in pair)
            for pair in re.findall(r"\[([ a012\^]+)\|([ a012\^]+)\]", text)]
    raw = bytes(x for row in rows for block in row for x in block)
    if (len(rows) != 14 or any(len(b) != 32 for row in rows for b in row)
            or sha256(raw).hexdigest() != DIGEST):
        raise ValueError("unexpected parent matrix")
    return rows


def check_even(blocks):
    """Solve for every scalar puncture, using two bits per site."""
    def entry(v, w, a):
        z = MUL[v & 3][w >> 2] ^ MUL[v >> 2][w & 3]
        return MUL[z][a] >> 1  # binary trace

    basis = {}
    kernel = []
    for i, block in enumerate(blocks):
        for b in (0, 1):
            col = sum(entry(v, w, 1 << b) << j for j, (v, w) in enumerate(combinations(block, 2)))
            dep = 1 << (2*i+b)
            while col:
                p = col.bit_length()
                if p not in basis:
                    basis[p] = col, dep
                    break
                v, w = basis[p]
                col ^= v
                dep ^= w
            else:
                kernel.append(dep)

    def odd(v):
        return ((v | (v >> 1)) & 0x5555555555555555).bit_count() % 2

    if (len(kernel) != 32 or any(map(odd, kernel))
            or any(odd(v ^ w) for v, w in combinations(kernel, 2))):
        raise ValueError("scalar parity check failed")


def check(tab):
    n = len(tab["generators"][0]["x"])
    errors = verify_cut_rank(certificate(4, n, n-7, 4, tab), "parent replay")
    if errors:
        raise ValueError([e.format() for e in errors])
    print(f"Checked [[{n},{n-7},>=4]]_4")


def replay(path):
    parent = parse(path)
    blocks = list(zip(*([u + 4*v for u, v in zip(x, z, strict=True)]
                        for x, z in parent), strict=True))
    check_even(blocks)
    for word in SCALARS:
        n = len(word)
        rows = [dict(x=x[:n], z=[MUL[v][int(a)] for v, a in zip(z[:n], word, strict=True)])
                for x, z in parent]
        check(dict(linearity="fp_additive", generators=rows))
    for masks in BINARY:
        check(tableau(blocks[:len(masks)], masks))


if __name__ == "__main__":
    replay(Path(sys.argv[1]))
