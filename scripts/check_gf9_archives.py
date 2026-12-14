#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay the six direct GF(9) rows from the two pinned archives offline.

Read ZIP entries as data. Never extract or run the supplied verifiers.
This independent cross-check neither writes certificates nor changes trust.
"""

import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from zipfile import ZipFile

import yaml

EVIDENCE = Path(__file__).resolve().parents[1] / "evidence/literature/additive.yaml"
ARCHIVES = {
    "10.5281/zenodo.25160261": ("boolean-circuits-v1.5.0", "gf9-length-25"),
    "10.5281/zenodo.25167765": ("coding-theory-records-v1.5.0", "gf9-matrices"),
}


# Both archives label a + b*i by a + 3*b, with i^2 = -1.
def mul(x, y):
    a, b, c, d = x % 3, x // 3, y % 3, y // 3
    return (a*c - b*d) % 3 + 3 * ((a*d + b*c) % 3)


F = range(9)
MUL = [[mul(x, y) for y in F] for x in F]
SUB = [[(x-y) % 3 + 3 * ((x//3 - y//3) % 3) for y in F] for x in F]
INV = {x: MUL[x].index(1) for x in F if x}


def eliminate(pivot, vector, column):
    factor = MUL[vector[column]][INV[pivot[column]]]
    if not factor:
        return vector
    multiples = MUL[factor]
    return [SUB[y][multiples[x]] for x, y in zip(pivot, vector)]


def independent_sets(columns, size):
    """Eliminate shared prefixes once. A dependent prefix fails every extension."""
    count = 0
    for i in range(len(columns) - size + 1):
        pivot = columns[i]
        j = next((j for j, x in enumerate(pivot) if x), None)
        if j is None:
            raise ValueError("Dependent support")
        if size == 1:
            count += 1
        else:
            reduced = [eliminate(pivot, c, j) for c in columns[i+1:]]
            count += independent_sets(reduced, size - 1)
    return count


def check(g, n, k, d):
    if (2 * len(g) != n - k or not 2 <= d <= n or
            any(len(row) != n or any(v not in F for v in row) for row in g)):
        raise ValueError("Wrong generator parameters")
    for i, row in enumerate(g):
        for other in g[:i+1]:
            total = 0
            for x, y in zip(row, other):
                conjugate = MUL[MUL[y][y]][y]
                total = SUB[total][MUL[x][conjugate]]
            if total:
                raise ValueError("Not Hermitian self-orthogonal")
    independent_sets(g, len(g))
    # A dual word of weight below d would give a dependence between at
    # most d-1 columns, using its conjugated symbols as coefficients.
    return independent_sets(list(zip(*g)), d - 1)


def replay(path):
    contents = path.read_bytes()
    digest = sha256(contents).hexdigest()
    papers = yaml.safe_load(EVIDENCE.read_text(encoding="utf-8"))["papers"]
    paper = next((p for p in papers if p["source"].get("doi") in ARCHIVES
                  and p["archive_sha256"] == digest), None)
    if paper is None:
        raise ValueError("Unrecognized archive")
    folder, slug = ARCHIVES[paper["source"]["doi"]]
    direct = next(g for g in paper["groups"] if g["slug"] == slug)
    with ZipFile(BytesIO(contents)) as archive:
        for n, k, d, *detail in direct["rows"]:
            if slug == "gf9-length-25":
                raw = archive.read(f"{folder}/codes/hso_gf9_25_10_dperp8.txt")
                g = [list(map(int, line.split())) for line in raw.splitlines()
                     if line and not line.startswith(b"#")]
            else:
                item = json.loads(archive.read(f"{folder}/{detail[0]}"))
                if (item["n"], item["k"], item["d_exact"], item["pure"]) != (n, k, d, True):
                    raise ValueError("Parameter mismatch")
                g = item["G"]
            total = check(g, n, k, d)
            print(f"q3-n{n}-k{k} rank {len(g)}, {total} full-rank supports, pure d >= {d}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", nargs="+", type=Path)
    for path in parser.parse_args().archives:
        replay(path)
