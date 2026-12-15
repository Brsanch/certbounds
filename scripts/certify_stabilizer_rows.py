#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Rebuild six tabulated stabilizers and one ternary double-circulant state offline."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds.propagation_backfill import (
    MAX_ROUNDS, apply_derived_lower_bounds, check_graph, compute_derived_lower_bounds,
)
from certbounds.stabilizer import rref_fp
from scripts.certify_cut_ranks import install
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-15T06:41:00Z"
ROWS = ROOT / "evidence/literature-matrices/stabilizer-rows.json"
DIGEST = "fac1fa66e6ce2cc7bfbb82762105433307af9105a5b3b00ab1e1488d927f3960"


def ququart_basis(rows):
    """Use alternate rows only if their GF(4)-span equals the full binary span."""
    def binary_basis(vectors):
        bits = [[v & 1 for v in row] + [v >> 1 for v in row] for row in vectors]
        return rref_fp(bits, 2)[0]

    # Source symbols 0, 1, a, a^2 are encoded 0, 1, 2, 3 with a^2 = a + 1.
    basis = rows[::2]
    expanded = basis + [[(0, 2, 3, 1)[v] for v in row] for row in basis]
    original = binary_basis(rows)
    if len(original) != len(rows) or binary_basis(expanded) != original:
        raise ValueError("GF(4) basis does not reproduce the independent binary rows")
    return basis


def double_circulant():
    """[I | C] over GF(9), digit x + 3z for x + iz, where i^2 = -1."""
    first = "246682373525"
    m = len(first)
    rows = []
    for j in range(m):
        v = [int(i == j) for i in range(m)] + [int(first[(i-j) % m]) for i in range(m)]
        x, z = [t % 3 for t in v], [t // 3 for t in v]
        # Include the i-multiple to expand each row over the prime field.
        rows.extend((x + z, [(-t) % 3 for t in z] + x))
    return rows


def witnesses():
    raw = ROWS.read_bytes()
    if sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Stabilizer source data changed")
    for record in json.loads(raw):
        q, n, k, d = (record[key] for key in ("q", "n", "k", "d"))
        rows = []
        for text in record["rows"]:
            x, z = text.split("|")
            if len(x) != n or len(z) != n or any(int(t) >= q for t in x + z):
                raise ValueError("Invalid stabilizer row")
            rows.append(list(map(int, x + z)))
        if q == 4:
            rows = ququart_basis(rows)
        yield q, n, k, d, rows, "Tabulated stabilizer in evidence/literature-matrices/stabilizer-rows.json"
    yield 3, 24, 0, 10, double_circulant(), "GF(9) double circulant with first row 246682373525"


def seeds():
    for q, n, k, d, rows, label in witnesses():
        generators = [{"x": r[:n], "z": r[n:]} for r in rows]
        yield (q, n, k, d, {"linearity": "fq_linear", "generators": generators}), label


def propagate_and_sync(stamp):
    # New field-linear premises can make a previously rejected chain valid.
    # Recheck against the serialized proofs and their full history after each pass.
    derived = 0
    for _ in range(MAX_ROUNDS):
        steps = compute_derived_lower_bounds(ROOT)
        if not steps:
            break
        apply_derived_lower_bounds(ROOT, steps, verified_at=stamp)
        if errors := check_graph(ROOT):
            raise ValueError(errors)
        derived += len(steps)
    else:
        raise RuntimeError("Lower propagation did not stabilize")
    sync_literature_claims(ROOT)
    subprocess.run([sys.executable, str(ROOT / "scripts/index_additive.py"), "--write"], check=True)
    return derived


def main():
    direct = sum(install([seed], STAMP, source_label=label) for seed, label in seeds())
    derived = propagate_and_sync(STAMP)
    print(f"Installed {direct} direct and {derived} propagated lower records")


if __name__ == "__main__":
    main()
