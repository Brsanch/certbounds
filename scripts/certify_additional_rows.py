#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Rebuild 29 direct lower proofs, their consequences and the binary split upper."""

from hashlib import sha256
import json
from pathlib import Path
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds.propagation_backfill import cell_path
from certbounds.semantics import jcs_sha256
from scripts.certify_binary_projection_split import certificate as split_certificate
from scripts.certify_closed_literature import _supersede_upper_entry
from scripts.certify_cut_ranks import install
from scripts.certify_stabilizer_rows import propagate_and_sync, ququart_basis

STAMP = "2026-12-15T15:37:00Z"
SOURCE = ROOT / "evidence/literature-matrices/additional-rows.json"
DIGEST = "d2ff71e6beed541713bf6a962d4a1fa7888cbca36a414fa42fc67be61cf8187d"


def expand_gf16(rows):
    """Write each symbol as x + t*z over GF(4), with t^4 = t + 1."""
    def times_t(v):
        return (v << 1) ^ (19 if v & 8 else 0)

    # The four digits of GF(4) map to 0, 1, t^2+t, t^2+t+1.
    subfield = (0, 1, 6, 7)
    components = {x ^ times_t(z): (i, j) for i, x in enumerate(subfield)
                  for j, z in enumerate(subfield)}
    for text in rows:
        row = [int(v, 16) for v in text]
        for word in (row, map(times_t, row)):
            pairs = [components[v] for v in word]
            yield [v for half in zip(*pairs, strict=True) for v in half]


def seeds():
    raw = SOURCE.read_bytes()
    if sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Stabilizer evidence changed")
    for item in json.loads(raw):
        q, n, k, d = (item[key] for key in ("q", "n", "k", "d"))
        if "gf16_rows" in item:
            rows = list(expand_gf16(item["gf16_rows"]))
        else:
            rows = []
            for line in item["rows"]:
                x, z = line.split("|")
                if len(x) != n or len(z) != n or any(int(t) >= q for t in x + z):
                    raise ValueError("Invalid tableau row")
                rows.append(list(map(int, x + z)))
            if q == 4:
                rows = ququart_basis(rows)
        generators = [dict(x=row[:n], z=row[n:]) for row in rows]
        if "commit" in item:
            label = f"Matrix from {item['repo_url']} at {item['commit']}"
            if "record_id" in item:
                owner = item["repo_url"].split("/")[-2]
                label = f"Matrix from {owner}, commit {item['commit']}, record {item['record_id']}"
        else:
            label = "Tabulated matrix in evidence/literature-matrices/additional-rows.json"
        yield (q, n, k, d, dict(linearity="fq_linear", generators=generators)), label


def install_upper():
    cert = split_certificate()
    key = jcs_sha256(cert).removeprefix("sha256:")
    path = ROOT / f"certificates/sha256/{key[:2]}/{key}.cert.json"
    if json.loads(path.read_bytes()) != cert:
        raise ValueError("Rebuild the split certificate before installing its bound")
    cell = cell_path(ROOT, 2, 23, 9)
    entries = yaml.safe_load(cell.read_bytes())["certified"]
    if entries["d_upper"]["value"] <= 5:
        return
    if entries["d_lower"]["value"] > 5:
        raise ValueError("Conflicting binary lower bound")
    entry = {
        "value": 5, "trust_level": "L2", "verification_id": f"sha256:{key}",
        "scope": {
            "code_family": "additive_stabilizer", "distance_mode": "degenerate",
            "assumptions": [],
            "proves": ("At distance at least six, projection parity forces a stabilizer of "
                       "weight 1, 4 or 5. Exact split enumerator duals exclude all three "
                       "cases, giving d ≤ 5 for [[23, 9]]_2."),
        },
        "certificate": {"certificate_kind": "lp_farkas_exact", "artifact_id": f"sha256:{key}"},
        "credits": {"verification": [{"name": "Codex", "role": "agent"}]},
        "verified_at": STAMP,
    }
    _supersede_upper_entry(cell, entry, STAMP)


def main():
    direct = sum(install([seed], STAMP, source_label=label) for seed, label in seeds())
    install_upper()
    derived = propagate_and_sync(STAMP)
    print(f"Checked split upper, installed {direct} direct and {derived} propagated lower records")


if __name__ == "__main__":
    main()
