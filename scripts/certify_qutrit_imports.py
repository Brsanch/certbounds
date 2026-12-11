#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Rebuild three pure qutrit witnesses and two shortenings from pinned sources."""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds.propagation_backfill import apply_derived_lower_bounds, compute_derived_lower_bounds
from certbounds.stabilizer import rref_fp
from scripts.certify_cut_ranks import install
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-11T23:35:00Z"
HASHIMOTO = "10.5281/zenodo.24624905"
REVISION = "4eafb8d1b63b4449a6e1b3583bb8bb3244344c30"
SOURCES = (
    (13, 1, 6, "QECC_q3_n13_k1_d6.json", "60bf3a4afdd50d107185680cfa128d14d6695516271e58e59e5ee98a01c2a8a0"),
    (19, 9, 5, "qutrit_19_9_5.json", "7202936ab490730b5ae13068ace6b5f9238ee65f6f32334c0f4a317b6d576588"),
    (20, 10, 5, "QECC_q3_n20_k10_d5.json", "38602d1915ac78992d294b0672b390a1563582dcfbd33065f0fe417342dd2491"),
)


def witnesses():
    for n, k, d, name, digest in SOURCES:
        raw = (ROOT / "evidence" / "qutrit-codes" / name).read_bytes()
        if sha256(raw).hexdigest() != digest:
            raise ValueError(f"Source checksum mismatch for {name}")
        data = json.loads(raw)
        if (data["q"], data["n"], data["k"], data.get("d", data.get("d_tar"))) != (3, n, k, d):
            raise ValueError(f"Unexpected parameters for {name}")
        if "H_X" in data:
            xs, zs = data["H_X"], data["H_Z"]
            repo = "https://github.com/nondoli11/qutrit-code-records"
            credit = dict(name="nondoli11", github="nondoli11", source_ref=f"{repo}/blob/{REVISION}/codes/{name}")
            label = f"Qutrit matrix from {repo}, commit {REVISION}, codes/{name}"
        else:
            xs, zs = data["X"], data["Z"]
            credit = dict(name="Katsutoshi Hashimoto", orcid="0009-0009-8292-5085",
                          doi=HASHIMOTO, source_ref=f"certificates/{name}")
            label = f"Qutrit matrix from Katsutoshi Hashimoto, doi:{HASHIMOTO}, certificates/{name}"
        rows = [{"x": list(map(int, x)), "z": list(map(int, z))} for x, z in zip(xs, zs, strict=True)]
        yield (3, n, k, d, {"linearity": "fq_linear", "generators": rows}), label, credit
        if d == 5:
            # A propagation pointer here would close a cycle through older bounds.
            # Certify the actual subspace vanishing on the first coordinate pair.
            ordered = [[r["x"][0], r["z"][0]] + r["x"][1:] + r["z"][1:] for r in rows]
            reduced, pivots = rref_fp(ordered, 3)
            if pivots[:2] != (0, 1) or len(pivots) != n-k:
                raise ValueError(f"Unexpected shortening rank for {name}")
            child = [{"x": v[2:n+1], "z": v[n+1:]} for v in reduced[2:]]
            origin = f"Shortening at site 1 of q3-n{n}-k{k} using the {label.removeprefix('Qutrit ')}"
            yield (3, n-1, k+1, d-1, {"linearity": "fq_linear", "generators": child}), origin, None


def main():
    seeds = list(witnesses())
    added = sum(install([seed], STAMP, source_label=label, construction=credit)
                for seed, label, credit in seeds)
    steps = compute_derived_lower_bounds(ROOT, q_values={3})
    apply_derived_lower_bounds(ROOT, steps, verified_at=STAMP)
    sync = sync_literature_claims(ROOT)
    print(f"{added} direct, {len(steps)} derived, {len(sync['changed_files'])} synchronized claims")


if __name__ == "__main__":
    main()
