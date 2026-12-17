#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Render the additive supplement and verify its finite tables against certified cells.

Run from the checkout with .venv/bin/python scripts/index_additive.py --check.
The default is a dry run. Use --write after updating the registry. The original
transcriptions in the cells' claimed layer always retain their L0 status.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from datetime import datetime
from pathlib import Path
import re
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from certbounds.paper_paths import paper_storage_key  # noqa: E402
from certbounds.semantics import (  # noqa: E402
    cell_discharge_verification_id,
    find_discharging_cell_bound,
)

INPUT = Path("evidence/literature/additive.yaml")
FAMILY = "additive_stabilizer"


def dump(data: dict) -> str:
    return yaml.safe_dump(data, sort_keys=False, allow_unicode=True, width=100)


def claims(doc: dict):
    """Only explicit (q,n,k,d) rows, one per paper, cell and direction."""
    papers = set()
    for paper in doc["papers"]:
        source = {**paper["source"], "accessed": doc["accessed"]}
        kind = "arxiv" if "arxiv" in source else "doi"
        identifier = source[kind]
        if identifier.casefold() in papers:
            raise ValueError(f"Duplicate paper {identifier}")
        papers.add(identifier.casefold())
        if kind == "arxiv" and not re.fullmatch(r"v[1-9]\d*", source.get("version", "")):
            raise ValueError(f"Missing version for {identifier}")
        folder = Path("claims") / paper_storage_key(kind, identifier)
        yield folder / "paper.yaml", {
            "schema_version": "1.2", "record_type": "paper_metadata", "source": source,
        }
        seen = set()
        for group in paper["groups"]:
            direction, q = group["direction"], group["q"]
            family = group.get("family", FAMILY)
            if family not in {FAMILY, "fq2_hermitian"}:
                raise ValueError(f"Unknown supplement family for {identifier}: {family}")
            if direction not in {"lower", "upper"} or q not in {2, 3, 4, 5, 7, 8, 9}:
                raise ValueError(f"Invalid direction or alphabet for {identifier}")
            slug = group["slug"]
            locator = group["locator"]
            rows = []
            for n, k, d, *detail in group["rows"]:
                if not 0 <= k <= n <= 30 or not 1 <= d <= n or len(detail) > 1:
                    raise ValueError(f"Invalid parameters for {identifier}")
                cid = f"q{q}-n{n}-k{k}"
                if (cid, direction) in seen:
                    raise ValueError(f"Duplicate {identifier} {cid} {direction}")
                seen.add((cid, direction))
                where = f"{locator}, {detail[0]}" if detail else locator
                rows.append({
                    "cell_id": cid, "q": q, "n": n, "k": k, "direction": direction,
                    "value": d, "code_family": family,
                    "distance_mode": "pure" if k == 0 else group["mode"],
                    "locator": f"{where} (n={n}, k={k})",
                })
            if not rows:
                raise ValueError(f"Empty group {slug}")
            mode = "pure" if all(r["distance_mode"] == "pure" for r in rows) else "degenerate"
            relation = ">=" if direction == "lower" else "<="
            if family == "fq2_hermitian":
                description = f"Finite {direction} bounds for Hermitian stabilizers"
            else:
                description = f"Reported {direction} bounds for unassisted stabilizers"
            yield folder / f"{slug}.yaml", {
                "schema_version": "1.2", "record_type": "paper_claim",
                "claim_id": f"{kind}:{identifier}#{slug}",
                "source": {**source, "locator": locator},
                "statement": {
                    "kind": "bound_table",
                    "linked_cells": [r["cell_id"] for r in rows],
                    "cell_bounds": rows,
                    "declared_scope": {
                        "code_family": family, "distance_mode": mode, "assumptions": [],
                        "proves": group["evidence"],
                    },
                    "summary": (
                        f"{locator}. {description} "
                        f"over q = {q} (d {relation} the listed value)."
                    ),
                },
                "status": "literature-cited", "highest_trust_level": "L0",
                "verifications": [], "disputes": [],
            }


def cell_path(row: dict) -> Path:
    return Path("cells") / f"q={row['q']:02d}" / f"n={row['n']:04d}" / f"k={row['k']:04d}.yaml"


def _confirmed(claim: dict, manifest: list[dict], verified_at: str) -> dict:
    level = min(entry["trust_level"] for entry in manifest)
    scope = claim["statement"]["declared_scope"]
    verification = {
        "verification_id": cell_discharge_verification_id(manifest),
        "outcome": "confirmed", "trust_level": level,
        "scope": {
            **scope, "assumptions": list(scope["assumptions"]),
            "proves": (
                f"Assumption-free certified cell bounds establish all {len(manifest)} listed "
                "distance bounds. This check covers the finite parameters only."
            ),
        },
        "certificate": {
            "certificate_kind": "cell_registry_discharge", "discharged_cells": manifest,
        },
        "credits": {"verification": [
            {"name": "CertBounds additive table verifier", "role": "agent"},
        ]},
        "verified_at": verified_at,
    }
    return {**claim, "status": "certified", "highest_trust_level": level,
            "verifications": [verification]}


def _discharge(claim: dict, cells: dict[Path, dict]) -> dict:
    """Bind each original obligation in order. One missing proof keeps the whole table at L0."""
    manifest = []
    timestamps = []
    for row in claim["statement"]["cell_bounds"]:
        bound = find_discharging_cell_bound(
            cells[cell_path(row)], direction=row["direction"], claimed_value=row["value"],
            code_family=row["code_family"], distance_mode=row["distance_mode"],
        )
        if bound is None:
            return claim
        manifest.append({
            "cell_id": row["cell_id"], "direction": row["direction"],
            "claimed_value": row["value"], "certified_value": bound["value"],
            "trust_level": bound["trust_level"], "cell_verification_id": bound["verification_id"],
        })
        timestamps.append(bound["verified_at"])
    return _confirmed(claim, manifest, max(timestamps, key=datetime.fromisoformat))


def _can_refresh(prior: dict, current: dict) -> bool:
    """Allow only our own complete manifest to be rebound on the same source and statement."""
    if prior.get("disputes"):
        return False
    if not prior.get("verifications"):
        return (prior.get("status") in (None, "literature-cited")
                and prior.get("highest_trust_level", "L0") == "L0")
    if current.get("status") != "certified" or prior.get("status") != "certified":
        return False
    verification = prior["verifications"][0]
    manifest = verification.get("certificate", {}).get("discharged_cells")
    if not manifest or prior != _confirmed(current, manifest, verification.get("verified_at")):
        return False
    if prior["highest_trust_level"] > current["highest_trust_level"]:
        return False
    rows = current["statement"]["cell_bounds"]
    return len(manifest) == len(rows) and all(
        (entry["cell_id"], entry["direction"], entry["claimed_value"])
        == (row["cell_id"], row["direction"], row["value"])
        for entry, row in zip(manifest, rows, strict=True)
    )


def render(root: Path) -> dict[Path, str]:
    """Keep all paper claims. Project only strict improvements to the grid."""
    doc = yaml.safe_load((root / INPUT).read_text(encoding="utf-8"))
    output = {}
    candidates = defaultdict(list)
    cells = {}
    for path, claim in claims(doc):
        if path in output:
            raise ValueError(f"Duplicate output {path}")
        for row in claim.get("statement", {}).get("cell_bounds", []):
            rel = cell_path(row)
            if rel not in cells:
                cells[rel] = yaml.safe_load((root / rel).read_text(encoding="utf-8"))
            if cells[rel]["cell_id"] != row["cell_id"]:
                raise ValueError(f"Cell mismatch at {rel}")
            # Keep narrower assertions on the paper page. In particular their upper
            # bounds cannot act as ceilings for unrestricted additive codes.
            if row["code_family"] == FAMILY:
                candidates[rel, "d_" + row["direction"]].append((row, claim))
        if claim["record_type"] == "paper_claim":
            claim = _discharge(claim, cells)
        output[path] = dump(claim)

    changes = {}
    for (path, side), options in candidates.items():
        text = changes.get(path) or (root / path).read_text(encoding="utf-8")
        cell = yaml.safe_load(text) if path in changes else cells[path]
        lower = side == "d_lower"
        other = "d_upper" if lower else "d_lower"
        sign = 1 if lower else -1
        strength = max(sign * r["value"] for r, _ in options)
        winners = [(r, c) for r, c in options if sign * r["value"] == strength]
        # At equal distances a pure existence result also supports shortening.
        winners.sort(key=lambda pair: (pair[0]["distance_mode"] != "pure",
                                       pair[1]["source"]["year"], pair[1]["claim_id"]))
        row, claim = winners[0]
        claimed = cell.get("claimed") or {}
        for layer in (cell["certified"], claimed):
            if layer.get(other) and strength > sign * layer[other]["value"]:
                raise ValueError(f"Contradiction at {path}")
        old = claimed.get(side) or {}
        managed = old.get("source_claim_id") in {c["claim_id"] for _, c in options}
        if not managed and (strength <= sign * cell["certified"][side]["value"]
                            or (old and strength <= sign * old["value"])):
            continue
        if managed and (old["trust_level"] != "L0" or sign * old["value"] > strength):
            raise ValueError(f"Refusing to weaken {side} in {path}")
        sources = []
        for r, c in winners:
            src = dict(c["source"])
            del src["locator"]
            sources.append({**src, "credit_note": r["locator"]})
        claimed[side] = {
            "value": row["value"], "trust_level": "L0", "source_type": "paper_claim",
            "source_claim_id": claim["claim_id"], "sources": sources,
            "scope": {"code_family": FAMILY, "distance_mode": row["distance_mode"],
                      "assumptions": [], "proves": claim["statement"]["declared_scope"]["proves"]},
        }
        # Preserve even the original line wrapping of certified and historical data.
        before, sep, after = text.partition("\ncertified:\n")
        if not sep:
            raise ValueError(f"Missing certified block in {path}")
        prefix = before.split("\nclaimed:\n")[0]
        result = prefix + "\n" + dump({"claimed": claimed}).rstrip() + sep + after
        if yaml.safe_load(result) != {**cell, "claimed": claimed}:
            raise ValueError(f"Unexpected cell layout at {path}")
        changes[path] = result
    output.update(changes)
    return output


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true")
    group.add_argument("--write", action="store_true")
    args = parser.parse_args()
    output = render(ROOT)
    changed = []
    for path, content in output.items():
        dest = ROOT / path
        if dest.exists() and dest.read_text(encoding="utf-8") == content:
            continue
        if path.parts[0] == "claims" and dest.exists():
            prior = yaml.safe_load(dest.read_text(encoding="utf-8"))
            if not _can_refresh(prior, yaml.safe_load(content)):
                raise ValueError(f"Preserve existing review at {path}")
        changed.append(path)
    for path in changed:
        if args.write:
            (ROOT / path).parent.mkdir(parents=True, exist_ok=True)
            (ROOT / path).write_text(output[path], encoding="utf-8")
        print(path)
    print(f"{len(output)} records, {len(changed)} changes")
    return int(bool(changed) and args.check)


if __name__ == "__main__":
    raise SystemExit(main())
