#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Render the versioned additive literature supplement, without certifying claims.

Run from the checkout with .venv/bin/python scripts/index_additive.py --check.
The default is a dry run. Use --write to materialize the reviewed transcriptions.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from pathlib import Path
import re
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from certbounds.paper_paths import paper_storage_key  # noqa: E402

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
            if direction not in {"lower", "upper"} or q not in {2, 3, 4}:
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
                    "value": d, "code_family": FAMILY,
                    "distance_mode": "pure" if k == 0 else group["mode"],
                    "locator": f"{where} (n={n}, k={k})",
                })
            if not rows:
                raise ValueError(f"Empty group {slug}")
            mode = "pure" if all(r["distance_mode"] == "pure" for r in rows) else "degenerate"
            relation = ">=" if direction == "lower" else "<="
            yield folder / f"{slug}.yaml", {
                "schema_version": "1.2", "record_type": "paper_claim",
                "claim_id": f"{kind}:{identifier}#{slug}",
                "source": {**source, "locator": locator},
                "statement": {
                    "kind": "bound_table",
                    "linked_cells": [r["cell_id"] for r in rows],
                    "cell_bounds": rows,
                    "declared_scope": {
                        "code_family": FAMILY, "distance_mode": mode, "assumptions": [],
                        "proves": group["evidence"],
                    },
                    "summary": (
                        f"{locator}. Reported {direction} bounds for unassisted stabilizers "
                        f"over q = {q} (d {relation} the listed value)."
                    ),
                },
                "status": "literature-cited", "highest_trust_level": "L0",
                "verifications": [], "disputes": [],
            }


def cell_path(row: dict) -> Path:
    return Path("cells") / f"q={row['q']:02d}" / f"n={row['n']:04d}" / f"k={row['k']:04d}.yaml"


def render(root: Path) -> dict[Path, str]:
    """Keep all paper claims. Project only strict improvements to the grid."""
    doc = yaml.safe_load((root / INPUT).read_text(encoding="utf-8"))
    output = {}
    candidates = defaultdict(list)
    for path, claim in claims(doc):
        if path in output:
            raise ValueError(f"Duplicate output {path}")
        output[path] = dump(claim)
        for row in claim.get("statement", {}).get("cell_bounds", []):
            candidates[cell_path(row), "d_" + row["direction"]].append((row, claim))

    changes = {}
    for (path, side), options in candidates.items():
        text = changes.get(path) or (root / path).read_text(encoding="utf-8")
        cell = yaml.safe_load(text)
        lower = side == "d_lower"
        other = "d_upper" if lower else "d_lower"
        sign = 1 if lower else -1
        strength = max(sign * r["value"] for r, _ in options)
        winners = [(r, c) for r, c in options if sign * r["value"] == strength]
        # At equal distances a pure existence result also supports shortening.
        winners.sort(key=lambda pair: (pair[0]["distance_mode"] != "pure",
                                       pair[1]["source"]["year"], pair[1]["claim_id"]))
        row, claim = winners[0]
        if row["cell_id"] != cell["cell_id"]:
            raise ValueError(f"Cell mismatch at {path}")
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
            if prior.get("verifications") or prior.get("disputes") or prior.get("status") not in (
                None, "literature-cited"
            ):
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
