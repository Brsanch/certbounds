#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Synchronize imported literature claims under claims/arxiv/ against certified cells/.

Reads ``evidence/literature/papers.yaml``, ``evidence/literature/records.csv``, and
``cells/**/*.yaml``, attaches explicit per-cell bound tables (``statement.kind == "bound_table"``
with ``statement.cell_bounds``) to each imported arXiv claim file, and promotes any claim
whose linked grid-slice bounds are 100% discharged by assumption-free L2/L3 certified cell
bounds to ``status: "certified"`` with a content-addressed ``cell_registry_discharge``
verification entry (weakest-link trust level L2 or L3). Partially certified multi-cell
tables remain ``status: "literature-cited"`` (``L0``) with exact ``X/Y`` progress prose.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import csv
from datetime import datetime, timezone
from pathlib import Path
import re
import sys
from typing import Any

import yaml

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from certbounds.semantics import (  # noqa: E402
    cell_discharge_verification_id,
    find_discharging_cell_bound,
)

SCHEMA_VERSION = "1.2"
GRID_Q = (2, 3, 4, 5, 7, 8, 9)
N_MIN, N_MAX = 1, 30
LOCATOR_MAX = 300
DEFAULT_VERIFIED_AT = "2026-12-07T00:00:00Z"
_CELL_ID_RE = re.compile(r"^q(\d+)-n(\d+)-k(\d+)$")
_L0_SUMMARY_SUFFIX = ", cited at L0 (not rechecked)."
_L0_PROVES_SUFFIX = " Literature-cited only, never counted as certified."


def _cell_id(q: int, n: int, k: int) -> str:
    return f"q{q}-n{n}-k{k}"


def _cell_sort_key(cid: str) -> tuple[int, int, int]:
    m = _CELL_ID_RE.fullmatch(cid)
    assert m is not None, f"invalid cell_id {cid!r}"
    return (int(m.group(1)), int(m.group(2)), int(m.group(3)))


def _dump(obj: Any) -> str:
    return yaml.safe_dump(obj, sort_keys=False, allow_unicode=True, width=100)


def _format_locator(row: dict[str, str]) -> str:
    note = row.get("note", "").strip()
    text = row["locator"].strip() + (f"; {note}" if note else "")
    return text[:LOCATOR_MAX]


def _parse_utc_iso(ts: str) -> datetime:
    dt = datetime.fromisoformat(ts.replace("Z", "+00:00"))
    return dt.astimezone(timezone.utc) if dt.tzinfo is not None else dt.replace(tzinfo=timezone.utc)


def _synced_summary(base_summary: str, *, n_cert: int, n_tot: int, min_trust: str | None) -> str:
    stem = (
        base_summary[: -len(_L0_SUMMARY_SUFFIX)]
        if base_summary.endswith(_L0_SUMMARY_SUFFIX)
        else base_summary.rstrip(".")
    )
    if n_cert == n_tot and min_trust is not None:
        return f"{stem}, all {n_tot} claimed bound(s) certified at {min_trust} in cells/."
    if n_cert > 0:
        return (
            f"{stem}, {n_cert}/{n_tot} claimed bound(s) certified in cells/ "
            f"({n_tot - n_cert} remaining at L0)."
        )
    return base_summary


def _synced_proves(base_proves: str, *, n_cert: int, n_tot: int, min_trust: str | None) -> str:
    stem = (
        base_proves[: -len(_L0_PROVES_SUFFIX)]
        if base_proves.endswith(_L0_PROVES_SUFFIX)
        else base_proves.strip()
    )
    if n_cert == n_tot and min_trust is not None:
        return (
            f"{stem} Every linked grid-slice bound ({n_tot}/{n_tot}) is discharged by an "
            f"assumption-free certified cell bound in cells/ (weakest trust {min_trust})."
        )
    if n_cert > 0:
        return (
            f"{stem} Currently {n_cert}/{n_tot} linked grid-slice bounds are discharged in cells/; "
            f"the remaining {n_tot - n_cert} uncertified bound(s) remain L0 literature-cited."
        )
    return base_proves


def sync_literature_claims(root: Path, *, write: bool = True) -> dict[str, Any]:
    """Synchronize claims/arxiv/** against cells/**; return a deterministic summary dict."""
    root = Path(root).resolve()
    papers_path = root / "evidence" / "literature" / "papers.yaml"
    records_path = root / "evidence" / "literature" / "records.csv"
    if not papers_path.is_file() or not records_path.is_file():
        raise FileNotFoundError(f"Missing literature evidence files under {root / 'evidence' / 'literature'}")

    papers_doc = yaml.safe_load(papers_path.read_text(encoding="utf-8"))
    accessed = str(papers_doc["accessed"])
    papers: dict[str, dict[str, Any]] = {p["key"]: p for p in papers_doc["papers"]}
    with records_path.open(encoding="utf-8", newline="") as fh:
        rows = list(csv.DictReader(fh))

    cells: dict[str, dict[str, Any]] = {}
    cells_dir = root / "cells"
    if cells_dir.is_dir():
        for path in sorted(cells_dir.rglob("*.yaml")):
            rec = yaml.safe_load(path.read_text(encoding="utf-8"))
            cells[str(rec["cell_id"])] = rec

    claims_meta: dict[tuple[str, str], tuple[dict[str, Any], dict[str, Any]]] = {}
    for paper in papers.values():
        if not paper.get("arxiv"):
            continue
        for claim in paper["claims"]:
            claims_meta[(str(paper["arxiv"]), str(claim["slug"]))] = (paper, claim)

    grouped_rows: dict[tuple[str, str], list[dict[str, str]]] = defaultdict(list)
    for row in rows:
        if row["action"] == "skip":
            continue
        q, n, k = int(row["q"]), int(row["n"]), int(row["k"])
        if not (q in GRID_Q and N_MIN <= n <= N_MAX and 0 <= k <= n):
            continue
        paper = papers.get(row["paper_key"])
        if paper is None:
            raise ValueError(f"record {row['record_id']}: unknown paper_key {row['paper_key']!r}")
        if not paper.get("arxiv"):
            continue
        grouped_rows[(str(paper["arxiv"]), str(row["claim_slug"]))].append(row)

    writes: dict[str, str] = {}
    claim_files: list[str] = []
    certified_claims: list[str] = []
    partial_claims: list[str] = []
    uncertified_claims: list[str] = []
    bounds_total = 0
    bounds_certified = 0

    for (arxiv, slug), claim_rows in sorted(grouped_rows.items()):
        if (arxiv, slug) not in claims_meta:
            raise ValueError(f"no claim {slug!r} in paper arXiv:{arxiv} of the literature evidence")
        paper, meta = claims_meta[(arxiv, slug)]

        # Collapse any duplicate (cell_id, direction) rows to strongest claimed bound, smallest record_id.
        by_pair: dict[tuple[str, str], list[dict[str, str]]] = defaultdict(list)
        for row in claim_rows:
            cid = _cell_id(int(row["q"]), int(row["n"]), int(row["k"]))
            by_pair[(cid, row["direction"])].append(row)

        ordered_pairs = sorted(
            by_pair.items(),
            key=lambda kv: (*_cell_sort_key(kv[0][0]), 0 if kv[0][1] == "lower" else 1),
        )

        cell_bounds: list[dict[str, Any]] = []
        discharged_cells: list[dict[str, Any]] = []
        verified_timestamps: list[str] = []
        ordered_cells: list[str] = []
        seen_cids: set[str] = set()

        for (cid, direction), pair_rows in ordered_pairs:
            values = [int(r["value"]) for r in pair_rows]
            target_val = max(values) if direction == "lower" else min(values)
            chosen = min(
                (r for r in pair_rows if int(r["value"]) == target_val),
                key=lambda r: r["record_id"],
            )
            q, n, k = int(chosen["q"]), int(chosen["n"]), int(chosen["k"])
            code_family = str(chosen.get("code_family") or "additive_stabilizer")
            distance_mode = str(chosen.get("distance_mode") or ("pure" if k == 0 else "degenerate"))
            cb_entry: dict[str, Any] = {
                "cell_id": cid,
                "q": q,
                "n": n,
                "k": k,
                "direction": direction,
                "value": target_val,
                "code_family": code_family,
                "distance_mode": distance_mode,
                "locator": _format_locator(chosen),
            }
            cell_bounds.append(cb_entry)
            if cid not in seen_cids:
                seen_cids.add(cid)
                ordered_cells.append(cid)

            discharger = find_discharging_cell_bound(
                cells.get(cid),
                direction=direction,
                claimed_value=target_val,
                code_family=code_family,
                distance_mode=distance_mode,
            )
            if discharger is not None:
                discharged_cells.append(
                    {
                        "cell_id": cid,
                        "direction": direction,
                        "claimed_value": target_val,
                        "certified_value": int(discharger["value"]),
                        "trust_level": str(discharger["trust_level"]),
                        "cell_verification_id": str(discharger["verification_id"]),
                    }
                )
                if isinstance(discharger.get("verified_at"), str):
                    verified_timestamps.append(str(discharger["verified_at"]))

        n_tot = len(cell_bounds)
        n_cert = len(discharged_cells)
        bounds_total += n_tot
        bounds_certified += n_cert

        mode = "pure" if all(c.endswith("-k0") for c in ordered_cells) else "degenerate"
        claim_id = f"arxiv:{arxiv}#{slug}"

        if n_cert == n_tot and n_tot > 0:
            min_trust = "L3" if all(d["trust_level"] == "L3" for d in discharged_cells) else "L2"
            status = "certified"
            highest_trust = min_trust
            verified_at = (
                max(verified_timestamps, key=_parse_utc_iso)
                if verified_timestamps
                else DEFAULT_VERIFIED_AT
            )
            directions = sorted({cb["direction"] for cb in cell_bounds})
            dir_label = directions[0] if len(directions) == 1 else "lower/upper"
            verifications: list[dict[str, Any]] = [
                {
                    "verification_id": cell_discharge_verification_id(discharged_cells),
                    "outcome": "confirmed",
                    "trust_level": min_trust,
                    "scope": {
                        "code_family": "additive_stabilizer",
                        "distance_mode": mode,
                        "assumptions": [],
                        "proves": (
                            f"All {n_tot} finite grid-slice {dir_label} bound(s) from arXiv:{arxiv} "
                            f"({slug}) are matched or exceeded by assumption-free certified cell bounds "
                            f"in cells/ (weakest trust {min_trust})."
                        ),
                    },
                    "certificate": {
                        "certificate_kind": "cell_registry_discharge",
                        "discharged_cells": discharged_cells,
                    },
                    "credits": {
                        "verification": [
                            {
                                "name": "CertBounds cell-registry claim verifier",
                                "role": "system",
                            }
                        ]
                    },
                    "verified_at": verified_at,
                }
            ]
            certified_claims.append(claim_id)
        else:
            min_trust = None
            status = "literature-cited"
            highest_trust = "L0"
            verifications = []
            if n_cert > 0:
                partial_claims.append(claim_id)
            else:
                uncertified_claims.append(claim_id)

        # Preserve any existing disputes if present on disk.
        rel = f"claims/arxiv/{arxiv}/{slug}.yaml"
        current = root / rel
        existing_disputes: list[Any] = []
        if current.is_file():
            existing_doc = yaml.safe_load(current.read_text(encoding="utf-8"))
            if isinstance(existing_doc, dict) and isinstance(existing_doc.get("disputes"), list):
                existing_disputes = existing_doc["disputes"]

        rec = {
            "schema_version": SCHEMA_VERSION,
            "record_type": "paper_claim",
            "claim_id": claim_id,
            "source": {
                "arxiv": arxiv,
                "title": paper["title"],
                "authors": list(paper["authors"]),
                "year": paper["year"],
                "accessed": accessed,
                "locator": meta["locator"],
            },
            "statement": {
                "kind": "bound_table",
                "linked_cells": ordered_cells,
                "cell_bounds": cell_bounds,
                "declared_scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": mode,
                    "assumptions": [],
                    "proves": _synced_proves(
                        str(meta["proves"]), n_cert=n_cert, n_tot=n_tot, min_trust=min_trust
                    ),
                },
                "summary": _synced_summary(
                    str(meta["summary"]), n_cert=n_cert, n_tot=n_tot, min_trust=min_trust
                ),
            },
            "status": status,
            "highest_trust_level": highest_trust,
            "verifications": verifications,
            "disputes": existing_disputes,
        }
        claim_files.append(rel)
        text = _dump(rec)
        if not current.is_file() or current.read_bytes() != text.encode("utf-8"):
            writes[rel] = text

    if write:
        for rel, text in writes.items():
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")

    return {
        "claim_files": sorted(claim_files),
        "certified_claims": sorted(certified_claims),
        "partial_claims": sorted(partial_claims),
        "uncertified_claims": sorted(uncertified_claims),
        "bounds_total": bounds_total,
        "bounds_certified": bounds_certified,
        "changed_files": sorted(writes),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--root",
        default=None,
        help="repository root (default: the repository containing this script)",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="write nothing; exit 1 if any claim file is out of sync with cells/",
    )
    args = parser.parse_args(argv)
    root = Path(args.root).resolve() if args.root else REPO_ROOT
    try:
        result = sync_literature_claims(root, write=not args.check)
    except (FileNotFoundError, ValueError) as exc:
        print(f"sync_literature_claims: {exc}", file=sys.stderr)
        return 2
    if args.check:
        if result["changed_files"]:
            preview = ", ".join(result["changed_files"][:5])
            more = " ..." if len(result["changed_files"]) > 5 else ""
            print(
                f"sync_literature_claims: {len(result['changed_files'])} claim file(s) out of sync "
                f"with cells/: {preview}{more}",
                file=sys.stderr,
            )
            return 1
        return 0
    print(
        f"sync_literature_claims: {len(result['certified_claims'])}/{len(result['claim_files'])} claims certified, "
        f"{len(result['partial_claims'])} partially certified, "
        f"{result['bounds_certified']}/{result['bounds_total']} cell bounds certified, "
        f"{len(result['changed_files'])} file(s) updated"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
