"""Import literature bounds (L0, literature-cited) into CertBounds records.

Reads ``evidence/literature/papers.yaml`` and ``evidence/literature/records.csv`` and
writes claimed bounds into ``cells/`` plus paper and claim files under
``claims/arxiv/``. Certified data is never modified and literature values are never
counted as certified: imported entries are ``trust_level: L0`` with
``source_type: paper_claim`` and carry literature-cited, not-certified wording.

The script is importable by path (it does not require ``__main__``) and works on a
tree containing only ``cells/``, ``claims/``, ``evidence/`` and ``schemas/``.
"""

from __future__ import annotations

import argparse
import copy
import csv
import re
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

import yaml

SCHEMA_VERSION = "1.2"
GRID_Q = (2, 3, 4, 5, 7, 8, 9)
N_MIN, N_MAX = 1, 30
SIDES = {"lower": "d_lower", "upper": "d_upper"}
PROVES_MAX = 1200
CREDIT_MAX = 300
_CELL_ID_RE = re.compile(r"^q(\d+)-n(\d+)-k(\d+)$")


# ---------------------------------------------------------------- helpers


def _cell_id(q: int, n: int, k: int) -> str:
    return f"q{q}-n{n}-k{k}"


def _cell_rel(q: int, n: int, k: int) -> str:
    return f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"


def _dump(obj: Any) -> str:
    return yaml.safe_dump(obj, sort_keys=False, allow_unicode=True, width=100)


def _order_key(src: dict[str, Any]) -> tuple[int, int, str]:
    zenodo = 1 if str(src.get("doi", "")).startswith("10.5281/zenodo.") else 0
    authors = src.get("authors") or [""]
    tokens = str(authors[0]).split()
    return (zenodo, int(src.get("year") or 0), tokens[-1] if tokens else "")


def _src_id(src: dict[str, Any]) -> str:
    return f"arxiv:{src['arxiv']}" if src.get("arxiv") else f"doi:{src.get('doi')}"


def _lit_source(paper: dict[str, Any], row: dict[str, str], accessed: str) -> dict[str, Any]:
    credit = row["locator"] + (f"; {row['note']}" if row["note"] else "")
    return {
        "arxiv": paper["arxiv"],
        "title": paper["title"],
        "authors": list(paper["authors"]),
        "year": paper["year"],
        "accessed": accessed,
        "credit_note": credit[:CREDIT_MAX],
    }


def _attaining_lit_sources(
    group: list[dict[str, str]], lit: int, papers: dict[str, dict[str, Any]], accessed: str
) -> list[dict[str, Any]]:
    """One literature source per paper attaining ``lit``, smallest record_id per paper."""
    by_paper: dict[str, dict[str, str]] = {}
    for row in sorted(group, key=lambda r: r["record_id"]):
        if int(row["value"]) == lit:
            by_paper.setdefault(row["paper_key"], row)
    sources: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for key, row in by_paper.items():
        src = _lit_source(papers[key], row, accessed)
        if _src_id(src) in seen_ids:
            continue
        seen_ids.add(_src_id(src))
        sources.append(src)
    return sources


def _fresh_entry(
    cid: str, side: str, lit: int, q: int, n: int, k: int,
    sources: list[dict[str, Any]], group: list[dict[str, str]],
    papers: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    sources = sorted(sources, key=_order_key)
    first = sources[0]
    row = min(
        (r for r in group
         if papers[r["paper_key"]]["arxiv"] == first["arxiv"] and int(r["value"]) == lit),
        key=lambda r: r["record_id"],
    )
    cited = ", ".join(f"arXiv:{s['arxiv']}" for s in sources)
    direction = "lower" if side == "d_lower" else "upper"
    bound = ">=" if side == "d_lower" else "<="
    proves = (
        f"Literature-cited {direction} bound d {bound} {lit} for [[{n}, {k}]]_{q} "
        f"as stated in {cited}; not certified (L0, not rechecked)."
    )
    return {
        "value": lit,
        "trust_level": "L0",
        "source_type": "paper_claim",
        "source_claim_id": f"arxiv:{first['arxiv']}#{row['claim_slug']}",
        "sources": sources,
        "scope": {
            "code_family": "additive_stabilizer",
            "distance_mode": "pure" if k == 0 else "degenerate",
            "proves": proves,
        },
    }


def _merged_entry(
    entry: dict[str, Any], sources: list[dict[str, Any]], q: int, n: int, k: int
) -> dict[str, Any]:
    """E with attaining literature sources folded in; E's shape and scope are kept."""
    merged = copy.deepcopy(entry)
    combined = list(merged.get("sources") or [])
    index = {_src_id(s): i for i, s in enumerate(combined)}
    for src in sorted(sources, key=_order_key):
        sid = _src_id(src)
        if sid in index:
            combined[index[sid]] = src  # on an arXiv collision the literature dict wins
        else:
            index[sid] = len(combined)
            combined.append(src)
    combined.sort(key=_order_key)  # stable
    merged["sources"] = combined

    scope = merged.get("scope")
    if not isinstance(scope, dict):
        scope = {"code_family": "additive_stabilizer", "distance_mode": "pure" if k == 0 else "degenerate",
                 "proves": ""}
        merged["scope"] = scope
    ids = [f"arXiv:{s['arxiv']}" for s in sorted(sources, key=_order_key)]
    proves = str(scope.get("proves", ""))
    missing = [x for x in ids if x not in proves]
    if missing:
        appendix = " Also stated in " + ", ".join(missing) + " (literature-cited, not certified)."
        if len(proves) + len(appendix) > PROVES_MAX:
            proves = proves[: PROVES_MAX - len(appendix)]
        scope["proves"] = proves + appendix
    return merged


def _with_claimed(rec: dict[str, Any], claimed: dict[str, Any]) -> dict[str, Any]:
    """Set ``claimed``, inserting it immediately before ``certified`` when absent."""
    if "claimed" in rec:
        rec["claimed"] = claimed
        return rec
    out: dict[str, Any] = {}
    inserted = False
    for key, value in rec.items():
        if not inserted and key == "certified":
            out["claimed"] = claimed
            inserted = True
        out[key] = value
    if not inserted:
        out["claimed"] = claimed
    return out


# ---------------------------------------------------------------- main


def import_literature(root: Path, *, write: bool = True) -> dict:
    """Import evidence/literature into cells and claims/arxiv; return a result dict."""
    root = Path(root)
    papers_doc = yaml.safe_load((root / "evidence" / "literature" / "papers.yaml").read_text(encoding="utf-8"))
    accessed = str(papers_doc["accessed"])
    papers: dict[str, dict[str, Any]] = {p["key"]: p for p in papers_doc["papers"]}
    with (root / "evidence" / "literature" / "records.csv").open(encoding="utf-8", newline="") as fh:
        rows = list(csv.DictReader(fh))

    # Scope and skip filter.
    in_scope: list[dict[str, str]] = []
    skipped: list[dict[str, str]] = []
    for row in rows:
        q, n, k = int(row["q"]), int(row["n"]), int(row["k"])
        if row["action"] == "skip":
            skipped.append({"record_id": row["record_id"], "reason": row["skip_reason"]})
        elif not (q in GRID_Q and N_MIN <= n <= N_MAX and 0 <= k <= n):
            skipped.append({"record_id": row["record_id"], "reason": "out of grid scope"})
        else:
            if row["paper_key"] not in papers:
                raise ValueError(
                    f"record {row['record_id']}: unknown paper_key {row['paper_key']!r}"
                )
            in_scope.append(row)

    # Existing cell records (cell_id -> parsed record). Certified data is read-only here.
    existing: dict[str, dict[str, Any]] = {}
    cells_dir = root / "cells"
    if cells_dir.is_dir():
        for path in sorted(cells_dir.rglob("*.yaml")):
            rec = yaml.safe_load(path.read_text(encoding="utf-8"))
            existing[rec["cell_id"]] = rec

    # Fail closed on contradictions before planning any write.
    by_cell: dict[str, dict[str, list[dict[str, str]]]] = defaultdict(lambda: {"lo": [], "up": []})
    for row in in_scope:
        q, n, k = int(row["q"]), int(row["n"]), int(row["k"])
        by_cell[_cell_id(q, n, k)]["lo" if row["direction"] == "lower" else "up"].append(row)
    offenders: list[str] = []
    for cid, sides in sorted(by_cell.items()):
        cert = (existing.get(cid) or {}).get("certified") or {}
        cert_upper = (cert.get("d_upper") or {}).get("value")
        cert_lower = (cert.get("d_lower") or {}).get("value")
        for row in sides["lo"]:
            if cert_upper is not None and int(row["value"]) > cert_upper:
                offenders.append(row["record_id"])
        for row in sides["up"]:
            if cert_lower is not None and int(row["value"]) < cert_lower:
                offenders.append(row["record_id"])
        if sides["lo"] and sides["up"]:
            lo_max = max(int(r["value"]) for r in sides["lo"])
            up_min = min(int(r["value"]) for r in sides["up"])
            if lo_max > up_min:
                offenders.extend(r["record_id"] for r in sides["lo"] if int(r["value"]) == lo_max)
                offenders.extend(r["record_id"] for r in sides["up"] if int(r["value"]) == up_min)
    if offenders:
        seen: set[str] = set()
        ids = [x for x in offenders if not (x in seen or seen.add(x))]
        raise ValueError("literature values contradict certified or other literature data; "
                         f"record ids: {', '.join(ids)}")

    # Per (cell, side) outcome and entry construction.
    by_side: dict[tuple[str, str], list[dict[str, str]]] = defaultdict(list)
    for row in in_scope:
        q, n, k = int(row["q"]), int(row["n"]), int(row["k"])
        by_side[(_cell_id(q, n, k), SIDES[row["direction"]])].append(row)

    imported: list[str] = []
    dominated: list[dict[str, str]] = []
    replaced: list[dict[str, Any]] = []
    planned: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)  # cid -> side -> plan
    for (cid, side), group in sorted(by_side.items()):
        lower = side == "d_lower"
        values = [int(r["value"]) for r in group]
        lit = max(values) if lower else min(values)
        rec = existing.get(cid) or {}
        entry = (rec.get("claimed") or {}).get(side)
        cert = (rec.get("certified") or {}).get(side)
        certified_value = cert.get("value") if cert else None
        weaker = (lambda a, b: a < b) if lower else (lambda a, b: a > b)
        if certified_value is not None and weaker(lit, certified_value):
            action, reason_all = "skip", "weaker than certified"
        elif entry is not None and weaker(lit, entry["value"]):
            action, reason_all = "keep", "weaker than existing claimed bound"
        elif entry is not None and entry.get("source_type") == "analytic_bound" and entry.get("value") == lit:
            action, reason_all = "keep", "equal to existing analytic bound"
        elif entry is not None and entry.get("value") == lit:
            action, reason_all = "merge", None
        else:
            action, reason_all = "fresh", None
            if entry is not None:
                replaced.append({"cell_id": cid, "side": side,
                                 "old_value": entry["value"], "new_value": lit})
        for row in group:
            if reason_all is not None:
                dominated.append({"record_id": row["record_id"], "reason": reason_all})
            elif int(row["value"]) == lit:
                imported.append(row["record_id"])
            else:
                dominated.append({"record_id": row["record_id"], "reason": "weaker literature value"})
        if action in ("merge", "fresh"):
            q, n, k = (int(x) for x in _CELL_ID_RE.fullmatch(cid).groups())  # type: ignore[union-attr]
            sources = _attaining_lit_sources(group, lit, papers, accessed)
            if action == "fresh":
                new_entry = _fresh_entry(cid, side, lit, q, n, k, sources, group, papers)
            else:
                new_entry = _merged_entry(entry, sources, q, n, k)
            planned[cid][side] = {"action": action, "entry": new_entry}

    # Cell plans and writes.
    writes: dict[str, str] = {}
    cells_created: list[str] = []
    cells_updated: list[str] = []
    for cid, side_plans in sorted(planned.items()):
        q, n, k = (int(x) for x in _CELL_ID_RE.fullmatch(cid).groups())  # type: ignore[union-attr]
        base = existing.get(cid)
        if base is None:
            rec: dict[str, Any] = {
                "schema_version": SCHEMA_VERSION,
                "record_type": "cell",
                "cell_id": cid,
                "parameters": {"q": q, "n": n, "k": k},
                "default_family": "additive_stabilizer",
            }
            claimed_old: dict[str, Any] | None = None
        else:
            rec = copy.deepcopy(base)
            claimed_old = copy.deepcopy(rec.get("claimed"))
        claimed_new: dict[str, Any] = {}
        for side in ("d_lower", "d_upper"):
            plan = side_plans.get(side)
            if plan is not None:
                claimed_new[side] = plan["entry"]
            elif isinstance(claimed_old, dict) and side in claimed_old:
                claimed_new[side] = claimed_old[side]
        if claimed_old is not None and claimed_new == claimed_old:
            continue  # parsed claimed mapping unchanged: never rewrite the file
        rec = _with_claimed(rec, claimed_new)
        rel = _cell_rel(q, n, k)
        text = _dump(rec)
        if base is None:
            cells_created.append(cid)
            writes[rel] = text
        else:
            current = (root / rel).read_bytes()
            if current != text.encode("utf-8"):
                cells_updated.append(cid)
                writes[rel] = text

    # Claim and paper files.
    claims_meta: dict[tuple[str, str], tuple[dict[str, Any], dict[str, Any]]] = {}
    for paper in papers.values():
        if not paper.get("arxiv"):
            continue
        for claim in paper["claims"]:
            claims_meta[(paper["arxiv"], claim["slug"])] = (paper, claim)

    linked: dict[tuple[str, str], set[str]] = defaultdict(set)
    claim_rows_by_key: dict[tuple[str, str], list[dict[str, str]]] = defaultdict(list)
    paper_keys_used: set[str] = set()
    for row in in_scope:
        paper = papers[row["paper_key"]]
        if not paper.get("arxiv"):
            continue
        paper_keys_used.add(row["paper_key"])
        q, n, k = int(row["q"]), int(row["n"]), int(row["k"])
        linked[(paper["arxiv"], row["claim_slug"])].add(_cell_id(q, n, k))
        claim_rows_by_key[(paper["arxiv"], row["claim_slug"])].append(row)

    def _expected_bound_table_rows(rows_for_claim: list[dict[str, str]]) -> list[dict[str, Any]]:
        by_pair: dict[tuple[str, str], list[dict[str, str]]] = defaultdict(list)
        for r in rows_for_claim:
            by_pair[(_cell_id(int(r["q"]), int(r["n"]), int(r["k"])), r["direction"])].append(r)
        ordered_pairs = sorted(
            by_pair.items(),
            key=lambda kv: (
                *(int(x) for x in _CELL_ID_RE.fullmatch(kv[0][0]).groups()),  # type: ignore[union-attr]
                0 if kv[0][1] == "lower" else 1,
            ),
        )
        expected_rows: list[dict[str, Any]] = []
        for (cid, direction), grp in ordered_pairs:
            vals = [int(r["value"]) for r in grp]
            target = max(vals) if direction == "lower" else min(vals)
            chosen = min((r for r in grp if int(r["value"]) == target), key=lambda r: r["record_id"])
            qn, nn, kn = int(chosen["q"]), int(chosen["n"]), int(chosen["k"])
            note = chosen.get("note", "").strip()
            loc = (chosen["locator"].strip() + (f"; {note}" if note else ""))[:CREDIT_MAX]
            expected_rows.append(
                {
                    "cell_id": cid,
                    "q": qn,
                    "n": nn,
                    "k": kn,
                    "direction": direction,
                    "value": target,
                    "code_family": str(chosen.get("code_family") or "additive_stabilizer"),
                    "distance_mode": str(chosen.get("distance_mode") or ("pure" if kn == 0 else "degenerate")),
                    "locator": loc,
                }
            )
        return expected_rows

    claim_files: list[str] = []
    paper_files: list[str] = []
    for (arxiv, slug), cell_ids in sorted(linked.items()):
        if (arxiv, slug) not in claims_meta:
            raise ValueError(f"no claim {slug!r} in paper arXiv:{arxiv} of the literature evidence")
        paper, meta = claims_meta[(arxiv, slug)]
        ordered = sorted(cell_ids, key=lambda c: tuple(int(x) for x in _CELL_ID_RE.fullmatch(c).groups()))  # type: ignore[union-attr]
        mode = "pure" if all(c.endswith("-k0") for c in ordered) else "degenerate"
        source_dict = {
            "arxiv": arxiv,
            "title": paper["title"],
            "authors": list(paper["authors"]),
            "year": paper["year"],
            "accessed": accessed,
            "locator": meta["locator"],
        }
        rel = f"claims/arxiv/{arxiv}/{slug}.yaml"
        claim_files.append(rel)
        current = root / rel
        if current.is_file():
            existing_claim = yaml.safe_load(current.read_text(encoding="utf-8"))
            if (
                isinstance(existing_claim, dict)
                and existing_claim.get("claim_id") == f"arxiv:{arxiv}#{slug}"
                and existing_claim.get("source") == source_dict
                and isinstance(existing_claim.get("statement"), dict)
                and existing_claim["statement"].get("kind") == "bound_table"
                and existing_claim["statement"].get("linked_cells") == ordered
                and existing_claim["statement"].get("cell_bounds")
                == _expected_bound_table_rows(claim_rows_by_key[(arxiv, slug)])
            ):
                continue
        rec = {
            "schema_version": SCHEMA_VERSION,
            "record_type": "paper_claim",
            "claim_id": f"arxiv:{arxiv}#{slug}",
            "source": source_dict,
            "statement": {
                "kind": meta["kind"],
                "linked_cells": ordered,
                "declared_scope": {"code_family": "additive_stabilizer", "distance_mode": mode,
                                   "assumptions": [], "proves": meta["proves"]},
                "summary": meta["summary"],
            },
            "status": "literature-cited",
            "highest_trust_level": "L0",
            "verifications": [],
            "disputes": [],
        }
        text = _dump(rec)
        if not current.is_file() or current.read_bytes() != text.encode("utf-8"):
            writes[rel] = text

    for key in sorted(paper_keys_used):
        paper = papers[key]
        arxiv = paper["arxiv"]
        rec = {
            "schema_version": SCHEMA_VERSION,
            "record_type": "paper_metadata",
            "source": {"arxiv": arxiv, "title": paper["title"], "authors": list(paper["authors"]),
                       "year": paper["year"], "accessed": accessed},
        }
        rel = f"claims/arxiv/{arxiv}/paper.yaml"
        paper_files.append(rel)
        text = _dump(rec)
        current = root / rel
        if not current.is_file() or current.read_bytes() != text.encode("utf-8"):
            writes[rel] = text

    if write:
        for rel, text in writes.items():
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")

    return {
        "records_total": len(rows),
        "imported": sorted(imported),
        "dominated": sorted(dominated, key=lambda d: d["record_id"]),
        "skipped": sorted(skipped, key=lambda d: d["record_id"]),
        "replaced": sorted(replaced, key=lambda d: (d["cell_id"], d["side"])),
        "cells_created": sorted(cells_created),
        "cells_updated": sorted(cells_updated),
        "claim_files": sorted(claim_files),
        "paper_files": sorted(paper_files),
        "changed_files": sorted(writes),
    }


# ---------------------------------------------------------------- CLI


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", default=None, help="repository root (default: the repository containing this script)")
    parser.add_argument("--check", action="store_true", help="write nothing; exit 1 if files would change")
    args = parser.parse_args(argv)
    root = Path(args.root).resolve() if args.root else Path(__file__).resolve().parents[1]
    try:
        result = import_literature(root, write=not args.check)
    except ValueError as exc:
        print(f"import_literature: {exc}", file=sys.stderr)
        return 2
    if args.check:
        if result["changed_files"]:
            print("import_literature: would change "
                  f"{len(result['changed_files'])} file(s): "
                  + ", ".join(result["changed_files"][:5]) + (" ..." if len(result["changed_files"]) > 5 else ""),
                  file=sys.stderr)
            return 1
        return 0
    print(f"import_literature: {len(result['imported'])} imported, {len(result['dominated'])} dominated, "
          f"{len(result['skipped'])} skipped, {len(result['replaced'])} replaced, "
          f"{len(result['cells_created'])} cells created, {len(result['cells_updated'])} cells updated, "
          f"{len(result['claim_files'])} claim files, {len(result['paper_files'])} paper files, "
          f"{len(result['changed_files'])} files changed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
