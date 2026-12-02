#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Run the CertBounds L3 Lean comparator (and its mutants) over cells/."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "src"))

from certbounds import lean_l3  # noqa: E402


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=REPO_ROOT)
    ap.add_argument("--report", type=Path, help="Run the comparator and write the JSON report here.")
    ap.add_argument("--mutants", action="store_true", help="Run Lean-level comparator mutants (all must fail closed).")
    ap.add_argument("--write-cells", action="store_true", help="Regenerate lean/CertBounds/Cells.lean from cells/.")
    ap.add_argument("--check-cells", action="store_true", help="Fail if lean/CertBounds/Cells.lean is stale.")
    ap.add_argument("--lake", default=None)
    args = ap.parse_args(argv)
    root = args.root.resolve()
    rc = 0

    obligations, errors = lean_l3.collect_cell_obligations(root)
    for e in errors:
        print(f"L3 FAIL-CLOSED: {e}", file=sys.stderr)
    if errors:
        rc = 1

    cells_path = root / lean_l3.CELLS_MODULE_REL
    rendered = lean_l3.render_cells_module(obligations)
    if args.write_cells:
        cells_path.write_text(rendered, encoding="utf-8")
        print(f"wrote {cells_path.relative_to(root)} ({len(obligations)} theorem(s))")
    if args.check_cells:
        current = cells_path.read_text(encoding="utf-8") if cells_path.is_file() else ""
        if current != rendered:
            print(f"{lean_l3.CELLS_MODULE_REL} is stale; run scripts/lean_l3_comparator.py --write-cells", file=sys.stderr)
            rc = 1
        else:
            print(f"{lean_l3.CELLS_MODULE_REL} matches cells/ ({len(obligations)} theorem(s))")

    if args.report is not None:
        report = lean_l3.run_comparator(root, lake=args.lake, obligations=obligations)
        if errors:
            report["errors"] = list(report.get("errors", [])) + errors
            report["ok"] = False
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        for entry in report["entries"]:
            print(f"[{entry['status']}] {entry['cell_id']} {entry['pointer']} {entry['lean_decl']} : {entry['statement']} -- {entry['detail']}")
        for e in report["errors"]:
            print(f"error: {e}", file=sys.stderr)
        print(f"comparator: {'OK' if report['ok'] else 'FAILED'} ({len(report['entries'])} obligation(s))")
        if not report["ok"]:
            rc = 1

    if args.mutants:
        base = obligations[0] if obligations else {
            "q": 4, "n": 9, "k": 1, "value": 5, "lean_decl": lean_l3.cell_decl_name(4, 9, 1),
        }
        res = lean_l3.run_lean_mutants(root, base, lake=args.lake)
        for r in res["results"]:
            flag = "ok" if r["as_expected"] else "UNEXPECTED"
            print(f"[{flag}] {r['mutant']}: comparator_passed={r['comparator_passed']} ({r['detail']})")
        for e in res["errors"]:
            print(f"error: {e}", file=sys.stderr)
        print(f"lean mutants: {'OK' if res['ok'] else 'FAILED'} ({len(res['results'])} case(s))")
        if not res["ok"]:
            rc = 1
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
