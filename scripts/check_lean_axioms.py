#!/usr/bin/env python3
"""Fail closed if a Lean `#print axioms` report uses forbidden axioms or skips declarations."""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys

ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})
DEPENDS_RE = re.compile(
    r"^'?(?P<name>[^'\s]+)'? depends on axioms?:\s*\[(?P<axioms>[^\]]*)\]\s*$"
)
NONE_RE = re.compile(r"^'?(?P<name>[^'\s]+)'? does not depend on any axioms\.?\s*$")
AUDIT_PRINT_RE = re.compile(r"^#print\s+axioms\s+(?P<name>[A-Za-z0-9_'.]+)\s*$")


def parse_report(text: str) -> tuple[list[tuple[str, frozenset[str]]], list[tuple[int, str]]]:
    """Parse `#print axioms` output; return (parsed_entries, unexpected_lines)."""
    found: list[tuple[str, frozenset[str]]] = []
    unexpected: list[tuple[int, str]] = []
    for line_no, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        m = DEPENDS_RE.match(line)
        if m:
            axioms = frozenset(a.strip() for a in m.group("axioms").split(",") if a.strip())
            found.append((m.group("name").strip(), axioms))
            continue
        m = NONE_RE.match(line)
        if m:
            found.append((m.group("name").strip(), frozenset()))
            continue
        unexpected.append((line_no, raw))
    return found, unexpected


def parse_expected_audit_decls(audit_path: Path) -> list[str]:
    """Extract `#print axioms <decl>` targets from Audit.lean (ignoring block/line comments)."""
    raw = audit_path.read_text(encoding="utf-8")
    # Strip Lean nested/non-nested `/- ... -/` block comments and `-- ...` line comments
    cleaned = re.sub(r"/-.*?-/", "", raw, flags=re.DOTALL)
    expected: list[str] = []
    for raw_line in cleaned.splitlines():
        line = raw_line.split("--", 1)[0].strip()
        if not line:
            continue
        m = AUDIT_PRINT_RE.match(line)
        if m:
            expected.append(m.group("name"))
    return expected


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("report", nargs="?", help="Path to `#print axioms` output; stdin if omitted")
    parser.add_argument(
        "--audit-file",
        type=Path,
        default=None,
        help="Path to Audit.lean whose `#print axioms` declarations must match 1-for-1",
    )
    args = parser.parse_args(argv)
    text = Path(args.report).read_text(encoding="utf-8") if args.report else sys.stdin.read()
    results, unexpected = parse_report(text)

    failed = False
    if unexpected:
        for line_no, raw in unexpected:
            print(
                f"FAIL unexpected line {line_no} in `#print axioms` output: {raw!r}",
                file=sys.stderr,
            )
        failed = True

    if not results:
        print("check_lean_axioms: no theorems found in `#print axioms` output", file=sys.stderr)
        return 1

    if args.audit_file is not None:
        expected_decls = parse_expected_audit_decls(args.audit_file)
        if not expected_decls:
            print(
                f"check_lean_axioms: no `#print axioms` declarations found in {args.audit_file}",
                file=sys.stderr,
            )
            return 1
        actual_decls = [name for name, _ in results]
        if actual_decls != expected_decls:
            missing = [d for d in expected_decls if d not in set(actual_decls)]
            extra_decls = [d for d in actual_decls if d not in set(expected_decls)]
            print(
                f"FAIL declaration mismatch vs {args.audit_file}: "
                f"expected {len(expected_decls)}, got {len(actual_decls)} "
                f"(missing={missing}, extra={extra_decls})",
                file=sys.stderr,
            )
            failed = True

    for name, axioms in results:
        extra = axioms - ALLOWED
        shown = ", ".join(sorted(axioms)) if axioms else "(none)"
        if extra:
            print(
                f"FAIL {name}: axioms {{{shown}}} notsubseteq {{{', '.join(sorted(ALLOWED))}}}",
                file=sys.stderr,
            )
            failed = True
        else:
            print(f"OK {name}: {shown}")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
