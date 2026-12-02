#!/usr/bin/env python3
"""CLI checker for CertBounds v1 propagation rules, contrapositives, and DAG acyclicity (§4.1.2)."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
from typing import Sequence

_REPO_ROOT = Path(__file__).resolve().parents[1]
_SRC_DIR = str(_REPO_ROOT / "src")
if _SRC_DIR not in sys.path:
    sys.path.insert(0, _SRC_DIR)

from certbounds.propagation import load_cells_from_directories, validate_propagation_graph  # noqa: E402


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="check_propagation.py",
        description="Validate CertBounds v1 propagation rules, trust monotonicity, and global DAG acyclicity.",
    )
    parser.add_argument(
        "paths",
        nargs="+",
        type=Path,
        help="Cell directories or individual cell YAML files to validate together.",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=None,
        help="Repository root for relative diagnostic paths.",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    repo_root = args.root.resolve() if args.root is not None else _REPO_ROOT

    cells, load_diags = load_cells_from_directories(args.paths, repo_root=repo_root)
    diags = list(load_diags)
    diags.extend(validate_propagation_graph(cells))

    if diags:
        for d in diags:
            print(d.format(), file=sys.stderr)
        return 1

    print(f"OK: checked {len(cells)} cell(s), propagation graph acyclic and sound")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
