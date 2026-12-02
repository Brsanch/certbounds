#!/usr/bin/env python3
"""CLI checker for GF(q) stabilizer tableaus and logical witnesses (spec §5.1)."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
from typing import Sequence

_REPO_ROOT = Path(__file__).resolve().parents[1]
_SRC_DIR = str(_REPO_ROOT / "src")
if _SRC_DIR not in sys.path:
    sys.path.insert(0, _SRC_DIR)

from certbounds.stabilizer import (  # noqa: E402
    load_tableau_document,
    validate_logical_witness,
    validate_stabilizer_tableau,
)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="check_stabilizer.py",
        description="Validate a GF(q) stabilizer tableau (and optional logical witness) per spec §5.1.",
    )
    parser.add_argument("path", type=Path, help="Path to *.cert.json or generator YAML/JSON file.")
    parser.add_argument("--q", type=int, default=None, help="Local qudit dimension q = p^m.")
    parser.add_argument("--n", type=int, default=None, help="Number of physical qudits n.")
    parser.add_argument("--k", type=int, default=None, help="Number of logical qudits k.")
    parser.add_argument("--linearity", type=str, default=None, help="Stabilizer linearity kind.")
    parser.add_argument(
        "--distance-mode",
        type=str,
        choices=["pure", "degenerate"],
        default=None,
        help="Distance mode ('pure' or 'degenerate').",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    label = str(args.path)
    try:
        field_spec, params, stabilizer, logical_witness = load_tableau_document(
            args.path,
            q_override=args.q,
            n_override=args.n,
            k_override=args.k,
            linearity_override=args.linearity,
            distance_mode_override=args.distance_mode,
        )
    except Exception as exc:
        print(f"{label}:1 [load_error] {exc}", file=sys.stderr)
        return 1

    validated, diags = validate_stabilizer_tableau(field_spec, params, stabilizer, display_path=label)
    if validated is not None and logical_witness is not None:
        diags.extend(
            validate_logical_witness(
                validated,
                logical_witness,
                str(params.get("distance_mode", "")),
                display_path=label,
            )
        )

    if diags:
        for d in diags:
            print(d.format(), file=sys.stderr)
        return 1

    assert validated is not None
    print(
        f"OK: [[{validated.n}, {validated.k}]]_{validated.field.q} "
        f"({validated.linearity}, F_{validated.field.p}-rank={validated.r})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
