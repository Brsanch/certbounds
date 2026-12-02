#!/usr/bin/env python3
"""CLI for pinned qecc-dist-cnf-v1.2 DIMACS CNF generation and cake_lpr proof checking."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
from typing import Sequence

_REPO_ROOT = Path(__file__).resolve().parents[1]
_SRC_DIR = str(_REPO_ROOT / "src")
if _SRC_DIR not in sys.path:
    sys.path.insert(0, _SRC_DIR)

from certbounds.cnf import generate_distance_cnf  # noqa: E402
from certbounds.lrat import verify_unsat_with_cake_lpr  # noqa: E402
from certbounds.stabilizer import load_tableau_document, validate_stabilizer_tableau  # noqa: E402


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="gen_distance_cnf.py",
        description="Emit byte-deterministic qecc-dist-cnf-v1.2 DIMACS CNF and optionally check an LRAT proof with cake_lpr.",
    )
    parser.add_argument("path", type=Path, help="Path to *.cert.json or generator YAML/JSON file.")
    parser.add_argument("--q", type=int, default=None, help="Local qudit dimension q = p^m.")
    parser.add_argument("--n", type=int, default=None, help="Physical qudit count n.")
    parser.add_argument("--k", type=int, default=None, help="Logical qudit count k.")
    parser.add_argument("--d-target", type=int, default=None, help="Target distance d_target >= 1.")
    parser.add_argument(
        "--distance-mode",
        type=str,
        choices=["pure", "degenerate"],
        default=None,
        help="Distance mode ('pure' or 'degenerate').",
    )
    parser.add_argument("--linearity", type=str, default=None, help="Stabilizer linearity kind.")
    parser.add_argument("--out", type=Path, default=None, help="Write DIMACS CNF bytes to this file.")
    parser.add_argument(
        "--check-lrat",
        type=Path,
        default=None,
        help="Verify the emitted CNF against this LRAT/LPR proof file using cake_lpr.",
    )
    parser.add_argument("--cake-lpr", type=Path, default=None, help="Explicit path to cake_lpr binary.")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    label = str(args.path)

    try:
        field_spec, params, stabilizer, _ = load_tableau_document(
            args.path,
            q_override=args.q,
            n_override=args.n,
            k_override=args.k,
            linearity_override=args.linearity,
            distance_mode_override=args.distance_mode,
            d_target_override=args.d_target,
        )
    except Exception as exc:
        print(f"{label}:1 [load_error] {exc}", file=sys.stderr)
        return 1

    validated, diags = validate_stabilizer_tableau(field_spec, params, stabilizer, display_path=label)
    if diags or validated is None:
        for d in diags:
            print(d.format(), file=sys.stderr)
        return 1

    d_target = params.get("d_target")
    if d_target is None:
        print(f"{label}:/parameters/d_target [missing_d_target] Specify --d-target or include d_target in input", file=sys.stderr)
        return 1

    try:
        cnf = generate_distance_cnf(validated, str(params["distance_mode"]), d_target)
    except ValueError as exc:
        print(f"{label}:/parameters [cnf_error] {exc}", file=sys.stderr)
        return 1

    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(cnf.cnf_bytes)
    elif args.check_lrat is None:
        sys.stdout.buffer.write(cnf.cnf_bytes)

    if args.check_lrat is not None:
        res = verify_unsat_with_cake_lpr(
            cnf.cnf_bytes,
            lrat_path=args.check_lrat,
            cake_lpr_bin=args.cake_lpr,
            repo_root=_REPO_ROOT,
        )
        if not res.verified:
            print(f"{args.check_lrat}:1 [cake_lpr_failed] {res.error}", file=sys.stderr)
            return 1
        print(
            f"VERIFIED UNSAT: cnf={cnf.sha256} vars={cnf.num_vars} clauses={cnf.num_clauses} "
            f"checker={res.binary}"
        )

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
