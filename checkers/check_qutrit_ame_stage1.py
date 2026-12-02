#!/usr/bin/env python3
"""Verify ONLY Stage-1 facts: the unique enumerator and LP infeasibility of
A_1..A_8 all vanishing. This does not by itself prove non-existence of any code.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Sequence

_REPO_ROOT = Path(__file__).resolve().parents[1]
_SRC_DIR = str(_REPO_ROOT / "src")
if _SRC_DIR not in sys.path:
    sys.path.insert(0, _SRC_DIR)

from certbounds.lp_bounds import (  # noqa: E402
    LpBoundsError,
    build_rows,
    rescale_archived_dual,
    rows_sha256,
    solve_unique_enumerator,
    verify_farkas,
)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--archive", type=Path,
        default=_REPO_ROOT / "evidence/qutrit-stabilizer-ame/ame_15_3_stage1.json",
        help="Path to the archived Stage-1 JSON.",
    )
    args = parser.parse_args(argv)
    try:
        raw = args.archive.read_bytes()
        archive = json.loads(raw)
        n, d = archive["n"], archive["d"]
        if type(n) is not int or type(d) is not int or (n, d) != (15, 8):
            raise LpBoundsError("Stage-1 archive requires n=15, d=8")
        if archive["sense"] != "A_eq x = b_eq, A_ub x <= b_ub, x >= 0":
            raise LpBoundsError("unsupported archived constraint sense")
        rows = build_rows(3, n, z=d)
        y_eq, y_ub = rescale_archived_dual(
            rows, archive["A_eq"], archive["b_eq"], archive["A_ub"], archive["b_ub"],
            archive["y_eq"], archive["y_ub"],
        )
        valid, reason = verify_farkas(rows, y_eq, y_ub)
        if not valid:
            raise LpBoundsError(reason)
        enumerator = solve_unique_enumerator(3, n, d)
        archived = archive["A_unique"]
        if (
            not isinstance(archived, list) or len(archived) != n + 1
            or any(type(value) is not int for value in archived)
        ):
            raise LpBoundsError("A_unique must contain n+1 integers, excluding bool")
        if enumerator is None or enumerator != archived:
            raise LpBoundsError("recomputed unique enumerator does not match A_unique")
        if enumerator[8] != 2 * math.comb(15, 8) or enumerator[8] != 12870:
            raise LpBoundsError("unique enumerator does not satisfy A_8 = 12870")
        digest = rows_sha256(rows)
    except (OSError, ValueError, TypeError, KeyError) as exc:
        print(f"Stage-1 check failed: {exc}", file=sys.stderr)
        return 1

    nonzero = sum(value != 0 for value in y_eq + y_ub)
    print(
        f"OK: Stage-1 ONLY: unique enumerator A_8=12870; "
        f"A_1..A_8 cannot all vanish together with the LP constraints; "
        f"canonical_dual_nonzero={nonzero}; rows_sha256={digest}; "
        f"file_sha256=sha256:{hashlib.sha256(raw).hexdigest()}; "
        "this certificate does not by itself prove non-existence of any code."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
