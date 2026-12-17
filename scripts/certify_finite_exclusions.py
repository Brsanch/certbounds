#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Reproduce the 16 additive stabilizer exclusions and their larger-distance duals."""

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
STAMP = "2026-12-16T13:45:00Z"


def main() -> None:
    sys.path.insert(0, str(ROOT))
    sys.path.insert(0, str(ROOT / "src"))

    from certbounds import binary_cubic, ternary_rank7, ternary_rank11
    from scripts.certify_binary_cases import install
    from scripts.sync_literature_claims import sync_literature_claims

    profiles = {module.PROFILE: module for module in (binary_cubic, ternary_rank11, ternary_rank7)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=profiles, action="append", help="Limit replay to this profile")
    args = parser.parse_args()
    for name in args.profile or profiles:
        module = profiles[name]
        install(module.TARGETS, STAMP, profile=module)
    print(sync_literature_claims(ROOT)["changed_files"])


if __name__ == "__main__":
    main()
