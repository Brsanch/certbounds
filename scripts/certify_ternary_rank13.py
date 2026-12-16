#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Recompute the nine ternary rank-thirteen distance-seven exclusions."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds import ternary_rank13
from scripts.certify_binary_cases import install
from scripts.sync_literature_claims import sync_literature_claims

if __name__ == "__main__":
    install(ternary_rank13.TARGETS, "2026-12-16T03:34:00Z", profile=ternary_rank13)
    print(sync_literature_claims(ROOT)["changed_files"])
