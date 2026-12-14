#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Rebuild the degenerate-distance upper bound at (3,11,2)."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds import ternary_shortening
from scripts.certify_binary_cases import install
from scripts.sync_literature_claims import sync_literature_claims

if __name__ == "__main__":
    install(((11, 2, 5),), "2026-12-11T23:45:00Z", profile=ternary_shortening)
    print(sync_literature_claims(ROOT)["changed_files"])
