#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Certify two additive ququart ceilings and preserve prior Singleton proofs."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds import ququart_short
from scripts.certify_binary_cases import install
from scripts.sync_literature_claims import sync_literature_claims


if __name__ == "__main__":
    install(ququart_short.TARGETS, "2026-12-14T02:07:00Z", profile=ququart_short)
    print(sync_literature_claims(ROOT)["changed_files"])
