#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Rebuild binary residue and shadow ceilings and synchronize the claims."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds import residue, shadow_pairs
from scripts import certify_binary_cases
from scripts.sync_literature_claims import sync_literature_claims


if __name__ == "__main__":
    certify_binary_cases.install(residue.TARGETS, "2026-12-13T15:37:00Z", profile=residue)
    certify_binary_cases.install(shadow_pairs.TARGETS, "2026-12-13T15:43:00Z", profile=shadow_pairs)
    print(sync_literature_claims(ROOT)["changed_files"])
