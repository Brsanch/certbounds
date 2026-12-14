#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate thirteen ququart ceilings and retain the previous proofs in history."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds import ququart_arc
from scripts.certify_binary_cases import install
from scripts.sync_literature_claims import sync_literature_claims

TARGETS = tuple((m+t, m-t, t+1) for m, last in ((14, 8), (15, 11)) for t in range(4, last+1))


if __name__ == "__main__":
    install(TARGETS, "2026-12-13T23:34:00Z", profile=ququart_arc)
    print(sync_literature_claims(ROOT)["changed_files"])
