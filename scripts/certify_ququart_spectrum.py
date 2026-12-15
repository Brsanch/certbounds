#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate the 27 additive ququart spectrum ceilings and preserve old proofs."""

from pathlib import Path
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from certbounds import ququart_spectrum
from scripts.certify_binary_cases import cell_path, install
from scripts.sync_literature_claims import sync_literature_claims


def main() -> None:
    install(ququart_spectrum.TARGETS, "2026-12-14T23:58:00Z", profile=ququart_spectrum)
    # Preserve the claim on the linear family, but remove the dated
    # assertion that the broader additive question is still open.
    for n, k in ((10, 2), (12, 2), (13, 1), (14, 0)):
        path = cell_path(ROOT, 4, n, k)
        cell = yaml.safe_load(path.read_bytes())
        scope = cell["claimed"]["d_upper"]["scope"]
        suffix = f" while F_2-additive d = {(n-k)//2+1} remains open."
        if scope["proves"].endswith(suffix):
            scope["proves"] = scope["proves"].removesuffix(suffix) + "."
            path.write_text(yaml.safe_dump(cell, sort_keys=False, width=100, allow_unicode=True),
                            encoding="utf-8")
    print(sync_literature_claims(ROOT)["changed_files"])


if __name__ == "__main__":
    main()
