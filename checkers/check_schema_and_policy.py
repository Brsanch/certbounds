#!/usr/bin/env python3
"""Thin CLI entrypoint for CertBounds schema, semantic, and policy checks."""

from __future__ import annotations

from pathlib import Path
import sys

_REPO_ROOT = Path(__file__).resolve().parents[1]
_SRC_DIR = str(_REPO_ROOT / "src")
if _SRC_DIR not in sys.path:
    sys.path.insert(0, _SRC_DIR)

from certbounds.cli import main  # noqa: E402

if __name__ == "__main__":
    raise SystemExit(main())
