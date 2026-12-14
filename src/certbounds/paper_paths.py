# SPDX-License-Identifier: MIT
"""Map bibliographic identifiers to shared registry and scorecard paths."""

from urllib.parse import quote


def paper_storage_key(kind: str, identifier: str) -> str:
    """Keep ordinary identifiers readable and escape punctuation in legacy DOIs.

    Use ~HH for escaped bytes because URL clients decode %HH before file
    lookup. The DOI alphabet in common.schema.json excludes a literal tilde.
    The original source identifier remains authoritative for citations.
    """
    if kind == "doi":
        identifier = quote(identifier, safe="/").replace("%", "~")
    return f"{kind}/{identifier}"
