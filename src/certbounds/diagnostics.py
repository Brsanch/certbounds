"""Structured diagnostics for schema, semantic, and policy checks."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable


@dataclass(frozen=True)
class Diagnostic:
    """Single validation or policy failure with file and line/JSON-pointer location."""

    path: str
    location: str
    code: str
    message: str

    def format(self) -> str:
        return f"{self.path}:{self.location} [{self.code}] {self.message}"


def json_pointer(parts: Iterable[str | int]) -> str:
    """Encode an iterable of path tokens as an RFC 6901 JSON Pointer."""
    escaped = [str(p).replace("~", "~0").replace("/", "~1") for p in parts]
    if not escaped:
        return "/"
    return "/" + "/".join(escaped)
