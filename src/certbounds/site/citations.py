"""Collect original-paper identifiers (DOI, arXiv, ISBN) cited in CertBounds data.

Catalog sites are not papers: CodeTables pages are ignored. Only structured
bibliographic keys are harvested, not identifiers mentioned in prose such as a
version archive DOI inside a credit note. Papers authored by people who also
maintain catalog pages are cited as papers.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Iterable, Mapping

from certbounds.paper_paths import paper_storage_key

_CATALOG_MARKERS = ("codetables",)
_ID_KEYS = ("doi", "arxiv", "isbn", "isbn13", "isbn10")


@dataclass
class CollectedCitation:
    kind: str  # "doi" | "arxiv" | "isbn"
    identifier: str
    title: str | None = None
    authors: tuple[str, ...] | None = None
    year: int | None = None
    cell_ids: set[str] = field(default_factory=set)

    @property
    def citation_id(self) -> str:
        return format_citation_id(self.kind, self.identifier)

    @property
    def paper_key(self) -> str:
        return paper_storage_key(self.kind, self.identifier)

    @property
    def display_id(self) -> str:
        if self.kind == "arxiv":
            return f"arXiv:{self.identifier}"
        if self.kind == "doi":
            return f"doi:{self.identifier}"
        return f"ISBN:{self.identifier}"


def format_citation_id(kind: str, identifier: str) -> str:
    if kind == "arxiv":
        return f"arxiv:{identifier}"
    if kind == "doi":
        return f"doi:{identifier}"
    return f"isbn:{identifier}"


def _is_catalog_record(obj: Mapping[str, Any]) -> bool:
    """True for catalog pages (CodeTables), which are not original papers.

    A record is a catalog page when it carries a codetables_url instead of a
    bibliographic identifier, or when any of its fields (other than the credit
    note) names the catalog. Author names never make a record a catalog page:
    papers written by catalog authors are cited as papers.
    """
    if obj.get("codetables_url") and not any(obj.get(k) for k in _ID_KEYS):
        return True
    blob = " ".join(str(v) for k, v in obj.items() if k != "credit_note" for v in _flatten(v)).lower()
    return any(marker in blob for marker in _CATALOG_MARKERS)


def _flatten(value: Any) -> list[Any]:
    if isinstance(value, (list, tuple)):
        out: list[Any] = []
        for item in value:
            out.extend(_flatten(item))
        return out
    if isinstance(value, dict):
        out = []
        for item in value.values():
            out.extend(_flatten(item))
        return out
    return [value]


def normalize_identifier(kind: str, raw: str) -> str:
    value = str(raw).strip()
    if kind == "doi":
        value = value.removeprefix("https://doi.org/").removeprefix("http://doi.org/")
        value = value.removeprefix("doi:").strip()
        return value
    if kind == "arxiv":
        value = value.removeprefix("https://arxiv.org/abs/").removeprefix("http://arxiv.org/abs/")
        if value.lower().startswith("arxiv:"):
            value = value[6:]
        return value.strip()
    return value.replace("-", "").replace(" ", "")


def _identifier_from_source(src: Mapping[str, Any]) -> tuple[str, str] | None:
    if src.get("arxiv"):
        return "arxiv", normalize_identifier("arxiv", str(src["arxiv"]))
    if src.get("doi"):
        return "doi", normalize_identifier("doi", str(src["doi"]))
    isbn = src.get("isbn") or src.get("isbn13") or src.get("isbn10")
    if isbn:
        return "isbn", normalize_identifier("isbn", str(isbn))
    return None


def _looks_like_source(obj: Mapping[str, Any]) -> bool:
    return any(key in obj and obj.get(key) for key in _ID_KEYS)


def iter_source_dicts(obj: Any) -> Iterable[Mapping[str, Any]]:
    if isinstance(obj, dict):
        if _looks_like_source(obj):
            yield obj
        for value in obj.values():
            yield from iter_source_dicts(value)
    elif isinstance(obj, list):
        for value in obj:
            yield from iter_source_dicts(value)


def _as_year(value: Any) -> int | None:
    if isinstance(value, int):
        return value
    if isinstance(value, str) and value.isdigit():
        return int(value)
    return None


def _as_authors(value: Any) -> tuple[str, ...] | None:
    if isinstance(value, list) and all(isinstance(item, str) and item.strip() for item in value):
        return tuple(item.strip() for item in value)
    if isinstance(value, str) and value.strip():
        return (value.strip(),)
    return None


def _merge_citation(target: CollectedCitation, src: Mapping[str, Any], cell_ids: Iterable[str]) -> None:
    title = src.get("title")
    if isinstance(title, str) and title.strip() and not target.title:
        target.title = title.strip()
    authors = _as_authors(src.get("authors"))
    if authors and not target.authors:
        target.authors = authors
    year = _as_year(src.get("year"))
    if year is not None and target.year is None:
        target.year = year
    target.cell_ids.update(cid for cid in cell_ids if cid)


def collect_citations(
    cell_records: Mapping[str, Mapping[str, Any] | None],
    extra_records: Iterable[Mapping[str, Any]] = (),
) -> dict[str, CollectedCitation]:
    """Harvest structured DOI / arXiv / ISBN citations from cell and paper/claim records."""
    found: dict[str, CollectedCitation] = {}

    def add(src: Mapping[str, Any], cell_ids: Iterable[str]) -> None:
        if _is_catalog_record(src):
            return
        ident = _identifier_from_source(src)
        if ident is None:
            return
        kind, identifier = ident
        if not identifier:
            return
        key = format_citation_id(kind, identifier)
        citation = found.get(key)
        if citation is None:
            citation = CollectedCitation(kind=kind, identifier=identifier)
            found[key] = citation
        _merge_citation(citation, src, cell_ids)

    for cell_id, record in cell_records.items():
        if not record:
            continue
        for src in iter_source_dicts(record):
            add(src, (cell_id,))

    for record in extra_records:
        linked = []
        statement = record.get("statement") if isinstance(record, dict) else None
        if isinstance(statement, dict):
            linked = [str(cid) for cid in statement.get("linked_cells", [])]
        for src in iter_source_dicts(record):
            add(src, linked)

    return dict(sorted(found.items()))


def citation_ids(citations: Mapping[str, CollectedCitation]) -> tuple[str, ...]:
    return tuple(citations)


def bibliography_source(citation: CollectedCitation) -> dict[str, Any]:
    """Build a venue-neutral source dict from known fields only; omit unknowns."""
    source: dict[str, Any] = {}
    source[citation.kind if citation.kind != "isbn" else "isbn"] = citation.identifier
    if citation.title:
        source["title"] = citation.title
    if citation.authors:
        source["authors"] = list(citation.authors)
    if citation.year is not None:
        source["year"] = citation.year
    return source
