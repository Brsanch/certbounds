"""Deterministic static site builder for CertBounds."""

from __future__ import annotations

from dataclasses import dataclass
import gzip
import json
from pathlib import Path
import shutil
from typing import Any

from certbounds.cli import default_repo_root
from certbounds.schemas import SCHEMA_FILES, default_schemas_dir, load_schema_bundle, validate_record_schema
from certbounds.semantics import validate_record_semantics
from certbounds.site.data import (
    SiteDataset,
    V1_Q_VALUES,
    build_gaps_feed,
    build_grid_feed,
    build_index_feed,
    build_literature_cited_feed,
    build_paper_feed,
    load_site_dataset,
)
from certbounds.site.render import (
    render_cell_page,
    render_grid_page,
    render_paper_scorecard_page,
    render_papers_index_page,
)

DEFAULT_GRID_Q = 4
_MANAGED_TOP_ENTRIES: tuple[str, ...] = (
    "index.html",
    "llms.txt",
    "LICENSE",
    "LICENSE-DATA",
    "q2",
    "q3",
    "q4",
    "cells",
    "papers",
    "api",
    "schemas",
    "assets",
)


@dataclass(frozen=True)
class SiteBuildResult:
    """Summary returned by build_site()."""

    out_dir: Path
    files_written: tuple[str, ...]
    cells_total: int
    papers_total: int
    claims_total: int
    gaps_total: int
    literature_cited_total: int
    grid_gzip_bytes: dict[int, int]

    def to_dict(self) -> dict[str, Any]:
        return {
            "out_dir": str(self.out_dir),
            "files_written_count": len(self.files_written),
            "cells_total": self.cells_total,
            "papers_total": self.papers_total,
            "claims_total": self.claims_total,
            "gaps_total": self.gaps_total,
            "literature_cited_total": self.literature_cited_total,
            "grid_gzip_bytes": {str(q): size for q, size in sorted(self.grid_gzip_bytes.items())},
        }


def _dump_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")


def _base_prefix(rel_posix_path: str) -> str:
    depth = len(Path(rel_posix_path).parts) - 1
    return "../" * depth


def _clean_managed_entries(out_dir: Path) -> None:
    if not out_dir.exists():
        return
    for name in _MANAGED_TOP_ENTRIES:
        target = out_dir / name
        if target.is_dir():
            shutil.rmtree(target)
        elif target.exists() or target.is_symlink():
            target.unlink()


def _resolve_schemas_dir(repo_root: Path) -> Path:
    candidate = repo_root / "schemas"
    if candidate.is_dir():
        return candidate
    return default_schemas_dir()


def _resolve_assets_dir(repo_root: Path) -> Path:
    candidate = repo_root / "site" / "assets"
    if candidate.is_dir():
        return candidate
    fallback = default_repo_root() / "site" / "assets"
    if fallback.is_dir():
        return fallback
    raise FileNotFoundError(f"Unable to locate site/assets directory under {repo_root} or {default_repo_root()}")


def _resolve_llms_txt(repo_root: Path) -> Path:
    candidate = repo_root / "llms.txt"
    if candidate.is_file():
        return candidate
    fallback = default_repo_root() / "llms.txt"
    if fallback.is_file():
        return fallback
    raise FileNotFoundError(f"Unable to locate llms.txt under {repo_root} or {default_repo_root()}")


def _validate_dataset_records(dataset: SiteDataset, schemas_dir: Path, repo_root: Path) -> None:
    """Validate all loaded cells, papers, and claims against v1.2 schemas and cross-file semantics."""
    bundle = load_schema_bundle(schemas_dir)
    cert_roots = [repo_root / "certificates"] if (repo_root / "certificates").is_dir() else []
    cells_map = {
        cid: (cid, summary.record)
        for cid, summary in dataset.cells_by_id.items()
        if summary.record is not None
    }
    errors: list[str] = []

    for cid, summary in dataset.cells_by_id.items():
        if summary.record is None:
            continue
        s_diags = validate_record_schema(summary.record, "cell", cid, bundle)
        sem_diags = validate_record_semantics(
            "cell",
            summary.record,
            display_path=cid,
            bundle=bundle,
            cert_roots=cert_roots,
            repo_root=repo_root,
            require_certificates=False,
        )
        errors.extend(d.format() for d in s_diags + sem_diags)

    for paper in dataset.papers:
        p_diags = validate_record_schema(paper.paper_record, "paper", paper.paper_key, bundle)
        errors.extend(d.format() for d in p_diags)
        for claim in paper.claims:
            claim_id = str(claim.get("claim_id", paper.paper_key))
            c_diags = validate_record_schema(claim, "claim", claim_id, bundle)
            c_sem = validate_record_semantics(
                "claim",
                claim,
                display_path=claim_id,
                bundle=bundle,
                cert_roots=cert_roots,
                repo_root=repo_root,
                require_certificates=False,
                cells=cells_map,
            )
            errors.extend(d.format() for d in c_diags + c_sem)

    if errors:
        preview = "; ".join(errors[:5])
        raise ValueError(f"Site dataset failed schema/semantic validation ({len(errors)} issue(s)): {preview}")


def build_site(repo_root: Path, out_dir: Path | None = None) -> SiteBuildResult:
    """Build the complete static CertBounds site deterministically into out_dir."""
    root = repo_root.resolve()
    target_dir = (out_dir if out_dir is not None else (root / "site" / "_build")).resolve()
    schemas_dir = _resolve_schemas_dir(root)
    dataset = load_site_dataset(root)
    _validate_dataset_records(dataset, schemas_dir, root)

    target_dir.mkdir(parents=True, exist_ok=True)
    _clean_managed_entries(target_dir)

    written: list[str] = []

    def _write_bytes(rel_posix: str, payload: bytes) -> None:
        dest = target_dir / rel_posix
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(payload)
        written.append(rel_posix)

    def _write_text(rel_posix: str, text: str) -> None:
        _write_bytes(rel_posix, text.encode("utf-8"))

    # 1. Copy verbatim llms.txt and license files
    llms_src = _resolve_llms_txt(root)
    _write_bytes("llms.txt", llms_src.read_bytes())
    for license_name in ("LICENSE", "LICENSE-DATA"):
        license_src = root / license_name
        if not license_src.is_file():
            raise FileNotFoundError(f"Missing {license_name} at {license_src}")
        _write_bytes(license_name, license_src.read_bytes())

    # 2. Copy all five v1.2 Draft 2020-12 JSON Schemas
    for _, filename in sorted(SCHEMA_FILES.items(), key=lambda kv: kv[1]):
        schema_path = schemas_dir / filename
        _write_bytes(f"schemas/{filename}", schema_path.read_bytes())

    # 3. Copy static CSS / JS assets
    assets_dir = _resolve_assets_dir(root)
    for asset_path in sorted(assets_dir.rglob("*")):
        if asset_path.is_file():
            rel = asset_path.relative_to(assets_dir).as_posix()
            _write_bytes(f"assets/{rel}", asset_path.read_bytes())

    # 4. Emit JSON feeds (protocol §1.1)
    index_feed = build_index_feed(dataset)
    gaps_feed = build_gaps_feed(dataset)
    lit_feed = build_literature_cited_feed(dataset)

    _write_bytes("api/index.json", _dump_json_bytes(index_feed))
    _write_bytes("api/gaps.json", _dump_json_bytes(gaps_feed))
    _write_bytes("api/literature-cited-claims.json", _dump_json_bytes(lit_feed))

    grid_gzip_bytes: dict[int, int] = {}
    for q in V1_Q_VALUES:
        grid_feed = build_grid_feed(dataset, q)
        raw = _dump_json_bytes(grid_feed)
        grid_gzip_bytes[q] = len(gzip.compress(raw, mtime=0))
        _write_bytes(f"api/grid-q{q}.json", raw)

    for paper in dataset.papers:
        paper_feed = build_paper_feed(paper)
        _write_bytes(f"api/papers/{paper.paper_key}.json", _dump_json_bytes(paper_feed))

    # 5. Emit HTML views
    # Root index.html defaults to q=4 grid (active dimension in grid-view.svg)
    _write_text("index.html", render_grid_page(dataset, DEFAULT_GRID_Q, base=_base_prefix("index.html")))

    for q in V1_Q_VALUES:
        rel = f"q{q}/index.html"
        _write_text(rel, render_grid_page(dataset, q, base=_base_prefix(rel)))

    for cell_id, summary in dataset.cells_by_id.items():
        rel = f"cells/{cell_id}/index.html"
        _write_text(rel, render_cell_page(dataset, summary, base=_base_prefix(rel)))

    papers_idx_rel = "papers/index.html"
    _write_text(papers_idx_rel, render_papers_index_page(dataset, base=_base_prefix(papers_idx_rel)))

    for paper in dataset.papers:
        rel = f"papers/{paper.paper_key}/index.html"
        _write_text(rel, render_paper_scorecard_page(dataset, paper, base=_base_prefix(rel)))

    written.sort()
    return SiteBuildResult(
        out_dir=target_dir,
        files_written=tuple(written),
        cells_total=len(dataset.cells_by_id),
        papers_total=len(dataset.papers),
        claims_total=len(dataset.claims_by_id),
        gaps_total=int(gaps_feed["count"]),
        literature_cited_total=int(lit_feed["count"]),
        grid_gzip_bytes=grid_gzip_bytes,
    )
