"""Deterministic static site builder for CertBounds."""

from __future__ import annotations

from dataclasses import dataclass, replace
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
from typing import Any

from certbounds.cli import default_repo_root
from certbounds.schemas import SCHEMA_FILES, default_schemas_dir, load_schema_bundle, validate_record_schema
from certbounds.semantics import validate_record_semantics
from certbounds.site.config import (
    DEFAULT_SITE_BASE_URL,
    DEFAULT_SITE_BASE_URL_IS_PLACEHOLDER,
    SiteConfig,
    is_placeholder_url,
    make_site_config,
    normalize_base_url,
)
from certbounds.site.data import (
    SiteDataset,
    V1_Q_VALUES,
    build_cells_csv,
    build_claims_csv,
    build_gaps_csv,
    build_gaps_feed,
    build_grid_feed,
    build_records_feed,
    build_index_feed,
    build_literature_cited_feed,
    build_left_to_certify_csv,
    build_paper_feed,
    cell_legacy_relpath,
    cell_pretty_relpath,
    cell_pretty_url_path,
    load_site_dataset,
)
from certbounds.site.evidence import evidence_feeds
from certbounds.site.expanded import (
    build_expanded_union,
    expanded_paper_feeds,
    render_expanded_page,
    split_expanded_bounds_by_q,
)
from certbounds.site.extended import build_extended_union, render_extended_page
from certbounds.site.highlights import build_highlights_feed
from certbounds.site.render import (
    atlas_metadata,
    render_cell_page,
    render_grid_page,
    render_highlights_page,
    render_paper_scorecard_page,
    render_papers_index_page,
    render_robots_txt,
    render_sitemap_xml,
)

DEFAULT_GRID_Q = 4
_MANAGED_TOP_ENTRIES: tuple[str, ...] = (
    "index.html",
    "llms.txt",
    "robots.txt",
    "sitemap.xml",
    "LICENSE",
    "LICENSE-DATA",
    "q2",
    "q3",
    "q4",
    "cells",
    "extended",
    "expanded",
    "atlas",
    "highlights",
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
    site_base_url: str = DEFAULT_SITE_BASE_URL
    site_base_url_is_placeholder: bool = DEFAULT_SITE_BASE_URL_IS_PLACEHOLDER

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
            "site_base_url": self.site_base_url,
            "site_base_url_is_placeholder": self.site_base_url_is_placeholder,
        }


def _dump_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")


def _base_prefix(rel_posix_path: str) -> str:
    depth = len(Path(rel_posix_path).parts) - 1
    return "../" * depth


_MANAGED_Q_DIR_RE = re.compile(r"^q[0-9]+$")


def _clean_managed_entries(out_dir: Path) -> None:
    if not out_dir.exists():
        return
    for name in _MANAGED_TOP_ENTRIES:
        target = out_dir / name
        if target.is_dir():
            shutil.rmtree(target)
        elif target.exists() or target.is_symlink():
            target.unlink()
    for child in list(out_dir.iterdir()):
        if child.is_dir() and _MANAGED_Q_DIR_RE.fullmatch(child.name):
            shutil.rmtree(child)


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
    cert_cache: dict[tuple[Path, str, bool], tuple[dict[str, Any] | None, tuple[Any, ...]]] = {}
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
            cert_cache=cert_cache,  # type: ignore[arg-type]
        )
        errors.extend(d.format() for d in s_diags + sem_diags)

    for paper in dataset.papers:
        source = paper.paper_record.get("source") or {}
        can_validate_paper = paper.entry_kind == "scored" or all(
            source.get(key) for key in ("title", "authors", "year")
        )
        if can_validate_paper:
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
                cert_cache=cert_cache,  # type: ignore[arg-type]
            )
            errors.extend(d.format() for d in c_diags + c_sem)

    if errors:
        preview = "; ".join(errors[:5])
        raise ValueError(f"Site dataset failed schema/semantic validation ({len(errors)} issue(s)): {preview}")


def build_site(
    repo_root: Path,
    out_dir: Path | None = None,
    *,
    base_url: str | None = None,
    config: SiteConfig | None = None,
    dataset: SiteDataset | None = None,
    validate: bool = True,
) -> SiteBuildResult:
    """Build the complete static CertBounds site deterministically into out_dir."""
    root = repo_root.resolve()
    target_dir = (out_dir if out_dir is not None else (root / "site" / "_build")).resolve()
    if config is not None:
        if base_url is not None:
            norm = normalize_base_url(base_url)
            site_config = replace(
                config,
                base_url=norm,
                is_placeholder_base_url=is_placeholder_url(norm),
            )
        else:
            site_config = config
    else:
        site_config = make_site_config(base_url)

    schemas_dir = _resolve_schemas_dir(root)
    if dataset is None:
        dataset = load_site_dataset(root)
    if validate:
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

    # 3. Copy static CSS / JS / SVG / PNG assets
    assets_dir = _resolve_assets_dir(root)
    for asset_path in sorted(assets_dir.rglob("*")):
        if asset_path.is_file():
            rel = asset_path.relative_to(assets_dir).as_posix()
            _write_bytes(f"assets/{rel}", asset_path.read_bytes())

    # 4. Emit JSON and CSV feeds (protocol §1.1 + stable tabular exports)
    index_feed = build_index_feed(dataset)
    gaps_feed = build_gaps_feed(dataset)
    lit_feed = build_literature_cited_feed(dataset)
    highlights_feed = build_highlights_feed(dataset)
    # Reuse the checked upper's profile, never a narrower subfamily obstruction.
    proof_docs = {
        entry["cell_id"]: group["doc_relpath"]
        for group in highlights_feed["obstruction_groups"] if group["doc_relpath"]
        for entry in group["entries"]
    }

    _write_bytes("api/index.json", _dump_json_bytes(index_feed))
    _write_bytes("api/gaps.json", _dump_json_bytes(gaps_feed))
    _write_bytes("api/literature-cited-claims.json", _dump_json_bytes(lit_feed))
    _write_bytes("api/highlights.json", _dump_json_bytes(highlights_feed))
    _write_text("api/cells.csv", build_cells_csv(dataset))
    _write_text("api/claims.csv", build_claims_csv(dataset))
    _write_text("api/gaps.csv", build_gaps_csv(dataset))
    _write_text("api/left-to-certify.csv", build_left_to_certify_csv(dataset))

    grid_gzip_bytes: dict[int, int] = {}
    for q in V1_Q_VALUES:
        grid_feed = build_grid_feed(dataset, q)
        # Compact encoding keeps the grid shard under the protocol's 40 KB gzipped cap
        # now that every diagonal slot (k = n, k = n - 1) carries a full cell record.
        raw = (json.dumps(grid_feed, separators=(",", ":"), sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
        grid_gzip_bytes[q] = len(gzip.compress(raw, mtime=0))
        _write_bytes(f"api/grid-q{q}.json", raw)
        records = build_records_feed(dataset, q, repo_url=site_config.repo_url, proof_docs=proof_docs)
        _write_bytes(f"api/records-q{q}.json", _dump_json_bytes(records))

    for paper in dataset.papers:
        paper_feed = build_paper_feed(paper)
        _write_bytes(f"api/papers/{paper.paper_key}.json", _dump_json_bytes(paper_feed))

    extended_union = build_extended_union(root, dataset)
    has_extended = extended_union is not None
    ext_summary_for_pages = extended_union[0] if extended_union is not None else None
    if extended_union is not None:
        ext_summary, ext_bounds = extended_union
        _write_bytes("api/extended/summary.json", _dump_json_bytes(ext_summary))
        _write_bytes(
            "api/extended/bounds.json",
            (json.dumps(ext_bounds, separators=(",", ":"), sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8"),
        )

    expanded_union = build_expanded_union(root, dataset)
    has_expanded = expanded_union is not None
    if expanded_union is not None:
        exp_summary, exp_bounds = expanded_union
        _write_bytes("api/expanded/summary.json", _dump_json_bytes(exp_summary))
        _write_bytes(
            "api/expanded/bounds.json",
            (json.dumps(exp_bounds, separators=(",", ":"), sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8"),
        )
        for name, proof in expanded_paper_feeds(root, exp_bounds):
            _write_bytes(name, _dump_json_bytes(proof))
        for q_val, q_feed in split_expanded_bounds_by_q(exp_bounds).items():
            _write_bytes(
                f"api/expanded/q{q_val}.json",
                (json.dumps(q_feed, separators=(",", ":"), sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8"),
            )

    # 5. Emit HTML views and collect canonical public URLs for sitemap.xml
    sitemap_urls: list[str] = []

    # Build the current table and the evidence behind every endpoint.
    explorer = ""
    if extended_union is not None:
        table = (root / "tables" / "atlas.csv").read_bytes().replace(b"\r\n", b"\n")
        if hashlib.sha256(table).hexdigest() != "d8fdb5f150fad9a2687f2362b5b0b37f3df3b5195fd7390acb7bb23f438a83c6":
            raise ValueError("Unexpected distance atlas data")
        for name, payload in evidence_feeds(root, dataset, table):
            _write_bytes(name, payload)
        template = (root / "site" / "explorer.html").read_text(encoding="utf-8")
        if (
            template.count("@@INTERVALS@@") != 1
            or template.count("@@EXPANDED_NAV@@") != 1
            or template.count("@@EXPANDED_FOOTER@@") != 1
            or template.count("@@EXPANDED_NOTE@@") != 1
        ):
            raise ValueError("Missing or repeated grid data marker")
        expanded_nav = expanded_note = expanded_footer = ""
        if expanded_union is not None:
            summary = expanded_union[0]
            expanded_nav = f'<a href="expanded/">Expanded (n&le;{summary["max_n"]})</a>'
            expanded_footer = ' · <a href="expanded/">Expanded archive</a>'
            expanded_note = (
                f' · <a href="expanded/">Explore {summary["total_cells"]:,} cells'
                f' through n = {summary["max_n"]} &rarr;</a>'
            )
        explorer = (
            template.replace("@@INTERVALS@@", table.decode("ascii"))
            .replace("@@EXPANDED_NAV@@", expanded_nav)
            .replace("@@EXPANDED_FOOTER@@", expanded_footer)
            .replace("@@EXPANDED_NOTE@@", expanded_note)
        )

    _write_text(
        "index.html",
        render_grid_page(
            dataset,
            DEFAULT_GRID_Q,
            base=_base_prefix("index.html"),
            config=site_config,
            is_home=True,
            explorer=explorer,
            has_extended=has_extended,
            has_expanded=has_expanded,
            extended_summary=ext_summary_for_pages,
        ),
    )
    sitemap_urls.append(site_config.abs_url(""))

    for q in V1_Q_VALUES:
        rel = f"q{q}/index.html"
        _write_text(
            rel,
            render_grid_page(
                dataset,
                q,
                base=_base_prefix(rel),
                config=site_config,
                is_home=False,
                has_extended=has_extended,
                has_expanded=has_expanded,
                extended_summary=ext_summary_for_pages,
            ),
        )
        sitemap_urls.append(site_config.abs_url(f"q{q}/"))

    for cell_id, summary in dataset.cells_by_id.items():
        pretty_rel = cell_pretty_relpath(summary.q, summary.n, summary.k)
        _write_text(
            pretty_rel,
            render_cell_page(
                dataset, summary, base=_base_prefix(pretty_rel), config=site_config,
                proof_doc=proof_docs.get(cell_id),
                has_extended=has_extended,
                has_expanded=has_expanded,
            ),
        )
        sitemap_urls.append(site_config.abs_url(cell_pretty_url_path(summary.q, summary.n, summary.k)))

        # Keep legacy /cells/<cell_id>/ route working (canonical points at the pretty URL)
        legacy_rel = cell_legacy_relpath(cell_id)
        _write_text(
            legacy_rel,
            render_cell_page(
                dataset, summary, base=_base_prefix(legacy_rel), config=site_config,
                proof_doc=proof_docs.get(cell_id),
                has_extended=has_extended,
                has_expanded=has_expanded,
            ),
        )

    highlights_rel = "highlights/index.html"
    _write_text(
        highlights_rel,
        render_highlights_page(
            dataset,
            base=_base_prefix(highlights_rel),
            config=site_config,
            has_extended=has_extended,
            has_expanded=has_expanded,
        ),
    )
    sitemap_urls.append(site_config.abs_url("highlights/"))

    if expanded_union is not None:
        exp_summary, _ = expanded_union
        exp_rel = "expanded/index.html"
        _write_text(
            exp_rel,
            render_expanded_page(
                exp_summary,
                dataset=dataset,
                script_sha256=hashlib.sha256((target_dir / "assets/expanded.js").read_bytes()).hexdigest(),
                base=_base_prefix(exp_rel),
                config=site_config,
                has_extended=has_extended,
            ),
        )
        sitemap_urls.append(site_config.abs_url("expanded/"))

    if extended_union is not None:
        ext_summary, _ = extended_union
        ext_rel = "extended/index.html"
        _write_text(
            ext_rel,
            render_extended_page(
                ext_summary, dataset=dataset, base=_base_prefix(ext_rel), config=site_config
            ),
        )
        sitemap_urls.append(site_config.abs_url("extended/"))

        # Historical comparison only. No atlas record enters the official feeds.
        page = (root / "site" / "atlas.html").read_text(encoding="utf-8")
        if page.count("@@INTERVALS@@") != 1 or page.count("@@METADATA@@") != 1:
            raise ValueError("Missing or repeated atlas template marker")
        page = page.replace("@@METADATA@@", atlas_metadata(site_config))
        _write_text("atlas/index.html", page.replace("@@INTERVALS@@", table.decode("ascii")))
        _write_bytes("atlas/intervals.csv", table)
        # The pinned comparison contains only integers and unquoted ASCII headers.
        current = [b"q,n,k,lower,upper"]
        for line in table.splitlines()[1:]:
            q, n, k, _, _, _, lower, upper = line.split(b",")
            current.append(b",".join((q, n, k, lower, upper)))
        _write_bytes("atlas/current.csv", b"\n".join(current) + b"\n")
        sitemap_urls.append(site_config.abs_url("atlas/"))

    papers_idx_rel = "papers/index.html"
    _write_text(
        papers_idx_rel,
        render_papers_index_page(
            dataset,
            base=_base_prefix(papers_idx_rel),
            config=site_config,
            has_extended=has_extended,
            has_expanded=has_expanded,
        ),
    )
    sitemap_urls.append(site_config.abs_url("papers/"))

    for paper in dataset.papers:
        rel = f"papers/{paper.paper_key}/index.html"
        _write_text(
            rel,
            render_paper_scorecard_page(
                dataset,
                paper,
                base=_base_prefix(rel),
                config=site_config,
                has_extended=has_extended,
                has_expanded=has_expanded,
            ),
        )
        sitemap_urls.append(site_config.abs_url(f"papers/{paper.paper_key}/"))

    # 6. Emit crawl discovery files (sitemap.xml + robots.txt)
    _write_text("sitemap.xml", render_sitemap_xml(sitemap_urls))
    _write_text("robots.txt", render_robots_txt(site_config))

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
        site_base_url=site_config.base_url,
        site_base_url_is_placeholder=bool(site_config.is_placeholder_base_url),
    )
