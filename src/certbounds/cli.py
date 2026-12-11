"""CLI for CertBounds schema validation, cross-file semantic gate, and policy linter."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any, Sequence

import yaml

from certbounds.diagnostics import Diagnostic
from certbounds.policy import (
    default_venue_hashes_path,
    hash_phrases_stream,
    lint_html_text,
    lint_markdown_text,
    lint_record_policy,
    lint_text,
    lint_yaml_comments,
    load_venue_hashes,
)
from certbounds.schemas import (
    SchemaBundle,
    _UniqueKeySafeLoader,
    default_schemas_dir,
    load_schema_bundle,
    validate_structured_file,
)
from certbounds.semantics import validate_record_semantics, verify_lrat_file

# Meta-documents that specify the policy linter's own blocked-word lists and synthetic negative examples.
# Salted venue-hash checks STILL run on these files; only self-referential pattern/tone rules are skipped under --all.
POLICY_SPEC_META_EXEMPT_PATHS: frozenset[str] = frozenset(
    {
        "docs/design/certbounds-agent-protocol-policy-linter-spec-v1.2.md",
    }
)

_PNG_MAGIC_BYTES = b"\x89PNG\r\n\x1a\n"

_IGNORED_DIRS = frozenset(
    {
        ".git",
        ".lake",
        ".venv",
        "venv",
        "__pycache__",
        ".pytest_cache",
        "node_modules",
        "third_party",
        "scratch",
        "_build",
        "_site",
    }
)


def _json_unique_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON object key: {key!r}")
        result[key] = value
    return result


def default_repo_root() -> Path:
    return Path(__file__).resolve().parents[2]


def _relative_label(path: Path, root: Path) -> str:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return str(path)


def _is_forbidden_cert_location(path: Path, repo_root: Path) -> bool:
    """Return True iff a .cert.json or .lrat artifact is placed inside cells/ or claims/."""
    resolved = path.resolve()
    root_resolved = repo_root.resolve()
    try:
        rel_parts = resolved.relative_to(root_resolved).parts
        return "cells" in rel_parts[:-1] or "claims" in rel_parts[:-1]
    except ValueError:
        parts = resolved.parts[:-1]
        for idx, part in enumerate(parts):
            if part in {"cells", "claims"} and (
                idx == len(parts) - 1 or "certificates" in parts[idx + 1 :]
            ):
                return True
        return False


def _discover_cert_roots(file_path: Path, repo_root: Path, extra_cert_dir: Path | None) -> list[Path]:
    roots: list[Path] = []
    if extra_cert_dir is not None:
        roots.append(extra_cert_dir)

    resolved = file_path.resolve()
    root_resolved = repo_root.resolve()
    inside_repo = False
    under_tests = False
    try:
        rel_parts = resolved.relative_to(root_resolved).parts
        inside_repo = True
        under_tests = bool(rel_parts and rel_parts[0] == "tests")
    except ValueError:
        inside_repo = False

    # Allow ancestor <parent>/certificates fallback ONLY outside repo_root or under tests/
    if not inside_repo or under_tests:
        for parent in resolved.parents:
            if inside_repo and parent == root_resolved:
                break
            candidate = parent / "certificates"
            if candidate.is_dir() and candidate not in roots:
                roots.append(candidate)

    default_certs = repo_root / "certificates"
    if default_certs not in roots:
        roots.append(default_certs)
    return roots


def check_file(
    path: Path,
    *,
    repo_root: Path,
    bundle: SchemaBundle,
    venue_hashes: frozenset[str],
    cert_dir: Path | None = None,
    require_certificates: bool = False,
    allow_meta_exempt: bool = False,
    cells_cache: dict[Path, tuple[dict[str, tuple[str, dict[str, Any]]], list[Diagnostic]]] | None = None,
    cert_cache: dict[tuple[Path, str, bool], tuple[dict[str, Any] | None, tuple[Diagnostic, ...]]] | None = None,
) -> list[Diagnostic]:
    """Validate a single file fail-closed according to its type."""
    label = _relative_label(path, repo_root)
    if not path.exists():
        return [Diagnostic(label, "1", "io_error", "File does not exist")]
    if not path.is_file():
        return [Diagnostic(label, "1", "io_error", "Target path is not a regular file")]

    name = path.name
    if name.endswith((".cert.json", ".lrat")) and _is_forbidden_cert_location(path, repo_root):
        return [
            Diagnostic(
                label,
                "/",
                "unexpected_certificate_location",
                f"Certificate/LRAT artifact {label!r} is forbidden inside cells/ or claims/; place artifacts under certificates/sha256/",
            )
        ]

    if name == "CITATION.cff":
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return [Diagnostic(label, "1", "io_error", f"Unable to read CITATION.cff: {exc}")]
        try:
            cff_data = yaml.load(text, Loader=_UniqueKeySafeLoader)
        except yaml.YAMLError as exc:
            return [Diagnostic(label, "1", "parse_error", f"Invalid YAML in CITATION.cff: {exc}")]
        if not isinstance(cff_data, dict):
            return [Diagnostic(label, "/", "parse_error", "CITATION.cff root must be a YAML mapping")]
        diags = lint_record_policy(cff_data, display_path=label, venue_hashes=venue_hashes)
        diags.extend(lint_yaml_comments(text, display_path=label, venue_hashes=venue_hashes))
        return diags

    if name.endswith((".yaml", ".yml", ".cert.json")):
        raw_yaml_text: str | None = None
        if name.endswith((".yaml", ".yml")):
            try:
                raw_yaml_text = path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return [Diagnostic(label, "1", "io_error", f"Unable to read file: {exc}")]

        schema_name, data, diags = validate_structured_file(
            path, bundle, display_path=label, repo_root=repo_root
        )
        if data is not None:
            if schema_name is not None:
                cert_roots = _discover_cert_roots(path, repo_root, cert_dir)
                diags.extend(
                    validate_record_semantics(
                        schema_name,
                        data,
                        display_path=label,
                        bundle=bundle,
                        cert_roots=cert_roots,
                        file_path=path,
                        repo_root=repo_root,
                        require_certificates=require_certificates,
                        cells_cache=cells_cache,
                        cert_cache=cert_cache,
                    )
                )
            diags.extend(
                lint_record_policy(
                    data,
                    display_path=label,
                    venue_hashes=venue_hashes,
                )
            )
        if raw_yaml_text is not None:
            diags.extend(
                lint_yaml_comments(
                    raw_yaml_text,
                    display_path=label,
                    venue_hashes=venue_hashes,
                )
            )
        return diags

    if name.endswith(".lrat"):
        return verify_lrat_file(path, display_path=label, repo_root=repo_root)

    if name.endswith((".md", ".lean", ".csv")) or name in {"llms.txt", "robots.txt", "LICENSE", "LICENSE-DATA"}:
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return [Diagnostic(label, "1", "io_error", f"Unable to read text file: {exc}")]
        # Official license legal code is scanned for venue names only.
        license_legal = name in {"LICENSE", "LICENSE-DATA"}
        check_structural = (not license_legal) and not (
            allow_meta_exempt and label in POLICY_SPEC_META_EXEMPT_PATHS
        )
        return lint_markdown_text(
            text,
            display_path=label,
            venue_hashes=venue_hashes,
            check_structural_and_tone=check_structural,
        )

    if name.endswith((".html", ".htm", ".svg", ".xml")):
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return [Diagnostic(label, "1", "io_error", f"Unable to read markup file: {exc}")]
        return lint_html_text(
            text,
            display_path=label,
            venue_hashes=venue_hashes,
        )

    if name.endswith(".png"):
        try:
            with path.open("rb") as fh:
                header = fh.read(len(_PNG_MAGIC_BYTES))
        except OSError as exc:
            return [Diagnostic(label, "1", "io_error", f"Unable to read PNG file: {exc}")]
        if not header:
            return [Diagnostic(label, "1", "invalid_png", "PNG file is empty")]
        if header != _PNG_MAGIC_BYTES:
            return [
                Diagnostic(
                    label,
                    "1",
                    "invalid_png",
                    "File with .png extension does not start with valid PNG magic bytes",
                )
            ]
        return []

    if name.endswith(".json"):
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return [Diagnostic(label, "1", "io_error", f"Unable to read JSON file: {exc}")]
        try:
            data = json.loads(text, object_pairs_hook=_json_unique_pairs)
        except (json.JSONDecodeError, ValueError) as exc:
            return [Diagnostic(label, "1", "parse_error", f"Invalid JSON: {exc}")]
        return lint_record_policy(
            data,
            display_path=label,
            venue_hashes=venue_hashes,
        )

    if name.endswith((".css", ".js")):
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            return [Diagnostic(label, "1", "io_error", f"Unable to read asset file: {exc}")]
        return lint_markdown_text(
            text,
            display_path=label,
            venue_hashes=venue_hashes,
        )

    return [
        Diagnostic(
            label,
            "1",
            "unknown_file_type",
            f"Unsupported file type for CertBounds gate: {path.name}",
        )
    ]


def collect_repo_files(repo_root: Path) -> list[Path]:
    """Collect all scannable repository records, certificates, docs, SVGs, Lean, assets, CITATION.cff, llms.txt, and license files."""
    files: list[Path] = []
    seen: set[Path] = set()

    def _add(p: Path) -> None:
        resolved = p.resolve()
        if resolved not in seen and p.is_file():
            seen.add(resolved)
            files.append(p)

    # Structured data directories (including any unexpected .cert.json/.lrat so check_file flags them)
    for folder in ("cells", "claims", "examples"):
        base = repo_root / folder
        if base.is_dir():
            for p in sorted(base.rglob("*")):
                rel_parts = p.relative_to(repo_root).parts
                if any(part in _IGNORED_DIRS for part in rel_parts):
                    continue
                if p.is_file() and (
                    p.name.endswith((".yaml", ".yml", ".cert.json", ".lrat"))
                ):
                    _add(p)

    certs_base = repo_root / "certificates"
    if certs_base.is_dir():
        for p in sorted(certs_base.rglob("*")):
            rel_parts = p.relative_to(repo_root).parts
            if any(part in _IGNORED_DIRS for part in rel_parts):
                continue
            if p.is_file() and p.name.endswith((".cert.json", ".lrat")):
                _add(p)

    # Markdown and SVG files across repo (excluding tests/, .lake/, .venv/, .git/, etc.)
    for pattern in ("*.md", "*.svg"):
        for p in sorted(repo_root.rglob(pattern)):
            rel = p.relative_to(repo_root)
            if any(part in _IGNORED_DIRS for part in rel.parts):
                continue
            if rel.parts and rel.parts[0] == "tests":
                continue
            _add(p)

    # Lean source files under lean/ (excluding .lake/)
    lean_base = repo_root / "lean"
    if lean_base.is_dir():
        for p in sorted(lean_base.rglob("*.lean")):
            rel_parts = p.relative_to(repo_root).parts
            if any(part in _IGNORED_DIRS for part in rel_parts):
                continue
            _add(p)

    # Static site CSS, JS, and PNG source assets (SVGs are already collected globally above)
    site_assets = repo_root / "site" / "assets"
    if site_assets.is_dir():
        for p in sorted(site_assets.rglob("*")):
            rel_parts = p.relative_to(repo_root).parts
            if any(part in _IGNORED_DIRS for part in rel_parts):
                continue
            if p.is_file() and p.name.endswith((".css", ".js", ".png")):
                _add(p)

    for root_file in ("llms.txt", "CITATION.cff", "LICENSE", "LICENSE-DATA"):
        cand = repo_root / root_file
        if cand.is_file():
            _add(cand)

    return files


def check_commit_range(
    commit_range: str,
    *,
    repo_root: Path,
    venue_hashes: frozenset[str],
) -> list[Diagnostic]:
    """Lint git commit messages across a base..head commit range (read-only)."""
    if (
        not commit_range
        or commit_range.startswith("-")
        or any(ch.isspace() or ch == "\x00" for ch in commit_range)
    ):
        return [
            Diagnostic(
                f"git:{commit_range}",
                "1",
                "invalid_commit_range",
                f"Commit range {commit_range!r} must not start with '-' or contain whitespace",
            )
        ]

    proc = subprocess.run(
        ["git", "-C", str(repo_root), "log", "--format=%H%x1f%B%x1e", commit_range, "--"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        err = (proc.stderr or proc.stdout).strip() or f"git log exited {proc.returncode}"
        return [
            Diagnostic(
                f"git:{commit_range}",
                "1",
                "git_error",
                f"Unable to read commit range {commit_range!r}: {err}",
            )
        ]

    diagnostics: list[Diagnostic] = []
    for entry in proc.stdout.split("\x1e"):
        if not entry.strip():
            continue
        if "\x1f" not in entry:
            continue
        sha, body = entry.split("\x1f", 1)
        sha_short = sha.strip()[:12]
        diagnostics.extend(
            lint_markdown_text(
                body,
                display_path=f"commit:{sha_short}",
                venue_hashes=venue_hashes,
            )
        )
    return diagnostics


def check_pr_metadata(
    *,
    pr_title: str | None,
    pr_body: str | None,
    venue_hashes: frozenset[str],
) -> list[Diagnostic]:
    """Lint PR title and PR body text."""
    diagnostics: list[Diagnostic] = []
    if pr_title:
        diagnostics.extend(
            lint_text(
                pr_title,
                display_path="PR",
                location="title",
                venue_hashes=venue_hashes,
            )
        )
    if pr_body:
        diagnostics.extend(
            lint_markdown_text(
                pr_body,
                display_path="PR:body",
                venue_hashes=venue_hashes,
            )
        )
    return diagnostics


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="check_schema_and_policy.py",
        description="CertBounds v1.2 schema validator, cross-file semantic gate, and policy linter.",
    )
    parser.add_argument(
        "paths",
        nargs="*",
        type=Path,
        help="Explicit files or directories to validate (YAML, *.cert.json, *.lrat, *.md, *.lean, *.csv, *.svg, *.xml, *.html, *.json, *.css, *.js, *.png, CITATION.cff, llms.txt, robots.txt, LICENSE, LICENSE-DATA).",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        help="Validate all repository records, certificates, examples, docs, SVGs, Lean, site assets, CITATION.cff, llms.txt, and license files.",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=None,
        help="Repository root directory (defaults to package repository root).",
    )
    parser.add_argument(
        "--schemas-dir",
        type=Path,
        default=None,
        help="Directory containing the five v1.2 JSON Schemas.",
    )
    parser.add_argument(
        "--certificates-dir",
        type=Path,
        default=None,
        help="Directory containing content-addressed certificates/sha256/ artifacts.",
    )
    parser.add_argument(
        "--venue-hashes",
        type=Path,
        default=None,
        help="Path to salted SHA-256 venue hashes file (default: checkers/venue_hashes.txt).",
    )
    parser.add_argument(
        "--commit-range",
        type=str,
        default=None,
        help="Git commit range (base..head) whose commit messages should be policy-linted.",
    )
    parser.add_argument(
        "--pr-title",
        type=str,
        default=None,
        help="Pull request title to policy-lint (also reads CERTBOUNDS_PR_TITLE / PR_TITLE if --check-pr-env).",
    )
    parser.add_argument(
        "--pr-body",
        type=str,
        default=None,
        help="Pull request body to policy-lint (also reads CERTBOUNDS_PR_BODY / PR_BODY if --check-pr-env).",
    )
    parser.add_argument(
        "--check-pr-env",
        action="store_true",
        help="Also read PR title/body from CERTBOUNDS_PR_TITLE/CERTBOUNDS_PR_BODY (or PR_TITLE/PR_BODY).",
    )
    parser.add_argument(
        "--require-certificates",
        action="store_true",
        help="Fail if a referenced *.cert.json artifact is missing from disk.",
    )
    parser.add_argument(
        "--strict-meta",
        action="store_true",
        help="Disable self-referential spec exemptions when running --all.",
    )
    parser.add_argument(
        "--hash-venues",
        action="store_true",
        help="Read plaintext 2-to-6-token phrases from stdin and print ONLY salted SHA-256 digests.",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.hash_venues:
        try:
            return hash_phrases_stream(sys.stdin, sys.stdout)
        except ValueError as exc:
            print(f"venue-hash:1 [hash_input_error] {exc}", file=sys.stderr)
            return 2

    repo_root = args.root.resolve() if args.root is not None else default_repo_root()
    schemas_dir = args.schemas_dir if args.schemas_dir is not None else (
        repo_root / "schemas" if (repo_root / "schemas").is_dir() else default_schemas_dir()
    )
    venue_hashes_path = args.venue_hashes if args.venue_hashes is not None else (
        repo_root / "checkers" / "venue_hashes.txt"
        if (repo_root / "checkers" / "venue_hashes.txt").is_file()
        else default_venue_hashes_path()
    )

    pr_title = args.pr_title
    pr_body = args.pr_body
    if args.check_pr_env:
        pr_title = pr_title or os.environ.get("CERTBOUNDS_PR_TITLE") or os.environ.get("PR_TITLE")
        pr_body = pr_body or os.environ.get("CERTBOUNDS_PR_BODY") or os.environ.get("PR_BODY")

    has_work = bool(
        args.all
        or args.paths
        or args.commit_range
        or pr_title
        or pr_body
    )
    if not has_work:
        print(
            "cli:1 [no_targets] Specify --all, one or more file paths, --commit-range, --pr-title/--pr-body, or --hash-venues.",
            file=sys.stderr,
        )
        return 2

    try:
        bundle = load_schema_bundle(schemas_dir)
    except Exception as exc:
        print(f"{schemas_dir}:1 [schema_load_error] Failed to load JSON schemas: {exc}", file=sys.stderr)
        return 2

    try:
        venue_hashes = load_venue_hashes(venue_hashes_path)
    except Exception as exc:
        print(
            f"{venue_hashes_path}:1 [venue_hashes_error] Failed to load venue hashes: {exc}",
            file=sys.stderr,
        )
        return 2

    diagnostics: list[Diagnostic] = []
    cells_cache: dict[Path, tuple[dict[str, tuple[str, dict[str, Any]]], list[Diagnostic]]] = {}
    cert_cache: dict[tuple[Path, str, bool], tuple[dict[str, Any] | None, tuple[Diagnostic, ...]]] = {}

    if args.all:
        for file_path in collect_repo_files(repo_root):
            try:
                rel_parts = file_path.resolve().relative_to(repo_root.resolve()).parts
            except ValueError:
                rel_parts = file_path.parts
            is_example = bool(rel_parts and rel_parts[0] == "examples")
            diagnostics.extend(
                check_file(
                    file_path,
                    repo_root=repo_root,
                    bundle=bundle,
                    venue_hashes=venue_hashes,
                    cert_dir=args.certificates_dir,
                    require_certificates=args.require_certificates and not is_example,
                    allow_meta_exempt=not args.strict_meta,
                    cells_cache=cells_cache,
                    cert_cache=cert_cache,
                )
            )

    for target in args.paths:
        if target.is_dir():
            subfiles = [
                p
                for p in sorted(target.rglob("*"))
                if p.is_file()
                and not any(part in _IGNORED_DIRS for part in p.relative_to(target).parts)
            ]
            if not subfiles:
                diagnostics.append(
                    Diagnostic(str(target), "1", "empty_directory", "Directory contains no files to check")
                )
            for p in subfiles:
                diagnostics.extend(
                    check_file(
                        p,
                        repo_root=repo_root,
                        bundle=bundle,
                        venue_hashes=venue_hashes,
                        cert_dir=args.certificates_dir,
                        require_certificates=args.require_certificates,
                        allow_meta_exempt=False,
                        cells_cache=cells_cache,
                        cert_cache=cert_cache,
                    )
                )
        else:
            diagnostics.extend(
                check_file(
                    target,
                    repo_root=repo_root,
                    bundle=bundle,
                    venue_hashes=venue_hashes,
                    cert_dir=args.certificates_dir,
                    require_certificates=args.require_certificates,
                    allow_meta_exempt=False,
                    cells_cache=cells_cache,
                    cert_cache=cert_cache,
                )
            )

    if args.commit_range:
        diagnostics.extend(
            check_commit_range(
                args.commit_range,
                repo_root=repo_root,
                venue_hashes=venue_hashes,
            )
        )

    if pr_title or pr_body:
        diagnostics.extend(
            check_pr_metadata(
                pr_title=pr_title,
                pr_body=pr_body,
                venue_hashes=venue_hashes,
            )
        )

    if diagnostics:
        for diag in diagnostics:
            print(diag.format(), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
