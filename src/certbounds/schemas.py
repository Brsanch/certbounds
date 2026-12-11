"""JSON Schema (Draft 2020-12) loading, registry resolution, and file dispatch."""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime
import json
from pathlib import Path
import re
from typing import Any
from urllib.parse import urlsplit

from jsonschema import Draft202012Validator, FormatChecker
from referencing import Registry, Resource
from referencing.jsonschema import DRAFT202012
import yaml

from certbounds.diagnostics import Diagnostic, json_pointer

SCHEMA_FILES: dict[str, str] = {
    "common": "common.schema.json",
    "cell": "cell.schema.json",
    "claim": "claim.schema.json",
    "certificate": "certificate.schema.json",
    "paper": "paper.schema.json",
}

_ISO_DATETIME_RE = re.compile(
    r"^[0-9]{4}-[0-9]{2}-[0-9]{2}[Tt][0-9]{2}:[0-9]{2}:[0-9]{2}"
    r"(?:\.[0-9]+)?(?:[Zz]|[+-][0-9]{2}:[0-9]{2})$"
)
_URI_SCHEME_RE = re.compile(r"^[A-Za-z][A-Za-z0-9+.-]*:")


def default_schemas_dir() -> Path:
    """Locate the repository schemas/ directory."""
    return Path(__file__).resolve().parents[2] / "schemas"


def _is_valid_datetime(value: object) -> bool:
    if not isinstance(value, str):
        return True
    if not _ISO_DATETIME_RE.fullmatch(value):
        return False
    normalized = value[:-1] + "+00:00" if value[-1] in ("Z", "z") else value
    try:
        dt = datetime.fromisoformat(normalized)
    except ValueError:
        return False
    return dt.tzinfo is not None


def _is_valid_uri(value: object) -> bool:
    if not isinstance(value, str):
        return True
    if not value or any(ch.isspace() for ch in value):
        return False
    if not _URI_SCHEME_RE.match(value):
        return False
    try:
        parsed = urlsplit(value)
    except ValueError:
        return False
    return bool(parsed.scheme and (parsed.netloc or parsed.path))


def build_format_checker() -> FormatChecker:
    """Create a Draft 2020-12 FormatChecker with stdlib date-time and uri support."""
    checker = FormatChecker()
    if "date-time" not in checker.checkers:
        checker.checks("date-time")(_is_valid_datetime)
    if "uri" not in checker.checkers:
        checker.checks("uri")(_is_valid_uri)
    return checker


_YAML_BASE_LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)


class _UniqueKeySafeLoader(_YAML_BASE_LOADER):  # type: ignore[misc,valid-type]
    """Safe YAML loader (C-accelerated when libyaml is present) rejecting duplicate keys."""


def _construct_unique_mapping(
    loader: _UniqueKeySafeLoader, node: yaml.MappingNode, deep: bool = False
) -> dict[Any, Any]:
    mapping: dict[Any, Any] = {}
    for key_node, value_node in node.value:
        key = loader.construct_object(key_node, deep=deep)
        if key in mapping:
            raise yaml.constructor.ConstructorError(
                "while constructing a mapping",
                node.start_mark,
                f"found duplicate key {key!r}",
                key_node.start_mark,
            )
        mapping[key] = loader.construct_object(value_node, deep=deep)
    return mapping


_UniqueKeySafeLoader.add_constructor(
    yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG,
    _construct_unique_mapping,
)


def _json_unique_object_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON object key: {key!r}")
        result[key] = value
    return result


@dataclass(frozen=True)
class SchemaBundle:
    """Loaded v1.2 JSON Schemas with a referencing.Registry and FormatChecker."""

    schemas: dict[str, dict[str, Any]]
    registry: Registry
    format_checker: FormatChecker
    _validators: dict[str, Draft202012Validator] = field(
        default_factory=dict, repr=False, compare=False
    )

    def validator(self, schema_name: str) -> Draft202012Validator:
        if schema_name not in self.schemas:
            raise KeyError(f"Unknown schema name: {schema_name!r}")
        cached = self._validators.get(schema_name)
        if cached is None:
            cached = Draft202012Validator(
                self.schemas[schema_name],
                registry=self.registry,
                format_checker=self.format_checker,
            )
            self._validators[schema_name] = cached
        return cached


def load_schema_bundle(schemas_dir: Path | None = None) -> SchemaBundle:
    """Load all five CertBounds v1.2 schemas into a referencing.Registry."""
    root = schemas_dir if schemas_dir is not None else default_schemas_dir()
    schemas: dict[str, dict[str, Any]] = {}
    registry: Registry = Registry()
    for name, filename in SCHEMA_FILES.items():
        schema_path = root / filename
        raw = schema_path.read_text(encoding="utf-8")
        schema_obj = json.loads(raw, object_pairs_hook=_json_unique_object_pairs)
        Draft202012Validator.check_schema(schema_obj)
        schemas[name] = schema_obj
        resource = Resource.from_contents(schema_obj, default_specification=DRAFT202012)
        schema_id = schema_obj.get("$id")
        if isinstance(schema_id, str) and schema_id:
            registry = registry.with_resource(schema_id, resource)
        registry = registry.with_resource(filename, resource)
    return SchemaBundle(
        schemas=schemas,
        registry=registry,
        format_checker=build_format_checker(),
    )


def load_structured_file(
    path: Path, display_path: str | None = None
) -> tuple[dict[str, Any] | None, list[Diagnostic]]:
    """Parse a YAML or *.cert.json file fail-closed, rejecting duplicate keys and non-objects."""
    label = display_path if display_path is not None else str(path)
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        return None, [Diagnostic(label, "1", "io_error", f"Unable to read file: {exc}")]

    name = path.name
    if name.endswith(".cert.json"):
        try:
            data = json.loads(text, object_pairs_hook=_json_unique_object_pairs)
        except (json.JSONDecodeError, ValueError) as exc:
            return None, [Diagnostic(label, "1", "parse_error", f"Invalid JSON: {exc}")]
    elif name.endswith((".yaml", ".yml")):
        try:
            data = yaml.load(text, Loader=_UniqueKeySafeLoader)
        except yaml.YAMLError as exc:
            line = "1"
            mark = getattr(exc, "problem_mark", None)
            if mark is not None:
                line = str(mark.line + 1)
            return None, [Diagnostic(label, line, "parse_error", f"Invalid YAML: {exc}")]
    else:
        return None, [
            Diagnostic(
                label,
                "1",
                "unknown_file_type",
                f"Unsupported structured record extension: {path.name}",
            )
        ]

    if not isinstance(data, dict):
        return None, [
            Diagnostic(
                label,
                "/",
                "parse_error",
                f"Root document must be a mapping/object, got {type(data).__name__}",
            )
        ]
    return data, []


def detect_schema_name(
    path: Path,
    data: dict[str, Any],
    display_path: str | None = None,
    repo_root: Path | None = None,
) -> tuple[str | None, list[Diagnostic]]:
    """Dispatch a structured record to its schema by path and record_type (fail-closed)."""
    label = display_path if display_path is not None else str(path)
    diagnostics: list[Diagnostic] = []
    if path.name.endswith(".cert.json"):
        return "certificate", diagnostics

    rel_parts: tuple[str, ...]
    if repo_root is not None:
        try:
            rel_parts = path.resolve().relative_to(repo_root.resolve()).parts
        except ValueError:
            rel_parts = path.parts
    else:
        rel_parts = path.parts

    path_hint: tuple[str, str] | None = None
    if path.name == "paper.yaml":
        path_hint = ("paper", "paper_metadata")
    else:
        # Use the innermost (rightmost) directory hint so ancestor dirs (e.g. /tmp/cells/...) cannot misclassify
        for part in reversed(rel_parts[:-1]):
            if part == "cells":
                path_hint = ("cell", "cell")
                break
            if part == "claims":
                path_hint = ("claim", "paper_claim")
                break

    record_type = data.get("record_type")
    type_map = {
        "cell": "cell",
        "paper_claim": "claim",
        "paper_metadata": "paper",
    }

    if path_hint is not None:
        expected_schema, expected_type = path_hint
        if record_type != expected_type:
            diagnostics.append(
                Diagnostic(
                    label,
                    "/record_type",
                    "record_type_path_mismatch",
                    f"Path implies record_type {expected_type!r}, found {record_type!r}",
                )
            )
        return expected_schema, diagnostics

    if isinstance(record_type, str) and record_type in type_map:
        return type_map[record_type], diagnostics

    diagnostics.append(
        Diagnostic(
            label,
            "/record_type",
            "unknown_record_type",
            f"Cannot determine schema for record_type={record_type!r} at {label}",
        )
    )
    return None, diagnostics


def validate_record_schema(
    data: dict[str, Any],
    schema_name: str,
    display_path: str,
    bundle: SchemaBundle,
) -> list[Diagnostic]:
    """Validate a parsed record dict against the selected v1.2 JSON Schema."""
    validator = bundle.validator(schema_name)
    errors = sorted(
        validator.iter_errors(data),
        key=lambda err: ([str(p) for p in err.absolute_path], err.message),
    )
    return [
        Diagnostic(
            path=display_path,
            location=json_pointer(err.absolute_path),
            code="schema",
            message=err.message,
        )
        for err in errors
    ]


def validate_structured_file(
    path: Path,
    bundle: SchemaBundle,
    display_path: str | None = None,
    repo_root: Path | None = None,
) -> tuple[str | None, dict[str, Any] | None, list[Diagnostic]]:
    """Load, dispatch, and schema-validate a YAML or *.cert.json file."""
    label = display_path if display_path is not None else str(path)
    data, parse_diags = load_structured_file(path, display_path=label)
    if parse_diags or data is None:
        return None, None, parse_diags

    schema_name, dispatch_diags = detect_schema_name(
        path, data, display_path=label, repo_root=repo_root
    )
    if schema_name is None:
        return None, data, dispatch_diags

    schema_diags = validate_record_schema(data, schema_name, label, bundle)
    return schema_name, data, dispatch_diags + schema_diags
