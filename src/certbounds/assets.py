"""Pinned GitHub Release-asset fetch for oversized LRAT proofs (fail-closed)."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import tempfile
import time
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import Any

from certbounds.diagnostics import Diagnostic
from certbounds.semantics import _strip_sha256, raw_file_sha256, resolve_artifact_path

# Only Brsanch/certbounds release-download URLs are accepted.
_ASSET_URL_RE = re.compile(
    r"^https://github\.com/Brsanch/certbounds/releases/download/"
    r"(?P<tag>[A-Za-z0-9][A-Za-z0-9._-]*)/(?P<name>[A-Za-z0-9][A-Za-z0-9._-]*)$"
)
_ALLOWED_COMPRESSION = frozenset({"zstd", "xz", "none"})
_SHA256_PREFIX = "sha256:"
MAX_DECOMPRESSED_LRAT_BYTES = 256 * 1024 * 1024
_CHUNK_BYTES = 65536

Fetcher = Callable[[str], bytes]


class AssetError(Exception):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code
        self.message = message


def asset_cache_dir(repo_root: Path | None = None) -> Path:
    env = os.environ.get("CERTBOUNDS_ASSET_CACHE")
    if env:
        return Path(env)
    if repo_root is not None:
        return repo_root / "scratch" / "release-assets"
    return Path.home() / ".cache" / "certbounds" / "release-assets"


def validate_lrat_asset(
    asset: Any,
    display_path: str,
    pointer: str = "/distance_unsat/lrat_asset",
) -> tuple[str, str, str] | list[Diagnostic]:
    """Validate an lrat_asset object. Fail closed on any defect."""
    if not isinstance(asset, dict):
        return [
            Diagnostic(
                display_path,
                pointer,
                "invalid_lrat_asset",
                "lrat_asset must be an object with url, sha256, and compression",
            )
        ]
    diags: list[Diagnostic] = []
    url = asset.get("url")
    sha = asset.get("sha256")
    compression = asset.get("compression")
    if not isinstance(url, str) or _ASSET_URL_RE.fullmatch(url) is None:
        diags.append(
            Diagnostic(
                display_path,
                pointer + "/url",
                "invalid_lrat_asset_url",
                "lrat_asset.url must be a Brsanch/certbounds GitHub Release download URL",
            )
        )
    if not isinstance(sha, str) or _strip_sha256(sha) is None:
        diags.append(
            Diagnostic(
                display_path,
                pointer + "/sha256",
                "invalid_lrat_asset_sha256",
                "lrat_asset.sha256 must be a sha256:<hex64> digest of the downloaded (compressed) asset",
            )
        )
    if compression not in _ALLOWED_COMPRESSION:
        diags.append(
            Diagnostic(
                display_path,
                pointer + "/compression",
                "invalid_lrat_asset_compression",
                "lrat_asset.compression must be one of zstd, xz, none",
            )
        )
    if diags:
        return diags
    assert isinstance(url, str) and isinstance(sha, str) and isinstance(compression, str)
    return url, sha, compression


def sha256_prefixed(data: bytes) -> str:
    return _SHA256_PREFIX + hashlib.sha256(data).hexdigest()


def _run_decompress(
    compression: str,
    data: bytes,
    *,
    max_bytes: int = MAX_DECOMPRESSED_LRAT_BYTES,
    timeout_seconds: int = 120,
) -> bytes:
    if compression == "none":
        if len(data) > max_bytes:
            raise AssetError(
                "asset_decompress_failed",
                f"Uncompressed LRAT asset ({len(data)} bytes) exceeds limit ({max_bytes} bytes)",
            )
        return data
    if compression not in {"zstd", "xz"}:
        raise AssetError("invalid_lrat_asset_compression", f"Unsupported compression {compression!r}")

    with tempfile.TemporaryDirectory(prefix="certbounds-decomp-") as tmp_dir:
        tmp_root = Path(tmp_dir)
        in_path = tmp_root / "compressed.bin"
        out_path = tmp_root / "decompressed.lrat"
        err_path = tmp_root / "stderr.log"
        in_path.write_bytes(data)

        if compression == "zstd":
            cmd = ["zstd", "-d", "-c", "--no-progress", "--", str(in_path)]
        else:
            cmd = ["xz", "-d", "-c", "--", str(in_path)]

        with err_path.open("wb") as err_fh:
            try:
                proc = subprocess.Popen(
                    cmd,
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=err_fh,
                )
            except FileNotFoundError as exc:
                raise AssetError(
                    "asset_decompress_failed",
                    f"{compression} decompressor is not installed ({exc})",
                ) from exc

            assert proc.stdout is not None
            deadline = time.monotonic() + timeout_seconds
            total = 0
            try:
                with out_path.open("wb") as out_fh:
                    while True:
                        if time.monotonic() > deadline:
                            proc.kill()
                            proc.wait()
                            raise AssetError("asset_decompress_failed", f"{compression} decompress timed out")
                        chunk = proc.stdout.read(_CHUNK_BYTES)
                        if not chunk:
                            break
                        total += len(chunk)
                        if total > max_bytes:
                            proc.kill()
                            proc.wait()
                            raise AssetError(
                                "asset_decompress_failed",
                                f"{compression} decompressed stream exceeds {max_bytes} bytes",
                            )
                        out_fh.write(chunk)
                remaining_timeout = max(1.0, deadline - time.monotonic())
                proc.wait(timeout=remaining_timeout)
            except subprocess.TimeoutExpired as exc:
                proc.kill()
                proc.wait()
                raise AssetError("asset_decompress_failed", f"{compression} decompress timed out") from exc
            except Exception:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
                raise
            finally:
                proc.stdout.close()

        if proc.returncode != 0:
            err = err_path.read_bytes().decode("utf-8", errors="replace").strip()[:400]
            raise AssetError(
                "asset_decompress_failed",
                f"{compression} decompress failed: {err or proc.returncode}",
            )
        return out_path.read_bytes()


_API_ASSET_URL_RE = re.compile(
    r"^https://api\.github\.com/repos/Brsanch/certbounds/releases/assets/\d+$"
)


def _parse_release_url(url: str) -> tuple[str, str]:
    m = _ASSET_URL_RE.fullmatch(url)
    if m is None:
        raise AssetError("invalid_lrat_asset_url", f"Rejected asset URL {url!r}")
    return m.group("tag"), m.group("name")


def default_fetch(url: str, *, timeout_seconds: int = 120) -> bytes:
    """Fetch a release asset with `gh` (when authenticated) or `curl` fallback.

    Tests must never call this against real network: inject a fetcher or mock subprocess.
    """
    if os.environ.get("CERTBOUNDS_ALLOW_NETWORK_ASSETS") == "0":
        raise AssetError("asset_missing", "Network asset fetch is disabled (CERTBOUNDS_ALLOW_NETWORK_ASSETS=0)")
    tag, name = _parse_release_url(url)
    gh_error: str | None = None
    gh = _which("gh")
    if gh is not None:
        with tempfile.TemporaryDirectory(prefix="certbounds-asset-") as tmp:
            dest_dir = Path(tmp)
            try:
                proc = subprocess.run(
                    [
                        gh,
                        "release",
                        "download",
                        tag,
                        "--repo",
                        "Brsanch/certbounds",
                        "--pattern",
                        name,
                        "--dir",
                        str(dest_dir),
                        "--clobber",
                    ],
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    text=True,
                    timeout=timeout_seconds,
                    check=False,
                )
                path = dest_dir / name
                if proc.returncode == 0 and path.is_file():
                    if path.stat().st_size > MAX_DECOMPRESSED_LRAT_BYTES:
                        raise AssetError(
                            "asset_missing",
                            f"Downloaded release asset {name} exceeds {MAX_DECOMPRESSED_LRAT_BYTES} bytes",
                        )
                    return path.read_bytes()
                err = (proc.stderr or proc.stdout or "").strip()[:300]
                gh_error = f"gh exited {proc.returncode}: {err}" if err else f"gh exited {proc.returncode}"
            except subprocess.TimeoutExpired:
                gh_error = f"gh timed out after {timeout_seconds}s"
            except OSError as exc:
                gh_error = f"gh execution error: {exc}"

    curl = _which("curl")
    if curl is None:
        detail = f" ({gh_error})" if gh_error else ""
        raise AssetError("asset_missing", f"Unable to fetch release asset {name}; curl not found{detail}")

    with tempfile.TemporaryDirectory(prefix="certbounds-curl-") as tmp_curl:
        out_file = Path(tmp_curl) / name
        # 1. Unauthenticated curl against public browser download URL (never pass tokens in argv!)
        pub_cmd = [
            curl,
            "-fsSL",
            "--max-time",
            str(timeout_seconds),
            "--max-filesize",
            str(MAX_DECOMPRESSED_LRAT_BYTES),
            "-A",
            "certbounds-asset-fetch",
            "-o",
            str(out_file),
            "--",
            url,
        ]
        try:
            proc_curl = subprocess.run(
                pub_cmd,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                timeout=timeout_seconds + 5,
                check=False,
            )
        except subprocess.TimeoutExpired as exc:
            raise AssetError("asset_missing", f"curl timed out fetching release asset {name}") from exc
        except OSError as exc:
            raise AssetError("asset_missing", f"curl execution failed: {exc}") from exc

        if proc_curl.returncode == 0 and out_file.is_file() and out_file.stat().st_size > 0:
            return out_file.read_bytes()

        # 2. Private-release API fallback when GITHUB_TOKEN/GH_TOKEN is set: pass headers via stdin (--config -)
        raw_token = (os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN") or "").strip()
        if raw_token and not any(ch in raw_token for ch in ('"', "\r", "\n", "\x00")):
            meta_url = f"https://api.github.com/repos/Brsanch/certbounds/releases/tags/{tag}"
            meta_cfg = (
                "silent\nshow-error\nfail\nlocation\n"
                'user-agent = "certbounds-asset-fetch"\n'
                'header = "Accept: application/vnd.github+json"\n'
                f'header = "Authorization: Bearer {raw_token}"\n'
                f'url = "{meta_url}"\n'
            ).encode("utf-8")
            try:
                proc_meta = subprocess.run(
                    [curl, "--max-time", str(timeout_seconds), "--config", "-"],
                    input=meta_cfg,
                    capture_output=True,
                    timeout=timeout_seconds + 5,
                    check=False,
                )
                if proc_meta.returncode == 0 and proc_meta.stdout:
                    rel_obj = json.loads(proc_meta.stdout.decode("utf-8"))
                    asset_api_url = next(
                        (
                            a.get("url")
                            for a in (rel_obj.get("assets") or [])
                            if isinstance(a, dict)
                            and a.get("name") == name
                            and isinstance(a.get("url"), str)
                            and _API_ASSET_URL_RE.fullmatch(a["url"])
                        ),
                        None,
                    )
                    if asset_api_url is not None:
                        out_file.unlink(missing_ok=True)
                        dl_cfg = (
                            "silent\nshow-error\nfail\nlocation\n"
                            'user-agent = "certbounds-asset-fetch"\n'
                            'header = "Accept: application/octet-stream"\n'
                            f'header = "Authorization: Bearer {raw_token}"\n'
                            f'url = "{asset_api_url}"\n'
                        ).encode("utf-8")
                        proc_dl = subprocess.run(
                            [
                                curl,
                                "--max-time",
                                str(timeout_seconds),
                                "--max-filesize",
                                str(MAX_DECOMPRESSED_LRAT_BYTES),
                                "-o",
                                str(out_file),
                                "--config",
                                "-",
                            ],
                            input=dl_cfg,
                            capture_output=True,
                            timeout=timeout_seconds + 5,
                            check=False,
                        )
                        if proc_dl.returncode == 0 and out_file.is_file() and out_file.stat().st_size > 0:
                            return out_file.read_bytes()
            except (subprocess.TimeoutExpired, OSError, UnicodeDecodeError, json.JSONDecodeError):
                pass

        err = (proc_curl.stderr or b"").decode("utf-8", errors="replace").strip()[:300]
        gh_part = f"; {gh_error}" if gh_error else ""
        raise AssetError(
            "asset_missing",
            f"curl failed to fetch release asset {name}: {err or proc_curl.returncode}{gh_part}",
        )


def _which(name: str) -> str | None:
    from shutil import which

    return which(name)


def fetch_pinned_asset(
    url: str,
    expected_sha256: str,
    *,
    cache_dir: Path,
    fetcher: Fetcher | None = None,
) -> bytes:
    """Return the downloaded (still compressed) asset bytes after a sha256 pin check."""
    hex_part = _strip_sha256(expected_sha256)
    if hex_part is None:
        raise AssetError("invalid_lrat_asset_sha256", f"Invalid asset digest {expected_sha256!r}")
    cache_dir.mkdir(parents=True, exist_ok=True)
    cached = cache_dir / hex_part
    if cached.is_file():
        actual = raw_file_sha256(cached)
        if actual == expected_sha256:
            return cached.read_bytes()
        raise AssetError(
            "asset_sha256_mismatch",
            f"Cached asset {cached} SHA-256 {actual} != declared {expected_sha256}",
        )
    get = fetcher if fetcher is not None else default_fetch
    try:
        data = get(url)
    except AssetError:
        raise
    except Exception as exc:  # noqa: BLE001 — fail closed
        raise AssetError("asset_missing", f"Failed to fetch release asset: {exc}") from exc
    if len(data) > MAX_DECOMPRESSED_LRAT_BYTES:
        raise AssetError(
            "asset_decompress_failed",
            f"Downloaded asset ({len(data)} bytes) exceeds {MAX_DECOMPRESSED_LRAT_BYTES} bytes",
        )
    actual = sha256_prefixed(data)
    if actual != expected_sha256:
        raise AssetError(
            "asset_sha256_mismatch",
            f"Downloaded asset SHA-256 {actual} != declared {expected_sha256}",
        )
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            dir=cache_dir, prefix=f".{hex_part}.", suffix=".tmp", delete=False
        ) as tf:
            tf.write(data)
            tmp_path = Path(tf.name)
        os.replace(tmp_path, cached)
    except Exception:
        if tmp_path is not None:
            tmp_path.unlink(missing_ok=True)
        raise
    return data


def resolve_lrat_proof(
    lrat_sha256: str,
    lrat_asset: Any,
    *,
    cert_roots: Sequence[Path],
    repo_root: Path | None,
    display_path: str,
    fetcher: Fetcher | None = None,
    lrat_pointer: str = "/distance_unsat/lrat_sha256",
    asset_pointer: str = "/distance_unsat/lrat_asset",
) -> tuple[bytes | None, Path | None, list[Diagnostic]]:
    """Locate an LRAT proof on disk or from a pinned Release asset. Fail closed."""
    local = resolve_artifact_path(lrat_sha256, ".lrat", cert_roots)
    if local is not None:
        actual = raw_file_sha256(local)
        if actual != lrat_sha256:
            return None, None, [
                Diagnostic(
                    display_path,
                    lrat_pointer,
                    "lrat_sha256_mismatch",
                    f"LRAT file raw SHA-256 {actual} != declared {lrat_sha256}",
                )
            ]
        return local.read_bytes(), local, []

    if lrat_asset is None:
        return None, None, [
            Diagnostic(
                display_path,
                lrat_pointer,
                "missing_lrat",
                f"LRAT proof artifact {lrat_sha256} not found under cert roots and no lrat_asset is declared",
            )
        ]

    parsed = validate_lrat_asset(lrat_asset, display_path, pointer=asset_pointer)
    if isinstance(parsed, list):
        return None, None, parsed
    url, asset_sha, compression = parsed
    cache = asset_cache_dir(repo_root)
    try:
        compressed = fetch_pinned_asset(url, asset_sha, cache_dir=cache, fetcher=fetcher)
        raw = _run_decompress(compression, compressed)
    except AssetError as exc:
        pointer = asset_pointer
        if exc.code in {"asset_sha256_mismatch", "invalid_lrat_asset_sha256"}:
            pointer = f"{asset_pointer}/sha256"
        elif exc.code in {"invalid_lrat_asset_url", "asset_missing"}:
            pointer = f"{asset_pointer}/url"
        elif exc.code == "asset_decompress_failed":
            pointer = f"{asset_pointer}/compression"
        return None, None, [Diagnostic(display_path, pointer, exc.code, exc.message)]

    actual_lrat = sha256_prefixed(raw)
    if actual_lrat != lrat_sha256:
        return None, None, [
            Diagnostic(
                display_path,
                lrat_pointer,
                "lrat_sha256_mismatch",
                f"Decompressed LRAT SHA-256 {actual_lrat} != declared {lrat_sha256}",
            )
        ]
    return raw, None, []
