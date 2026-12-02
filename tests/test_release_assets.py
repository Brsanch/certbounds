"""Fail-closed GitHub Release-asset LRAT fetch: local fixtures only, no network."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess

import pytest

from certbounds.assets import (
    AssetError,
    _run_decompress,
    default_fetch,
    fetch_pinned_asset,
    resolve_lrat_proof,
    validate_lrat_asset,
)
from certbounds.lrat import verify_certificate_math
from certbounds.schemas import load_schema_bundle, validate_record_schema
from certbounds.semantics import validate_certificate_semantics

REPO_ROOT = Path(__file__).resolve().parents[1]
TINY_CERT = (
    REPO_ROOT
    / "certificates/sha256/80/804c490f5db17aa76670bc1c4b1815794c6642af6c6618d8c217952cd21da629.cert.json"
)
TINY_LRAT = (
    REPO_ROOT
    / "certificates/sha256/38/383e8578e9c7709f37079e36ef64b97ec6e36a5f1450abd166f85fd866740593.lrat"
)
FAKE_URL = "https://github.com/Brsanch/certbounds/releases/download/proofs-v1/fixture-q3-n4-k0.lrat.zst"


def _sha(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def _zstd(data: bytes) -> bytes:
    proc = subprocess.run(["zstd", "-q", "-c", "-3"], input=data, capture_output=True, check=True)
    return proc.stdout


def _asset_cert(lrat_sha: str, url: str, asset_sha: str, compression: str = "zstd") -> dict:
    cert = json.loads(TINY_CERT.read_text(encoding="utf-8"))
    cert["distance_unsat"]["lrat_sha256"] = lrat_sha
    cert["distance_unsat"]["lrat_asset"] = {
        "url": url,
        "sha256": asset_sha,
        "compression": compression,
    }
    return cert


def test_lrat_asset_schema_accepts_valid_object() -> None:
    bundle = load_schema_bundle(REPO_ROOT / "schemas")
    raw = TINY_LRAT.read_bytes()
    zst = _zstd(raw)
    cert = _asset_cert(_sha(raw), FAKE_URL, _sha(zst))
    diags = validate_record_schema(cert, "certificate", "fixture.cert.json", bundle)
    assert not diags, [d.format() for d in diags]


def test_validate_lrat_asset_rejects_foreign_url() -> None:
    parsed = validate_lrat_asset(
        {
            "url": "https://evil.example/proof.lrat.zst",
            "sha256": "sha256:" + "a" * 64,
            "compression": "zstd",
        },
        "fixture.cert.json",
    )
    assert isinstance(parsed, list)
    assert any(d.code == "invalid_lrat_asset_url" for d in parsed)


def test_fetch_pinned_asset_hash_mismatch_and_missing_fail_closed(tmp_path: Path) -> None:
    zst = _zstd(TINY_LRAT.read_bytes())
    declared = "sha256:" + "b" * 64

    def fetcher(url: str) -> bytes:
        assert url == FAKE_URL
        return zst

    with pytest.raises(AssetError) as mismatch:
        fetch_pinned_asset(FAKE_URL, declared, cache_dir=tmp_path / "cache", fetcher=fetcher)
    assert mismatch.value.code == "asset_sha256_mismatch"

    def missing(url: str) -> bytes:
        raise AssetError("asset_missing", "not on the release")

    with pytest.raises(AssetError) as miss:
        fetch_pinned_asset(FAKE_URL, _sha(zst), cache_dir=tmp_path / "cache2", fetcher=missing)
    assert miss.value.code == "asset_missing"


def test_resolve_and_cake_lpr_from_local_fetcher_without_network(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("CERTBOUNDS_ALLOW_NETWORK_ASSETS", "0")
    monkeypatch.setenv("CERTBOUNDS_ASSET_CACHE", str(tmp_path / "cache"))
    raw = TINY_LRAT.read_bytes()
    zst = _zstd(raw)
    lrat_sha = _sha(raw)
    asset_sha = _sha(zst)
    calls = {"n": 0}

    def fetcher(url: str) -> bytes:
        calls["n"] += 1
        return zst

    def banned(url: str) -> bytes:
        raise AssertionError("default_fetch must not be called from this test")

    monkeypatch.setattr("certbounds.assets.default_fetch", banned)
    cert = _asset_cert(lrat_sha, FAKE_URL, asset_sha)
    # Empty cert roots: the proof must come from the asset, not certificates/.
    empty_roots = [tmp_path / "no-certs"]
    empty_roots[0].mkdir()
    bytes_out, path_out, diags = resolve_lrat_proof(
        lrat_sha,
        cert["distance_unsat"]["lrat_asset"],
        cert_roots=empty_roots,
        repo_root=REPO_ROOT,
        display_path="fixture.cert.json",
        fetcher=fetcher,
    )
    assert not diags and path_out is None and bytes_out == raw
    assert calls["n"] == 1

    math_diags = verify_certificate_math(
        cert,
        cert_roots=empty_roots,
        repo_root=REPO_ROOT,
        display_path="fixture.cert.json",
    )
    # verify_certificate_math uses default fetch unless cache is already populated;
    # the previous resolve_lrat_proof call cached the compressed asset.
    assert not math_diags, [d.format() for d in math_diags]

    sem = validate_certificate_semantics(
        cert,
        "fixture.cert.json",
        cert_roots=empty_roots,
        repo_root=REPO_ROOT,
        require_certificates=True,
    )
    assert not [d for d in sem if d.code == "missing_lrat"], [d.format() for d in sem]


def test_decompressed_lrat_hash_mismatch_fail_closed(tmp_path: Path) -> None:
    raw = TINY_LRAT.read_bytes()
    zst = _zstd(raw)
    wrong_lrat_sha = "sha256:" + "c" * 64
    asset = {"url": FAKE_URL, "sha256": _sha(zst), "compression": "zstd"}

    def fetcher(url: str) -> bytes:
        return zst

    _bytes, _path, diags = resolve_lrat_proof(
        wrong_lrat_sha,
        asset,
        cert_roots=[tmp_path / "no-certs"],
        repo_root=REPO_ROOT,
        display_path="fixture.cert.json",
        fetcher=fetcher,
    )
    (tmp_path / "no-certs").mkdir(exist_ok=True)
    assert any(d.code == "lrat_sha256_mismatch" for d in diags)


def test_require_certificates_without_asset_or_file_is_missing_lrat(tmp_path: Path) -> None:
    cert = json.loads(TINY_CERT.read_text(encoding="utf-8"))
    empty = tmp_path / "no-certs"
    empty.mkdir()
    diags = validate_certificate_semantics(
        cert,
        "fixture.cert.json",
        cert_roots=[empty],
        repo_root=REPO_ROOT,
        require_certificates=True,
    )
    assert any(d.code == "missing_lrat" for d in diags)


def test_default_fetch_disabled_by_env(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("CERTBOUNDS_ALLOW_NETWORK_ASSETS", "0")
    with pytest.raises(AssetError) as exc:
        default_fetch(FAKE_URL)
    assert exc.value.code == "asset_missing"


def test_s2_04_asset_url_rejects_leading_dash_dot_underscore() -> None:
    bad_urls = [
        "https://github.com/Brsanch/certbounds/releases/download/-badtag/file.lrat.zst",
        "https://github.com/Brsanch/certbounds/releases/download/.badtag/file.lrat.zst",
        "https://github.com/Brsanch/certbounds/releases/download/proofs-v1/-badfile.lrat.zst",
        "https://github.com/Brsanch/certbounds/releases/download/proofs-v1/_badfile.lrat.zst",
    ]
    for u in bad_urls:
        parsed = validate_lrat_asset(
            {"url": u, "sha256": "sha256:" + "a" * 64, "compression": "zstd"},
            "fixture.cert.json",
        )
        assert isinstance(parsed, list)
        assert any(d.code == "invalid_lrat_asset_url" for d in parsed), u


def test_s2_04_default_fetch_falls_back_from_gh_to_curl(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("CERTBOUNDS_ALLOW_NETWORK_ASSETS", "1")
    monkeypatch.setenv("GITHUB_TOKEN", "ghs_secret_never_in_argv")
    monkeypatch.setattr("shutil.which", lambda name: f"/usr/bin/{name}")

    calls: list[str] = []

    def fake_run_public(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[bytes]:
        prog = Path(cmd[0]).name
        calls.append(prog)
        # Never leak token or Authorization header into argv!
        assert all("ghs_secret_never_in_argv" not in arg and "Authorization" not in arg for arg in cmd)
        if prog == "gh":
            return subprocess.CompletedProcess(cmd, 1, b"", b"gh auth login required")
        assert prog == "curl"
        assert "--" in cmd
        out_idx = cmd.index("-o") + 1
        Path(cmd[out_idx]).write_bytes(b"mock-zstd-payload")
        return subprocess.CompletedProcess(cmd, 0, b"", b"")

    monkeypatch.setattr("subprocess.run", fake_run_public)
    payload = default_fetch(FAKE_URL)
    assert payload == b"mock-zstd-payload"
    assert calls == ["gh", "curl"]

    # Private-repo fallback: public curl fails -> resolves asset via api.github.com using stdin --config -
    api_calls: list[tuple[list[str], bytes]] = []

    def fake_run_private(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[bytes]:
        prog = Path(cmd[0]).name
        assert all("ghs_secret_never_in_argv" not in arg and "Authorization" not in arg for arg in cmd)
        stdin_bytes = kwargs.get("input") or b""
        assert isinstance(stdin_bytes, bytes)
        api_calls.append((cmd, stdin_bytes))
        if prog == "gh":
            return subprocess.CompletedProcess(cmd, 1, b"", b"gh failed")
        if "--config" not in cmd:
            # First public curl fails (e.g. 404 on private release)
            return subprocess.CompletedProcess(cmd, 22, b"", b"404")
        if "-o" not in cmd:
            # Metadata call via --config -
            assert b"ghs_secret_never_in_argv" in stdin_bytes
            meta = json.dumps(
                {
                    "assets": [
                        {
                            "name": "fixture-q3-n4-k0.lrat.zst",
                            "url": "https://api.github.com/repos/Brsanch/certbounds/releases/assets/999111",
                        }
                    ]
                }
            ).encode("utf-8")
            return subprocess.CompletedProcess(cmd, 0, meta, b"")
        # Asset binary download via --config -
        assert b"Accept: application/octet-stream" in stdin_bytes
        out_idx = cmd.index("-o") + 1
        Path(cmd[out_idx]).write_bytes(b"private-zstd-payload")
        return subprocess.CompletedProcess(cmd, 0, b"", b"")

    monkeypatch.setattr("subprocess.run", fake_run_private)
    payload_priv = default_fetch(FAKE_URL)
    assert payload_priv == b"private-zstd-payload"
    assert len(api_calls) == 4


def test_s2_04_streaming_decompression_enforces_size_cap() -> None:
    import gc
    import warnings

    # 4096 bytes of compressible payload with max_bytes=1024 must abort cleanly with zero ResourceWarnings
    big_raw = b"1 0\n" * 1024
    zst_bytes = _zstd(big_raw)
    with warnings.catch_warnings():
        warnings.simplefilter("error", ResourceWarning)
        with pytest.raises(AssetError) as exc:
            _run_decompress("zstd", zst_bytes, max_bytes=1024)
        gc.collect()
    assert exc.value.code == "asset_decompress_failed"
    assert "exceeds 1024 bytes" in exc.value.message

