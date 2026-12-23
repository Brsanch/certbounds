"""Regression tests for scripts/build_extended_grassl.py publication safeguards."""

from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
EXTENDED_DIR = REPO_ROOT / "tables" / "extended"


def _load_module(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    prev = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec.loader.exec_module(mod)
    finally:
        sys.dont_write_bytecode = prev
    return mod


def _css_713_witness(wid: str = "w-0001") -> dict[str, Any]:
    h = [
        [1, 0, 1, 0, 1, 0, 1],
        [0, 1, 1, 0, 0, 1, 1],
        [0, 0, 0, 1, 1, 1, 1],
    ]
    z = [0] * 7
    return {
        "id": wid, "q": 2, "p": 2, "m": 1, "n": 7, "k": 1, "d": 3, "pure": True,
        "H_X": [list(r) for r in h] + [list(z) for _ in range(3)],
        "H_Z": [list(z) for _ in range(3)] + [list(r) for r in h],
    }


def _make_tiny_bundle(tmp_path: Path, builder: Any) -> tuple[Path, list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
    bdir = tmp_path / "mini_ext"
    (bdir / "data").mkdir(parents=True)
    lowers = [_css_713_witness()]
    uppers: list[dict[str, Any]] = []
    dag_edges, table_out = builder.build_full_dag_and_table([2], {2: 7}, lowers, uppers)
    (bdir / "data" / "lower_witnesses.jsonl").write_text(
        "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in lowers), encoding="utf-8"
    )
    (bdir / "data" / "upper_certificates.jsonl").write_text("", encoding="utf-8")
    (bdir / "data" / "propagation_dag.jsonl").write_text(
        "".join(json.dumps(e, separators=(",", ":")) + "\n" for e in dag_edges), encoding="utf-8"
    )
    (bdir / "data" / "bounds_table.json").write_text(
        json.dumps(table_out, separators=(",", ":")) + "\n", encoding="utf-8"
    )
    builder._write_manifest(bdir)
    return bdir, lowers, uppers, dag_edges, table_out


@pytest.fixture(scope="module")
def checker_bin(tmp_path_factory: pytest.TempPathFactory) -> str:
    out = tmp_path_factory.mktemp("chk") / "distance_checker"
    subprocess.run(
        [
            "c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
            str(EXTENDED_DIR / "distance_checker.cpp"), "-o", str(out),
        ],
        check=True,
    )
    return str(out)


def test_builder_rejects_symlinks_and_bytecode_artifacts(tmp_path: Path) -> None:
    builder = _load_module("build_extended_grassl_t1", REPO_ROOT / "scripts" / "build_extended_grassl.py")
    bdir, _, _, _, _ = _make_tiny_bundle(tmp_path, builder)

    # 1. Symlink at supplied bundle root rejected before resolution.
    link_root = tmp_path / "symlink_ext"
    link_root.symlink_to(bdir)
    with pytest.raises(ValueError, match="symlink"):
        builder._resolve_non_symlink_bundle_dir(link_root)

    # 2. Symlink inside bundle rejected.
    outside = tmp_path / "outside.txt"
    outside.write_text("do not touch", encoding="utf-8")
    (bdir / "data" / "sneaky.link").symlink_to(outside)
    with pytest.raises(ValueError, match="Symlink"):
        builder._assert_clean_bundle_tree(bdir)
    (bdir / "data" / "sneaky.link").unlink()

    # 3. Bytecode / __pycache__ artifact rejected (never silently excluded).
    pycache = bdir / "__pycache__"
    pycache.mkdir()
    (pycache / "verify.cpython-312.pyc").write_bytes(b"0000")
    with pytest.raises(ValueError, match="cache|bytecode"):
        builder._assert_clean_bundle_tree(bdir)


def test_builder_rejects_corrupted_witness_before_publishing(tmp_path: Path, checker_bin: str) -> None:
    builder = _load_module("build_extended_grassl_t2", REPO_ROOT / "scripts" / "build_extended_grassl.py")
    bdir, lowers, uppers, dag_edges, table_out = _make_tiny_bundle(tmp_path, builder)
    orig_manifest = (bdir / "manifest.json").read_text(encoding="utf-8")
    orig_sha = hashlib.sha256(orig_manifest.encode("utf-8")).hexdigest()

    # Rank-deficient witness (zero out row 0) must fail staged full verification, leaving live untouched.
    bad_w = _css_713_witness()
    bad_w["H_X"][0] = [0] * 7
    with pytest.raises(ValueError, match="rank"):
        builder._publish_staged_bundle(
            bdir, [bad_w], uppers, dag_edges, table_out,
            expected_manifest_sha256=orig_sha, checker_bin=checker_bin,
        )
    assert (bdir / "manifest.json").read_text(encoding="utf-8") == orig_manifest


def test_builder_recovers_interrupted_publish_and_guards_concurrent_generation(tmp_path: Path, checker_bin: str) -> None:
    builder = _load_module("build_extended_grassl_t3", REPO_ROOT / "scripts" / "build_extended_grassl.py")
    bdir, lowers, uppers, dag_edges, table_out = _make_tiny_bundle(tmp_path, builder)
    orig_manifest = (bdir / "manifest.json").read_text(encoding="utf-8")
    orig_sha = hashlib.sha256(orig_manifest.encode("utf-8")).hexdigest()

    # 1. Inject crash halfway through publication; live files are mixed until recovery runs.
    with pytest.raises(RuntimeError, match="Injected publication crash"):
        builder._publish_staged_bundle(
            bdir, lowers, uppers, dag_edges, table_out,
            expected_manifest_sha256=orig_sha, checker_bin=checker_bin,
            _inject_failure_after=2,
        )
    assert builder._recover_interrupted_publish(bdir) is True
    assert (bdir / "manifest.json").read_text(encoding="utf-8") == orig_manifest
    builder.ext_verify.verify_bundle(bdir, checker_bin, 1, 10.0, skip_lower=False)

    # 2. Changed generation SHA rejected cleanly before modifying live files.
    with pytest.raises(ValueError, match="changed concurrently"):
        builder._publish_staged_bundle(
            bdir, lowers, uppers, dag_edges, table_out,
            expected_manifest_sha256="0" * 64, checker_bin=checker_bin,
        )


def test_builder_preserves_algebraic_witnesses_and_gzip_uppers(tmp_path: Path, checker_bin: str) -> None:
    import gzip as _gzip

    builder = _load_module("build_extended_grassl_t4", REPO_ROOT / "scripts" / "build_extended_grassl.py")
    bdir = tmp_path / "mini_alg_gz"
    (bdir / "data").mkdir(parents=True)
    alg_713 = {
        "id": "a-0001", "kind": "css_cyclic_bch", "q": 2, "p": 2, "m": 1,
        "n": 7, "k": 1, "d": 3, "pure": True, "n_cyc": 7, "extended": False,
        "Z_1": [1, 2, 4], "Z_2": [1, 2, 4],
        "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
    }
    tiny_upper = {
        "id": "u-0001", "q": 2, "n": 1, "k": 1, "d": 2, "pure": False,
        "dual": {"y_a0": -3, "y_macwilliams_eq": {"0": 2, "1": 1}},
    }
    lowers: list[dict[str, Any]] = []
    uppers = [tiny_upper]
    dag_edges, table_out = builder.build_full_dag_and_table([2], {2: 7}, lowers, uppers, algebraic_records=[alg_713])
    assert table_out["summary"]["algebraic_witnesses"] == 1
    assert table_out["cells"]["q2-n7-k1"][0] == 3
    (bdir / "data" / "lower_witnesses.jsonl").write_text("", encoding="utf-8")
    (bdir / "data" / "algebraic_witnesses.jsonl").write_text(json.dumps(alg_713) + "\n", encoding="utf-8")
    with (bdir / "data" / "upper_certificates.jsonl.gz").open("wb") as raw_f, _gzip.GzipFile(
        filename="", mode="wb", fileobj=raw_f, compresslevel=6, mtime=0
    ) as gz:
        gz.write((json.dumps(tiny_upper) + "\n").encode("utf-8"))
    (bdir / "data" / "propagation_dag.jsonl").write_text(
        "".join(json.dumps(e, separators=(",", ":")) + "\n" for e in dag_edges), encoding="utf-8"
    )
    (bdir / "data" / "bounds_table.json").write_text(
        json.dumps(table_out, separators=(",", ":")) + "\n", encoding="utf-8"
    )
    builder._write_manifest(bdir)
    orig_sha = hashlib.sha256((bdir / "manifest.json").read_bytes()).hexdigest()

    builder._publish_staged_bundle(
        bdir, lowers, uppers, dag_edges, table_out,
        expected_manifest_sha256=orig_sha, checker_bin=checker_bin,
    )
    res = builder.ext_verify.verify_bundle(bdir, checker_bin, 1, 10.0, skip_lower=False)
    assert res["ok"] is True
    assert res["algebraic_witnesses"] == 1
    assert res["upper_certificates"] == 1


def test_recovery_rejects_corrupted_or_missing_backup_before_mutating_live(tmp_path: Path, checker_bin: str) -> None:
    builder = _load_module("build_extended_grassl_t5", REPO_ROOT / "scripts" / "build_extended_grassl.py")
    bdir, lowers, uppers, dag_edges, table_out = _make_tiny_bundle(tmp_path, builder)
    orig_manifest = (bdir / "manifest.json").read_text(encoding="utf-8")
    orig_sha = hashlib.sha256(orig_manifest.encode("utf-8")).hexdigest()

    with pytest.raises(RuntimeError, match="Injected publication crash"):
        builder._publish_staged_bundle(
            bdir, lowers, uppers, dag_edges, table_out,
            expected_manifest_sha256=orig_sha, checker_bin=checker_bin,
            _inject_failure_after=2,
        )
    _, journal_path = builder._journal_paths(bdir)
    journal_obj = json.loads(journal_path.read_text(encoding="utf-8"))
    bak_dir = bdir.parent / journal_obj["backup_dir"]
    live_bt_before = (bdir / "data" / "bounds_table.json").read_bytes()

    # 1. Missing backup file must abort BEFORE mutating live files.
    bak_bt = bak_dir / "data" / "bounds_table.json"
    saved_bak_bt = bak_bt.read_bytes()
    bak_bt.unlink()
    with pytest.raises(ValueError, match="Backup file missing"):
        builder._recover_interrupted_publish(bdir)
    assert (bdir / "data" / "bounds_table.json").read_bytes() == live_bt_before

    # 2. Tampered backup file digest must abort BEFORE mutating live files.
    bak_bt.write_bytes(saved_bak_bt + b" ")
    with pytest.raises(ValueError, match="integrity mismatch"):
        builder._recover_interrupted_publish(bdir)
    assert (bdir / "data" / "bounds_table.json").read_bytes() == live_bt_before
    bak_bt.write_bytes(saved_bak_bt)

    # 3. Disallowed relpath in journal rejected.
    saved_journal = journal_path.read_text(encoding="utf-8")
    bad_j = dict(journal_obj)
    bad_j["relpaths"] = ["../escape.txt", "manifest.json"]
    journal_path.write_text(json.dumps(bad_j) + "\n", encoding="utf-8")
    with pytest.raises(ValueError, match="disallowed relpaths"):
        builder._recover_interrupted_publish(bdir)

    # 4. Restore valid journal and verify recovery succeeds cleanly.
    journal_path.write_text(saved_journal, encoding="utf-8")
    assert builder._recover_interrupted_publish(bdir) is True
    builder.ext_verify.verify_bundle(bdir, checker_bin, 1, 10.0, skip_lower=False)


def test_prune_dominated_upper_certificates_is_lossless() -> None:
    builder = _load_module("build_extended_grassl_t6", REPO_ROOT / "scripts" / "build_extended_grassl.py")
    # Strictly sub-Singleton upper certs for q=2 (prime, max_n=20) so every domination
    # test genuinely exercises upper propagation rules rather than Singleton:
    # - u-0001 at (14, 2) d=5 (u=4 < Singleton=7): irredundant -> KEPT
    # - u-0002 at (13, 2) d=5 (u=4 < Singleton=6): dominated by lengthening_upper from (14,2)<=4 -> PRUNED
    # - u-0003 at (14, 3) d=5 (u=4 < Singleton=6): dominated by subcode_upper from (14,2)<=4 -> PRUNED
    # - u-0004 at (15, 2) d=6 (u=5 < Singleton=7): dominated by puncturing_upper from (14,2)<=4 -> PRUNED
    # - u-0005 at (12, 0) d=5 (u=4 < Singleton=7): irredundant (k=0 has no upper predecessors) -> KEPT
    # - u-0006 at (12, 0) d=6 (u=5 < Singleton=7): looser duplicate at (12,0) -> PRUNED
    # - u-0007 at (14, 2) d=6 (u=5 < Singleton=7): looser duplicate at (14,2) -> PRUNED
    # Plus composite q=4 (max_n=16): puncturing_upper is FORBIDDEN for composite q!
    # - u-0008 at (14, 2) d=5 (u=4 < Singleton=7): irredundant -> KEPT
    # - u-0009 at (15, 2) d=6 (u=5 < Singleton=7): NOT dominated at composite q=4 -> MUST BE KEPT!
    certs = [
        {"id": "u-0001", "q": 2, "n": 14, "k": 2, "d": 5},
        {"id": "u-0002", "q": 2, "n": 13, "k": 2, "d": 5},
        {"id": "u-0003", "q": 2, "n": 14, "k": 3, "d": 5},
        {"id": "u-0004", "q": 2, "n": 15, "k": 2, "d": 6},
        {"id": "u-0005", "q": 2, "n": 12, "k": 0, "d": 5},
        {"id": "u-0006", "q": 2, "n": 12, "k": 0, "d": 6},
        {"id": "u-0007", "q": 2, "n": 14, "k": 2, "d": 6},
        {"id": "u-0008", "q": 4, "n": 14, "k": 2, "d": 5},
        {"id": "u-0009", "q": 4, "n": 15, "k": 2, "d": 6},
    ]
    kept, pruned = builder.prune_dominated_upper_certificates([2, 4], {2: 20, 4: 16}, certs)
    assert pruned == 5
    assert [c["id"] for c in kept] == ["u-0001", "u-0005", "u-0008", "u-0009"]


def test_recovery_rejects_backup_dir_aliasing_live_bundle(tmp_path: Path) -> None:
    builder = _load_module("build_extended_grassl_t9", REPO_ROOT / "scripts" / "build_extended_grassl.py")
    bdir, _, _, _, _ = _make_tiny_bundle(tmp_path, builder)
    _, journal_path = builder._journal_paths(bdir)
    manifest_sha = hashlib.sha256((bdir / "manifest.json").read_bytes()).hexdigest()
    journal_path.write_text(
        json.dumps({
            "relpaths": ["manifest.json"],
            "prev_manifest_sha256": manifest_sha,
            "backup_dir": bdir.name,
        }) + "\n",
        encoding="utf-8",
    )
    with pytest.raises(ValueError, match="backup_dir must start with"):
        builder._recover_interrupted_publish(bdir)
    # Live bundle must remain completely intact!
    assert (bdir / "manifest.json").is_file()
    assert (bdir / "data" / "bounds_table.json").is_file()


def test_publish_rejects_divergent_verifier_sources(tmp_path: Path, checker_bin: str) -> None:
    builder = _load_module("build_extended_grassl_t8", REPO_ROOT / "scripts" / "build_extended_grassl.py")
    bdir, lowers, uppers, dag_edges, table_out = _make_tiny_bundle(tmp_path, builder)
    for vrel in ("verify.py", "algebraic_verifier.py", "distance_checker.cpp"):
        (bdir / vrel).write_bytes((EXTENDED_DIR / vrel).read_bytes())
    # Tamper verify.py in target bundle and re-sign manifest.
    (bdir / "verify.py").write_text("# stale verifier\n", encoding="utf-8")
    builder._write_manifest(bdir)
    init_sha = hashlib.sha256((bdir / "manifest.json").read_bytes()).hexdigest()

    with pytest.raises(ValueError, match="diverges from checkout verifier"):
        builder._publish_staged_bundle(
            bdir, lowers, uppers, dag_edges, table_out,
            expected_manifest_sha256=init_sha,
            checker_bin=checker_bin,
            workers=1,
        )
