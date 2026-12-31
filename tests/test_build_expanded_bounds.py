"""Regression tests for scripts/build_expanded_bounds.py publication safeguards."""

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
EXPANDED_DIR = REPO_ROOT / "tables" / "expanded"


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
            str(EXPANDED_DIR / "distance_checker.cpp"), "-o", str(out),
        ],
        check=True,
    )
    return str(out)


def test_builder_rejects_symlinks_and_bytecode_artifacts(tmp_path: Path) -> None:
    builder = _load_module("build_expanded_bounds_t1", REPO_ROOT / "scripts" / "build_expanded_bounds.py")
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
    builder = _load_module("build_expanded_bounds_t2", REPO_ROOT / "scripts" / "build_expanded_bounds.py")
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
    builder = _load_module("build_expanded_bounds_t3", REPO_ROOT / "scripts" / "build_expanded_bounds.py")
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

    builder = _load_module("build_expanded_bounds_t4", REPO_ROOT / "scripts" / "build_expanded_bounds.py")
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
    builder = _load_module("build_expanded_bounds_t5", REPO_ROOT / "scripts" / "build_expanded_bounds.py")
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


def test_main_cli_executes_cleanly_on_tiny_bundle(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    builder = _load_module("build_expanded_bounds_t6", REPO_ROOT / "scripts" / "build_expanded_bounds.py")
    bdir, _, _, _, _ = _make_tiny_bundle(tmp_path, builder)
    monkeypatch.setattr(builder, "DEFAULT_QS", [2])
    monkeypatch.setattr(builder, "DEFAULT_MAX_N_BY_Q", {2: 7})
    monkeypatch.setattr(
        sys,
        "argv",
        ["build_expanded_bounds.py", "--bundle-dir", str(bdir), "--skip-lp-sweep", "--skip-new-lowers", "--workers", "1"],
    )
    rc = builder.main()
    assert rc == 0
    assert builder.ext_verify.verify_manifest(bdir) == 4


def test_horizon_derivatives_share_the_rollback_journal(tmp_path: Path) -> None:
    import shutil

    builder = _load_module("_horizon_builder", REPO_ROOT / "scripts/build_expanded_bounds.py")
    live, *_ = _make_tiny_bundle(tmp_path, builder)
    dag, table = "data/horizon_dag.jsonl.gz", "data/bounds_table.json"
    (live / dag).write_bytes(b"previous trace")
    builder._write_manifest(live)
    before = {name: (live / name).read_bytes() for name in (dag, table, "manifest.json")}
    stage = tmp_path / "stage"
    shutil.copytree(live, stage)
    for name in (dag, table):
        (stage / name).write_bytes(b"new generation")
    builder._write_manifest(stage)
    _, journal = builder._journal_paths(live)
    with pytest.raises(RuntimeError, match="Injected publication crash"):
        builder._commit_stage(live, stage, tuple(before), hashlib.sha256(before["manifest.json"]).hexdigest(),
                              journal, _inject_failure_after=2)
    assert journal.exists()
    assert builder._recover_interrupted_publish(live)
    assert not journal.exists()
    assert {name: (live / name).read_bytes() for name in before} == before


def test_horizon_refuses_partial_or_substituted_bundles(tmp_path: Path) -> None:
    builder = _load_module("_horizon_builder_guard", REPO_ROOT / "scripts/build_expanded_bounds.py")
    live, *_ = _make_tiny_bundle(tmp_path, builder)
    (live / "data/seed_bounds_table.json").write_bytes((live / "data/bounds_table.json").read_bytes())
    builder._write_manifest(live)
    with pytest.raises(ValueError, match="complete horizon verifier"):
        builder.ext_verify.verify_bundle(live, None, 1, 120.0, skip_lower=True)
    with pytest.raises(ValueError, match="native shard"):
        builder.ext_verify.verify_bundle(EXPANDED_DIR, None, 1, 120.0, native_shard=1, skip_lower=True)
    with pytest.raises(ValueError, match="Metal"):
        builder.ext_verify.verify_bundle(EXPANDED_DIR, None, 1, 120.0, native_shard=1, metal=True)


def test_separate_seed_builder_generalized_concatenation(tmp_path: Path) -> None:
    builder = _load_module("_gc_builder", REPO_ROOT / "scripts/build_expanded_bounds.py")
    grid = {2: 18, 4: 3}
    seeds = [
        dict(id="w-0001", q=2, n=6, k=4, d=2, pure=True),
        dict(id="w-0002", q=4, n=3, k=1, d=2, pure=True),
    ]
    edges, table = builder.build_full_dag_and_table(list(grid), grid, seeds, [])
    assert table["cells"]["q2-n18-k14"][0] == 2
    assert any(e["rule"] == "gen_concat" and len(e["parents"]) == 2 for e in edges)
    lo, hi = builder.ext_verify.replay_textbook_grid(list(grid), grid, seeds, [])
    expected = {key: (lo[key], hi[key]) for key in lo}
    path = tmp_path / "edges.jsonl"
    path.write_text("".join(json.dumps(e) + "\n" for e in edges))
    assert builder.ext_verify.verify_dag(
        path, list(grid), grid, {w["id"]: w for w in seeds}, {}, expected,
    ) == len(edges)


def test_manifest_rechecked_after_replay(tmp_path: Path) -> None:
    builder = _load_module("_generation_builder", REPO_ROOT / "scripts/build_expanded_bounds.py")
    live, *_ = _make_tiny_bundle(tmp_path, builder)
    verifier = builder.ext_verify
    digest = verifier._sha256_file(live / "manifest.json")
    verifier._confirm_generation(live, digest)
    (live / "unlisted").write_text("changed")
    with pytest.raises(ValueError):
        verifier._confirm_generation(live, digest)
    builder._write_manifest(live)
    with pytest.raises(ValueError, match="manifest changed"):
        verifier._confirm_generation(live, digest)


def test_ci_requires_full_cpu_matrix() -> None:
    import yaml

    workflows = REPO_ROOT / ".github/workflows"
    gate = yaml.safe_load((workflows / "verify-expanded.yml").read_text())
    jobs = gate["jobs"]
    assert set(jobs["expanded-gate"]["needs"]) == {"expanded-fast", "expanded-witnesses", "expanded-native"}
    native = jobs["expanded-native"]
    assert native["runs-on"] == "ubuntu-24.04-arm"
    assert native["timeout-minutes"] < 360
    assert native["strategy"]["fail-fast"] is False
    assert "native-shards" in native["strategy"]["matrix"]["shard"]
    assert "--native-shard" in native["steps"][-1]["run"]
    assert not any(job.get("continue-on-error") for job in jobs.values())
    assert "needs.expanded-native.result" in jobs["expanded-gate"]["steps"][-1]["run"]
    parent = yaml.safe_load((workflows / "verify-pr.yml").read_text())
    assert parent["jobs"]["expanded"]["uses"] == "./.github/workflows/verify-expanded.yml"
    pages = yaml.safe_load((workflows / "pages.yml").read_text())
    assert pages["jobs"]["manual-proof"]["uses"] == parent["jobs"]["expanded"]["uses"]
    assert "needs.manual-proof.result == 'success'" in pages["jobs"]["build"]["if"]
    deploy_if = pages["jobs"]["deploy"]["if"]
    assert "!cancelled()" in deploy_if
    assert "needs.build.result == 'success'" in deploy_if
