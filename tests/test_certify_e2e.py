"""End-to-end tests for ./certify on [[5,1,3]]_2, [[4,0,3]]_3, and mutated inputs."""

from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import shutil
import subprocess

import pytest
import yaml

from certbounds.lrat import find_cadical, find_cake_lpr

HAS_CADICAL = find_cadical() is not None


def _run_certify(repo_root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(repo_root / "certify"), *args],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )


class TestCertifyEndToEnd:
    def test_verify_diff_passes_on_clean_repo(self, repo_root: Path) -> None:
        if os.environ.get("CERTBOUNDS_SKIP_E2E_VERIFY_DIFF") == "1":
            pytest.skip("covered by dedicated ./certify verify-diff CI step")
        assert find_cake_lpr(repo_root=repo_root) is not None
        proc = _run_certify(repo_root, "verify-diff")
        assert proc.returncode == 0, f"stdout={proc.stdout}\nstderr={proc.stderr}"
        assert "OK:" in proc.stdout

    def test_verify_targeted_m2_fixtures_passes(self, repo_root: Path) -> None:
        m2_dir = repo_root / "tests" / "fixtures" / "m2"
        proc = _run_certify(
            repo_root,
            "verify",
            str(m2_dir / "cells"),
            str(m2_dir / "certificates"),
        )
        assert proc.returncode == 0, f"stdout={proc.stdout}\nstderr={proc.stderr}"

    def test_verify_existing_lrat_pass_and_spoiled_proof_fail(
        self, repo_root: Path, tmp_path: Path
    ) -> None:
        m2_dir = repo_root / "tests" / "fixtures" / "m2"
        certs_root = m2_dir / "certificates"
        cert_5 = next(certs_root.rglob("c40fbb90*.cert.json"))
        cert_obj = json.loads(cert_5.read_text(encoding="utf-8"))
        lrat_hex = cert_obj["distance_unsat"]["lrat_sha256"].split(":", 1)[1]
        lrat_5 = certs_root / "sha256" / lrat_hex[:2] / f"{lrat_hex}.lrat"

        # Pass with valid committed LRAT (works even without cadical in CI!)
        out_dir = tmp_path / "certs_ok"
        proc_ok = _run_certify(
            repo_root,
            "code",
            "--q",
            "2",
            "--generators",
            str(m2_dir / "q2_n5_k1.generators.yaml"),
            "--d-target",
            "3",
            "--lrat",
            str(lrat_5),
            "--out-dir",
            str(out_dir),
        )
        assert proc_ok.returncode == 0, proc_ok.stderr
        payload = json.loads(proc_ok.stdout)
        assert payload["status"] == "VERIFIED UNSAT"
        assert Path(payload["cert_path"]).is_file()

        # Verify generated workspace passes ./certify verify
        proc_v = _run_certify(repo_root, "verify", str(out_dir))
        assert proc_v.returncode == 0, proc_v.stderr

        # Spoil one byte of the LRAT proof -> MUST FAIL in both code --lrat and verify
        spoiled_lrat = tmp_path / "spoiled.lrat"
        raw_lrat = bytearray(lrat_5.read_bytes())
        raw_lrat[0] ^= 0x01
        spoiled_lrat.write_bytes(bytes(raw_lrat))

        proc_spoiled = _run_certify(
            repo_root,
            "code",
            "--q",
            "2",
            "--generators",
            str(m2_dir / "q2_n5_k1.generators.yaml"),
            "--d-target",
            "3",
            "--lrat",
            str(spoiled_lrat),
            "--out-dir",
            str(tmp_path / "certs_bad"),
        )
        assert proc_spoiled.returncode != 0

        # Also spoil the LRAT inside out_dir in place -> ./certify verify MUST FAIL
        lrat_in_out = Path(payload["lrat_path"])
        lrat_in_out.write_bytes(bytes(raw_lrat))
        proc_v_bad = _run_certify(repo_root, "verify", str(out_dir))
        assert proc_v_bad.returncode != 0

    def test_verify_rejects_mutated_generator_and_illegal_propagation(
        self, repo_root: Path, tmp_path: Path
    ) -> None:
        m2_dir = repo_root / "tests" / "fixtures" / "m2"
        # Copy certificates and flip a generator entry in the [[4,0,3]]_3 cert
        bad_certs = tmp_path / "certificates"
        shutil.copytree(m2_dir / "certificates", bad_certs)
        cert_3 = next(bad_certs.rglob("ca427096*.cert.json"))
        data = json.loads(cert_3.read_text(encoding="utf-8"))
        data["stabilizer"]["generators"][0]["x"][0] = 2
        cert_3.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
        proc_bad_cert = _run_certify(repo_root, "verify", str(bad_certs))
        assert proc_bad_cert.returncode != 0

        # Illegal propagation cell (k=0 lengthening) -> ./certify propagate MUST FAIL
        bad_cells = tmp_path / "cells"
        shutil.copytree(m2_dir / "cells", bad_cells)
        illegal = bad_cells / "q=03" / "n=0005" / "k=0000.yaml"
        illegal.parent.mkdir(parents=True, exist_ok=True)
        illegal.write_text(
            yaml.safe_dump(
                {
                    "schema_version": "1.2",
                    "record_type": "cell",
                    "cell_id": "q3-n5-k0",
                    "parameters": {"q": 3, "n": 5, "k": 0},
                    "default_family": "additive_stabilizer",
                    "certified": {
                        "d_lower": {
                            "value": 3,
                            "trust_level": "L2",
                            "verification_id": "prop:illegal-k0-lengthen",
                            "scope": {
                                "code_family": "additive_stabilizer",
                                "distance_mode": "pure",
                                "assumptions": [],
                                "proves": "Illegal k=0 lengthening mutant cell for end-to-end propagate test.",
                            },
                            "certificate": {
                                "certificate_kind": "propagation_step",
                                "propagation": {
                                    "rule": "lengthening",
                                    "direction": "lower",
                                    "parent_cell_id": "q3-n4-k0",
                                },
                            },
                            "credits": {"verification": [{"name": "Test Checker", "role": "system"}]},
                            "verified_at": "2026-12-01T14:00:00Z",
                        }
                    },
                    "history": [],
                    "disputes": [],
                }
            ),
            encoding="utf-8",
        )
        proc_bad_prop = _run_certify(repo_root, "propagate", str(bad_cells))
        assert proc_bad_prop.returncode != 0

    @pytest.mark.skipif(not HAS_CADICAL, reason="cadical not installed in this environment")
    def test_solve_lrat_5qubit_pass_and_mutations_fail(
        self, repo_root: Path, tmp_path: Path
    ) -> None:
        m2_dir = repo_root / "tests" / "fixtures" / "m2"
        gen_5 = m2_dir / "q2_n5_k1.generators.yaml"
        out_dir = tmp_path / "out5"

        # Happy path: [[5, 1, 3]]_2 d_target=3 UNSAT solved by cadical & checked by cake_lpr
        proc_ok = _run_certify(
            repo_root,
            "code",
            "--q",
            "2",
            "--generators",
            str(gen_5),
            "--d-target",
            "3",
            "--solve-lrat",
            "--propagate",
            "--out-dir",
            str(out_dir),
        )
        assert proc_ok.returncode == 0, proc_ok.stderr
        payload = json.loads(proc_ok.stdout)
        assert payload["status"] == "VERIFIED UNSAT"
        assert payload["cell_id"] == "q2-n5-k1"
        assert len(payload["propagation_targets"]) == 2

        # Overclaiming d_target=4 (SAT) MUST FAIL at solver step (not CLI/file conflict!)
        gen_5_no_d = copy.deepcopy(yaml.safe_load(gen_5.read_text(encoding="utf-8")))
        gen_5_no_d.pop("d_target", None)
        gen_5_nod_path = tmp_path / "q2_n5_k1_no_d.yaml"
        gen_5_nod_path.write_text(yaml.safe_dump(gen_5_no_d), encoding="utf-8")
        proc_sat = _run_certify(
            repo_root,
            "code",
            "--q",
            "2",
            "--generators",
            str(gen_5_nod_path),
            "--d-target",
            "4",
            "--solve-lrat",
            "--out-dir",
            str(tmp_path / "out5_d4"),
        )
        assert proc_sat.returncode != 0
        assert "[solve_sat]" in proc_sat.stderr

        # Mutated generator matrix (flipped bit breaking commutativity) MUST FAIL with symplectic_non_commuting
        bad_doc = copy.deepcopy(yaml.safe_load(gen_5.read_text(encoding="utf-8")))
        bad_doc["stabilizer"]["generators"][0]["x"][2] = 1
        bad_gen = tmp_path / "mutated_5qubit.yaml"
        bad_gen.write_text(yaml.safe_dump(bad_doc), encoding="utf-8")
        proc_mut = _run_certify(
            repo_root,
            "code",
            "--q",
            "2",
            "--generators",
            str(bad_gen),
            "--d-target",
            "3",
            "--solve-lrat",
            "--out-dir",
            str(tmp_path / "out5_mut"),
        )
        assert proc_mut.returncode != 0
        assert "[symplectic_non_commuting]" in proc_mut.stderr

    @pytest.mark.skipif(not HAS_CADICAL, reason="cadical not installed in this environment")
    def test_solve_lrat_qutrit_ame43_pass_and_mutations_fail(
        self, repo_root: Path, tmp_path: Path
    ) -> None:
        m2_dir = repo_root / "tests" / "fixtures" / "m2"
        gen_3 = m2_dir / "q3_n4_k0.generators.yaml"
        out_dir = tmp_path / "out3"

        # Happy path: [[4, 0, 3]]_3 (k=0, pure) d_target=3 UNSAT
        proc_ok = _run_certify(
            repo_root,
            "code",
            "--q",
            "3",
            "--generators",
            str(gen_3),
            "--d-target",
            "3",
            "--solve-lrat",
            "--out-dir",
            str(out_dir),
        )
        assert proc_ok.returncode == 0, proc_ok.stderr
        payload = json.loads(proc_ok.stdout)
        assert payload["status"] == "VERIFIED UNSAT"
        assert payload["distance_mode"] == "pure"

        # Trying distance_mode=degenerate on k=0 MUST FAIL with k_zero_requires_pure (not load_error)
        gen_3_no_mode = copy.deepcopy(yaml.safe_load(gen_3.read_text(encoding="utf-8")))
        gen_3_no_mode.pop("distance_mode", None)
        gen_3_nomode_path = tmp_path / "q3_n4_k0_nomode.yaml"
        gen_3_nomode_path.write_text(yaml.safe_dump(gen_3_no_mode), encoding="utf-8")
        proc_deg = _run_certify(
            repo_root,
            "code",
            "--q",
            "3",
            "--generators",
            str(gen_3_nomode_path),
            "--d-target",
            "3",
            "--distance-mode",
            "degenerate",
            "--solve-lrat",
            "--out-dir",
            str(tmp_path / "out3_deg"),
        )
        assert proc_deg.returncode != 0
        assert "[k_zero_requires_pure]" in proc_deg.stderr

        # Mutated qutrit generator entry MUST FAIL with fq_symplectic_non_isotropic
        bad_doc = copy.deepcopy(yaml.safe_load(gen_3.read_text(encoding="utf-8")))
        bad_doc["stabilizer"]["generators"][0]["x"][3] = 2
        bad_gen = tmp_path / "mutated_qutrit.yaml"
        bad_gen.write_text(yaml.safe_dump(bad_doc), encoding="utf-8")
        proc_mut = _run_certify(
            repo_root,
            "code",
            "--q",
            "3",
            "--generators",
            str(bad_gen),
            "--d-target",
            "3",
            "--solve-lrat",
            "--out-dir",
            str(tmp_path / "out3_mut"),
        )
        assert proc_mut.returncode != 0
        assert "[fq_symplectic_non_isotropic]" in proc_mut.stderr

    def test_verify_and_propagate_fail_closed_on_empty_or_missing_paths(
        self, repo_root: Path, tmp_path: Path
    ) -> None:
        empty_dir = tmp_path / "empty_dir"
        empty_dir.mkdir()
        proc_empty = _run_certify(repo_root, "verify", str(empty_dir))
        assert proc_empty.returncode != 0
        assert "[empty_directory]" in proc_empty.stderr

        proc_miss_prop = _run_certify(repo_root, "propagate", str(tmp_path / "missing_cells"))
        assert proc_miss_prop.returncode != 0
        assert "[io_error]" in proc_miss_prop.stderr

        # Passing both --solve-lrat and --lrat is rejected
        m2_dir = repo_root / "tests" / "fixtures" / "m2"
        proc_both = _run_certify(
            repo_root,
            "code",
            "--q",
            "2",
            "--generators",
            str(m2_dir / "q2_n5_k1.generators.yaml"),
            "--d-target",
            "3",
            "--solve-lrat",
            "--lrat",
            str(tmp_path / "dummy.lrat"),
        )
        assert proc_both.returncode == 2

    def test_s2_03_single_cell_verify_and_default_propagate(self, repo_root: Path) -> None:
        # ./certify propagate with zero path args defaults to repo cells/
        proc_prop = _run_certify(repo_root, "propagate")
        assert proc_prop.returncode == 0, proc_prop.stderr
        assert "OK:" in proc_prop.stdout

        # ./certify verify on direct L2 cell verifies its referenced certificate via cake_lpr
        proc_11 = _run_certify(repo_root, "verify", "cells/q=04/n=0011/k=0003.yaml")
        assert proc_11.returncode == 0, proc_11.stderr
        assert "1 certificate(s) with cake_lpr" in proc_11.stdout

        # ./certify verify on propagated child cell loads repo cells/ context and verifies parent cert via cake_lpr
        proc_12 = _run_certify(repo_root, "verify", "cells/q=04/n=0012/k=0003.yaml")
        assert proc_12.returncode == 0, proc_12.stderr
        assert "1 certificate(s) with cake_lpr" in proc_12.stdout

        # ./certify verify on propagated claim validates propagation graph and verifies parent cert via cake_lpr
        proc_claim = _run_certify(
            repo_root,
            "verify",
            "claims/doi/10.5281/zenodo.24613225/cor-1-derived-12-3-5.yaml",
        )
        assert proc_claim.returncode == 0, proc_claim.stderr
        assert "1 certificate(s) with cake_lpr" in proc_claim.stdout

    def test_s2_05_check_lean_axioms_strict_parser_and_manifest(
        self, repo_root: Path, tmp_path: Path
    ) -> None:
        import sys

        script = str(repo_root / "scripts" / "check_lean_axioms.py")
        audit_file = tmp_path / "Audit.lean"
        audit_file.write_text(
            "import QeccFarkas\n/- comment -/\n#print axioms Foo.t1\n#print axioms Foo.t2\n",
            encoding="utf-8",
        )

        ok_report = (
            "'Foo.t1' depends on axioms: [propext, Quot.sound]\n"
            "'Foo.t2' does not depend on any axioms\n"
        )
        proc_ok = subprocess.run(
            [sys.executable, script, "--audit-file", str(audit_file)],
            input=ok_report,
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc_ok.returncode == 0, proc_ok.stderr

        # Unexpected line must fail closed
        proc_garbage = subprocess.run(
            [sys.executable, script, "--audit-file", str(audit_file)],
            input=ok_report + "unexpected compiler diagnostic\n",
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc_garbage.returncode != 0

        # Missing declaration from Audit.lean must fail closed
        proc_missing = subprocess.run(
            [sys.executable, script, "--audit-file", str(audit_file)],
            input="'Foo.t1' depends on axioms: [propext]\n",
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc_missing.returncode != 0

