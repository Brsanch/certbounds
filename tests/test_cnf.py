"""Golden-byte, structural, and cake_lpr tests for qecc-dist-cnf-v1.2 (§5.2–5.3)."""

from __future__ import annotations

import copy
import json
from pathlib import Path
import subprocess
import sys

import pytest

from certbounds.cnf import (
    ENCODER_VERSION,
    TRIVIAL_UNSAT_CNF_BYTES,
    generate_distance_cnf,
    scale_onehot,
)
from certbounds.lrat import (
    find_cake_lpr,
    verify_certificate_math,
    verify_unsat_with_cake_lpr,
)
from certbounds.stabilizer import (
    default_field_spec,
    validate_stabilizer_tableau,
)

from conftest import make_5qubit_stabilizer


def _parse_dimacs(raw: bytes) -> tuple[int, int, list[tuple[int, ...]]]:
    assert b"\r" not in raw, "DIMACS must use LF (0x0a) only"
    lines = raw.decode("ascii").splitlines()
    assert lines, "DIMACS must not be empty"
    for line in lines:
        assert not line.startswith("c"), f"Comment lines forbidden in qecc-dist-cnf-v1.2: {line!r}"
    header = lines[0].split()
    assert header[0] == "p" and header[1] == "cnf" and len(header) == 4
    num_vars = int(header[2])
    num_clauses = int(header[3])
    clauses: list[tuple[int, ...]] = []
    for line in lines[1:]:
        parts = [int(tok) for tok in line.split()]
        assert parts[-1] == 0
        lits = tuple(parts[:-1])
        assert lits and all(lit != 0 and 1 <= abs(lit) <= num_vars for lit in lits)
        clauses.append(lits)
    assert len(clauses) == num_clauses
    return num_vars, num_clauses, clauses


class TestCnfGoldenAndStructural:
    def test_d_target_1_exact_ascii_formula(self) -> None:
        v, diags = validate_stabilizer_tableau(
            default_field_spec(2),
            {"q": 2, "n": 5, "k": 1, "distance_mode": "degenerate"},
            make_5qubit_stabilizer(),
        )
        assert diags == [] and v is not None
        art = generate_distance_cnf(v, "degenerate", 1)
        assert art.cnf_bytes == b"p cnf 1 2\n1 0\n-1 0\n"
        assert art.cnf_bytes == TRIVIAL_UNSAT_CNF_BYTES
        assert art.num_vars == 1
        assert art.num_clauses == 2
        assert art.encoder_version == ENCODER_VERSION

    def test_determinism_under_generator_basis_change(self) -> None:
        stab_a = make_5qubit_stabilizer()
        # Permute rows and replace row 3 with row 3 XOR row 0 (same stabilizer group S)
        stab_b = copy.deepcopy(stab_a)
        g0 = stab_b["generators"][0]
        g3 = stab_b["generators"][3]
        stab_b["generators"][3] = {
            "x": [(a ^ b) for a, b in zip(g0["x"], g3["x"])],
            "z": [(a ^ b) for a, b in zip(g0["z"], g3["z"])],
        }
        stab_b["generators"].reverse()

        va, da = validate_stabilizer_tableau(
            default_field_spec(2), {"q": 2, "n": 5, "k": 1, "distance_mode": "degenerate"}, stab_a
        )
        vb, db = validate_stabilizer_tableau(
            default_field_spec(2), {"q": 2, "n": 5, "k": 1, "distance_mode": "degenerate"}, stab_b
        )
        assert not da and not db and va is not None and vb is not None
        cnf_a = generate_distance_cnf(va, "degenerate", 3)
        cnf_b = generate_distance_cnf(vb, "degenerate", 3)
        assert cnf_a.cnf_bytes == cnf_b.cnf_bytes
        assert cnf_a.sha256 == cnf_b.sha256

    def test_p2_xor_exact_4_clause_order(self) -> None:
        v, diags = validate_stabilizer_tableau(
            default_field_spec(2),
            {"q": 2, "n": 5, "k": 1, "distance_mode": "degenerate"},
            make_5qubit_stabilizer(),
        )
        assert not diags and v is not None
        art = generate_distance_cnf(v, "degenerate", 3)
        num_vars, num_clauses, clauses = _parse_dimacs(art.cnf_bytes)
        assert num_vars == art.num_vars and num_clauses == art.num_clauses

        # First clause is U_nontriv = [u_4, u_5] -> DIMACS vars (5, 6)
        assert clauses[0] == (5, 6)

        # Immediately following clauses are 4-clause XOR blocks for columns with |J_c| >= 2.
        # Verify the first XOR block has exact order (-acc, -b, -z), (acc, b, -z), (acc, -b, z), (-acc, b, z)
        c1, c2, c3, c4 = clauses[1], clauses[2], clauses[3], clauses[4]
        acc, b, z = abs(c1[0]), abs(c1[1]), abs(c1[2])
        assert z == 7  # first fresh intermediate var after D=6 basis vars
        assert (c1, c2, c3, c4) == (
            (-acc, -b, -z),
            (acc, b, -z),
            (acc, -b, z),
            (-acc, b, z),
        )

    def test_p5_scale_pin_and_odd_p_amo_clauses(self) -> None:
        x = (10, 11, 12, 13, 14)
        # Spec §5.3 Variant 2 reference pin: p=5, c=2 -> c_inv=3 -> (x[0], x[3], x[1], x[4], x[2])
        assert scale_onehot(x, 2, 5) == (10, 13, 11, 14, 12)
        assert scale_onehot(x, 3, 5) == (10, 12, 14, 11, 13)
        assert scale_onehot(x, 1, 5) == x
        assert scale_onehot(x, 4, 5) == (10, 14, 13, 12, 11)
        # General algebraic identity: scale(scale(x, c), c_inv) == x
        for p in (3, 5, 7):
            vec = tuple(range(100, 100 + p))
            for c in range(1, p):
                c_inv = pow(c, -1, p)
                assert scale_onehot(scale_onehot(vec, c, p), c_inv, p) == vec

    def test_w_ge_n_omits_sinz_counter(self) -> None:
        # 2-qubit Bell state [[2, 0, 2]]_2 has n=2, k=0, max d_target = n-k+1 = 3 => W = 2 == n
        stab = {
            "linearity": "fp_additive",
            "generators": [
                {"x": [1, 1], "z": [0, 0]},
                {"x": [0, 0], "z": [1, 1]},
            ],
        }
        v, diags = validate_stabilizer_tableau(
            default_field_spec(2), {"q": 2, "n": 2, "k": 0, "distance_mode": "pure"}, stab
        )
        assert not diags and v is not None
        art_w2 = generate_distance_cnf(v, "pure", 3)  # W = 2 >= n = 2
        art_w1 = generate_distance_cnf(v, "pure", 2)  # W = 1 < n = 2 -> Sinz adds s_{1,1} + 2 clauses
        nv2, nc2, cl2 = _parse_dimacs(art_w2.cnf_bytes)
        nv1, nc1, cl1 = _parse_dimacs(art_w1.cnf_bytes)
        # W=1 emits exactly 1 Sinz var s_{1,1} and 2 Sinz clauses (-w_0 s_{1,1}), (-w_1 -s_{1,1})
        assert nv1 == nv2 + 1
        assert nc1 == nc2 + 2
        assert cl1[:-2] == cl2


class TestCakeLprIntegration:
    def test_cake_lpr_binary_available(self, repo_root: Path) -> None:
        binary = find_cake_lpr(repo_root=repo_root)
        assert binary is not None, "cake_lpr binary must be available on this machine"

    def test_all_committed_m2_fixture_certs_verify_with_cake_lpr(self, repo_root: Path) -> None:
        certs_root = repo_root / "tests" / "fixtures" / "m2" / "certificates"
        cert_files = sorted(certs_root.rglob("*.cert.json"))
        assert len(cert_files) >= 4
        for cert_path in cert_files:
            cert_data = json.loads(cert_path.read_text(encoding="utf-8"))
            diags = verify_certificate_math(
                cert_data,
                cert_roots=[certs_root],
                repo_root=repo_root,
                display_path=str(cert_path),
            )
            assert diags == [], f"{cert_path.name} failed: {[d.format() for d in diags]}"

    def test_cake_lpr_fails_closed_on_spoiled_proof_and_missing_binary(
        self, repo_root: Path, tmp_path: Path
    ) -> None:
        certs_root = repo_root / "tests" / "fixtures" / "m2" / "certificates"
        cert_path = next(certs_root.rglob("c40fbb90*.cert.json"))
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        lrat_hex = cert["distance_unsat"]["lrat_sha256"].split(":", 1)[1]
        cnf_hex = cert["distance_unsat"]["expected_cnf_sha256"].split(":", 1)[1]
        cnf_bytes = (certs_root / "sha256" / cnf_hex[:2] / f"{cnf_hex}.cnf").read_bytes()
        lrat_bytes = (certs_root / "sha256" / lrat_hex[:2] / f"{lrat_hex}.lrat").read_bytes()

        # Happy path passes
        ok_res = verify_unsat_with_cake_lpr(cnf_bytes, lrat_bytes=lrat_bytes, repo_root=repo_root)
        assert ok_res.verified is True

        # Empty proof fails closed
        empty_res = verify_unsat_with_cake_lpr(cnf_bytes, lrat_bytes=b"", repo_root=repo_root)
        assert empty_res.verified is False

        # Truncated proof fails closed (even though cake_lpr exits 0!)
        trunc_res = verify_unsat_with_cake_lpr(cnf_bytes, lrat_bytes=lrat_bytes[:20], repo_root=repo_root)
        assert trunc_res.verified is False

        # Missing binary fails closed
        miss_res = verify_unsat_with_cake_lpr(
            cnf_bytes,
            lrat_bytes=lrat_bytes,
            cake_lpr_bin=tmp_path / "nonexistent_cake_lpr",
        )
        assert miss_res.verified is False

    def test_gen_distance_cnf_cli_check_lrat(self, repo_root: Path, tmp_path: Path) -> None:
        script = repo_root / "checkers" / "gen_distance_cnf.py"
        certs_root = repo_root / "tests" / "fixtures" / "m2" / "certificates"
        cert_path = next(certs_root.rglob("c40fbb90*.cert.json"))
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        lrat_hex = cert["distance_unsat"]["lrat_sha256"].split(":", 1)[1]
        lrat_path = certs_root / "sha256" / lrat_hex[:2] / f"{lrat_hex}.lrat"

        proc_ok = subprocess.run(
            [sys.executable, str(script), str(cert_path), "--check-lrat", str(lrat_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc_ok.returncode == 0, proc_ok.stderr
        assert "VERIFIED UNSAT" in proc_ok.stdout

        bad_lrat = tmp_path / "spoiled.lrat"
        bad_lrat.write_bytes(b"1 0\n")
        proc_bad = subprocess.run(
            [sys.executable, str(script), str(cert_path), "--check-lrat", str(bad_lrat)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc_bad.returncode != 0
