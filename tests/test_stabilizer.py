"""Unit tests for GF(q) arithmetic, Conway pins, stabilizer validation, and logical witnesses (§5.1)."""

from __future__ import annotations

import copy
from pathlib import Path
import subprocess
import sys

import pytest

from certbounds.stabilizer import (
    CONWAY_POLYNOMIALS,
    FiniteField,
    HermitianProjector,
    build_omega_tr,
    canonical_modulus_poly,
    default_field_spec,
    factor_prime_power,
    flatten_pauli_row,
    idx_x,
    idx_z,
    symplectic_inner_product_fp,
    validate_logical_witness,
    validate_stabilizer_tableau,
)

from conftest import make_5qubit_stabilizer


class TestFiniteFieldAndConwayPins:
    @pytest.mark.parametrize(
        "p,m,expected_poly",
        [
            (2, 1, [0, 1]),
            (3, 1, [0, 1]),
            (5, 1, [0, 1]),
            (2, 2, [1, 1, 1]),
            (2, 3, [1, 1, 0, 1]),
            (2, 4, [1, 1, 0, 0, 1]),
            (3, 2, [2, 2, 1]),
        ],
    )
    def test_pinned_conway_polynomials(self, p: int, m: int, expected_poly: list[int]) -> None:
        assert canonical_modulus_poly(p, m) == expected_poly
        field = FiniteField(p, m, expected_poly)
        assert field.q == p**m
        # Verify multiplicative inverses and Fermat's little theorem for all nonzero elements
        for a in range(1, field.q):
            inv_a = field.inv(a)
            assert field.mul(a, inv_a) == 1
            assert field.mul(inv_a, a) == 1
            assert field.pow(a, field.q - 1) == 1
            assert field.add(a, field.neg(a)) == 0
        # Verify base-p little-endian roundtrip
        for u in range(field.q):
            assert field.encode(field.decode(u)) == u

    def test_rejects_wrong_modulus_poly_and_unpinned_conway(self) -> None:
        # Wrong modulus for GF(4): x^2 + 1 is reducible
        with pytest.raises(ValueError, match="does not match pinned"):
            FiniteField(2, 2, [1, 0, 1])
        # Wrong modulus for m = 1
        with pytest.raises(ValueError, match="does not match pinned"):
            FiniteField(2, 1, [1, 1])
        # Unpinned higher Conway polynomial fails closed
        with pytest.raises(ValueError, match="not pinned"):
            canonical_modulus_poly(11, 2)
        # Non-prime characteristic
        with pytest.raises(ValueError, match="not prime"):
            FiniteField(4, 1, [0, 1])
        # Non-prime-power q
        with pytest.raises(ValueError, match="not a prime power"):
            factor_prime_power(6)

    def test_trace_gram_matrix_matches_field_trace_for_gf2_gf3_gf4_gf9(self) -> None:
        for q in (2, 3, 4, 8, 9):
            spec = default_field_spec(q)
            field = FiniteField.from_field_spec(spec, expected_q=q)
            T = field.trace_gram_matrix()
            assert len(T) == field.m
            if field.m == 1:
                assert T == [[1]]
            elif (field.p, field.m) == (2, 2):
                assert T == [[0, 1], [1, 1]]
            # Verify Tr(a * b) == vec(a)^T T vec(b) mod p for ALL pairs (a, b) in GF(q)
            for a in range(field.q):
                va = field.decode(a)
                for b in range(field.q):
                    vb = field.decode(b)
                    lhs = field.trace(field.mul(a, b))
                    rhs = (
                        sum(va[j] * T[j][jp] * vb[jp] for j in range(field.m) for jp in range(field.m))
                        % field.p
                    )
                    assert lhs == rhs

    def test_flatten_and_explicit_omega_tr_consistency(self) -> None:
        field = FiniteField.from_field_spec(default_field_spec(4), expected_q=4)
        T = field.trace_gram_matrix()
        omega = build_omega_tr(T, n=3, p=2)
        assert len(omega) == 12
        assert idx_x(2, 1, 2) == 9
        assert idx_z(2, 1, 2) == 11

        v1 = flatten_pauli_row([1, 2, 3], [3, 0, 1], field)
        v2 = flatten_pauli_row([2, 1, 0], [1, 3, 2], field)
        fast = symplectic_inner_product_fp(v1, v2, T, n=3, p=2)
        dense = sum(v1[r] * omega[r][c] * v2[c] for r in range(12) for c in range(12)) % 2
        # Compare against direct GF(4) trace-symplectic inner product
        gf4_ip = 0
        for x1, z1, x2, z2 in zip([1, 2, 3], [3, 0, 1], [2, 1, 0], [1, 3, 2]):
            gf4_ip = field.add(gf4_ip, field.sub(field.mul(x1, z2), field.mul(z1, x2)))
        assert fast == dense == field.trace(gf4_ip)


class TestStabilizerLinearitiesAndFailClosed:
    def test_five_qubit_fp_additive_valid(self) -> None:
        v, diags = validate_stabilizer_tableau(
            default_field_spec(2),
            {"q": 2, "n": 5, "k": 1, "distance_mode": "degenerate"},
            make_5qubit_stabilizer(),
        )
        assert diags == []
        assert v is not None
        assert v.r == 4
        assert len(v.g_rref) == 4

    def test_qutrit_css_and_graph_state_valid(self) -> None:
        css_stab = {
            "linearity": "css_fq_linear",
            "generators": [
                {"x": [1, 0, 1, 1], "z": [0, 0, 0, 0]},
                {"x": [0, 1, 1, 2], "z": [0, 0, 0, 0]},
                {"x": [0, 0, 0, 0], "z": [1, 0, 1, 1]},
                {"x": [0, 0, 0, 0], "z": [0, 1, 1, 2]},
            ],
        }
        v_css, diags_css = validate_stabilizer_tableau(
            default_field_spec(3), {"q": 3, "n": 4, "k": 0, "distance_mode": "pure"}, css_stab
        )
        assert diags_css == [] and v_css is not None and v_css.r == 4

        graph_stab = {
            "linearity": "graph_state_fq",
            "generators": [
                {"x": [1, 0, 0, 0], "z": [0, 0, 1, 1]},
                {"x": [0, 1, 0, 0], "z": [0, 0, 1, 2]},
                {"x": [0, 0, 1, 0], "z": [1, 1, 0, 0]},
                {"x": [0, 0, 0, 1], "z": [1, 2, 0, 0]},
            ],
        }
        v_g, diags_g = validate_stabilizer_tableau(
            default_field_spec(3), {"q": 3, "n": 4, "k": 0, "distance_mode": "pure"}, graph_stab
        )
        assert diags_g == [] and v_g is not None and v_g.r == 4

    def test_gf4_fq_linear_and_fq2_hermitian_valid(self) -> None:
        # q = 4 fq_linear [[4, 2, 2]]_4: X=[1,1,1,1], Z=[1,1,1,1]
        stab_fq = {
            "linearity": "fq_linear",
            "generators": [
                {"x": [1, 1, 1, 1], "z": [0, 0, 0, 0]},
                {"x": [0, 0, 0, 0], "z": [1, 1, 1, 1]},
            ],
        }
        v_fq, d_fq = validate_stabilizer_tableau(
            default_field_spec(4), {"q": 4, "n": 4, "k": 2, "distance_mode": "degenerate"}, stab_fq
        )
        assert d_fq == [] and v_fq is not None and v_fq.r == 4

        # q = 4 fq2_hermitian [[4, 0, 3]]_4 over GF(16)
        proj = HermitianProjector(FiniteField.from_field_spec(default_field_spec(4), expected_q=4))
        assert proj.ext_field.q == 16
        stab_h = {
            "linearity": "fq2_hermitian",
            "hermitian_fq2_generators": [[1, 0, 2, 4], [0, 1, 6, 2]],
        }
        v_h, d_h = validate_stabilizer_tableau(
            default_field_spec(4), {"q": 4, "n": 4, "k": 0, "distance_mode": "pure"}, stab_h
        )
        assert d_h == [] and v_h is not None and v_h.r == 8

    def test_fail_closed_invalid_tableaus(self) -> None:
        base_spec = default_field_spec(2)
        base_params = {"q": 2, "n": 5, "k": 1, "distance_mode": "degenerate"}

        # 1. Wrong rank (duplicate generator row)
        dup = make_5qubit_stabilizer()
        dup["generators"][3] = copy.deepcopy(dup["generators"][0])
        v, diags = validate_stabilizer_tableau(base_spec, base_params, dup)
        assert v is None and any(d.code == "stabilizer_rank_mismatch" for d in diags)

        # 2. Wrong generator count
        short = make_5qubit_stabilizer()
        short["generators"].pop()
        v, diags = validate_stabilizer_tableau(base_spec, base_params, short)
        assert v is None and any(d.code == "generator_count_mismatch" for d in diags)

        # 3. Wrong row length
        bad_len = make_5qubit_stabilizer()
        bad_len["generators"][0]["x"] = [1, 0, 0]
        v, diags = validate_stabilizer_tableau(base_spec, base_params, bad_len)
        assert v is None and any(d.code == "stabilizer_length_mismatch" for d in diags)

        # 4. Out-of-range entry
        bad_val = make_5qubit_stabilizer()
        bad_val["generators"][0]["x"][0] = 2
        v, diags = validate_stabilizer_tableau(base_spec, base_params, bad_val)
        assert v is None and any(d.code == "stabilizer_entry_out_of_range" for d in diags)

        # 5. CSS mixed row rejected
        mixed_css = {
            "linearity": "css_fq_linear",
            "generators": [
                {"x": [1, 0, 1, 1], "z": [1, 0, 0, 0]},
                {"x": [0, 1, 1, 2], "z": [0, 0, 0, 0]},
                {"x": [0, 0, 0, 0], "z": [1, 0, 1, 1]},
                {"x": [0, 0, 0, 0], "z": [0, 1, 1, 2]},
            ],
        }
        v, diags = validate_stabilizer_tableau(
            default_field_spec(3), {"q": 3, "n": 4, "k": 0, "distance_mode": "pure"}, mixed_css
        )
        assert v is None and any(d.code == "css_mixed_row" for d in diags)

        # 6. graph_state_fq with nonzero k, non-symmetric Z, or nonzero diagonal rejected
        bad_graph = {
            "linearity": "graph_state_fq",
            "generators": [
                {"x": [1, 0], "z": [1, 1]},
                {"x": [0, 1], "z": [1, 0]},
            ],
        }
        v, diags = validate_stabilizer_tableau(
            default_field_spec(3), {"q": 3, "n": 2, "k": 0, "distance_mode": "pure"}, bad_graph
        )
        assert v is None and any(d.code == "graph_state_nonzero_diagonal" for d in diags)

        v, diags = validate_stabilizer_tableau(
            default_field_spec(3), {"q": 3, "n": 2, "k": 1, "distance_mode": "degenerate"}, bad_graph
        )
        assert v is None and any(d.code == "graph_state_nonzero_k" for d in diags)

        # 7. fq2_hermitian odd (n-k) and non-orthogonal rejected
        v, diags = validate_stabilizer_tableau(
            default_field_spec(4),
            {"q": 4, "n": 5, "k": 2, "distance_mode": "degenerate"},
            {"linearity": "fq2_hermitian", "hermitian_fq2_generators": [[1, 1, 1, 1, 1]]},
        )
        assert v is None and any(d.code == "hermitian_odd_codimension" for d in diags)

        v, diags = validate_stabilizer_tableau(
            default_field_spec(4),
            {"q": 4, "n": 4, "k": 0, "distance_mode": "pure"},
            {"linearity": "fq2_hermitian", "hermitian_fq2_generators": [[1, 0, 2, 4], [0, 1, 6, 3]]},
        )
        assert v is None and any(d.code == "hermitian_non_orthogonal" for d in diags)

    def test_logical_witness_validation(self) -> None:
        v, diags = validate_stabilizer_tableau(
            default_field_spec(2),
            {"q": 2, "n": 5, "k": 1, "distance_mode": "degenerate"},
            make_5qubit_stabilizer(),
        )
        assert diags == [] and v is not None

        # Valid weight-3 logical operator outside S: X_L * g_0 = (0,1,1,0,1 | 0,1,1,0,0)
        good_wit = {"vector": {"x": [0, 1, 1, 0, 1], "z": [0, 1, 1, 0, 0]}, "expected_weight": 3}
        assert validate_logical_witness(v, good_wit, "degenerate") == []

        # Stabilizer element g_0 lies inside S -> rejected in degenerate mode
        stab_wit = {"vector": {"x": [1, 0, 0, 1, 0], "z": [0, 1, 1, 0, 0]}, "expected_weight": 4}
        bad_in_s = validate_logical_witness(v, stab_wit, "degenerate")
        assert any(d.code == "witness_in_stabilizer" for d in bad_in_s)
        # In pure mode, a stabilizer element DOES witness pure distance <= 4
        assert validate_logical_witness(v, stab_wit, "pure") == []

        # Anticommuting vector rejected
        anti_wit = {"vector": {"x": [1, 1, 1, 0, 0], "z": [0, 0, 0, 0, 0]}, "expected_weight": 3}
        bad_anti = validate_logical_witness(v, anti_wit, "degenerate")
        assert any(d.code == "witness_not_in_normalizer" for d in bad_anti)

        # Missing or boolean expected_weight fails closed
        no_wt = {"vector": {"x": [0, 1, 1, 0, 1], "z": [0, 1, 1, 0, 0]}}
        assert any(d.code == "invalid_expected_weight" for d in validate_logical_witness(v, no_wt, "degenerate"))
        bool_wt = {"vector": {"x": [0, 1, 1, 0, 1], "z": [0, 1, 1, 0, 0]}, "expected_weight": True}
        assert any(d.code == "invalid_expected_weight" for d in validate_logical_witness(v, bool_wt, "degenerate"))

        # Invalid distance_mode rejected by validate_stabilizer_tableau
        v_bad_mode, d_bad_mode = validate_stabilizer_tableau(
            default_field_spec(2),
            {"q": 2, "n": 5, "k": 1, "distance_mode": "bogus"},
            make_5qubit_stabilizer(),
        )
        assert v_bad_mode is None and any(d.code == "invalid_distance_mode" for d in d_bad_mode)

    def test_verify_certificate_math_fail_closed_cap_and_nonexistence(self) -> None:
        from certbounds.lrat import verify_certificate_math
        from conftest import make_class_nonexistence_cert

        # stabilizer_and_logical_cap with valid witness passes; mismatched d_upper_witness fails
        cap_cert = {
            "cert_schema_version": "1.2",
            "certificate_kind": "stabilizer_and_logical_cap",
            "field_spec": default_field_spec(2),
            "parameters": {"q": 2, "n": 5, "k": 1, "distance_mode": "degenerate", "d_upper_witness": 3},
            "stabilizer": make_5qubit_stabilizer(),
            "logical_witness": {"vector": {"x": [0, 1, 1, 0, 1], "z": [0, 1, 1, 0, 0]}, "expected_weight": 3},
        }
        assert verify_certificate_math(cap_cert) == []

        bad_cap = copy.deepcopy(cap_cert)
        bad_cap["parameters"]["d_upper_witness"] = 1
        diags_cap = verify_certificate_math(bad_cap)
        assert any(d.code == "witness_weight_mismatch" for d in diags_cap)

        # class_nonexistence_lrat MUST fail closed in M2 (never silently pass)
        nonex_cert = make_class_nonexistence_cert("sha256:" + "1" * 64)
        diags_nonex = verify_certificate_math(nonex_cert)
        assert any(d.code == "class_nonexistence_unimplemented" for d in diags_nonex)

    def test_check_stabilizer_cli(self, repo_root: Path, tmp_path: Path) -> None:
        script = repo_root / "checkers" / "check_stabilizer.py"
        good_gen = repo_root / "tests" / "fixtures" / "m2" / "q2_n5_k1.generators.yaml"
        proc_ok = subprocess.run(
            [sys.executable, str(script), str(good_gen)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc_ok.returncode == 0, proc_ok.stderr
        assert "OK:" in proc_ok.stdout

        bad_gen = tmp_path / "bad.yaml"
        bad_gen.write_text(
            "q: 2\nn: 5\nk: 1\ndistance_mode: degenerate\nstabilizer:\n  linearity: fp_additive\n  generators:\n"
            "    - { x: [1, 0, 1, 1, 0], z: [0, 1, 1, 0, 0] }\n"
            "    - { x: [0, 1, 0, 0, 1], z: [0, 0, 1, 1, 0] }\n"
            "    - { x: [1, 0, 1, 0, 0], z: [0, 0, 0, 1, 1] }\n"
            "    - { x: [0, 1, 0, 1, 0], z: [1, 0, 0, 0, 1] }\n",
            encoding="utf-8",
        )
        proc_bad = subprocess.run(
            [sys.executable, str(script), str(bad_gen)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc_bad.returncode != 0
        assert "symplectic_non_commuting" in proc_bad.stderr
