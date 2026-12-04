"""Unit tests for v1 propagation rules, contrapositives, trust monotonicity, and DAG acyclicity (§4.1.2)."""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
from typing import Any

from certbounds.propagation import (
    validate_propagation_graph,
    validate_single_propagation_step,
)


def _bound(
    value: int,
    *,
    code_family: str = "additive_stabilizer",
    distance_mode: str = "degenerate",
    trust_level: str = "L2",
    subfamily: str | None = None,
) -> dict[str, Any]:
    scope: dict[str, Any] = {
        "code_family": code_family,
        "distance_mode": distance_mode,
        "assumptions": [],
        "proves": "Certified bound fixture for propagation unit tests.",
    }
    if subfamily is not None:
        scope["subfamily"] = subfamily
    return {
        "value": value,
        "trust_level": trust_level,
        "scope": scope,
    }


class TestSinglePropagationRules:
    def test_lengthening_lower_and_upper_valid_and_invalid(self) -> None:
        # Valid lower: [[5,1,3]]_2 -> [[6,1,3]]_2 (degenerate)
        res = validate_single_propagation_step(
            rule="lengthening",
            direction="lower",
            parent_params={"q": 2, "n": 5, "k": 1},
            premise_bound=_bound(3),
            derived_params={"q": 2, "n": 6, "k": 1},
            derived_bound=_bound(3),
        )
        assert res.ok, res.reasons

        # Overclaiming d_lower=4 from premise d_lower=3 fails
        res_bad_val = validate_single_propagation_step(
            rule="lengthening",
            direction="lower",
            parent_params={"q": 2, "n": 5, "k": 1},
            premise_bound=_bound(3),
            derived_params={"q": 2, "n": 6, "k": 1},
            derived_bound=_bound(4),
        )
        assert not res_bad_val.ok

        # Valid upper contrapositive: [[6,1,<=3]]_2 -> [[5,1,<=3]]_2 (both degenerate)
        res_up = validate_single_propagation_step(
            rule="lengthening",
            direction="upper",
            parent_params={"q": 2, "n": 6, "k": 1},
            premise_bound=_bound(3, code_family="general_quantum", trust_level="L3"),
            derived_params={"q": 2, "n": 5, "k": 1},
            derived_bound=_bound(3, code_family="additive_stabilizer", trust_level="L2"),
        )
        assert res_up.ok, res_up.reasons

        # fq2_hermitian is NOT closed under single-qudit ancilla Z-lengthening -> upper fails
        res_herm = validate_single_propagation_step(
            rule="lengthening",
            direction="upper",
            parent_params={"q": 4, "n": 12, "k": 2},
            premise_bound=_bound(5, code_family="fq2_hermitian"),
            derived_params={"q": 4, "n": 11, "k": 2},
            derived_bound=_bound(5, code_family="fq2_hermitian"),
        )
        assert not res_herm.ok

    def test_puncturing_lower_and_upper_prime_vs_prime_power(self) -> None:
        # Valid lower at prime q=2: [[5,1,3]]_2 -> [[4,1,2]]_2
        res = validate_single_propagation_step(
            rule="puncturing",
            direction="lower",
            parent_params={"q": 2, "n": 5, "k": 1},
            premise_bound=_bound(3),
            derived_params={"q": 2, "n": 4, "k": 1},
            derived_bound=_bound(2),
        )
        assert res.ok, res.reasons

        # At prime-power q=4, additive_stabilizer is NOT sufficient for puncturing; fq_linear_stabilizer IS
        res_q4_add = validate_single_propagation_step(
            rule="puncturing",
            direction="lower",
            parent_params={"q": 4, "n": 5, "k": 1},
            premise_bound=_bound(3, code_family="additive_stabilizer"),
            derived_params={"q": 4, "n": 4, "k": 1},
            derived_bound=_bound(2, code_family="additive_stabilizer"),
        )
        assert not res_q4_add.ok

        res_q4_lin = validate_single_propagation_step(
            rule="puncturing",
            direction="lower",
            parent_params={"q": 4, "n": 5, "k": 1},
            premise_bound=_bound(3, code_family="fq_linear_stabilizer"),
            derived_params={"q": 4, "n": 4, "k": 1},
            derived_bound=_bound(2, code_family="fq_linear_stabilizer"),
        )
        assert res_q4_lin.ok, res_q4_lin.reasons

        # Valid upper contrapositive: [[4,1,<=2]]_2 -> [[5,1,<=3]]_2
        res_up = validate_single_propagation_step(
            rule="puncturing",
            direction="upper",
            parent_params={"q": 2, "n": 4, "k": 1},
            premise_bound=_bound(2, code_family="additive_stabilizer"),
            derived_params={"q": 2, "n": 5, "k": 1},
            derived_bound=_bound(3, code_family="additive_stabilizer"),
        )
        assert res_up.ok, res_up.reasons

        # Tightening below u+1 fails
        res_up_bad = validate_single_propagation_step(
            rule="puncturing",
            direction="upper",
            parent_params={"q": 2, "n": 4, "k": 1},
            premise_bound=_bound(2, code_family="additive_stabilizer"),
            derived_params={"q": 2, "n": 5, "k": 1},
            derived_bound=_bound(2, code_family="additive_stabilizer"),
        )
        assert not res_up_bad.ok

    def test_subcode_lower_and_upper_k_constraints(self) -> None:
        # Valid lower k=2 -> k=1 (degenerate)
        res_lo = validate_single_propagation_step(
            rule="subcode",
            direction="lower",
            parent_params={"q": 2, "n": 8, "k": 2},
            premise_bound=_bound(3),
            derived_params={"q": 2, "n": 8, "k": 1},
            derived_bound=_bound(3),
        )
        assert res_lo.ok, res_lo.reasons

        # Valid upper k_p=1 -> k_d=2 (both degenerate)
        res_up = validate_single_propagation_step(
            rule="subcode",
            direction="upper",
            parent_params={"q": 2, "n": 8, "k": 1},
            premise_bound=_bound(3),
            derived_params={"q": 2, "n": 8, "k": 2},
            derived_bound=_bound(3),
        )
        assert res_up.ok, res_up.reasons

        # Forbidden upper at derived k == 1 (premise k == 0)
        res_up_k1 = validate_single_propagation_step(
            rule="subcode",
            direction="upper",
            parent_params={"q": 2, "n": 8, "k": 0},
            premise_bound=_bound(3, distance_mode="pure"),
            derived_params={"q": 2, "n": 8, "k": 1},
            derived_bound=_bound(3, distance_mode="degenerate"),
        )
        assert not res_up_k1.ok

    def test_audit_regressions_subfamily_bounds_and_param_ranges(self) -> None:
        # Arbitrary named subfamily cannot propagate on upper contrapositive (even if sub_p == sub_d)
        res_sub_up = validate_single_propagation_step(
            rule="lengthening",
            direction="upper",
            parent_params={"q": 2, "n": 8, "k": 1},
            premise_bound=_bound(3, subfamily="quasi_cyclic_1_2"),
            derived_params={"q": 2, "n": 7, "k": 1},
            derived_bound=_bound(3, subfamily="quasi_cyclic_1_2"),
        )
        assert not res_sub_up.ok

        # Arbitrary named subfamily cannot be claimed on lower propagation
        res_sub_lo = validate_single_propagation_step(
            rule="lengthening",
            direction="lower",
            parent_params={"q": 2, "n": 5, "k": 1},
            premise_bound=_bound(3),
            derived_params={"q": 2, "n": 6, "k": 1},
            derived_bound=_bound(3, subfamily="quasi_cyclic_1_2"),
        )
        assert not res_sub_lo.ok

        # Out-of-range k > n rejected on subcode upper
        res_kn = validate_single_propagation_step(
            rule="subcode",
            direction="upper",
            parent_params={"q": 2, "n": 4, "k": 4},
            premise_bound=_bound(1),
            derived_params={"q": 2, "n": 4, "k": 5},
            derived_bound=_bound(1),
        )
        assert not res_kn.ok

        # graph_state rejected at k >= 1
        res_gs = validate_single_propagation_step(
            rule="puncturing",
            direction="upper",
            parent_params={"q": 4, "n": 4, "k": 1},
            premise_bound=_bound(2, code_family="fq_linear_stabilizer"),
            derived_params={"q": 4, "n": 5, "k": 1},
            derived_bound=_bound(3, code_family="graph_state"),
        )
        assert not res_gs.ok


class TestPropagationGraphAndCli:
    def test_self_loop_and_missing_parent_rejected(self) -> None:
        self_loop = {
            "q2-n5-k1": (
                "self.yaml",
                {
                    "schema_version": "1.2",
                    "record_type": "cell",
                    "cell_id": "q2-n5-k1",
                    "parameters": {"q": 2, "n": 5, "k": 1},
                    "certified": {
                        "d_lower": {
                            **_bound(3),
                            "verification_id": "prop:self",
                            "certificate": {
                                "certificate_kind": "propagation_step",
                                "propagation": {
                                    "rule": "lengthening",
                                    "direction": "lower",
                                    "parent_cell_id": "q2-n5-k1",
                                },
                            },
                        }
                    },
                },
            )
        }
        diags = validate_propagation_graph(self_loop)
        assert any(d.code == "propagation_cycle" for d in diags)

        missing_parent = {
            "q2-n6-k1": (
                "miss.yaml",
                {
                    "schema_version": "1.2",
                    "record_type": "cell",
                    "cell_id": "q2-n6-k1",
                    "parameters": {"q": 2, "n": 6, "k": 1},
                    "certified": {
                        "d_lower": {
                            **_bound(3),
                            "verification_id": "prop:miss",
                            "certificate": {
                                "certificate_kind": "propagation_step",
                                "propagation": {
                                    "rule": "lengthening",
                                    "direction": "lower",
                                    "parent_cell_id": "q2-n5-k1",
                                },
                            },
                        }
                    },
                },
            )
        }
        miss_diags = validate_propagation_graph(missing_parent)
        assert any(d.code == "missing_parent_cell" for d in miss_diags)

    def test_check_propagation_cli_on_m2_fixture_cells(self, repo_root: Path, tmp_path: Path) -> None:
        script = repo_root / "checkers" / "check_propagation.py"
        cells_dir = repo_root / "tests" / "fixtures" / "m2" / "cells"
        proc = subprocess.run(
            [sys.executable, str(script), str(cells_dir)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, proc.stderr
        assert "OK:" in proc.stdout

        # Missing path must fail closed (non-zero)
        proc_miss = subprocess.run(
            [sys.executable, str(script), str(tmp_path / "does_not_exist")],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc_miss.returncode != 0
        assert "io_error" in proc_miss.stderr


class TestSubcodePurityGuard:
    """k = 1 -> k = 0 subcode (lower) needs a pure premise; an impure (degenerate) parent must fail."""

    def _step(self, premise_mode: str, derived_mode: str, q: int = 4):
        return validate_single_propagation_step(
            rule="subcode",
            direction="lower",
            parent_params={"q": q, "n": 9, "k": 1},
            premise_bound=_bound(5, code_family="fq_linear_stabilizer", distance_mode=premise_mode),
            derived_params={"q": q, "n": 9, "k": 0},
            derived_bound=_bound(5, code_family="fq_linear_stabilizer", distance_mode=derived_mode),
        )

    def test_pure_parent_pure_child_ok(self) -> None:
        res = self._step("pure", "pure")
        assert res.ok, res.reasons

    def test_impure_parent_rejected(self) -> None:
        res = self._step("degenerate", "pure")
        assert not res.ok
        assert any("premise distance_mode=='pure'" in r for r in res.reasons), res.reasons

    def test_degenerate_derived_k0_rejected(self) -> None:
        res = self._step("pure", "degenerate")
        assert not res.ok
        assert any("derived distance_mode=='pure'" in r for r in res.reasons), res.reasons

    def test_subcode_k2_to_k1_degenerate_ok(self) -> None:
        res = validate_single_propagation_step(
            rule="subcode",
            direction="lower",
            parent_params={"q": 4, "n": 9, "k": 2},
            premise_bound=_bound(4, code_family="fq_linear_stabilizer"),
            derived_params={"q": 4, "n": 9, "k": 1},
            derived_bound=_bound(4, code_family="fq_linear_stabilizer"),
        )
        assert res.ok, res.reasons

    def test_graph_rejects_impure_parent_record(self) -> None:
        def cell(cid, q, n, k, bound, prop=None):
            b = {**bound, "verification_id": "prop:test" if prop else "sha256:" + "0" * 64}
            if prop:
                b["certificate"] = {"certificate_kind": "propagation_step", "propagation": prop}
            return (cid + ".yaml", {
                "schema_version": "1.2",
                "record_type": "cell",
                "cell_id": cid,
                "parameters": {"q": q, "n": n, "k": k},
                "certified": {"d_lower": b},
            })

        cells = {
            "q4-n9-k1": cell("q4-n9-k1", 4, 9, 1,
                             _bound(5, code_family="fq_linear_stabilizer", distance_mode="degenerate")),
            "q4-n9-k0": cell("q4-n9-k0", 4, 9, 0,
                             _bound(5, code_family="fq_linear_stabilizer", distance_mode="pure"),
                             {"rule": "subcode", "direction": "lower", "parent_cell_id": "q4-n9-k1"}),
        }
        diags = validate_propagation_graph(cells)
        assert diags, "impure k=1 parent must not certify a pure k=0 child"
