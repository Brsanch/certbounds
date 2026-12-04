# SPDX-License-Identifier: MIT
"""L3 Lean comparator: statement generation, pins, generated module, and (optionally) Lean mutants."""

from __future__ import annotations

import os
from pathlib import Path
import shutil

import pytest

from certbounds import lean_l3

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_prime_power_and_canonical_statements() -> None:
    assert lean_l3.prime_power(2) == (2, 1)
    assert lean_l3.prime_power(3) == (3, 1)
    assert lean_l3.prime_power(4) == (2, 2)
    assert lean_l3.prime_power(9) == (3, 2)
    assert lean_l3.prime_power(6) is None
    assert lean_l3.prime_power(1) is None
    assert lean_l3.canonical_statement(4, 9, 1, "upper", 5) == "CertBounds.Spec.UpperBound 2 2 9 1 5"
    assert lean_l3.canonical_statement(3, 7, 1, "lower", 3) == "CertBounds.Spec.LowerBound 3 1 7 1 3"
    with pytest.raises(lean_l3.L3Unsupported):
        lean_l3.canonical_statement(6, 7, 1, "upper", 3)
    with pytest.raises(lean_l3.L3Unsupported):
        lean_l3.canonical_statement(4, 7, 1, "sideways", 3)


def test_pins_match_trusted_lean_files() -> None:
    assert lean_l3.verify_pins(REPO_ROOT) == []


def test_cells_module_is_generated_from_cells() -> None:
    obligations, errors = lean_l3.collect_cell_obligations(REPO_ROOT)
    assert errors == []
    assert {ob["cell_id"] for ob in obligations} == {
        "q4-n9-k1",
        "q4-n10-k2",
        "q4-n11-k2",
        "q4-n11-k3",
        "q4-n12-k2",
        "q4-n12-k3",
        "q4-n12-k4",
        "q4-n13-k1",
        "q4-n17-k9",
        "q4-n4-k0",
        "q4-n6-k4",
        "q4-n7-k3",
        "q4-n7-k4",
        "q4-n8-k1",
        "q4-n8-k2",
        "q4-n8-k3",
        "q4-n9-k0",
        "q4-n9-k2",
        "q4-n10-k0",
        "q4-n10-k1",
        "q4-n10-k3",
        "q4-n11-k6",
        "q4-n12-k5",
        "q4-n12-k6",
        "q4-n13-k6",
        "q4-n16-k9",
        "q4-n17-k8",
        "q4-n18-k9",
    }
    rendered = lean_l3.render_cells_module(obligations)
    assert (REPO_ROOT / lean_l3.CELLS_MODULE_REL).read_text(encoding="utf-8") == rendered


def test_render_check_file_refuses_non_identifiers() -> None:
    with pytest.raises(lean_l3.L3Unsupported):
        lean_l3.render_check_file([("Foo.bar\n#eval 1", "True")])


_LEAN_READY = (
    os.environ.get("CERTBOUNDS_RUN_LEAN") == "1"
    and (shutil.which("lake") is not None or (Path.home() / ".elan" / "bin" / "lake").is_file())
    and (REPO_ROOT / "lean" / ".lake" / "packages").is_dir()
)


@pytest.mark.skipif(not _LEAN_READY, reason="set CERTBOUNDS_RUN_LEAN=1 with a built lean/ project")
def test_lean_comparator_and_mutants_end_to_end() -> None:
    report = lean_l3.run_comparator(REPO_ROOT)
    assert report["ok"], report
    assert len(report["entries"]) == 9
    obligations, _ = lean_l3.collect_cell_obligations(REPO_ROOT)
    res = lean_l3.run_lean_mutants(REPO_ROOT, obligations[0])
    assert res["ok"], res
    by_id = {r["mutant"]: r for r in res["results"]}
    assert by_id["M-L3-00-control"]["comparator_passed"] is True
    assert all(not r["comparator_passed"] for mid, r in by_id.items() if mid != "M-L3-00-control")
