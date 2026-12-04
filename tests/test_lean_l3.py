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
        "q2-n1-k0",
        "q2-n1-k1",
        "q2-n2-k1",
        "q2-n2-k2",
        "q2-n3-k2",
        "q2-n3-k3",
        "q2-n4-k3",
        "q2-n4-k4",
        "q2-n5-k4",
        "q2-n5-k5",
        "q2-n6-k5",
        "q2-n6-k6",
        "q2-n7-k6",
        "q2-n7-k7",
        "q2-n8-k7",
        "q2-n8-k8",
        "q2-n9-k8",
        "q2-n9-k9",
        "q2-n10-k9",
        "q2-n10-k10",
        "q2-n11-k10",
        "q2-n11-k11",
        "q2-n12-k11",
        "q2-n12-k12",
        "q2-n13-k12",
        "q2-n13-k13",
        "q2-n14-k13",
        "q2-n14-k14",
        "q2-n15-k14",
        "q2-n15-k15",
        "q2-n16-k15",
        "q2-n16-k16",
        "q2-n17-k16",
        "q2-n17-k17",
        "q2-n18-k17",
        "q2-n18-k18",
        "q2-n19-k18",
        "q2-n19-k19",
        "q2-n20-k19",
        "q2-n20-k20",
        "q2-n21-k20",
        "q2-n21-k21",
        "q2-n22-k21",
        "q2-n22-k22",
        "q2-n23-k22",
        "q2-n23-k23",
        "q2-n24-k23",
        "q2-n24-k24",
        "q2-n25-k24",
        "q2-n25-k25",
        "q2-n26-k25",
        "q2-n26-k26",
        "q2-n27-k26",
        "q2-n27-k27",
        "q2-n28-k27",
        "q2-n28-k28",
        "q2-n29-k28",
        "q2-n29-k29",
        "q2-n30-k29",
        "q2-n30-k30",
        "q3-n1-k0",
        "q3-n1-k1",
        "q3-n2-k1",
        "q3-n2-k2",
        "q3-n3-k2",
        "q3-n3-k3",
        "q3-n4-k3",
        "q3-n4-k4",
        "q3-n5-k4",
        "q3-n5-k5",
        "q3-n6-k5",
        "q3-n6-k6",
        "q3-n7-k6",
        "q3-n7-k7",
        "q3-n8-k7",
        "q3-n8-k8",
        "q3-n9-k8",
        "q3-n9-k9",
        "q3-n10-k9",
        "q3-n10-k10",
        "q3-n11-k10",
        "q3-n11-k11",
        "q3-n12-k11",
        "q3-n12-k12",
        "q3-n13-k12",
        "q3-n13-k13",
        "q3-n14-k13",
        "q3-n14-k14",
        "q3-n15-k14",
        "q3-n15-k15",
        "q3-n16-k15",
        "q3-n16-k16",
        "q3-n17-k16",
        "q3-n17-k17",
        "q3-n18-k17",
        "q3-n18-k18",
        "q3-n19-k18",
        "q3-n19-k19",
        "q3-n20-k19",
        "q3-n20-k20",
        "q3-n21-k20",
        "q3-n21-k21",
        "q3-n22-k21",
        "q3-n22-k22",
        "q3-n23-k22",
        "q3-n23-k23",
        "q3-n24-k23",
        "q3-n24-k24",
        "q3-n25-k24",
        "q3-n25-k25",
        "q3-n26-k25",
        "q3-n26-k26",
        "q3-n27-k26",
        "q3-n27-k27",
        "q3-n28-k27",
        "q3-n28-k28",
        "q3-n29-k28",
        "q3-n29-k29",
        "q3-n30-k29",
        "q3-n30-k30",
        "q4-n1-k0",
        "q4-n1-k1",
        "q4-n2-k1",
        "q4-n2-k2",
        "q4-n3-k2",
        "q4-n3-k3",
        "q4-n4-k0",
        "q4-n4-k3",
        "q4-n4-k4",
        "q4-n5-k4",
        "q4-n5-k5",
        "q4-n6-k0",
        "q4-n6-k1",
        "q4-n6-k4",
        "q4-n6-k5",
        "q4-n6-k6",
        "q4-n7-k0",
        "q4-n7-k1",
        "q4-n7-k3",
        "q4-n7-k4",
        "q4-n7-k6",
        "q4-n7-k7",
        "q4-n8-k0",
        "q4-n8-k1",
        "q4-n8-k2",
        "q4-n8-k3",
        "q4-n8-k7",
        "q4-n8-k8",
        "q4-n9-k0",
        "q4-n9-k1",
        "q4-n9-k2",
        "q4-n9-k3",
        "q4-n9-k8",
        "q4-n9-k9",
        "q4-n10-k0",
        "q4-n10-k1",
        "q4-n10-k2",
        "q4-n10-k3",
        "q4-n10-k9",
        "q4-n10-k10",
        "q4-n11-k0",
        "q4-n11-k1",
        "q4-n11-k2",
        "q4-n11-k3",
        "q4-n11-k6",
        "q4-n11-k10",
        "q4-n11-k11",
        "q4-n12-k1",
        "q4-n12-k2",
        "q4-n12-k3",
        "q4-n12-k4",
        "q4-n12-k5",
        "q4-n12-k6",
        "q4-n12-k11",
        "q4-n12-k12",
        "q4-n13-k1",
        "q4-n13-k3",
        "q4-n13-k6",
        "q4-n13-k12",
        "q4-n13-k13",
        "q4-n14-k3",
        "q4-n14-k13",
        "q4-n14-k14",
        "q4-n15-k3",
        "q4-n15-k14",
        "q4-n15-k15",
        "q4-n16-k3",
        "q4-n16-k9",
        "q4-n16-k15",
        "q4-n16-k16",
        "q4-n17-k3",
        "q4-n17-k8",
        "q4-n17-k9",
        "q4-n17-k16",
        "q4-n17-k17",
        "q4-n18-k3",
        "q4-n18-k9",
        "q4-n18-k17",
        "q4-n18-k18",
        "q4-n19-k3",
        "q4-n19-k18",
        "q4-n19-k19",
        "q4-n20-k3",
        "q4-n20-k19",
        "q4-n20-k20",
        "q4-n21-k3",
        "q4-n21-k20",
        "q4-n21-k21",
        "q4-n22-k3",
        "q4-n22-k21",
        "q4-n22-k22",
        "q4-n23-k3",
        "q4-n23-k22",
        "q4-n23-k23",
        "q4-n24-k3",
        "q4-n24-k23",
        "q4-n24-k24",
        "q4-n25-k3",
        "q4-n25-k24",
        "q4-n25-k25",
        "q4-n26-k3",
        "q4-n26-k25",
        "q4-n26-k26",
        "q4-n27-k3",
        "q4-n27-k26",
        "q4-n27-k27",
        "q4-n28-k3",
        "q4-n28-k27",
        "q4-n28-k28",
        "q4-n29-k3",
        "q4-n29-k28",
        "q4-n29-k29",
        "q4-n30-k3",
        "q4-n30-k29",
        "q4-n30-k30",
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
