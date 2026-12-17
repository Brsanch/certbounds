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
    expected = {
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
        "q3-n2-k0",
        "q3-n2-k1",
        "q3-n2-k2",
        "q3-n3-k0",
        "q3-n3-k2",
        "q3-n3-k3",
        "q3-n4-k0",
        "q3-n4-k3",
        "q3-n4-k4",
        "q3-n5-k0",
        "q3-n5-k4",
        "q3-n5-k5",
        "q3-n6-k0",
        "q3-n6-k5",
        "q3-n6-k6",
        "q3-n7-k0",
        "q3-n7-k6",
        "q3-n7-k7",
        "q3-n8-k2",
        "q3-n8-k7",
        "q3-n8-k8",
        "q3-n9-k0",
        "q3-n9-k2",
        "q3-n9-k3",
        "q3-n9-k8",
        "q3-n9-k9",
        "q3-n10-k0",
        "q3-n10-k3",
        "q3-n10-k4",
        "q3-n10-k9",
        "q3-n10-k10",
        "q3-n11-k4",
        "q3-n11-k5",
        "q3-n11-k10",
        "q3-n11-k11",
        "q3-n12-k3",
        "q3-n12-k4",
        "q3-n12-k11",
        "q3-n12-k12",
        "q3-n13-k2",
        "q3-n13-k3",
        "q3-n13-k12",
        "q3-n13-k13",
        "q3-n14-k2",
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
        "q4-n2-k0",
        "q4-n2-k1",
        "q4-n2-k2",
        "q4-n3-k0",
        "q4-n3-k1",
        "q4-n3-k2",
        "q4-n3-k3",
        "q4-n4-k0",
        "q4-n4-k1",
        "q4-n4-k3",
        "q4-n4-k4",
        "q4-n5-k1",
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
        "q4-n8-k4",
        "q4-n8-k7",
        "q4-n8-k8",
        "q4-n9-k0",
        "q4-n9-k1",
        "q4-n9-k2",
        "q4-n9-k3",
        "q4-n9-k4",
        "q4-n9-k8",
        "q4-n9-k9",
        "q4-n10-k0",
        "q4-n10-k1",
        "q4-n10-k2",
        "q4-n10-k3",
        "q4-n10-k4",
        "q4-n10-k5",
        "q4-n10-k6",
        "q4-n10-k9",
        "q4-n10-k10",
        "q4-n11-k0",
        "q4-n11-k1",
        "q4-n11-k2",
        "q4-n11-k3",
        "q4-n11-k4",
        "q4-n11-k5",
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
        "q4-n13-k2",
        "q4-n13-k3",
        "q4-n13-k4",
        "q4-n13-k5",
        "q4-n13-k6",
        "q4-n13-k12",
        "q4-n13-k13",
        "q4-n14-k0",
        "q4-n14-k1",
        "q4-n14-k2",
        "q4-n14-k3",
        "q4-n14-k4",
        "q4-n14-k5",
        "q4-n14-k6",
        "q4-n14-k7",
        "q4-n14-k8",
        "q4-n14-k9",
        "q4-n14-k13",
        "q4-n14-k14",
        "q4-n15-k1",
        "q4-n15-k2",
        "q4-n15-k3",
        "q4-n15-k4",
        "q4-n15-k5",
        "q4-n15-k6",
        "q4-n15-k7",
        "q4-n15-k8",
        "q4-n15-k9",
        "q4-n15-k14",
        "q4-n15-k15",
        "q4-n16-k1",
        "q4-n16-k2",
        "q4-n16-k3",
        "q4-n16-k4",
        "q4-n16-k5",
        "q4-n16-k6",
        "q4-n16-k7",
        "q4-n16-k8",
        "q4-n16-k9",
        "q4-n16-k15",
        "q4-n16-k16",
        "q4-n17-k1",
        "q4-n17-k2",
        "q4-n17-k3",
        "q4-n17-k4",
        "q4-n17-k5",
        "q4-n17-k6",
        "q4-n17-k7",
        "q4-n17-k8",
        "q4-n17-k9",
        "q4-n17-k16",
        "q4-n17-k17",
        "q4-n18-k1",
        "q4-n18-k2",
        "q4-n18-k3",
        "q4-n18-k4",
        "q4-n18-k5",
        "q4-n18-k6",
        "q4-n18-k7",
        "q4-n18-k8",
        "q4-n18-k9",
        "q4-n18-k17",
        "q4-n18-k18",
        "q4-n19-k1",
        "q4-n19-k2",
        "q4-n19-k3",
        "q4-n19-k4",
        "q4-n19-k5",
        "q4-n19-k6",
        "q4-n19-k7",
        "q4-n19-k8",
        "q4-n19-k9",
        "q4-n19-k18",
        "q4-n19-k19",
        "q4-n20-k1",
        "q4-n20-k2",
        "q4-n20-k3",
        "q4-n20-k4",
        "q4-n20-k5",
        "q4-n20-k6",
        "q4-n20-k7",
        "q4-n20-k8",
        "q4-n20-k9",
        "q4-n20-k19",
        "q4-n20-k20",
        "q4-n21-k1",
        "q4-n21-k2",
        "q4-n21-k3",
        "q4-n21-k4",
        "q4-n21-k5",
        "q4-n21-k6",
        "q4-n21-k7",
        "q4-n21-k8",
        "q4-n21-k9",
        "q4-n21-k20",
        "q4-n21-k21",
        "q4-n22-k1",
        "q4-n22-k2",
        "q4-n22-k3",
        "q4-n22-k4",
        "q4-n22-k5",
        "q4-n22-k6",
        "q4-n22-k7",
        "q4-n22-k8",
        "q4-n22-k9",
        "q4-n22-k21",
        "q4-n22-k22",
        "q4-n23-k1",
        "q4-n23-k2",
        "q4-n23-k3",
        "q4-n23-k4",
        "q4-n23-k5",
        "q4-n23-k6",
        "q4-n23-k7",
        "q4-n23-k8",
        "q4-n23-k9",
        "q4-n23-k22",
        "q4-n23-k23",
        "q4-n24-k1",
        "q4-n24-k2",
        "q4-n24-k3",
        "q4-n24-k4",
        "q4-n24-k5",
        "q4-n24-k6",
        "q4-n24-k7",
        "q4-n24-k8",
        "q4-n24-k9",
        "q4-n24-k23",
        "q4-n24-k24",
        "q4-n25-k1",
        "q4-n25-k2",
        "q4-n25-k3",
        "q4-n25-k4",
        "q4-n25-k5",
        "q4-n25-k6",
        "q4-n25-k7",
        "q4-n25-k8",
        "q4-n25-k9",
        "q4-n25-k24",
        "q4-n25-k25",
        "q4-n26-k1",
        "q4-n26-k2",
        "q4-n26-k3",
        "q4-n26-k4",
        "q4-n26-k5",
        "q4-n26-k6",
        "q4-n26-k7",
        "q4-n26-k8",
        "q4-n26-k9",
        "q4-n26-k25",
        "q4-n26-k26",
        "q4-n27-k1",
        "q4-n27-k2",
        "q4-n27-k3",
        "q4-n27-k4",
        "q4-n27-k5",
        "q4-n27-k6",
        "q4-n27-k7",
        "q4-n27-k8",
        "q4-n27-k9",
        "q4-n27-k26",
        "q4-n27-k27",
        "q4-n28-k1",
        "q4-n28-k2",
        "q4-n28-k3",
        "q4-n28-k4",
        "q4-n28-k5",
        "q4-n28-k6",
        "q4-n28-k7",
        "q4-n28-k8",
        "q4-n28-k9",
        "q4-n28-k27",
        "q4-n28-k28",
        "q4-n29-k1",
        "q4-n29-k2",
        "q4-n29-k3",
        "q4-n29-k4",
        "q4-n29-k5",
        "q4-n29-k6",
        "q4-n29-k7",
        "q4-n29-k8",
        "q4-n29-k9",
        "q4-n29-k28",
        "q4-n29-k29",
        "q4-n30-k1",
        "q4-n30-k2",
        "q4-n30-k3",
        "q4-n30-k4",
        "q4-n30-k5",
        "q4-n30-k6",
        "q4-n30-k7",
        "q4-n30-k8",
        "q4-n30-k9",
        "q4-n30-k29",
        "q4-n30-k30",
    }
    # All 495 q = 2 cells now carry a certified lower bound; the 328 pre-Batch-1 q = 2 cells
    # retain their L3 Singleton upper obligations (active or superseded into history).
    import yaml

    q2_lower = set()
    q2_l3_upper = set()
    for path in (REPO_ROOT / "cells" / "q=02").rglob("*.yaml"):
        cell = yaml.safe_load(path.read_text(encoding="utf-8"))
        cert = cell.get("certified") or {}
        if "d_lower" in cert:
            q2_lower.add(cell["cell_id"])
        if (cert.get("d_upper") or {}).get("trust_level") == "L3" or any(
            h.get("direction") == "upper" and (h.get("bound") or {}).get("trust_level") == "L3"
            for h in (cell.get("history") or [])
        ):
            q2_l3_upper.add(cell["cell_id"])
    assert len(q2_lower) == 495
    assert len(q2_l3_upper) == 328
    assert {"q2-n2-k0", "q2-n4-k2", "q2-n5-k1", "q2-n6-k0", "q2-n7-k1", "q2-n8-k3", "q2-n9-k1"} <= q2_l3_upper
    assert {cid for cid in expected if cid.startswith("q2-")} <= q2_l3_upper
    expected |= q2_l3_upper
    # Item C: L3 Singleton uppers on the 137 q = 4 cells newly populated or improved by the
    # backfill (direct sums, k = 0 puncturing, shortening, lengthening).
    c_q4 = (
        "q4-n5-k0 q4-n6-k2 q4-n6-k3 q4-n7-k2 q4-n12-k0 q4-n12-k7 q4-n12-k8 q4-n13-k0 q4-n13-k7 q4-n13-k8 "
        "q4-n14-k10 q4-n14-k11 q4-n14-k12 q4-n15-k0 q4-n15-k10 q4-n15-k11 q4-n15-k12 q4-n16-k0 q4-n16-k10 "
        "q4-n16-k11 q4-n17-k10 q4-n17-k11 q4-n17-k12 q4-n17-k13 q4-n18-k0 q4-n18-k10 q4-n18-k11 "
        "q4-n18-k12 q4-n18-k13 q4-n19-k0 q4-n19-k10 q4-n19-k11 q4-n19-k12 q4-n20-k0 q4-n20-k10 q4-n20-k11 "
        "q4-n20-k13 q4-n20-k14 q4-n20-k15 q4-n20-k16 q4-n21-k0 q4-n21-k10 q4-n21-k11 q4-n21-k12 "
        "q4-n21-k13 q4-n21-k14 q4-n21-k15 q4-n21-k16 q4-n22-k0 q4-n22-k10 q4-n22-k11 q4-n22-k12 "
        "q4-n22-k13 q4-n22-k14 q4-n23-k0 q4-n23-k10 q4-n23-k11 q4-n23-k12 q4-n23-k13 q4-n23-k14 q4-n24-k0 "
        "q4-n24-k10 q4-n24-k11 q4-n24-k12 q4-n24-k13 q4-n24-k14 q4-n25-k0 q4-n25-k10 q4-n25-k11 "
        "q4-n25-k12 q4-n25-k13 q4-n25-k15 q4-n26-k0 q4-n26-k10 q4-n26-k11 q4-n26-k12 q4-n26-k13 "
        "q4-n26-k14 q4-n26-k15 q4-n26-k16 q4-n26-k17 q4-n26-k19 q4-n26-k20 q4-n27-k0 q4-n27-k10 "
        "q4-n27-k11 q4-n27-k12 q4-n27-k13 q4-n27-k14 q4-n27-k16 q4-n27-k17 q4-n27-k18 q4-n27-k19 "
        "q4-n27-k20 q4-n28-k0 q4-n28-k10 q4-n28-k11 q4-n28-k12 q4-n28-k13 q4-n28-k14 q4-n28-k15 "
        "q4-n28-k16 q4-n28-k17 q4-n28-k18 q4-n28-k22 q4-n28-k23 q4-n28-k24 q4-n29-k0 q4-n29-k10 "
        "q4-n29-k11 q4-n29-k12 q4-n29-k13 q4-n29-k14 q4-n29-k15 q4-n29-k16 q4-n29-k17 q4-n29-k18 "
        "q4-n29-k19 q4-n29-k20 q4-n29-k21 q4-n29-k22 q4-n29-k23 q4-n29-k24 q4-n30-k0 q4-n30-k10 "
        "q4-n30-k11 q4-n30-k12 q4-n30-k13 q4-n30-k14 q4-n30-k15 q4-n30-k16 q4-n30-k17 q4-n30-k18 "
        "q4-n30-k19 q4-n30-k20 q4-n30-k21 q4-n30-k22 "
    ).split()
    assert len(c_q4) == 137 and not set(c_q4) & expected
    expected |= set(c_q4)
    # Item D: L3 Singleton uppers on the 287 q = 3 cells populated by the backfill from the
    # certified k = 0 anchors (q3-n11-k0 / q3-n14-k0 keep their tighter literature uppers).
    d_q3 = (
        "q3-n3-k1 q3-n4-k1 q3-n4-k2 q3-n5-k1 q3-n5-k2 q3-n6-k1 q3-n6-k2 q3-n6-k3 q3-n6-k4 q3-n7-k1 "
        "q3-n7-k2 q3-n7-k3 q3-n7-k4 q3-n8-k1 q3-n8-k3 q3-n8-k4 q3-n9-k1 q3-n9-k4 q3-n9-k5 q3-n10-k1 "
        "q3-n10-k2 q3-n10-k5 q3-n10-k6 q3-n11-k1 q3-n11-k3 q3-n11-k6 q3-n12-k1 q3-n12-k2 q3-n12-k5 "
        "q3-n12-k6 q3-n12-k7 q3-n12-k8 q3-n13-k1 q3-n13-k4 q3-n13-k5 q3-n13-k6 q3-n13-k7 q3-n13-k8 "
        "q3-n14-k1 q3-n14-k3 q3-n14-k4 q3-n14-k5 q3-n14-k6 q3-n14-k7 q3-n14-k8 q3-n15-k1 q3-n15-k2 "
        "q3-n15-k3 q3-n15-k4 q3-n15-k5 q3-n15-k6 q3-n15-k7 q3-n15-k8 q3-n15-k9 q3-n16-k0 q3-n16-k1 "
        "q3-n16-k2 q3-n16-k3 q3-n16-k4 q3-n16-k5 q3-n16-k6 q3-n16-k7 q3-n16-k8 q3-n16-k9 q3-n16-k10 "
        "q3-n17-k0 q3-n17-k1 q3-n17-k2 q3-n17-k3 q3-n17-k4 q3-n17-k5 q3-n17-k6 q3-n17-k7 q3-n17-k8 "
        "q3-n17-k9 q3-n17-k10 q3-n18-k0 q3-n18-k1 q3-n18-k2 q3-n18-k3 q3-n18-k4 q3-n18-k5 q3-n18-k6 "
        "q3-n18-k7 q3-n18-k8 q3-n18-k9 q3-n18-k10 q3-n18-k11 q3-n18-k12 q3-n19-k0 q3-n19-k1 q3-n19-k2 "
        "q3-n19-k3 q3-n19-k4 q3-n19-k5 q3-n19-k6 q3-n19-k7 q3-n19-k8 q3-n19-k9 q3-n19-k10 q3-n19-k11 "
        "q3-n19-k12 q3-n20-k0 q3-n20-k1 q3-n20-k2 q3-n20-k3 q3-n20-k4 q3-n20-k5 q3-n20-k6 q3-n20-k7 "
        "q3-n20-k8 q3-n20-k9 q3-n20-k10 q3-n20-k11 q3-n20-k12 q3-n21-k0 q3-n21-k1 q3-n21-k2 q3-n21-k3 "
        "q3-n21-k4 q3-n21-k5 q3-n21-k6 q3-n21-k7 q3-n21-k8 q3-n21-k9 q3-n21-k10 q3-n21-k11 q3-n21-k12 "
        "q3-n21-k13 q3-n22-k0 q3-n22-k1 q3-n22-k2 q3-n22-k3 q3-n22-k4 q3-n22-k5 q3-n22-k6 q3-n22-k7 "
        "q3-n22-k8 q3-n22-k9 q3-n22-k10 q3-n22-k11 q3-n22-k12 q3-n22-k13 q3-n22-k14 q3-n23-k0 q3-n23-k1 "
        "q3-n23-k2 q3-n23-k3 q3-n23-k4 q3-n23-k5 q3-n23-k6 q3-n23-k7 q3-n23-k8 q3-n23-k9 q3-n23-k10 "
        "q3-n23-k11 q3-n23-k12 q3-n23-k13 q3-n23-k14 q3-n24-k0 q3-n24-k1 q3-n24-k2 q3-n24-k3 q3-n24-k4 "
        "q3-n24-k5 q3-n24-k6 q3-n24-k7 q3-n24-k8 q3-n24-k9 q3-n24-k10 q3-n24-k11 q3-n24-k12 q3-n24-k13 "
        "q3-n24-k14 q3-n24-k15 q3-n24-k16 q3-n25-k0 q3-n25-k1 q3-n25-k2 q3-n25-k3 q3-n25-k4 q3-n25-k5 "
        "q3-n25-k6 q3-n25-k7 q3-n25-k8 q3-n25-k9 q3-n25-k10 q3-n25-k11 q3-n25-k12 q3-n25-k13 q3-n25-k14 "
        "q3-n25-k15 q3-n25-k16 q3-n26-k0 q3-n26-k1 q3-n26-k2 q3-n26-k3 q3-n26-k4 q3-n26-k5 q3-n26-k6 "
        "q3-n26-k7 q3-n26-k8 q3-n26-k9 q3-n26-k10 q3-n26-k11 q3-n26-k12 q3-n26-k13 q3-n26-k14 q3-n26-k15 "
        "q3-n26-k16 q3-n27-k0 q3-n27-k1 q3-n27-k2 q3-n27-k3 q3-n27-k4 q3-n27-k5 q3-n27-k6 q3-n27-k7 "
        "q3-n27-k8 q3-n27-k9 q3-n27-k10 q3-n27-k11 q3-n27-k12 q3-n27-k13 q3-n27-k14 q3-n27-k15 q3-n27-k16 "
        "q3-n27-k17 q3-n28-k0 q3-n28-k1 q3-n28-k2 q3-n28-k3 q3-n28-k4 q3-n28-k5 q3-n28-k6 q3-n28-k7 "
        "q3-n28-k8 q3-n28-k9 q3-n28-k10 q3-n28-k11 q3-n28-k12 q3-n28-k13 q3-n28-k14 q3-n28-k15 q3-n28-k16 "
        "q3-n28-k17 q3-n28-k18 q3-n29-k0 q3-n29-k1 q3-n29-k2 q3-n29-k3 q3-n29-k4 q3-n29-k5 q3-n29-k6 "
        "q3-n29-k7 q3-n29-k8 q3-n29-k9 q3-n29-k10 q3-n29-k11 q3-n29-k12 q3-n29-k13 q3-n29-k14 q3-n29-k15 "
        "q3-n29-k16 q3-n29-k17 q3-n29-k18 q3-n30-k0 q3-n30-k1 q3-n30-k2 q3-n30-k3 q3-n30-k4 q3-n30-k5 "
        "q3-n30-k6 q3-n30-k7 q3-n30-k8 q3-n30-k9 q3-n30-k10 q3-n30-k11 q3-n30-k12 q3-n30-k13 q3-n30-k14 "
        "q3-n30-k15 q3-n30-k16 q3-n30-k17 q3-n30-k18 q3-n30-k19 q3-n30-k20 "
    ).split()
    assert len(d_q3) == 287 and not set(d_q3) & expected
    expected |= set(d_q3)
    # CB-18: five q = 4 cells from the shortening chain of [[11, 2, 5]]_4 and its direct sums.
    cb18_q4 = {"q4-n8-k5", "q4-n22-k15", "q4-n22-k16", "q4-n25-k14", "q4-n28-k19"}
    assert not cb18_q4 & expected
    expected |= cb18_q4
    # CB-19: the 28 q = 4 cells recorded by the propagation fixpoint.
    cb19_q4 = set((
        "q4-n8-k6 q4-n9-k5 q4-n9-k6 q4-n11-k7 q4-n16-k12 q4-n17-k0 q4-n19-k13 q4-n20-k12 q4-n22-k17 "
        "q4-n22-k18 q4-n23-k15 q4-n23-k16 q4-n23-k17 q4-n23-k18 q4-n24-k15 q4-n24-k16 q4-n24-k17 "
        "q4-n24-k18 q4-n25-k16 q4-n25-k17 q4-n25-k18 q4-n25-k19 q4-n26-k18 q4-n27-k15 q4-n28-k20 "
        "q4-n28-k21 q4-n30-k23 q4-n30-k24 "
    ).split())
    assert len(cb19_q4) == 28 and not cb19_q4 & expected
    expected |= cb19_q4
    # All 495 q = 3 cells now carry L3 Lean lower-bound obligations (Q3Seeds + ReplayQ3).
    expected |= {f"q3-n{n}-k{k}" for n in range(1, 31) for k in range(n + 1)}
    # All 495 q = 5 cells carry L3 Singleton upper-bound obligations except the 12 cells
    # where the exact rational MacWilliams + Rains shadow LP strictly beats Singleton.
    q5_lp_tightened = {
        "q5-n27-k1", "q5-n27-k23",
        "q5-n28-k0", "q5-n28-k22", "q5-n28-k24",
        "q5-n29-k21", "q5-n29-k23", "q5-n29-k25",
        "q5-n30-k20", "q5-n30-k22", "q5-n30-k24", "q5-n30-k26",
    }
    q5_l3 = {f"q5-n{n}-k{k}" for n in range(1, 31) for k in range(n + 1)} - q5_lp_tightened
    assert len(q5_l3) == 483 and not q5_l3 & expected
    expected |= q5_l3
    # All 1,485 q in {7, 8, 9} cells carry L3 Singleton upper-bound obligations.
    q789_l3 = {f"q{q}-n{n}-k{k}" for q in (7, 8, 9) for n in range(1, 31) for k in range(n + 1)}
    assert len(q789_l3) == 1485 and not q789_l3 & expected
    expected |= q789_l3
    assert {ob["cell_id"] for ob in obligations} == expected
    rendered = lean_l3.render_cells_module(obligations)
    assert (REPO_ROOT / lean_l3.CELLS_MODULE_REL).read_text(encoding="utf-8") == rendered


def test_l3_worker_selection_and_chunk_merge(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.delenv("CERTBOUNDS_L3_WORKERS", raising=False)
    assert lean_l3._default_l3_workers(50, None) == 1
    assert lean_l3._default_l3_workers(500, None) in (1, 2)
    assert lean_l3._default_l3_workers(500, 3) == 3
    assert lean_l3._default_l3_workers(500, 0) == 1
    assert lean_l3._default_l3_workers(500, -3) == 1
    monkeypatch.setenv("CERTBOUNDS_L3_WORKERS", "4")
    assert lean_l3._default_l3_workers(10, None) == 4
    monkeypatch.setenv("CERTBOUNDS_L3_WORKERS", "0")
    assert lean_l3._default_l3_workers(500, None) == 1
    monkeypatch.setenv("CERTBOUNDS_L3_WORKERS", "-2")
    assert lean_l3._default_l3_workers(500, None) == 1
    monkeypatch.setenv("CERTBOUNDS_L3_WORKERS", "not-an-int")
    assert lean_l3._default_l3_workers(10, None) == 1
    monkeypatch.delenv("CERTBOUNDS_L3_WORKERS", raising=False)

    def make_ob(i: int, decl: str | None = None) -> dict:
        return {
            "cell": f"cells/q=07/n=0001/k=000{i % 2}.yaml",
            "cell_id": f"q7-n{i + 1}-k0",
            "pointer": "/certified/d_upper",
            "lean_decl": decl or f"CertBounds.Cells.q7_n{i + 1}_k0_d_upper",
            "statement": f"CertBounds.Pure.PureUpperBound 7 1 {i + 1} 1",
            "direction": "upper",
            "q": 7,
            "n": i + 1,
            "k": 0,
            "value": 1,
        }

    fake_obs = [make_ob(i) for i in range(6)]
    seen_rels: list[Path] = []

    def fake_run_ok(repo_root: Path, rel: Path, text: str, lake: str, timeout: int) -> tuple[int, str]:
        p = repo_root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
        seen_rels.append(rel)
        lines_out = []
        for raw in text.splitlines():
            if raw.startswith("#certbounds_l3_check "):
                decl = raw.split()[1]
                lines_out.append(f"CERTBOUNDS_L3_OK {decl} axioms=[propext, Quot.sound]")
        return 0, "\n".join(lines_out) + "\n"

    monkeypatch.setattr(lean_l3, "verify_pins", lambda _r: [])
    monkeypatch.setattr(lean_l3, "_find_lake", lambda _l: "/fake/lake")
    monkeypatch.setattr(lean_l3, "_run_lean_file", fake_run_ok)

    # 1. Happy path: exact order preserved, unique chunk files created and unlinked on exit.
    report = lean_l3.run_comparator(tmp_path, obligations=fake_obs, workers=3)
    assert report["ok"] is True
    assert [e["cell_id"] for e in report["entries"]] == [ob["cell_id"] for ob in fake_obs]
    assert len(seen_rels) == 3
    assert all(rel.name.startswith("L3Check_") and rel.name.endswith(".lean") for rel in seen_rels)
    assert all(not (tmp_path / rel).exists() for rel in seen_rels)

    # 2. Empty obligations list runs cleanly on single path.
    empty_report = lean_l3.run_comparator(tmp_path, obligations=[], workers=3)
    assert empty_report["ok"] is True and empty_report["entries"] == []

    # 3. Chunk error diagnostics + stray error + duplicate decl in same chunk:
    #    - chunk 0 has a stray error on line 1;
    #    - chunk 1 has duplicate decl: first line passes, second line fails with CERTBOUNDS_L3_FAIL!
    dup_obs = [
        make_ob(0),
        make_ob(1),
        make_ob(2, decl="CertBounds.Cells.dup_decl"),
        make_ob(3, decl="CertBounds.Cells.dup_decl"),
    ]

    def fake_run_mixed(repo_root: Path, rel: Path, text: str, lake: str, timeout: int) -> tuple[int, str]:
        p = repo_root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
        check_rows = [(idx + 1, line) for idx, line in enumerate(text.splitlines()) if line.startswith("#certbounds_l3_check ")]
        out_lines = []
        if rel.name.endswith("_0.lean"):
            out_lines.append(f".lake/certbounds-l3/{rel.name}:1:0: error: stray import failure")
            for _ln, raw in check_rows:
                out_lines.append(f"CERTBOUNDS_L3_OK {raw.split()[1]} axioms=[propext]")
            return 1, "\n".join(out_lines) + "\n"
        # Chunk 1: first check passes, second check fails with explicit line diagnostic.
        ln0, raw0 = check_rows[0]
        ln1, raw1 = check_rows[1]
        out_lines.append(f"CERTBOUNDS_L3_OK {raw0.split()[1]} axioms=[propext]")
        out_lines.append(f".lake/certbounds-l3/{rel.name}:{ln1}:0: error: CERTBOUNDS_L3_FAIL {raw1.split()[1]}: statement mismatch")
        return 1, "\n".join(out_lines) + "\n"

    monkeypatch.setattr(lean_l3, "_run_lean_file", fake_run_mixed)
    mixed = lean_l3.run_comparator(tmp_path, obligations=dup_obs, workers=2)
    assert mixed["ok"] is False
    assert any("stray import failure" in err and "_0.lean:line 1:" in err for err in mixed["errors"]), mixed["errors"]
    assert mixed["entries"][2]["status"] == "ok"
    assert mixed["entries"][3]["status"] == "fail"
    assert "statement mismatch" in mixed["entries"][3]["detail"]

    # 4. Nonzero exit code even if every check logged OK must still fail closed.
    def fake_run_rc1(repo_root: Path, rel: Path, text: str, lake: str, timeout: int) -> tuple[int, str]:
        rc, out = fake_run_ok(repo_root, rel, text, lake, timeout)
        return 1, out

    monkeypatch.setattr(lean_l3, "_run_lean_file", fake_run_rc1)
    bad_rc = lean_l3.run_comparator(tmp_path, obligations=fake_obs, workers=2)
    assert bad_rc["ok"] is False
    assert any("exited with code 1" in err for err in bad_rc["errors"])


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
