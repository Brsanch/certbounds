"""The source supplement and the certification registry have separate trust levels."""

from collections import Counter
from pathlib import Path
import subprocess
import sys

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[1]


def test_additive_evidence_replays_offline():
    subprocess.run([sys.executable, "scripts/index_additive.py", "--check"], cwd=ROOT, check=True)
    doc = yaml.safe_load((ROOT / "evidence/literature/additive.yaml").read_text())
    assert len(doc["papers"]) == 14
    rows = []
    for paper in doc["papers"]:
        source = paper["source"]
        kind = "arxiv" if "arxiv" in source else "doi"
        folder = ROOT / "claims" / kind / source[kind]
        if kind == "arxiv":
            assert source["version"].startswith("v")
            assert len(bytes.fromhex(paper["pdf_sha256"])) == 32
        assert {p.stem for p in folder.glob("*.yaml")} == {"paper", *(g["slug"] for g in paper["groups"])}
        for group in paper["groups"]:
            claim = yaml.safe_load((folder / (group["slug"] + ".yaml")).read_text())
            assert (claim["status"], claim["highest_trust_level"]) == ("literature-cited", "L0")
            assert claim["verifications"] == []
            for bound in claim["statement"]["cell_bounds"]:
                assert bound["code_family"] == "additive_stabilizer"
                assert bound["locator"]
                rows.append((bound["cell_id"], bound["direction"]))
    assert (len(rows), len(set(rows))) == (145, 129)
    assert Counter(side for _, side in rows) == {"lower": 141, "upper": 4}


def test_only_explicit_zero_ebit_inputs():
    path = ROOT / "claims/arxiv/2202.08084/unassisted-inner.yaml"
    bounds = yaml.safe_load(path.read_text())["statement"]["cell_bounds"]
    assert all(b["q"] == 2 and b["direction"] == "lower" for b in bounds)
    assert {(b["n"], b["k"], b["value"]) for b in bounds} == {
        (4, 2, 2), (5, 2, 2), (5, 1, 3), (8, 3, 3), (10, 2, 4), (11, 2, 4),
        (16, 2, 6), (17, 2, 6), (28, 2, 10), (29, 2, 10),
    }


@pytest.mark.parametrize("cid,side,value,certified,mode", [
    ("q4-n7-k1", "d_upper", 3, 4, "degenerate"),
    ("q4-n8-k0", "d_upper", 4, 5, "pure"),
    ("q2-n28-k12", "d_lower", 6, 5, "pure"),
    ("q3-n28-k6", "d_lower", 9, 5, "pure"),
    ("q3-n23-k11", "d_lower", 5, 4, "pure"),
])
def test_direct_literature_is_not_a_certificate(site_dataset, cid, side, value, certified, mode):
    rec = site_dataset.cells_by_id[cid].record
    lit = rec["claimed"][side]
    assert (lit["value"], lit["trust_level"], lit["scope"]["distance_mode"]) == (value, "L0", mode)
    assert rec["certified"][side]["value"] == certified
    if cid == "q3-n23-k11":
        assert {s["arxiv"] for s in lit["sources"]} == {"1906.04964", "2009.02543"}
    assert getattr(site_dataset.left_to_certify[cid], side).kind == "literature"


def test_literature_propagation_counts_and_intervals(site_dataset):
    propagated = site_dataset.left_to_certify["q2-n27-k8"].d_lower
    assert (propagated.kind, propagated.value, propagated.basis) == (
        "literature", 6, "propagation lengthening from q2-n26-k8",
    )
    slots = site_dataset.left_to_certify.values()
    assert all(s.d_lower.value <= s.d_upper.value for s in slots)
    assert Counter(s.q for s in slots if s.d_lower.kind == "literature") == {2: 73, 3: 138}
    assert {s.cell_id for s in slots if s.q == 4 and s.d_upper.kind == "literature"} == {
        "q4-n7-k1", "q4-n8-k0",
    }
