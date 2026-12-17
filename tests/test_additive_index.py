"""The source supplement and the certification registry have separate trust levels."""

from collections import Counter
from pathlib import Path
import subprocess
import sys

import pytest
import yaml

from certbounds.paper_paths import paper_storage_key

ROOT = Path(__file__).resolve().parents[1]


def test_additive_evidence_replays_offline():
    subprocess.run([sys.executable, "scripts/index_additive.py", "--check"], cwd=ROOT, check=True)
    doc = yaml.safe_load((ROOT / "evidence/literature/additive.yaml").read_text())
    assert len(doc["papers"]) == 38
    rows = []
    for paper in doc["papers"]:
        source = paper["source"]
        kind = "arxiv" if "arxiv" in source else "doi"
        folder = ROOT / "claims" / paper_storage_key(kind, source[kind])
        if kind == "arxiv":
            assert source["version"].startswith("v")
            assert len(bytes.fromhex(paper["pdf_sha256"])) == 32
        assert {p.stem for p in folder.glob("*.yaml")} == {"paper", *(g["slug"] for g in paper["groups"])}
        for group in paper["groups"]:
            claim = yaml.safe_load((folder / (group["slug"] + ".yaml")).read_text())
            assert claim["status"] == "certified"
            verification, = claim["verifications"]
            cert = verification["certificate"]
            assert cert["certificate_kind"] == "cell_registry_discharge"
            manifest = cert["discharged_cells"]
            assert claim["highest_trust_level"] == min(r["trust_level"] for r in manifest)
            assert [(r["cell_id"], r["direction"], r["claimed_value"]) for r in manifest] == [
                (r["cell_id"], r["direction"], r["value"]) for r in claim["statement"]["cell_bounds"]
            ]
            family = group.get("family", "additive_stabilizer")
            assert claim["statement"]["declared_scope"]["code_family"] == family
            assert verification["scope"]["code_family"] == family
            for bound in claim["statement"]["cell_bounds"]:
                assert bound["code_family"] == family
                assert bound["locator"]
                rows.append((bound["cell_id"], bound["direction"]))
    assert (len(rows), len(set(rows))) == (395, 307)
    assert Counter(side for _, side in rows) == {"lower": 391, "upper": 4}


def test_only_explicit_zero_ebit_inputs():
    path = ROOT / "claims/arxiv/2202.08084/unassisted-inner.yaml"
    bounds = yaml.safe_load(path.read_text())["statement"]["cell_bounds"]
    assert all(b["q"] == 2 and b["direction"] == "lower" for b in bounds)
    assert {(b["n"], b["k"], b["value"]) for b in bounds} == {
        (4, 2, 2), (5, 2, 2), (5, 1, 3), (8, 3, 3), (10, 2, 4), (11, 2, 4),
        (16, 2, 6), (17, 2, 6), (28, 2, 10), (29, 2, 10),
    }


@pytest.mark.parametrize("cid,side,value,mode", [
    ("q4-n7-k1", "d_upper", 3, "degenerate"),
    ("q4-n8-k0", "d_upper", 4, "pure"),
    ("q2-n28-k12", "d_lower", 6, "pure"),
    ("q3-n28-k6", "d_lower", 9, "pure"),
    ("q3-n23-k11", "d_lower", 5, "pure"),
    ("q2-n20-k4", "d_lower", 6, "degenerate"),
    ("q2-n21-k5", "d_lower", 6, "degenerate"),
    ("q3-n25-k0", "d_lower", 10, "pure"),
    ("q3-n25-k5", "d_lower", 8, "pure"),
    ("q3-n28-k8", "d_lower", 8, "pure"),
    ("q3-n29-k8", "d_lower", 8, "degenerate"),
])
def test_direct_literature_is_not_a_certificate(site_dataset, cid, side, value, mode):
    rec = site_dataset.cells_by_id[cid].record
    lit = rec["claimed"][side]
    assert (lit["value"], lit["trust_level"], lit["scope"]["distance_mode"]) == (value, "L0", mode)
    proof = rec["certified"][side]
    assert proof["trust_level"] in {"L2", "L3"}
    assert (proof["value"] >= value if side == "d_lower" else proof["value"] <= value)
    if cid == "q3-n23-k11":
        assert {s["arxiv"] for s in lit["sources"]} == {"1906.04964", "2009.02543"}
    assert getattr(site_dataset.left_to_certify[cid], side).kind == "certified"


def test_literature_propagation_counts_and_intervals(site_dataset):
    propagated = site_dataset.left_to_certify["q2-n27-k8"].d_lower
    assert (propagated.kind, propagated.value, propagated.basis) == (
        "certified", 6, "L2 propagation_step",
    )
    slots = site_dataset.left_to_certify.values()
    assert all(s.d_lower.value <= s.d_upper.value for s in slots)
    assert all("literature" not in (s.d_lower.kind, s.d_upper.kind) for s in slots)


def test_corrected_twisted_codes_and_new_ternary_bounds(site_dataset):
    # The corrected supplement has both ordinary BCH intervals and their
    # standard lengthenings. The e marker changes n, k and d together.
    doi = "10.1002/(SICI)1520-6610(2000)8:3<174::AID-JCD3>3.0.CO;2-T"
    claim = yaml.safe_load((ROOT / "claims" / paper_storage_key("doi", doi) / "twisted-ternary.yaml").read_text())
    assert claim["source"]["doi"] == doi
    rows = claim["statement"]["cell_bounds"]
    base = {(26, 26 - 3 * j, j + 1) for j in range(2, 7)}
    extended = {(27, 25 - 3 * j, j + 2) for j in range(1, 7)}
    assert {(r["n"], r["k"], r["value"]) for r in rows} == base | extended
    assert all(r["distance_mode"] == "pure" for r in rows)
    for n, k, value in [
        (18, 8, 5), (23, 12, 5), (26, 14, 5), (27, 10, 7),
        (27, 13, 6), (27, 16, 5), (30, 3, 10),
    ]:
        cid = f"q3-n{n}-k{k}"
        record = site_dataset.cells_by_id[cid].record
        lower = record["claimed"]["d_lower"]
        assert (lower["value"], lower["trust_level"]) == (value, "L0")
        assert record["certified"]["d_lower"]["value"] >= value
        assert site_dataset.left_to_certify[cid].d_lower.kind == "certified"
    # The matrix exists, but the original paper's table is still unavailable.
    missing = site_dataset.cells_by_id["q3-n22-k11"].record
    assert "d_lower" not in missing.get("claimed", {})
    # The new rank-eleven ceiling moved the Singleton upper bound to history last,
    # so check the most recent superseded lower bound rather than the last entry.
    last_lower = [h for h in missing["history"] if h["direction"] == "lower"][-1]
    assert last_lower["bound"]["value"] == 4
    assert missing["certified"]["d_upper"]["value"] == 5
    current = site_dataset.left_to_certify["q3-n22-k11"].d_lower
    assert (current.value, current.kind, current.basis) == (5, "certified", "L2 stabilizer_cut_rank")


def test_independent_binary_source_preserves_the_deposit(site_dataset):
    bound = site_dataset.cells_by_id["q2-n20-k11"].record["claimed"]["d_lower"]
    assert bound["source_claim_id"] == "arxiv:2610.24025#two-ten-cycles"
    assert bound["scope"]["distance_mode"] == "pure"
    assert {s.get("doi") or s.get("arxiv") for s in bound["sources"]} == {
        "2610.24025", "10.5281/zenodo.23295497", "10.5281/zenodo.23303035",
    }


def test_graph_states_use_attained_distances_only(site_dataset):
    path = ROOT / "claims/arxiv/2312.12288/mdc-states.yaml"
    bounds = yaml.safe_load(path.read_text())["statement"]["cell_bounds"]
    assert [(r["n"], r["value"]) for r in bounds] == list(
        zip(range(21, 31), [8, 9, 9, 9, 10, 10, 10, 10, 10, 10])
    )
    assert all((r["q"], r["k"], r["distance_mode"], r["direction"]) ==
               (3, 0, "pure", "lower") for r in bounds)
    slots = site_dataset.left_to_certify
    assert slots["q3-n30-k0"].d_lower.value == 12
    assert slots["q3-n24-k1"].d_lower.value == 9
    assert slots["q3-n24-k1"].d_lower.basis == "L2 stabilizer_cut_rank"
    for cid in ("q2-n20-k4", "q2-n21-k5"):
        assert slots[cid].problem_status == "exact_certified"


def test_o3_has_no_weight_22_puncture_word():
    from runpy import run_path

    replay = run_path(str(ROOT / "scripts/check_ternary_sources.py"))
    assert replay["check_o3"]() == 22


def test_gf9_archive_crosscheck(tmp_path):
    from runpy import run_path

    replay = run_path(str(ROOT / "scripts/check_gf9_archives.py"))
    # Norm(1+i) = 2. Both singleton columns in the self-dual example are nonzero.
    assert replay["check"]([[1, 4]], 2, 0, 2) == 2
    assert replay["check"]([[1, 0, 1, 1], [0, 1, 1, 2]], 4, 0, 3) == 6
    with pytest.raises(ValueError, match="Hermitian"):
        replay["check"]([[1, 1]], 2, 0, 2)
    with pytest.raises(ValueError, match="Dependent support"):
        replay["check"]([[1, 4, 0]], 3, 1, 2)
    with pytest.raises(ValueError, match="Dependent support"):
        replay["check"]([[1, 4, 1, 4], [3, 5, 3, 5]], 4, 0, 2)
    fake = tmp_path / "coding-theory-records-v1.5.0.zip"
    fake.write_bytes(b"unpinned")
    with pytest.raises(ValueError, match="Unrecognized archive"):
        replay["replay"](fake)


def test_ternary_matrix_crosscheck_rejects_altered_inputs():
    from runpy import run_path

    replay = run_path(str(ROOT / "scripts/check_ternary_sources.py"))
    # A plausible header and dimensions alone cannot substitute for pinned data.
    row = "[" + " ".join("0" * 18) + "|" + " ".join("0" * 18) + "]"
    page = "Construction of a [[18,8,5]] quantum code: GF(3^2) stabilizer matrix:\n"
    with pytest.raises(ValueError, match="Unrecognized matrix"):
        replay["parse"](page + (row + "\n") * 10 + "</PRE>")

    # These eight independent rows have no Z components, so commute but fail
    # the distance screen. Replacing the last row by Z on site one breaks
    # commutation, while duplicating the first row breaks the rank.
    rows = [[int(i == j) for i in range(18)] for j in range(8)]
    with pytest.raises(ValueError, match="Dependent columns"):
        replay["check"](9, 1, rows)
    rows[-1] = [int(i == 9) for i in range(18)]
    with pytest.raises(ValueError, match="Noncommuting"):
        replay["check"](9, 1, rows)
    rows[-1] = rows[0]
    with pytest.raises(ValueError, match="rank"):
        replay["check"](9, 1, rows)


def test_hermitian_rows_need_family_evidence(tmp_path):
    """A broader Lean existence statement cannot certify Hermitian linearity."""
    from runpy import run_path

    index = run_path(str(ROOT / "scripts/index_additive.py"))
    doc = yaml.safe_load((ROOT / index["INPUT"]).read_bytes())
    paper = next(p for p in doc["papers"] if p["source"].get("arxiv") == "2208.13389")
    path = tmp_path / index["INPUT"]
    path.parent.mkdir(parents=True)
    path.write_text(yaml.safe_dump({**doc, "papers": [paper]}))
    _, (_, claim) = index["claims"]({**doc, "papers": [paper]})
    rows = claim["statement"]["cell_bounds"]
    assert [(r["n"], r["k"], r["value"]) for r in rows] == [
        (4*t + 2 - s, 2*t + s, t + 2 - s) for t in (1, 2) for s in range(t+1)
    ]
    for row in rows:
        rel = index["cell_path"](row)
        record = yaml.safe_load((ROOT / rel).read_bytes())
        active = record["certified"]["d_lower"]
        assert active["trust_level"] == "L3"
        assert active["scope"]["code_family"] == "fq_linear_stabilizer"
        saved = next(item["bound"] for item in record["subfamily_bounds"]
                     if item["direction"] == "lower" and item["bound"]["scope"]["code_family"] == "fq2_hermitian")
        assert any(item["direction"] == "lower" and item["bound"] == saved for item in record["history"])
        assert saved["scope"]["distance_mode"] == "pure"
        if row["n"] == 10:
            del record["subfamily_bounds"]
        (tmp_path / rel).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / rel).write_text(yaml.safe_dump(record))
    outputs = index["render"](tmp_path)
    assert all(p.parts[0] == "claims" for p in outputs)
    missing = yaml.safe_load(outputs[Path("claims/arxiv/2208.13389/shortened-extended-grs.yaml")])
    assert missing["status"] == "literature-cited" and missing["verifications"] == []
    paper["groups"][0]["family"] = "unknown"
    with pytest.raises(ValueError, match="Unknown supplement family"):
        list(index["claims"]({**doc, "papers": [paper]}))
