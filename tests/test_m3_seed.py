"""Milestone 3 seed verification tests: cells, claims, certificates, cake_lpr, propagation, and venue policy."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

import pytest
import yaml

from certbounds.certify_cli import main as certify_main
from certbounds.cli import check_file, collect_repo_files, main as gate_main
from certbounds.lrat import find_cake_lpr, verify_certificate_math
from certbounds.policy import default_venue_hashes_path, load_venue_hashes
from certbounds.propagation import load_cells_from_directories, validate_propagation_graph
from certbounds.schemas import load_schema_bundle, load_structured_file

REPO_ROOT = Path(__file__).resolve().parents[1]
CELLS_DIR = REPO_ROOT / "cells"
CLAIMS_DIR = REPO_ROOT / "claims"
CERTS_DIR = REPO_ROOT / "certificates"
INVENTORY_DOC = REPO_ROOT / "docs" / "design" / "M3-seed-inventory.md"

MAX_DIRECT_GIT_LRAT_BYTES = 5 * 1024 * 1024  # Spec §2: LFS/Release-backed above 5 MB


def _load_all_cells() -> dict[str, dict]:
    cells: dict[str, dict] = {}
    for p in sorted(CELLS_DIR.rglob("*.yaml")):
        data, diags = load_structured_file(p)
        assert not diags and data is not None, f"Failed to load {p}: {diags}"
        cells[data["cell_id"]] = data
    return cells


def _load_all_claims() -> dict[str, dict]:
    claims: dict[str, dict] = {}
    for p in sorted(CLAIMS_DIR.rglob("*.yaml")):
        data, diags = load_structured_file(p)
        assert not diags and data is not None, f"Failed to load {p}: {diags}"
        if data.get("record_type") == "paper_claim":
            claims[data["claim_id"]] = data
    return claims


def test_m3_seed_directories_and_inventory_exist() -> None:
    assert CELLS_DIR.is_dir()
    assert CLAIMS_DIR.is_dir()
    assert CERTS_DIR.is_dir()
    assert INVENTORY_DOC.is_file()

    cells = _load_all_cells()
    claims = _load_all_claims()
    assert len(cells) >= 29
    assert len(cells) == len(list(CELLS_DIR.rglob("*.yaml")))
    assert len(claims) >= 16

    papers = sorted(CLAIMS_DIR.rglob("paper.yaml"))
    assert len(papers) >= 2
    assert len(claims) + len(papers) == len(list(CLAIMS_DIR.rglob("*.yaml")))


def test_m3_policy_and_schema_all_and_strict_certs() -> None:
    # --all must cover cells/, claims/, certificates/, and M3-seed-inventory.md
    collected = {p.resolve() for p in collect_repo_files(REPO_ROOT)}
    assert INVENTORY_DOC.resolve() in collected
    assert (CELLS_DIR / "q=04" / "n=0011" / "k=0003.yaml").resolve() in collected
    assert (CELLS_DIR / "q=03" / "n=0011" / "k=0002.yaml").resolve() in collected
    assert (CELLS_DIR / "q=03" / "n=0015" / "k=0000.yaml").resolve() in collected
    assert (CLAIMS_DIR / "doi" / "10.5281" / "zenodo.24613225" / "paper.yaml").resolve() in collected
    assert (CLAIMS_DIR / "doi" / "10.5281" / "zenodo.24603361" / "paper.yaml").resolve() in collected

    assert gate_main(["--root", str(REPO_ROOT), "--all"]) == 0
    assert gate_main(["--root", str(REPO_ROOT), "--all", "--require-certificates"]) == 0
    assert (
        gate_main(
            [
                "--root",
                str(REPO_ROOT),
                "--require-certificates",
                str(CELLS_DIR),
                str(CLAIMS_DIR),
                str(CERTS_DIR),
            ]
        )
        == 0
    )


def test_m3_all_committed_certificates_verify_with_cake_lpr_and_stay_under_5mb() -> None:
    cake_lpr = find_cake_lpr(repo_root=REPO_ROOT)
    assert cake_lpr is not None, "cake_lpr binary must be available for M3 L2 verification"

    cert_files = sorted(CERTS_DIR.rglob("*.cert.json"))
    lrat_files = sorted(CERTS_DIR.rglob("*.lrat"))
    assert len(cert_files) >= 24
    assert len(lrat_files) >= 17

    # Ensure no .cnf files are committed under certificates/ (only .cert.json and .lrat)
    unexpected = [p for p in CERTS_DIR.rglob("*") if p.is_file() and not p.name.endswith((".cert.json", ".lrat"))]
    assert unexpected == [], f"Unexpected non-certificate files under certificates/: {unexpected}"

    # Every committed LRAT proof must stay strictly below the 5 MB direct-git threshold (spec §2)
    for lrat in lrat_files:
        size = lrat.stat().st_size
        assert 0 < size < MAX_DIRECT_GIT_LRAT_BYTES, f"{lrat} size {size} exceeds 5 MB direct-git cap"

    bundle = load_schema_bundle(REPO_ROOT / "schemas")
    venue_hashes = load_venue_hashes(default_venue_hashes_path())
    cells_cache: dict = {}
    cert_cache: dict = {}
    for cert_path in cert_files:
        diags = check_file(
            cert_path,
            repo_root=REPO_ROOT,
            bundle=bundle,
            venue_hashes=venue_hashes,
            require_certificates=True,
            cells_cache=cells_cache,
            cert_cache=cert_cache,
        )
        assert not diags, f"Schema/policy failure on {cert_path}: {[d.format() for d in diags]}"
        cert_data, load_diags = load_structured_file(cert_path)
        assert not load_diags and cert_data is not None
        math_diags = verify_certificate_math(
            cert_data,
            cert_roots=[CERTS_DIR],
            cake_lpr_bin=cake_lpr,
            repo_root=REPO_ROOT,
            display_path=str(cert_path),
        )
        assert not math_diags, f"Math/cake_lpr failure on {cert_path}: {[d.format() for d in math_diags]}"


def test_m3_cross_references_and_no_orphan_certificates() -> None:
    cells = _load_all_cells()
    claims = _load_all_claims()

    referenced_artifacts: set[str] = set()

    def _collect_bound_refs(cid: str, entry: dict, loc: str) -> None:
        src_claim = entry.get("source_claim_id")
        if src_claim is not None:
            assert src_claim in claims, f"{cid}.{loc} references missing claim {src_claim}"
        cert = entry.get("certificate") or {}
        if "artifact_id" in cert:
            referenced_artifacts.add(cert["artifact_id"])
        if "lrat_sha256" in cert:
            referenced_artifacts.add(cert["lrat_sha256"])

    for cid, cell in cells.items():
        for section in ("claimed", "certified"):
            block = cell.get(section) or {}
            for side in ("d_lower", "d_upper"):
                entry = block.get(side)
                if not isinstance(entry, dict):
                    continue
                _collect_bound_refs(cid, entry, f"{section}.{side}")
        for i, scoped in enumerate(cell.get("subfamily_bounds") or []):
            _collect_bound_refs(cid, scoped["bound"], f"subfamily_bounds/{i}/bound")
        for i, hist in enumerate(cell.get("history") or []):
            bound = hist.get("bound") if isinstance(hist, dict) else None
            if isinstance(bound, dict):
                _collect_bound_refs(cid, bound, f"history/{i}/bound")

    for claim_id, claim in claims.items():
        for linked in claim["statement"]["linked_cells"]:
            assert linked in cells, f"Claim {claim_id} links to missing cell {linked}"
        for ver in claim.get("verifications", []):
            cert = ver.get("certificate") or {}
            if "artifact_id" in cert:
                referenced_artifacts.add(cert["artifact_id"])
            if "lrat_sha256" in cert:
                referenced_artifacts.add(cert["lrat_sha256"])

    # Class-nonexistence (and asset-backed) LRAT pins live on the certificate, not always on the cell pointer.
    for cert_path in CERTS_DIR.rglob("*.cert.json"):
        data = json.loads(cert_path.read_text(encoding="utf-8"))
        dist = data.get("distance_unsat") or {}
        if isinstance(dist, dict) and isinstance(dist.get("lrat_sha256"), str):
            referenced_artifacts.add(dist["lrat_sha256"])
        nonex = data.get("nonexistence_unsat") or {}
        if isinstance(nonex, dict):
            if isinstance(nonex.get("cover_tautology_lrat_sha256"), str):
                referenced_artifacts.add(nonex["cover_tautology_lrat_sha256"])
            for case in nonex.get("cases") or []:
                if isinstance(case, dict) and isinstance(case.get("lrat_sha256"), str):
                    referenced_artifacts.add(case["lrat_sha256"])

    # Every committed .cert.json and .lrat must be referenced by at least one seeded record
    for p in sorted(CERTS_DIR.rglob("*")):
        if not p.is_file():
            continue
        if p.name.endswith(".cert.json"):
            digest = "sha256:" + p.name[: -len(".cert.json")]
        elif p.name.endswith(".lrat"):
            digest = "sha256:" + p.name[: -len(".lrat")]
        else:
            pytest.fail(f"Unexpected file under certificates/: {p}")
        assert digest in referenced_artifacts, f"Orphan certificate artifact not referenced by cells/claims: {p}"


def test_m3_honesty_invariants_on_seeded_cells_and_claims() -> None:
    cells = _load_all_cells()
    claims = _load_all_claims()

    # L3 is allowed only for Lean-comparator-checked quantum Singleton upper bounds
    # (additive_stabilizer; degenerate for k >= 1, pure for k = 0 via CertBounds.Pure).
    # Everything else stays at L2.
    l3_singleton_cells = {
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
    seen_l3: set[str] = set()
    seen_l3_superseded_upper: set[str] = set()
    seen_l3_lower: set[str] = set()
    for cid, cell in cells.items():
        cert = cell.get("certified") or {}
        for h in cell.get("history") or []:
            if h.get("direction") == "upper" and h["bound"]["trust_level"] == "L3":
                params = cell["parameters"]
                n_i, k_i = params["n"], params["k"]
                assert h["bound"]["value"] == (n_i - k_i) // 2 + 1
                assert cert["d_upper"]["trust_level"] == "L2"
                assert cert["d_upper"]["certificate"]["certificate_kind"] in {
                    "lp_farkas_exact",
                    "class_nonexistence_lrat",
                }
                assert cert["d_upper"]["value"] < h["bound"]["value"]
                seen_l3_superseded_upper.add(cid)
        for side in ("d_lower", "d_upper"):
            if side not in cert:
                continue
            if cert[side]["trust_level"] == "L3":
                if side == "d_lower":
                    # The only L3 lower bound is the Lean-kernel-checked constructive witness.
                    params = cell["parameters"]
                    assert cert[side]["certificate"]["certificate_kind"] == "lean_theorem", (
                        f"{cid}.certified.d_lower: L3 lower only via lean_theorem"
                    )
                    # L3 lower bounds are Lean-kernel-checked: constructive witnesses, propagation
                    # replays, and their F4-linear / Hermitian-family refinements at q = 4.
                    from certbounds import lean_l3

                    allowed = set(lean_l3.allowed_lower_decl_names(params["q"], params["n"], params["k"]))
                    for kind in ("f4_linear", "hermitian"):
                        allowed |= set(
                            lean_l3.allowed_lower_decl_names(params["q"], params["n"], params["k"], kind)
                        )
                    assert cert[side]["certificate"]["lean_decl"] in allowed
                    if params["k"] == 0:
                        assert cert[side]["scope"]["distance_mode"] == "pure"
                    seen_l3_lower.add(cid)
                    continue
                assert side == "d_upper", f"{cid}.certified.{side}: L3 only for Singleton d_upper"
                params = cell["parameters"]
                n_i, k_i = params["n"], params["k"]
                assert k_i >= 0
                assert cert[side]["value"] == (n_i - k_i) // 2 + 1
                assert cert[side]["certificate"] == {
                    "certificate_kind": "closed_form_bound",
                    "bound_formula": "quantum_singleton",
                    "lean_decl": f"CertBounds.Cells.q{params['q']}_n{n_i}_k{k_i}_d_upper",
                }
                assert cert[side]["scope"]["code_family"] == "additive_stabilizer"
                assert cert[side]["scope"]["distance_mode"] == ("pure" if k_i == 0 else "degenerate")
                seen_l3.add(cid)
            else:
                assert cert[side]["trust_level"] == "L2", f"{cid}.certified.{side} unexpected trust level"
    # All 495 q = 2 cells now carry a certified lower bound; the 328 pre-Batch-1 cells keep
    # their L3 Singleton upper bounds (active or superseded into history by tighter L2 LP duals).
    q2_lower = {cid for cid, cell in cells.items()
                if cid.startswith("q2-") and "d_lower" in (cell.get("certified") or {})}
    assert len(q2_lower) == 495
    q2_l3_upper = {cid for cid in (seen_l3 | seen_l3_superseded_upper) if cid.startswith("q2-")}
    assert len(q2_l3_upper) == 328
    assert {cid for cid in l3_singleton_cells if cid.startswith("q2-")} <= q2_l3_upper
    # Item C: L3 Singleton uppers on the 137 q = 4 cells newly populated by the backfill.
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
    assert len(c_q4) == 137 and not set(c_q4) & l3_singleton_cells
    # Item D: L3 Singleton uppers on the 287 q = 3 cells populated by the backfill.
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
    assert len(d_q3) == 287 and not set(d_q3) & l3_singleton_cells
    # CB-18: L3 Singleton uppers on the five q = 4 cells populated by the shortening chain of
    # [[11, 2, 5]]_4 and its direct sums.
    cb18_q4 = {"q4-n8-k5", "q4-n22-k15", "q4-n22-k16", "q4-n25-k14", "q4-n28-k19"}
    assert not cb18_q4 & (l3_singleton_cells | set(c_q4))
    # CB-19: L3 Singleton uppers on the 28 q = 4 cells recorded by the propagation fixpoint.
    cb19_q4 = set((
        "q4-n8-k6 q4-n9-k5 q4-n9-k6 q4-n11-k7 q4-n16-k12 q4-n17-k0 q4-n19-k13 q4-n20-k12 q4-n22-k17 "
        "q4-n22-k18 q4-n23-k15 q4-n23-k16 q4-n23-k17 q4-n23-k18 q4-n24-k15 q4-n24-k16 q4-n24-k17 "
        "q4-n24-k18 q4-n25-k16 q4-n25-k17 q4-n25-k18 q4-n25-k19 q4-n26-k18 q4-n27-k15 q4-n28-k20 "
        "q4-n28-k21 q4-n30-k23 q4-n30-k24 "
    ).split())
    assert len(cb19_q4) == 28 and not cb19_q4 & (l3_singleton_cells | set(c_q4) | cb18_q4)
    # q = 5: L3 Singleton uppers on all 483 cells not strictly tightened by the exact rational Rains LP.
    q5_lp_tightened = {
        "q5-n27-k1", "q5-n27-k23",
        "q5-n28-k0", "q5-n28-k22", "q5-n28-k24",
        "q5-n29-k21", "q5-n29-k23", "q5-n29-k25",
        "q5-n30-k20", "q5-n30-k22", "q5-n30-k24", "q5-n30-k26",
    }
    q5_l3_upper = {f"q5-n{n}-k{k}" for n in range(1, 31) for k in range(n + 1)} - q5_lp_tightened
    assert len(q5_l3_upper) == 483 and not q5_l3_upper & (l3_singleton_cells | q2_l3_upper | set(c_q4) | set(d_q3) | cb18_q4 | cb19_q4)
    # q in {7, 8, 9}: L3 Singleton uppers on all 1,485 cells.
    q789_l3_upper = {f"q{q}-n{n}-k{k}" for q in (7, 8, 9) for n in range(1, 31) for k in range(n + 1)}
    assert len(q789_l3_upper) == 1485 and not q789_l3_upper & (
        l3_singleton_cells | q2_l3_upper | set(c_q4) | set(d_q3) | cb18_q4 | cb19_q4 | q5_l3_upper
    )
    assert not seen_l3 & seen_l3_superseded_upper
    assert (
        seen_l3 | seen_l3_superseded_upper
        == l3_singleton_cells | q2_l3_upper | set(c_q4) | set(d_q3) | cb18_q4 | cb19_q4 | q5_l3_upper | q789_l3_upper
    )
    # q = 2: 26 active L3 replay nodes remain at optimal distance (7 Lean seeds + 19 derived);
    # the other 242 suboptimal L3 replay nodes were superseded into history by strictly larger L2 bounds.
    q2_l3_lower = {cid for cid in seen_l3_lower if cid.startswith("q2-")}
    assert len(q2_l3_lower) == 26
    assert {"q2-n2-k0", "q2-n4-k2", "q2-n5-k1", "q2-n6-k0", "q2-n7-k1", "q2-n8-k3", "q2-n9-k1"} <= q2_l3_lower
    assert not any(cells[cid]["parameters"]["k"] >= cells[cid]["parameters"]["n"] - 1
                   and cells[cid]["parameters"]["n"] > 1 for cid in q2_l3_lower)
    # q = 3: 258 of the 495 Lean bounds are now in history after stronger L2 results.
    q3_l3_lower = {cid for cid in seen_l3_lower if cid.startswith("q3-")}
    assert len(q3_l3_lower) == 237
    assert {"q3-n2-k0", "q3-n6-k0", "q3-n11-k2", "q3-n15-k0", "q3-n15-k3"} <= q3_l3_lower
    # q = 4: 35 active L3 nodes remain (superseded replay nodes moved to history,
    # including q4-n9-k3 superseded by L2 [[9, 3, 4]]_4).
    q4_l3_lower = {cid for cid in seen_l3_lower if cid.startswith("q4-")}
    assert len(q4_l3_lower) == 35
    assert {"q4-n2-k0", "q4-n3-k0", "q4-n3-k1", "q4-n4-k0", "q4-n9-k1", "q4-n11-k2", "q4-n11-k3"} <= q4_l3_lower
    for claim_id, claim in claims.items():
        assert claim["highest_trust_level"] in {"L0", "L1", "L2", "L3"}, f"{claim_id} unexpected trust level"
        if claim["status"] == "literature-cited":
            assert claim["highest_trust_level"] == "L0"
            assert claim["verifications"] == []
        elif claim["status"] == "reproduced":
            assert claim["highest_trust_level"] == "L1"
            assert len(claim["verifications"]) >= 1
        elif claim["status"] == "certified":
            assert claim["highest_trust_level"] in {"L2", "L3"}
            assert len(claim["verifications"]) >= 1
            if claim["highest_trust_level"] == "L3":
                assert any(
                    v.get("outcome") == "confirmed"
                    and v.get("trust_level") == "L3"
                    and not (v.get("scope") or {}).get("assumptions")
                    for v in claim["verifications"]
                ), f"{claim_id} claims L3 without an assumption-free L3 verification"

    # Required ququad cells
    c_11_3_5 = cells["q4-n11-k3"]
    assert c_11_3_5["certified"]["d_lower"]["value"] == 5
    assert c_11_3_5["certified"]["d_lower"]["trust_level"] == "L3"
    assert c_11_3_5["certified"]["d_lower"]["certificate"]["certificate_kind"] == "lean_theorem"
    l2_history = [
        e["bound"] for e in c_11_3_5.get("history", [])
        if e.get("direction") == "lower" and e["bound"]["trust_level"] == "L2"
    ]
    assert len(l2_history) == 1
    assert l2_history[0]["certificate"]["certificate_kind"] == "stabilizer_and_lrat"
    assert c_11_3_5["certified"]["d_lower"]["scope"]["code_family"] == "fq2_hermitian"
    assert c_11_3_5["certified"]["d_lower"]["scope"]["distance_mode"] == "pure"
    assert c_11_3_5["certified"]["d_upper"]["value"] == 5
    assert c_11_3_5["certified"]["d_upper"]["trust_level"] == "L3"

    assert cells["q4-n11-k2"]["certified"]["d_lower"]["value"] == 5
    assert cells["q4-n11-k2"]["certified"]["d_lower"]["scope"]["code_family"] == "fq_linear_stabilizer"
    assert cells["q4-n11-k2"]["certified"]["d_lower"]["scope"]["distance_mode"] == "pure"

    # q4-n14-k0: Danielsen arXiv:0801.3773 Table 6 claimed lower 7 (original paper, not an import baseline).
    danielsen = cells["q4-n14-k0"]["claimed"]["d_lower"]
    assert danielsen["value"] == 7
    assert danielsen["sources"][0]["arxiv"] == "0801.3773"
    assert cells["q4-n14-k0"]["claimed"]["d_upper"]["value"] == 8

    # S1-06: q=4 cells with default_family == additive_stabilizer carry contravariant claimed.d_upper
    # Claimed d_lower values that cited only the internal import baseline were dropped
    # (Bryan, 2026-12-03): no verified original paper was found for them.
    for cid, expected_hi in (
        ("q4-n10-k2", 5),
        ("q4-n12-k2", 6),
        ("q4-n12-k4", 5),
        ("q4-n13-k1", 7),
    ):
        assert "d_lower" not in cells[cid]["claimed"]
        assert cells[cid]["claimed"]["d_upper"]["value"] == expected_hi
        assert cells[cid]["claimed"]["d_upper"]["sources"][0]["arxiv"] == "quant-ph/9703048"
        assert cells[cid]["claimed"]["d_upper"]["scope"]["code_family"] in {
            "general_quantum",
            "additive_stabilizer",
        }

    c_12_3_5 = cells["q4-n12-k3"]
    assert c_12_3_5["certified"]["d_lower"]["value"] == 5
    # Active: L3 F4-linear replay theorem. The superseded L2 propagation step stays in history.
    assert c_12_3_5["certified"]["d_lower"]["certificate"]["certificate_kind"] == "lean_theorem"
    assert c_12_3_5["certified"]["d_lower"]["certificate"]["lean_decl"] == "CertBounds.LinearReplay.q4_n12_k3_f4_linear"
    hist_steps = [
        h["bound"]["certificate"]["propagation"]
        for h in c_12_3_5.get("history") or []
        if h.get("direction") == "lower"
        and h["bound"]["certificate"].get("certificate_kind") == "propagation_step"
    ]
    assert hist_steps[-1] == {
        "rule": "lengthening",
        "direction": "lower",
        "parent_cell_id": "q4-n11-k3",
    }

    # The three-site upper proof retains the general ceiling in history.
    c_11_2_5 = cells["q3-n11-k2"]
    assert c_11_2_5["certified"]["d_upper"]["value"] == 4
    assert c_11_2_5["certified"]["d_upper"]["trust_level"] == "L2"
    assert any(e["direction"] == "upper" and e["bound"]["value"] == 5 for e in c_11_2_5["history"])
    assert c_11_2_5["certified"]["d_upper"]["certificate"]["certificate_kind"] == "lp_farkas_exact"
    assert c_11_2_5["certified"]["d_lower"]["value"] == 4
    assert c_11_2_5["certified"]["d_lower"]["trust_level"] == "L3"
    assert c_11_2_5["certified"]["d_lower"]["certificate"]["certificate_kind"] == "lean_theorem"
    assert c_11_2_5["certified"]["d_lower"]["certificate"]["lean_decl"] == "CertBounds.Witnesses.q3_n11_k2_d_lower"
    assert any(
        e["bound"]["certificate"]["certificate_kind"] == "stabilizer_and_lrat"
        for e in c_11_2_5.get("history", [])
        if e.get("direction") == "lower"
    )
    # claimed d_lower=4 cited only the internal import baseline; dropped (no verified original paper)
    assert "d_lower" not in c_11_2_5["claimed"]
    assert c_11_2_5["claimed"]["d_upper"]["value"] == 4

    # [[15, 0, 7]]_3: L3 d_lower = 7 (Lean syndrome-minor witness promoted from the Release-backed
    # witness_2 graph-state proof preserved in history); certified.d_upper holds the L2 coupled plane ceiling.
    c_15_0_7 = cells["q3-n15-k0"]
    assert c_15_0_7["certified"]["d_lower"]["value"] == 7
    assert c_15_0_7["certified"]["d_lower"]["trust_level"] == "L3"
    assert c_15_0_7["certified"]["d_lower"]["scope"]["code_family"] == "fq_linear_stabilizer"
    assert c_15_0_7["certified"]["d_lower"]["scope"]["distance_mode"] == "pure"
    assert c_15_0_7["certified"]["d_lower"]["credits"]["construction"][0]["name"] == "Bryan Sanchez"
    assert c_15_0_7["certified"]["d_upper"]["value"] == 7
    assert c_15_0_7["certified"]["d_upper"]["certificate"]["certificate_kind"] == "lp_farkas_exact"
    assert c_15_0_7["claimed"]["d_upper"]["value"] == 7
    c_15_0_7_l2 = [
        e["bound"] for e in c_15_0_7.get("history", [])
        if e.get("direction") == "lower" and e["bound"]["trust_level"] == "L2"
    ]
    assert len(c_15_0_7_l2) == 1
    assert c_15_0_7_l2[0]["scope"]["code_family"] == "graph_state"
    assert "lrat_asset" in json.loads(
        (
            CERTS_DIR
            / "sha256"
            / c_15_0_7_l2[0]["verification_id"].split(":")[1][:2]
            / (c_15_0_7_l2[0]["verification_id"].split(":")[1] + ".cert.json")
        ).read_text(encoding="utf-8")
    )["distance_unsat"]

    # [[17, 9, 5]]_4: L2 d_lower (Release-backed unique GRS proof) and L3 Lean Singleton d_upper.
    c_17_9_5 = cells["q4-n17-k9"]
    assert c_17_9_5["certified"]["d_lower"]["value"] == 5
    assert c_17_9_5["certified"]["d_lower"]["trust_level"] == "L2"
    assert c_17_9_5["certified"]["d_lower"]["scope"]["code_family"] == "fq2_hermitian"
    assert c_17_9_5["certified"]["d_lower"]["scope"]["distance_mode"] == "pure"
    assert c_17_9_5["certified"]["d_upper"]["value"] == 5
    assert c_17_9_5["certified"]["d_upper"]["trust_level"] == "L3"
    assert c_17_9_5["claimed"]["d_upper"]["value"] == 5

    # Qutrit stabilizer AME(n, 3) existence vs nonexistence cells (active L3 Lean seeds + L2 graph_state in history)
    for n_ex in (2, 3, 4, 5, 6, 7, 9, 10):
        cell = cells[f"q3-n{n_ex}-k0"]
        assert cell["claimed"]["d_lower"]["source_type"] == "paper_claim"
        assert cell["certified"]["d_lower"]["value"] == n_ex // 2 + 1
        assert cell["certified"]["d_lower"]["trust_level"] == "L3"
        assert cell["certified"]["d_lower"]["scope"]["code_family"] == "fq_linear_stabilizer"
        assert cell["certified"]["d_lower"]["scope"]["distance_mode"] == "pure"
        assert cell["certified"]["d_lower"]["certificate"]["certificate_kind"] == "lean_theorem"
        prior_lo = [
            e["bound"] for e in cell.get("history") or []
            if e.get("direction") == "lower" and e["bound"]["trust_level"] == "L2"
        ]
        assert prior_lo[-1]["scope"]["code_family"] == "graph_state"
        assert prior_lo[-1]["certificate"]["certificate_kind"] == "stabilizer_and_lrat"
        # Active upper is the L3 Lean Singleton closed form (same ceiling). The prior
        # L2 certificate (class_nonexistence_lrat or lp_farkas_exact) stays in history.
        assert cell["certified"]["d_upper"]["value"] == n_ex // 2 + 1
        assert cell["certified"]["d_upper"]["trust_level"] == "L3"
        assert cell["certified"]["d_upper"]["scope"]["code_family"] == "additive_stabilizer"
        assert cell["certified"]["d_upper"]["scope"]["distance_mode"] == "pure"
        assert cell["certified"]["d_upper"]["certificate"]["certificate_kind"] == "closed_form_bound"
        assert cell["certified"]["d_upper"]["certificate"]["bound_formula"] == "quantum_singleton"
        prior = [
            e["bound"] for e in cell.get("history") or []
            if e.get("direction") == "upper" and e["bound"]["trust_level"] == "L2"
        ]
        assert len(prior) == 1
        expected_kind = "class_nonexistence_lrat" if n_ex in (2, 3, 4, 5, 6, 7) else "lp_farkas_exact"
        assert prior[0]["certificate"]["certificate_kind"] == expected_kind
        assert prior[0]["value"] == n_ex // 2 + 1

    # Nonexistence lengths settled by an L2 LP Farkas dual: q3-n8-k0 (exact 4 via puncturing),
    # q3-n12-k0 (exact 6 via circulant graph_state), and q3-n13-k0 (exact 6 via circulant graph_state),
    # with lower bounds promoted to L3 Lean theorems and L2 history preserved.
    for n_lp, d_up, d_lo, kind_lo in (
        (8, 4, 4, "propagation_step"),
        (12, 6, 6, "stabilizer_and_lrat"),
        (13, 6, 6, "stabilizer_and_lrat"),
    ):
        cell = cells[f"q3-n{n_lp}-k0"]
        assert set(cell["certified"]) == {"d_lower", "d_upper"}
        lower = cell["certified"]["d_lower"]
        assert (lower["value"], lower["trust_level"], lower["scope"]["distance_mode"]) == (d_lo, "L3", "pure")
        assert lower["certificate"]["certificate_kind"] == "lean_theorem"
        prior_lo = [
            e["bound"] for e in cell.get("history") or []
            if e.get("direction") == "lower" and e["bound"]["trust_level"] == "L2"
        ]
        assert prior_lo[-1]["certificate"]["certificate_kind"] == kind_lo
        assert cell["certified"]["d_upper"]["value"] == d_up
        assert cell["certified"]["d_upper"]["trust_level"] == "L2"
        assert cell["certified"]["d_upper"]["certificate"]["certificate_kind"] == "lp_farkas_exact"
        assert cell["claimed"]["d_upper"]["value"] == d_up
    # q3-n14-k0 is now L2 certified at d_upper = 7 via general LP Farkas dual (arXiv:1708.06298);
    # q3-n11-k0 has a matching L2 coupled plane ceiling.
    for n_no, cert_up, claimed_up, d_lo in ((11, 5, 5, 5), (14, 7, 7, 6)):
        cell = cells[f"q3-n{n_no}-k0"]
        assert set(cell["certified"]) == {"d_lower", "d_upper"}
        assert cell["certified"]["d_lower"]["value"] == d_lo
        assert cell["certified"]["d_lower"]["trust_level"] == "L3"
        assert cell["certified"]["d_upper"]["value"] == cert_up
        assert cell["certified"]["d_upper"]["trust_level"] == "L2"
        assert cell["certified"]["d_upper"]["certificate"]["certificate_kind"] == "lp_farkas_exact"
        assert cell["claimed"]["d_upper"]["value"] == claimed_up
        assert cell["claimed"]["d_upper"]["scope"]["distance_mode"] == "pure"
    # n=15 has certified d_lower = 7 and a matching L2 upper bound
    assert cells["q3-n15-k0"]["claimed"]["d_upper"]["value"] == 7
    assert cells["q3-n15-k0"]["certified"]["d_upper"]["value"] == 7


def test_m3_propagation_graph_sound_and_exercises_all_v1_rules() -> None:
    cells_map, load_diags = load_cells_from_directories([CELLS_DIR], repo_root=REPO_ROOT)
    assert not load_diags
    prop_diags = validate_propagation_graph(cells_map)
    assert not prop_diags, [d.format() for d in prop_diags]

    rules_seen: set[str] = set()
    for _, (_, cell) in cells_map.items():
        dl = (cell.get("certified") or {}).get("d_lower")
        if isinstance(dl, dict) and dl["certificate"]["certificate_kind"] == "propagation_step":
            rules_seen.add(dl["certificate"]["propagation"]["rule"])
    assert {"lengthening", "puncturing", "subcode"}.issubset(rules_seen)

    # Both explicit directory and default no-arg invocation must succeed
    assert certify_main(["--root", str(REPO_ROOT), "propagate", str(CELLS_DIR)]) == 0
    assert certify_main(["--root", str(REPO_ROOT), "propagate"]) == 0


def test_m3_venue_free_policy_over_cells_claims_and_inventory() -> None:
    bundle = load_schema_bundle(REPO_ROOT / "schemas")
    venue_hashes = load_venue_hashes(default_venue_hashes_path())
    cells_cache: dict = {}
    cert_cache: dict = {}

    cell_files = sorted(CELLS_DIR.rglob("*.yaml"))
    claim_files = sorted(CLAIMS_DIR.rglob("*.yaml"))
    targets = cell_files + claim_files + [INVENTORY_DOC]
    assert len(cell_files) >= 29
    assert len(claim_files) >= 18
    for path in targets:
        diags = check_file(
            path,
            repo_root=REPO_ROOT,
            bundle=bundle,
            venue_hashes=venue_hashes,
            require_certificates=True,
            allow_meta_exempt=False,
            cells_cache=cells_cache,
            cert_cache=cert_cache,
        )
        assert not diags, f"Policy/schema violation in {path}: {[d.format() for d in diags]}"


def test_m3_cli_script_smoke() -> None:
    proc = subprocess.run(
        [sys.executable, str(REPO_ROOT / "checkers" / "check_schema_and_policy.py"), "--all"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr


def _certified(cell_id: str) -> dict:
    q, n, k = (int(x[1:]) for x in cell_id.split("-"))
    path = CELLS_DIR / f"q={q:02d}" / f"n={n:04d}" / f"k={k:04d}.yaml"
    return yaml.safe_load(path.read_text(encoding="utf-8"))["certified"]


def test_q4_k1_row_and_small_k0_values_are_pinned() -> None:
    """The q = 4 k = 1 row reaches 7 by shortening and 8 through 11 via
    explicit tableaux and propagation. The small
    Lean-seeded rows are pinned by value and trust (the seeds [[13, 1, 6]]_4 and [[14, 0, 7]]_4 are
    L2 stabilizer + LRAT certificates, so their descendants stay L2)."""
    seed = _certified("q4-n13-k1")["d_lower"]
    assert (seed["value"], seed["trust_level"], seed["certificate"]["certificate_kind"]) == (6, "L2", "stabilizer_and_lrat")
    distances = (6, 7, 7, 7, 7, 8, 8, 9, 9, 9, 9, 10, 10, 10, 11, 11, 11)
    for n, distance in enumerate(distances, start=14):
        low = _certified(f"q4-n{n}-k1")["d_lower"]
        kind = "stabilizer_cut_rank" if n in {19, 21, 25, 28} else "propagation_step"
        assert (low["value"], low["trust_level"], low["certificate"]["certificate_kind"]) == (
            distance, "L2", kind), n
    low13 = _certified("q4-n13-k0")["d_lower"]
    assert (low13["value"], low13["trust_level"], low13["scope"]["distance_mode"]) == (6, "L2", "pure")
    assert low13["certificate"]["propagation"]["rule"] == "puncturing"
    low12 = _certified("q4-n12-k0")["d_lower"]
    assert (low12["value"], low12["trust_level"], low12["scope"]["distance_mode"]) == (6, "L2", "pure")
    assert low12["certificate"]["certificate_kind"] == "stabilizer_and_lrat"
    for cid, value in (("q4-n2-k0", 2), ("q4-n3-k0", 2), ("q4-n3-k1", 2), ("q4-n4-k0", 3)):
        cert = _certified(cid)
        assert (cert["d_lower"]["value"], cert["d_lower"]["trust_level"]) == (value, "L3"), cid
        assert (cert["d_upper"]["value"], cert["d_upper"]["trust_level"]) == (value, "L3"), cid
