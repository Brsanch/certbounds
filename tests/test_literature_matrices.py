"""Positive, negative and binding checks for the additive literature witnesses."""

from copy import deepcopy
from itertools import combinations
from math import comb
from types import SimpleNamespace

import yaml

from certbounds import cut_rank
from certbounds.lrat import verify_certificate_math
from certbounds.schemas import validate_record_schema
from certbounds.semantics import jcs_sha256, validate_cell_semantics


def test_protected_ancilla_and_free_qubit(monkeypatch, repo_root, schema_bundle):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_cut_ranks import certificate

    rows = [
        dict(x=[1, 1, 1, 1, 0], z=[0]*5),
        dict(x=[0]*5, z=[1, 1, 1, 1, 0]),
        dict(x=[0]*5, z=[0, 0, 0, 0, 1]),
    ]
    cert = certificate(2, 5, 2, 2, dict(linearity="fq_linear", generators=rows))
    assert verify_certificate_math(cert)  # A weight-one stabilizer violates purity.
    cert["parameters"]["distance_mode"] = "degenerate"
    assert not validate_record_schema(cert, "certificate", "test", schema_bundle)
    assert not verify_certificate_math(cert)
    # Same rank and self-orthogonality, now the fourth qubit is unprotected.
    rows[0]["x"] = [1, 1, 0, 0, 0]
    rows[1]["z"] = [1, 1, 1, 0, 0]
    assert any("logical operator" in e.message for e in verify_certificate_math(cert))
    cert["parameters"]["q"] = 3
    assert validate_record_schema(cert, "certificate", "test", schema_bundle)
    assert verify_certificate_math(cert)


def test_support_rank_mode_is_bound(repo_root, schema_bundle):
    path = repo_root / "cells/q=02/n=0024/k=0004.yaml"
    cell = yaml.safe_load(path.read_bytes())
    lower = cell["certified"]["d_lower"]
    assert lower["scope"]["distance_mode"] == "degenerate"
    lower["scope"]["distance_mode"] = "pure"
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root / "certificates"],
                                     repo_root=repo_root)
    assert any("distance_mode" in e.message for e in errors)


def test_ternary_checker_exact_support_count_and_pivot_restoration():
    # Vandermonde points 0, 1, 2, infinity, projected to consecutive X,Z pairs.
    rows = ("10101000", "01010100", "00102010", "00010201")
    check = cut_rank._ternary_support_failure
    assert check(4, 2, rows) is None
    for i, j in combinations(range(4), 2):
        mutant = tuple(r[:2*j] + r[2*i:2*i+2] + r[2*j+2:] for r in rows)
        assert "dependent" in check(4, 2, mutant)
    assert "incomplete" in check(4, 2, (*rows[:-1], "x0010201"))


def test_ternary_checker_unavailable_or_truncated(monkeypatch):
    replay = cut_rank._ternary_support_failure.__wrapped__
    def missing(*args, **kwargs):
        raise FileNotFoundError("missing compiler")
    with monkeypatch.context() as m:
        m.setattr(cut_rank.subprocess, "run", missing)
        assert "unavailable" in replay(4, 2, ())
    result = SimpleNamespace(returncode=0, stdout=str(comb(4, 2)-1))
    monkeypatch.setattr(cut_rank.subprocess, "run", lambda *a, **kw: result)
    assert "incomplete" in replay(4, 2, ())


def test_extra_pure_proofs_do_not_replace_other_families(monkeypatch, repo_root):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_literature_matrices import bell_extension, hermitian_shortening

    for cert, family in [(hermitian_shortening(), "fq2_hermitian"),
                         (bell_extension(), "additive_stabilizer")]:
        n, k = (cert["parameters"][x] for x in ("n", "k"))
        cell = yaml.safe_load((repo_root / f"cells/q=04/n={n:04d}/k={k:04d}.yaml").read_bytes())
        assert not verify_certificate_math(cert)
        bound = next(s["bound"] for s in cell["subfamily_bounds"] if s["direction"] == "lower"
                     and s["bound"]["verification_id"] == jcs_sha256(cert))
        assert bound["scope"]["code_family"] == family
        assert bound["scope"]["distance_mode"] == "pure"
        assert cell["certified"]["d_lower"]["verification_id"] != bound["verification_id"]
        changed = deepcopy(cert)
        if n == 9:
            changed["stabilizer"]["hermitian_fq2_generators"][0][0] = 0
        else:
            changed["stabilizer"]["generators"][-1]["z"][-1] = 0
        assert verify_certificate_math(changed)


def test_cyclic_binary_requires_invariant_span_and_full_coverage(monkeypatch):
    check = cut_rank._binary_cyclic_failure.__wrapped__
    rows = ((1, 0)*4, (0, 1)*4)
    assert check(4, 1, rows) is None
    assert "dependent" in check(4, 2, rows)
    assert "not cyclic" in check(4, 1, (rows[0], (0, 1)*2 + (0, 0)*2))
    monkeypatch.setattr(cut_rank, "cyclic_supports", lambda n, t: [((0,), 1)])
    assert "incomplete" in check(4, 1, rows)


def test_all_matrix_sources_match_current_or_retained_proofs(monkeypatch, repo_root):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_literature_matrices import artifact, cell_path, derived_witnesses, entry_for, matrices
    import json

    for batch, expected in enumerate([74, 16, 6, 11]):
        inputs = list(derived_witnesses() if batch == 3 else matrices(batch))
        assert len(inputs) == expected
        for cert, source in inputs:
            p = cert["parameters"]
            record = yaml.safe_load(cell_path(repo_root, p["q"], p["n"], p["k"]).read_bytes())
            proofs = [record["certified"]["d_lower"]]
            for group in ("history", "subfamily_bounds"):
                proofs.extend(x["bound"] for x in record.get(group, []) if x["direction"] == "lower")
            entry = entry_for(cert, source)
            assert entry in proofs
            if source.startswith("arxiv:"):
                identifier, suffix = source[6:].rsplit("v", 1)
                metadata = repo_root / "claims" / "arxiv" / identifier / "paper.yaml"
                ref = yaml.safe_load(metadata.read_bytes())["source"]
                assert (ref["arxiv"], ref["version"]) == (identifier, f"v{suffix}")
                assert f"arxiv:{identifier} (version v{suffix})" in entry["scope"]["proves"]
                assert source not in entry["scope"]["proves"]
            assert json.loads(artifact(jcs_sha256(cert).split(":")[1]).read_bytes()) == cert


def test_linear_propagation_preserves_the_independent_pure_witness(repo_root):
    def record(n, k):
        return yaml.safe_load((repo_root / f"cells/q=04/n={n:04d}/k={k:04d}.yaml").read_bytes())

    parent = record(19, 6)["certified"]["d_lower"]
    assert (parent["value"], parent["scope"]["distance_mode"]) == (6, "pure")
    assert parent["scope"]["code_family"] == "fq_linear_stabilizer"
    for k in (6, 7):
        cell = record(20, k)
        current = cell["certified"]["d_lower"]
        assert current["value"] == 6
        assert current["scope"]["code_family"] == "fq_linear_stabilizer"
        assert current["scope"]["distance_mode"] == "degenerate"
        step = current["certificate"]["propagation"]
        assert (step["rule"], step["parent_cell_id"]) == ("lengthening", f"q4-n19-k{k}")
    other = record(20, 7)
    witness = next(x["bound"] for x in other["subfamily_bounds"] if x["direction"] == "lower")
    assert (witness["value"], witness["scope"]["distance_mode"]) == (6, "pure")
    assert witness["scope"]["code_family"] == "additive_stabilizer"
    assert witness["certificate"]["certificate_kind"] == "stabilizer_cut_rank"
    assert witness in [x["bound"] for x in other["history"] if x["direction"] == "lower"]


def test_hermitian_curve_bound_keeps_original_lean_statement(monkeypatch, repo_root):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_literature_matrices import artin_schreier_15

    cell = yaml.safe_load((repo_root / "cells/q=03/n=0015/k=0009.yaml").read_bytes())
    assert cell["certified"]["d_lower"]["trust_level"] == "L3"
    entry = next(r["bound"] for r in cell["subfamily_bounds"]
                 if r["direction"] == "lower" and r["bound"]["scope"]["code_family"] == "fq2_hermitian")
    cert = artin_schreier_15()
    assert jcs_sha256(cert) == entry["verification_id"]
    assert cert["parameters"] == dict(q=3, n=15, k=9, d_target=3, distance_mode="pure")
    assert not verify_certificate_math(cert)
    rows = cert["stabilizer"]["hermitian_fq2_generators"]
    for row in rows:
        row[1] = row[0]
    assert verify_certificate_math(cert)


def test_graph_table_pure_witnesses_replay(monkeypatch, repo_root):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_graph_tables import witnesses

    seen = set()
    for cert, _ in witnesses():
        p = cert["parameters"]
        q, n, k = (p[key] for key in ("q", "n", "k"))
        assert p["distance_mode"] == "pure"
        seen.add((q, n, k))
        path = repo_root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"
        cell = yaml.safe_load(path.read_bytes())
        bound = next(r["bound"] for r in cell["subfamily_bounds"]
                     if r["direction"] == "lower" and r["bound"]["verification_id"] == jcs_sha256(cert))
        assert bound["scope"]["distance_mode"] == "pure"
        assert bound["value"] == p["d_target"] <= cell["certified"]["d_lower"]["value"]
        assert not verify_certificate_math(cert)
    assert len(seen) == 21


def test_mds_specializations_replay_in_hermitian_scope(monkeypatch, repo_root):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_literature_matrices import mds_hermitian

    checked = set()
    for cert, _ in mds_hermitian():
        p = cert["parameters"]
        q, n, k, d = (p[key] for key in ("q", "n", "k", "d_target"))
        checked.add((q, n, k, d))
        assert n - k == 2*(d-1)
        path = repo_root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"
        cell = yaml.safe_load(path.read_bytes())
        bound = next(r["bound"] for r in cell["subfamily_bounds"]
                     if r["direction"] == "lower" and r["bound"]["scope"]["code_family"] == "fq2_hermitian")
        assert bound["verification_id"] == jcs_sha256(cert)
        assert not verify_certificate_math(cert)
    assert checked == {(2, 5, 1, 3)} | {
        (q, 10-r, r, 6-r) for q, start in ((3, 0), (4, 2)) for r in range(start, 5)
    }


def test_wheel_proof_locators_match_the_table_rows(monkeypatch, repo_root):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_graph_tables import witnesses

    for cert, source in witnesses():
        if "wheel" not in source:
            continue
        q, n, k = (cert["parameters"][key] for key in ("q", "n", "k"))
        path = repo_root / f"claims/arxiv/0712.1979/graph-search-q{q}.yaml"
        statement = yaml.safe_load(path.read_bytes())["statement"]
        row = next(r for r in statement["cell_bounds"] if r["n"] == n and r["k"] == k)
        assert f', {source.split(", ")[-1]}, d=' in row["locator"]
        path = repo_root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"
        cell = yaml.safe_load(path.read_bytes())
        proof = next(r["bound"] for r in cell["subfamily_bounds"]
                     if r["bound"]["verification_id"] == jcs_sha256(cert))
        assert source in proof["scope"]["proves"]


def test_truncations_bind_the_paper_and_keep_extensions_separate(monkeypatch, repo_root):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_cyclic_truncations import witnesses

    papers = repo_root / "claims/arxiv/2108.08088"
    stated = set()
    for path in papers.glob("*.yaml"):
        claim = yaml.safe_load(path.read_bytes())
        if claim["record_type"] != "paper_claim":
            continue
        for r in claim["statement"]["cell_bounds"]:
            assert r["code_family"] == "fq2_hermitian" and r["distance_mode"] == "pure"
            stated.add((r["q"], r["n"], r["k"], r["value"]))
    assert len(stated) == 21
    seen = set()
    for cert, source in witnesses():
        p = cert["parameters"]
        q, n, k, d = (p[key] for key in ("q", "n", "k", "d_target"))
        assert p["distance_mode"] == "pure"
        assert not verify_certificate_math(cert)
        seen.add((q, n, k, d))
        if (q, n, k) == (3, 9, 1):
            continue  # The active witness is from a separate construction.
        path = repo_root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"
        cell = yaml.safe_load(path.read_bytes())
        active = [cell["certified"]["d_lower"]]
        active.extend(r["bound"] for r in cell.get("subfamily_bounds", []) if r["direction"] == "lower")
        assert any(b["verification_id"] == jcs_sha256(cert) for b in active)
        if (q, n, k, d) not in stated:
            assert "independent" in source
    assert seen == stated | {(3, 24, 10, 6), (3, 25, 11, 6)}
    assert len(seen) == 23


def test_puncture_spectra_and_logical_supports(repo_root):
    import subprocess
    import sys

    result = subprocess.run([sys.executable, "scripts/check_puncture_endpoints.py"],
                            cwd=repo_root, capture_output=True, text=True, check=True)
    assert "Parent five-column supports covered 15020334" in result.stdout
    assert "Pure [[55,41,6]]_3" in result.stdout
    assert result.stdout.count("Pure [[") == 63


def test_shortening_keeps_the_29_site_pure_witness(monkeypatch, repo_root):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_cyclic_truncations import shortened_ternary

    cert = shortened_ternary()
    assert not verify_certificate_math(cert)
    assert cert["parameters"] == dict(q=3, n=29, k=17, d_target=5, distance_mode="pure")
    short = yaml.safe_load((repo_root / "cells/q=03/n=0029/k=0017.yaml").read_bytes())
    bound = short["certified"]["d_lower"]
    assert bound["verification_id"] == jcs_sha256(cert)
    assert bound["scope"]["distance_mode"] == "pure"
    extended = yaml.safe_load((repo_root / "cells/q=03/n=0030/k=0017.yaml").read_bytes())
    bound = extended["certified"]["d_lower"]
    assert bound["value"] == 5 and bound["scope"]["distance_mode"] == "degenerate"
    assert bound["certificate"]["propagation"]["parent_cell_id"] == short["cell_id"]
