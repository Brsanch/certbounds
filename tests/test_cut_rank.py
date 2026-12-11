"""Cut-rank certificates, checked against direct small cases and adversarial edits."""

from itertools import combinations, product
import json
from math import comb

import pytest
import yaml

from certbounds.cut_rank import KIND, cyclic_supports
from certbounds.lrat import verify_certificate_math
from certbounds.schemas import validate_record_schema
from certbounds.semantics import validate_cell_semantics
from certbounds.stabilizer import FiniteField, default_field_spec


def graph(q, digits, d):
    n = len(digits)
    return {
        "cert_schema_version": "1.2", "certificate_kind": KIND,
        "parameters": dict(q=q, n=n, k=0, d_target=d, distance_mode="pure"),
        "field_spec": default_field_spec(q),
        "stabilizer": {"linearity": "graph_state_fq", "generators": [
            {"x": [int(i == j) for j in range(n)],
             "z": [int(digits[(j - i) % n]) for j in range(n)]} for i in range(n)
        ]},
    }


def test_cyclic_supports_are_an_exact_partition():
    for n in range(1, 12):
        for t in range(n + 1):
            expanded = set()
            for sites, period in cyclic_supports(n, t):
                orbit = {tuple(sorted((i + j) % n for i in sites)) for j in range(n)}
                assert len(orbit) == period
                assert expanded.isdisjoint(orbit)
                expanded.update(orbit)
            assert expanded == set(combinations(range(n), t))


@pytest.mark.parametrize("q", [2, 3, 4])
def test_cut_rank_matches_direct_low_weight_enumeration(q):
    field = FiniteField.from_field_spec(default_field_spec(q))
    # All loopless circulants of order four. Directly form graph words with
    # one or two occupied X sites, including vectors supported at just one site.
    for a, b in product(range(q), repeat=2):
        cert = graph(q, [0, a, b, a], 3)
        rows = [r["z"] for r in cert["stabilizer"]["generators"]]
        low = any(
            all(field.add(rows[i][h], field.mul(c, rows[j][h])) == 0
                for h in range(4) if h not in (i, j))
            for i, j in combinations(range(4), 2) for c in range(q)
        )
        assert bool(verify_certificate_math(cert)) == low


def test_accepts_graph_and_rejects_false_rank_or_malformed_tableau(schema_bundle):
    cert = graph(2, "01001", 3)
    assert not validate_record_schema(cert, "certificate", "test", schema_bundle)
    assert not verify_certificate_math(cert)
    assert verify_certificate_math(graph(2, "01111", 3))
    rows = cert["stabilizer"]["generators"]
    rows[0]["z"][2] = 1
    assert verify_certificate_math(cert)
    rows[2]["z"][0] = 1
    # A single chord destroys cyclic symmetry but preserves distance three.
    assert not verify_certificate_math(cert)
    rows[0]["x"][0] = 0
    assert verify_certificate_math(cert)


@pytest.mark.parametrize("key,value", [("distance_mode", "degenerate"), ("k", 1),
                                        ("d_target", 4), ("d_target", True), ("q", 5)])
def test_rejects_wrong_parameters(key, value):
    cert = graph(2, "01001", 3)
    cert["parameters"][key] = value
    assert verify_certificate_math(cert)


def test_binary_pure_positive_k_and_bad_syndrome():
    cert = graph(2, "0000", 2)
    cert["parameters"]["k"] = 2
    cert["stabilizer"] = {"linearity": "fq_linear", "generators": [
        {"x": [1]*4, "z": [0]*4}, {"x": [0]*4, "z": [1]*4}]}
    assert not verify_certificate_math(cert)
    cert["stabilizer"]["generators"][1]["z"] = [1, 1, 0, 0]
    assert verify_certificate_math(cert)


def test_cut_rank_bound_binding(repo_root, schema_bundle):
    path = repo_root / "cells/q=04/n=0016/k=0000.yaml"
    cell = yaml.safe_load(path.read_bytes())
    bound = cell["certified"]["d_lower"]
    ptr = bound["certificate"]
    assert ptr["certificate_kind"] == KIND
    key = ptr["artifact_id"].split(":")[1]
    directory = repo_root / "certificates"
    cert = json.loads((directory / "sha256" / key[:2] / (key + ".cert.json")).read_bytes())
    assert not verify_certificate_math(cert)
    assert sum(p for _, p in cyclic_supports(16, 7)) == comb(16, 7)
    bound["trust_level"] = "L3"
    assert validate_record_schema(cell, "cell", str(path), schema_bundle)
    bound["trust_level"] = "L2"
    bound["value"] -= 1
    bound["verification_id"] = "sha256:" + "0"*64
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [directory], repo_root=repo_root)
    assert {"d_lower_target_mismatch", "verification_id_mismatch"} <= {e.code for e in errors}
    cell["certified"]["d_upper"] = bound
    assert validate_record_schema(cell, "cell", str(path), schema_bundle)


def test_shortening_and_literature_stay_distinct(site_dataset):
    for cid, value in [("q4-n15-k1", 7), ("q4-n14-k2", 6), ("q3-n11-k0", 5), ("q3-n15-k0", 7), ("q3-n14-k7", 4)]:
        slot = site_dataset.left_to_certify[cid]
        assert slot.problem_status == "exact_certified"
        assert slot.d_lower.value == slot.d_upper.value == value
    certified = site_dataset.left_to_certify["q2-n17-k6"]
    assert certified.problem_status == "exact_certified"
    assert certified.d_lower.value == certified.d_upper.value == 4
    for cid, cap in [("q3-n11-k2", 4)]:
        slot = site_dataset.left_to_certify[cid]
        assert slot.d_upper.value == cap
        assert slot.d_upper.kind == "literature"
        assert slot.problem_status == "closed_literature_needs_result"


def test_no_symmetry_shortcut_for_noncirculants():
    # All weight-one supports are translates. Isolating site zero in a
    # cycle must be detected even though the necklace representative is site four.
    cert = graph(3, "01001", 2)
    rows = cert["stabilizer"]["generators"]
    for site in (1, 4):
        rows[0]["z"][site] = rows[site]["z"][0] = 0
    assert list(cyclic_supports(5, 1)) == [((4,), 5)]
    assert any("cut (0,)" in e.message for e in verify_certificate_math(cert))
    big = graph(2, "01" + "0"*21 + "1", 8)
    rows = big["stabilizer"]["generators"]
    rows[0]["z"][2] = rows[2]["z"][0] = 1
    assert any("support limit" in e.message for e in verify_certificate_math(big))


def test_two_block_qutrit_witness_and_weight_seven_word(repo_root):
    cell = yaml.safe_load((repo_root / "cells/q=03/n=0016/k=0000.yaml").read_bytes())
    lower = cell["certified"]["d_lower"]
    assert lower["value"] == 7
    key = lower["certificate"]["artifact_id"].split(":")[1]
    cert = json.loads((repo_root / "certificates" / "sha256" / key[:2] / (key + ".cert.json")).read_bytes())
    assert not verify_certificate_math(cert)
    graph_rows = cert["stabilizer"]["generators"]
    x = list(map(int, "1222100000000000"))
    z = [sum(c * r["z"][i] for c, r in zip(x, graph_rows, strict=True)) % 3 for i in range(16)]
    assert sum(bool(a or b) for a, b in zip(x, z, strict=True)) == 7
    cert["parameters"]["d_target"] = 8
    assert verify_certificate_math(cert)


@pytest.mark.parametrize("q", [3, 4])
def test_extension_and_odd_field_syndromes(q):
    cert = graph(q, "0000", 2)
    cert["parameters"]["k"] = 2
    # The two checks commute. Each site sees independent X and Z checks.
    z = [1, 2, 1, 2]
    cert["stabilizer"] = {"linearity": "fq_linear", "generators": [
        {"x": [1]*4, "z": [0]*4}, {"x": [0]*4, "z": z}]}
    assert not verify_certificate_math(cert)
    z[:] = [1, 2 if q == 3 else 1, 0, 0]
    assert any("syndrome" in e.message for e in verify_certificate_math(cert))
    z[2:] = [1, 0]
    assert verify_certificate_math(cert)


def test_cyclic_and_neighbor_tableaux_match_certified_bounds(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_cyclic_neighbors import seeds
    from scripts.certify_cut_ranks import certificate
    from certbounds.semantics import jcs_sha256

    targets = set()
    for q, n, k, d, matrix in seeds():
        path = repo_root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"
        bound = yaml.safe_load(path.read_bytes())["certified"]["d_lower"]
        proof = certificate(q, n, k, d, matrix)
        assert not verify_certificate_math(proof)
        assert bound["value"] == d
        assert bound["certificate"]["artifact_id"] == jcs_sha256(proof)
        proof["parameters"]["d_target"] = d + 1
        assert verify_certificate_math(proof)
        targets.add((q, n, k, d))
    assert targets == {
        (2, 14, 2, 5), (3, 13, 3, 5), (3, 13, 6, 4), (3, 14, 2, 6),
        (3, 14, 3, 5), (3, 16, 6, 5), (4, 14, 4, 5), (4, 15, 3, 6),
    }
