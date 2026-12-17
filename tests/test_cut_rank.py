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
                                        ("d_target", 4), ("d_target", True), ("q", 5), ("q", 6)])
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
    slot = site_dataset.left_to_certify["q3-n11-k2"]
    assert slot.d_upper.value == 4
    assert slot.d_upper.kind == "certified"
    assert slot.problem_status == "exact_certified"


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


def test_source_tableaux_and_double_circulant_reproduce_registry(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_cut_ranks import certificate
    from scripts.certify_stabilizer_rows import seeds
    from certbounds.semantics import jcs_sha256

    targets = []
    for seed, label in seeds():
        q, n, k, d, _ = seed
        path = repo_root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"
        lower = yaml.safe_load(path.read_bytes())["certified"]["d_lower"]
        cert = certificate(*seed)
        assert lower["scope"]["proves"].startswith(label)
        assert lower["scope"]["distance_mode"] == "pure"
        assert lower["value"] == d
        assert jcs_sha256(cert) == lower["verification_id"] == lower["certificate"]["artifact_id"]
        targets.append((q, n, k, d))
    assert sorted(targets) == [
        (2, 16, 4, 5), (3, 14, 4, 5), (3, 24, 0, 10), (3, 26, 15, 5),
        (3, 28, 23, 3), (4, 21, 1, 9), (4, 22, 0, 10),
    ]


def test_ququart_basis_rejects_inequivalent_or_dependent_rows(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_stabilizer_rows import ququart_basis

    assert ququart_basis([[1, 0], [3, 0]]) == [[1, 0]]
    for second in ([1, 0], [0, 1]):
        with pytest.raises(ValueError, match="binary rows"):
            ququart_basis([[1, 0], second])


@pytest.mark.parametrize("q,n,k,rule,parent,mode", [
    (3, 23, 1, "shortening", "q3-n24-k0", "degenerate"),
    (4, 21, 0, "puncturing", "q4-n22-k0", "pure"),
    (4, 22, 1, "lengthening", "q4-n21-k1", "degenerate"),
])
def test_tableau_propagation_and_history(repo_root, q, n, k, rule, parent, mode):
    path = repo_root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml"
    cell = yaml.safe_load(path.read_bytes())
    lower = cell["certified"]["d_lower"]
    assert (lower["value"], lower["trust_level"], lower["scope"]["distance_mode"]) == (9, "L2", mode)
    assert lower["certificate"]["propagation"] == dict(rule=rule, parent_cell_id=parent, direction="lower")
    former = [item["bound"] for item in cell["history"] if item["direction"] == "lower"]
    assert former[-1]["value"] == 8


def test_ququart_same_distance_steps_keep_additive_history(repo_root):
    for n, k, d, parent, rule in [
        (19, 0, 7, "q4-n20-k0", "puncturing"),
        (19, 3, 7, "q4-n20-k2", "shortening"),
        (20, 2, 8, "q4-n21-k1", "shortening"),
        (20, 3, 7, "q4-n19-k3", "lengthening"),
        (21, 2, 8, "q4-n20-k2", "lengthening"),
        (22, 2, 8, "q4-n21-k2", "lengthening"),
        (20, 0, 8, "q4-n21-k0", "puncturing"),
        (20, 1, 8, "q4-n21-k0", "shortening"),
        (23, 1, 9, "q4-n22-k1", "lengthening"),
        (24, 1, 9, "q4-n23-k1", "lengthening"),
        (25, 1, 9, "q4-n24-k1", "lengthening"),
    ]:
        cell = yaml.safe_load((repo_root / f"cells/q=04/n={n:04d}/k={k:04d}.yaml").read_bytes())
        chain = [h["bound"] for h in cell["history"] if h["direction"] == "lower"]
        chain.append(cell["certified"]["d_lower"])
        if (n, k) in {(19, 0), (20, 0), (25, 1)}:
            current = chain.pop()
            assert current["value"] == d + 1
            assert current["certificate"]["certificate_kind"] == KIND
        previous, lower = chain[-2:]
        assert lower["value"] == previous["value"] == d
        assert lower["scope"]["code_family"] == "fq_linear_stabilizer"
        assert lower["scope"]["distance_mode"] == ("degenerate" if k else "pure")
        assert lower["certificate"]["propagation"] == dict(rule=rule, parent_cell_id=parent, direction="lower")
        assert previous["scope"]["code_family"] == "additive_stabilizer"
        if k == 3:
            assert previous["scope"]["distance_mode"] == "degenerate"
            assert previous["certificate"]["certificate_kind"] == "propagation_step"
        else:
            assert previous["scope"]["distance_mode"] == "pure"
            assert previous["certificate"]["certificate_kind"] == "stabilizer_cut_rank"


def test_ququint_css_grs_and_adversarial_mutations(schema_bundle):
    """Pure CSS GRS [[6, 0, 4]]_5 and [[6, 1, 3]]_5 verify via extended Vandermonde and reject mutants."""
    # Extended RS on P^1(F_5) = (0, 1, 2, 3, 4, inf): sum_{x in F_5} x^s = 0 for s=0..3, = 4 for s=4.
    # Setting v_inf = 1 on H_X and w_inf = 1 on H_Z makes H_X H_Z^T = 0 for a + b <= 4!
    def ext_rs_rows(r: int) -> list[list[int]]:
        rows = []
        for a in range(r):
            row = [pow(x, a, 5) for x in range(5)] + [1 if a == r - 1 else 0]
            rows.append(row)
        return rows

    hx = ext_rs_rows(3)
    hz = ext_rs_rows(3)
    gens = [{"x": r, "z": [0] * 6} for r in hx] + [{"x": [0] * 6, "z": r} for r in hz]
    cert = {
        "cert_schema_version": "1.2",
        "certificate_kind": KIND,
        "parameters": {"q": 5, "n": 6, "k": 0, "d_target": 4, "distance_mode": "pure"},
        "field_spec": default_field_spec(5),
        "stabilizer": {"linearity": "css_fq_linear", "generators": gens},
    }
    assert not validate_record_schema(cert, "certificate", "test", schema_bundle)
    assert not verify_certificate_math(cert)

    # Odd redundancy [[5, 0, 3]]_5 on F_5 (no infinity point): r_x = 3, r_z = 2 -> max(a+b) = 3 < 4 -> exact d = 3!
    def aff_rs_rows(r: int) -> list[list[int]]:
        return [[pow(x, a, 5) for x in range(5)] for a in range(r)]

    gens_odd = [{"x": r, "z": [0] * 5} for r in aff_rs_rows(3)] + [
        {"x": [0] * 5, "z": r} for r in aff_rs_rows(2)
    ]
    cert_odd = {
        "cert_schema_version": "1.2",
        "certificate_kind": KIND,
        "parameters": {"q": 5, "n": 5, "k": 0, "d_target": 3, "distance_mode": "pure"},
        "field_spec": default_field_spec(5),
        "stabilizer": {"linearity": "css_fq_linear", "generators": gens_odd},
    }
    assert not validate_record_schema(cert_odd, "certificate", "test", schema_bundle)
    assert not verify_certificate_math(cert_odd)
    # Requesting d=4 must fail (exceeds r_z + 1 = 3 and Singleton floor(5/2)+1 = 3).
    cert_odd_bad = {**cert_odd, "parameters": {**cert_odd["parameters"], "d_target": 4}}
    assert verify_certificate_math(cert_odd_bad)

    # Mutant: commuting full-rank CSS [[5, 1]]_5 with duplicate columns in H_X -> pure d = 2, not 3!
    cert_low = {
        "cert_schema_version": "1.2",
        "certificate_kind": KIND,
        "parameters": {"q": 5, "n": 5, "k": 1, "d_target": 3, "distance_mode": "pure"},
        "field_spec": default_field_spec(5),
        "stabilizer": {
            "linearity": "css_fq_linear",
            "generators": [
                {"x": [1, 1, 1, 1, 1], "z": [0] * 5},
                {"x": [1, 4, 0, 0, 0], "z": [0] * 5},
                {"x": [0] * 5, "z": [1, 1, 1, 1, 1]},
                {"x": [0] * 5, "z": [0, 0, 1, 4, 0]},
            ],
        },
    }
    # Commutes (H_X H_Z^T = 0) and full rank 4, but columns (2, 3) of H_X are identical -> pure d = 2, not 3!
    assert verify_certificate_math(cert_low)
    cert_low["parameters"]["d_target"] = 2
    assert not verify_certificate_math(cert_low)


def test_ququint_hermitian_grs_and_field_supports(schema_bundle):
    """Hermitian GRS over F_25 and compiled field_supports.cpp accept true codes and reject mutants."""
    from certbounds.cut_rank import _is_extended_vandermonde
    from certbounds.stabilizer import HermitianProjector

    f5 = FiniteField(5, 1, (0, 1))
    f25 = HermitianProjector(f5).ext_field

    def f25_pow(a: int, e: int) -> int:
        res = 1
        for _ in range(e):
            res = f25.mul(res, a)
        return res

    # Extended Hermitian GRS [[26, 16, 6]]_5 on P^1(F_25) = F_25 U {inf}, r = 5:
    # sum_{x in F_25} x^{a + 5b} = 0 for 0 <= a, b < 5 except (4, 4) where x^{24} = 1 -> sum = 24 = 4 (mod 5).
    # At inf: h_a(inf) = 1 if a == 4 else 0, contributing +1 to (4, 4) -> 4 + 1 = 0 (mod 5)!
    h_rows = []
    for a in range(5):
        row = [f25_pow(x, a) for x in range(25)] + [1 if a == 4 else 0]
        h_rows.append(row)
    assert _is_extended_vandermonde(h_rows, f25)

    cert = {
        "cert_schema_version": "1.2",
        "certificate_kind": KIND,
        "parameters": {"q": 5, "n": 26, "k": 16, "d_target": 6, "distance_mode": "pure"},
        "field_spec": default_field_spec(5),
        "stabilizer": {"linearity": "fq2_hermitian", "hermitian_fq2_generators": h_rows},
    }
    assert not validate_record_schema(cert, "certificate", "test", schema_bundle)
    assert not verify_certificate_math(cert)

    # Mutant 1: claiming d_target = 7 exceeds Singleton (2*(7-1) = 12 > 10) -> rejected.
    cert_bad_d = {**cert, "parameters": {**cert["parameters"], "d_target": 7}}
    assert verify_certificate_math(cert_bad_d)

    # Mutant 2: two infinity columns rejected by _is_extended_vandermonde.
    h_two_inf = [r[:-2] + [1 if a == 4 else 0, 1 if a == 4 else 0] for a, r in enumerate(h_rows)]
    assert not _is_extended_vandermonde(h_two_inf, f25)

    # Non-Vandermonde Hermitian code [[6, 0, 4]]_5 (r=3) exercises compiled field_supports.cpp over F_25.
    # Start from extended Hermitian GRS [[6, 0, 4]]_5 on P^1(F_5) and swap rows 1 and 2 so
    # monomial powers are out of order -> _is_extended_vandermonde is False -> field_supports.cpp verifies!
    h_n6 = [
        [1, 1, 1, 1, 1, 0],
        [0, 1, 2, 3, 4, 0],
        [0, 1, 4, 4, 1, 1],
    ]
    h_swapped = [h_n6[0], h_n6[2], h_n6[1]]
    assert not _is_extended_vandermonde(h_swapped, f25)
    cert_cpp = {
        "cert_schema_version": "1.2",
        "certificate_kind": KIND,
        "parameters": {"q": 5, "n": 6, "k": 0, "d_target": 4, "distance_mode": "pure"},
        "field_spec": default_field_spec(5),
        "stabilizer": {"linearity": "fq2_hermitian", "hermitian_fq2_generators": h_swapped},
    }
    assert not validate_record_schema(cert_cpp, "certificate", "test", schema_bundle)
    assert not verify_certificate_math(cert_cpp)

    # Low-distance non-Vandermonde Hermitian [[6, 2]]_5 with duplicate columns -> d=2 passes, d=3 fails!
    # Rows (1,1,1,1,1,0) and (0,0,0,0,0,?) -> use two disjoint weight-5 vectors on n=10? Better: n=6, r=2:
    # [[1,1,1,1,1,0], [1,1,0,0,3,0]] -> col 5 is zero -> d=1 (fails even d=2!)
    # [[1,1,1,1,1,0], [0,0,1,2,2,1]]? Check: row0.row0 = 5 = 0, row0.row1 = 1+2+2 = 5 = 0, row1.row1 = 1+4+4+1 = 10 = 0!
    # Columns 0 and 1 are both (1, 0)^T -> dependent 2-subset -> pure d = 2, NOT 3!
    h_dep = [[1, 1, 1, 1, 1, 0], [0, 0, 1, 2, 2, 1]]
    cert_dep = {
        "cert_schema_version": "1.2",
        "certificate_kind": KIND,
        "parameters": {"q": 5, "n": 6, "k": 2, "d_target": 3, "distance_mode": "pure"},
        "field_spec": default_field_spec(5),
        "stabilizer": {"linearity": "fq2_hermitian", "hermitian_fq2_generators": h_dep},
    }
    assert verify_certificate_math(cert_dep)
    cert_dep["parameters"]["d_target"] = 2
    assert not verify_certificate_math(cert_dep)


def test_ququint_seeds_and_lp_duals_reproduce_registry(repo_root):
    """Frozen ququint seeds and LP duals reproduce committed q=5 certificates and bounds."""
    from certbounds.lp_bounds import GENERAL_PROFILE, build_general_rows, rows_sha256, verify_farkas
    from certbounds.semantics import jcs_sha256

    seeds = json.loads((repo_root / "evidence" / "ququint" / "seeds.json").read_text(encoding="utf-8"))
    assert len(seeds) == 41
    for seed in seeds:
        n, k, d = seed["n"], seed["k"], seed["d"]
        cert = {
            "cert_schema_version": "1.2",
            "certificate_kind": KIND,
            "field_spec": default_field_spec(5),
            "parameters": {"q": 5, "n": n, "k": k, "d_target": d, "distance_mode": "pure"},
            "stabilizer": seed["stabilizer"],
        }
        digest = jcs_sha256(cert)
        key = digest.split(":")[1]
        disk_cert = json.loads((repo_root / "certificates" / "sha256" / key[:2] / f"{key}.cert.json").read_bytes())
        assert disk_cert == cert
        assert not verify_certificate_math(cert), f"Seed q5-n{n}-k{k} failed verify_certificate_math"
        cell = yaml.safe_load((repo_root / f"cells/q=05/n={n:04d}/k={k:04d}.yaml").read_bytes())
        candidates = [cell["certified"]["d_lower"]] + [
            h["bound"] for h in cell.get("history", []) if h.get("direction") == "lower"
        ]
        assert any(
            b["verification_id"] == digest and b["value"] == d
            for b in candidates
        ), f"Missing seed digest for q5-n{n}-k{k}"

    lp_duals = json.loads((repo_root / "evidence" / "ququint" / "lp_duals.json").read_text(encoding="utf-8"))
    assert len(lp_duals) == 12
    for v in lp_duals.values():
        n, k, dt, dup = v["n"], v["k"], v["d_target"], v["d_upper"]
        rows = build_general_rows(5, n, k, dt)
        assert verify_farkas(rows, v["y_eq"], v["y_ub"])[0]
        cert = {
            "cert_schema_version": "1.2",
            "certificate_kind": "lp_farkas_exact",
            "field_spec": default_field_spec(5),
            "parameters": {
                "q": 5,
                "n": n,
                "k": k,
                "distance_mode": "pure" if k == 0 else "degenerate",
                "d_target": dt,
            },
            "lp_farkas": {
                "encoding_profile": GENERAL_PROFILE,
                "rows_sha256": rows_sha256(rows),
                "y_eq": [str(x) for x in v["y_eq"]],
                "y_ub": [str(x) for x in v["y_ub"]],
            },
        }
        digest = jcs_sha256(cert)
        cell = yaml.safe_load((repo_root / f"cells/q=05/n={n:04d}/k={k:04d}.yaml").read_bytes())
        up = cell["certified"]["d_upper"]
        assert (up["value"], up["trust_level"], up["verification_id"]) == (dup, "L2", digest)


def test_higher_alphabet_cut_rank_edge_cases_and_mutants(schema_bundle):
    """Cover q=8 r>64, q=7/9 GF(49)/GF(81), cyclic fq_linear, rank guards, and asymmetric CSS mutants."""
    from certbounds.cut_rank import (
        _constacyclic_shift_exists,
        _cyclic_site_shift_exists,
        _is_extended_vandermonde,
    )
    from certbounds.stabilizer import HermitianProjector

    def make_field(q: int) -> FiniteField:
        spec = default_field_spec(q)
        return FiniteField(spec["p"], spec["m"], tuple(spec["modulus_poly"]))

    # 1. Rank-deficient inputs must never pass cyclic/constacyclic symmetry guards.
    f5 = make_field(5)
    assert not _constacyclic_shift_exists([[1, 0, 0, 0], [1, 0, 0, 0]], f5)
    assert not _cyclic_site_shift_exists([[1, 0, 0, 0], [1, 0, 0, 0]], 5, 2)

    # 2. _is_extended_vandermonde edge cases.
    assert not _is_extended_vandermonde([[1, 0, 1]], f5)
    assert not _is_extended_vandermonde([[1, 2, 1], [1, 2, 2]], f5)
    assert not _is_extended_vandermonde([[1, 1, 1, 0], [0, 1, 2, 1], [0, 1, 4, 1]], f5)

    # 3. Asymmetric css_fq_linear: one half is Vandermonde (d=3) while the other has duplicate columns (d=2).
    hx_mds = [[1, 1, 1, 1, 1], [0, 1, 2, 3, 4]]
    hz_dup = [[1, 1, 1, 1, 1], [0, 1, 4, 4, 1]]
    assert _is_extended_vandermonde(hx_mds, f5)
    assert not _is_extended_vandermonde(hz_dup, f5)
    for left, right in ((hx_mds, hz_dup), (hz_dup, hx_mds)):
        gens = [{"x": r, "z": [0] * 5} for r in left] + [{"x": [0] * 5, "z": r} for r in right]
        cert_asym = {
            "cert_schema_version": "1.2",
            "certificate_kind": KIND,
            "parameters": {"q": 5, "n": 5, "k": 1, "d_target": 3, "distance_mode": "pure"},
            "field_spec": default_field_spec(5),
            "stabilizer": {"linearity": "css_fq_linear", "generators": gens},
        }
        assert verify_certificate_math(cert_asym)
        cert_asym["parameters"]["d_target"] = 2
        assert not verify_certificate_math(cert_asym)

    # 4. q = 5 cyclic fq_linear [[5, 1, 3]]_5 exercises _cyclic_site_shift_exists with width = 2.
    cyc_q5_rows = [
        {"x": [1, 0, 0, 1, 0], "z": [0, 1, 1, 0, 0]},
        {"x": [0, 1, 0, 0, 1], "z": [0, 0, 1, 1, 0]},
        {"x": [1, 0, 1, 0, 0], "z": [0, 0, 0, 1, 1]},
        {"x": [0, 1, 0, 1, 0], "z": [1, 0, 0, 0, 1]},
    ]
    cert_q5_cyc = {
        "cert_schema_version": "1.2",
        "certificate_kind": KIND,
        "parameters": {"q": 5, "n": 5, "k": 1, "d_target": 3, "distance_mode": "pure"},
        "field_spec": default_field_spec(5),
        "stabilizer": {"linearity": "fq_linear", "generators": cyc_q5_rows},
    }
    assert not validate_record_schema(cert_q5_cyc, "certificate", "test", schema_bundle)
    assert not verify_certificate_math(cert_q5_cyc)
    cert_q5_cyc_bad = {**cert_q5_cyc, "parameters": {**cert_q5_cyc["parameters"], "d_target": 4}}
    assert verify_certificate_math(cert_q5_cyc_bad)

    # 5. q = 8 (m = 3) fq_linear C_22 graph state [[22, 0, 3]]_8 has r = 66 > 64 rows over GF(2).
    n_q8 = 22
    gens_q8 = []
    for i in range(n_q8):
        x_row = [1 if j == i else 0 for j in range(n_q8)]
        z_row = [1 if j in ((i - 1) % n_q8, (i + 1) % n_q8) else 0 for j in range(n_q8)]
        gens_q8.append({"x": x_row, "z": z_row})
    cert_q8 = {
        "cert_schema_version": "1.2",
        "certificate_kind": KIND,
        "parameters": {"q": 8, "n": n_q8, "k": 0, "d_target": 3, "distance_mode": "pure"},
        "field_spec": default_field_spec(8),
        "stabilizer": {"linearity": "fq_linear", "generators": gens_q8},
    }
    assert not validate_record_schema(cert_q8, "certificate", "test", schema_bundle)
    assert not verify_certificate_math(cert_q8)
    cert_q8_bad = {**cert_q8, "parameters": {**cert_q8["parameters"], "d_target": 4}}
    assert verify_certificate_math(cert_q8_bad)

    # 6. q = 7 (GF(49)) and q = 9 (GF(81)) Hermitian GRS and non-Vandermonde field_supports.cpp replay.
    for q in (7, 9):
        base_f = make_field(q)
        ext_f = HermitianProjector(base_f).ext_field

        def ext_pow(a: int, e: int, fld: FiniteField = ext_f) -> int:
            res = 1
            for _ in range(e):
                res = fld.mul(res, a)
            return res

        # Base subfield elements satisfy x^q == x inside GF(q^2).
        sub_pts = [x for x in range(ext_f.q) if ext_pow(x, q) == x]
        assert len(sub_pts) == q
        h_grs = [[ext_pow(x, a) for x in sub_pts] for a in range(3)]
        assert _is_extended_vandermonde(h_grs, ext_f)
        h_swapped = [h_grs[0], h_grs[2], h_grs[1]]
        assert not _is_extended_vandermonde(h_swapped, ext_f)
        for rows in (h_grs, h_swapped):
            cert_hq = {
                "cert_schema_version": "1.2",
                "certificate_kind": KIND,
                "parameters": {"q": q, "n": q, "k": q - 6, "d_target": 4, "distance_mode": "pure"},
                "field_spec": default_field_spec(q),
                "stabilizer": {"linearity": "fq2_hermitian", "hermitian_fq2_generators": rows},
            }
            assert not validate_record_schema(cert_hq, "certificate", "test", schema_bundle)
            assert not verify_certificate_math(cert_hq)
            cert_hq_bad = {**cert_hq, "parameters": {**cert_hq["parameters"], "d_target": 5}}
            assert verify_certificate_math(cert_hq_bad)


def test_higher_q_seeds_reproduce_registry(repo_root):
    """Frozen q in {7, 8, 9} seeds reproduce committed certificates, math verification, and cell bounds."""
    from certbounds.semantics import jcs_sha256

    seeds = json.loads((repo_root / "evidence" / "higher-q" / "seeds.json").read_text(encoding="utf-8"))
    assert len(seeds) == 111
    counts = {7: 0, 8: 0, 9: 0}
    for seed in seeds:
        q, n, k, d = seed["q"], seed["n"], seed["k"], seed["d"]
        counts[q] += 1
        cert = {
            "cert_schema_version": "1.2",
            "certificate_kind": KIND,
            "field_spec": default_field_spec(q),
            "parameters": {"q": q, "n": n, "k": k, "d_target": d, "distance_mode": "pure"},
            "stabilizer": seed["stabilizer"],
        }
        digest = jcs_sha256(cert)
        key = digest.split(":")[1]
        disk_cert = json.loads((repo_root / "certificates" / "sha256" / key[:2] / f"{key}.cert.json").read_bytes())
        assert disk_cert == cert
        assert not verify_certificate_math(cert), f"Seed q{q}-n{n}-k{k} failed verify_certificate_math"
        cell = yaml.safe_load((repo_root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml").read_bytes())
        candidates = [cell["certified"]["d_lower"]] + [
            h["bound"] for h in cell.get("history", []) if h.get("direction") == "lower"
        ]
        assert any(
            b["verification_id"] == digest and b["value"] == d
            for b in candidates
        ), f"Missing seed digest for q{q}-n{n}-k{k}"
    assert counts == {7: 38, 8: 37, 9: 36}


def test_compiled_field_supports_cleanup_on_error_and_pid_guard(monkeypatch, tmp_path):
    """Compile failure removes the temp dir and atexit cleanup is restricted to the owner PID."""
    import atexit
    import os
    import subprocess
    from certbounds import cut_rank

    created: list[Path] = []
    registered: list = []

    def fake_mkdtemp(prefix: str = "") -> str:
        d = tmp_path / f"{prefix}{len(created)}"
        d.mkdir()
        created.append(d)
        return str(d)

    monkeypatch.setattr(cut_rank.tempfile, "mkdtemp", fake_mkdtemp)
    monkeypatch.setattr(atexit, "register", registered.append)

    # 1. Compile error cleans up tmpdir and registers nothing.
    cut_rank._compiled_field_supports_binary.cache_clear()
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda *a, **kw: (_ for _ in ()).throw(subprocess.CalledProcessError(1, "c++")),
    )
    with pytest.raises(subprocess.CalledProcessError):
        cut_rank._compiled_field_supports_binary()
    assert len(created) == 1 and not created[0].exists()
    assert registered == []

    # 2. Successful compile registers PID-guarded cleanup that skips deletion in a child PID.
    cut_rank._compiled_field_supports_binary.cache_clear()
    monkeypatch.setattr(subprocess, "run", lambda *a, **kw: None)
    binary = cut_rank._compiled_field_supports_binary()
    assert len(created) == 2 and created[1].exists() and binary.parent == created[1]
    assert len(registered) == 1
    real_pid = os.getpid()
    monkeypatch.setattr(os, "getpid", lambda: real_pid + 1)
    registered[0]()
    assert created[1].exists()
    monkeypatch.setattr(os, "getpid", lambda: real_pid)
    registered[0]()
    assert not created[1].exists()
    cut_rank._compiled_field_supports_binary.cache_clear()





