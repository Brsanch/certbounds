"""Replay the binary-only proofs and reject partial or over-scoped use."""

from copy import deepcopy
import json

import pytest
import yaml

from certbounds import binary_lp, refined_lp
from certbounds.lrat import verify_certificate_math
from certbounds.semantics import jcs_sha256, validate_cell_semantics


def load(repo_root, n, k):
    path = repo_root / "cells" / "q=02" / f"n={n:04d}" / f"k={k:04d}.yaml"
    cell = yaml.safe_load(path.read_bytes())
    bound = cell["certified"]["d_upper"]
    key = bound["certificate"]["artifact_id"].split(":")[1]
    cert = json.loads((repo_root / "certificates" / "sha256" / key[:2] / (key + ".cert.json")).read_bytes())
    return path, cell, cert


@pytest.mark.parametrize("n,k,d", [(13, 0, 6), (17, 6, 5), (18, 12, 3), (19, 8, 5),
                                   (19, 13, 3), (22, 14, 4), (25, 0, 10),
                                   (14, 3, 5), (15, 4, 5), (15, 7, 4), (16, 8, 4)])
def test_every_case_essential(repo_root, n, k, d):
    _, cell, cert = load(repo_root, n, k)
    bound = cell["certified"]["d_upper"]
    assert bound["value"] == d - 1
    assert bound["verification_id"] == jcs_sha256(cert)
    assert bound["scope"]["code_family"] == "additive_stabilizer"
    assert any(h["direction"] == "upper" and h["bound"]["value"] == d for h in cell["history"])
    assert not verify_certificate_math(cert)
    refined_sizes = {(14, 3): 8, (15, 4): 6, (15, 7): 3, (16, 8): 6}
    implementation = refined_lp if (n, k) in refined_sizes else binary_lp
    assert cert["lp_farkas"]["encoding_profile"] == implementation.PROFILE
    cases = implementation.build_cases(n, k, d)
    assert len(cases) == refined_sizes.get((n, k), 2 if k == 0 else 4)
    e = u = 0
    for case in cases:
        mutant = deepcopy(cert)
        proof = mutant["lp_farkas"]
        a, b = len(case.eq_rows), len(case.ub_rows)
        proof["y_eq"][e:e+a] = ["0"] * a
        proof["y_ub"][u:u+b] = ["0"] * b
        assert verify_certificate_math(mutant)
        e, u = e+a, u+b
    for name in ("y_eq", "y_ub"):
        for extra in ([], ["0", "0"]):
            mutant = deepcopy(cert)
            mutant["lp_farkas"][name][-1:] = extra
            assert verify_certificate_math(mutant)


def test_binary_profile_is_bound_to_parameters_and_scope(repo_root, schema_bundle):
    path, cell, cert = load(repo_root, 18, 12)
    for key, value in (("q", 3), ("q", True), ("n", 19), ("k", 11),
                       ("d_target", 4), ("distance_mode", "pure")):
        mutant = deepcopy(cert)
        mutant["parameters"][key] = value
        assert verify_certificate_math(mutant)
    cert["lp_farkas"]["rows_sha256"] = "sha256:" + "0" * 64
    assert any(e.code == "lp_rows_hash_mismatch" for e in verify_certificate_math(cert))
    cell["certified"]["d_upper"]["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root / "certificates"],
                                     repo_root=repo_root)
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)


@pytest.mark.parametrize("n,k,d,weights", [
    (5, 1, 3, {0: 1, 4: 15}),          # perfect five-qubit code
    (6, 0, 4, {0: 1, 4: 45, 6: 18}),   # self-dual hexacode
    (6, 1, 3, {0: 1, 1: 1, 4: 15, 5: 15}),  # five-qubit code with an ancilla
])
def test_known_enumerators_survive_exactly_one_case(n, k, d, weights):
    def evaluate(row):
        return sum(row[i] * v for i, v in weights.items())

    def satisfies(lp):
        return (all(evaluate(row) == b for row, b in zip(lp.eq_rows, lp.eq_rhs, strict=True))
                and all(evaluate(row) <= b for row, b in zip(lp.ub_rows, lp.ub_rhs, strict=True)))

    assert sum(map(satisfies, binary_lp.build_cases(n, k, d))) == 1


def test_refined_profile_and_congruences_fail_closed(repo_root, schema_bundle, monkeypatch):
    path, cell, cert = load(repo_root, 14, 3)
    cell["certified"]["d_upper"]["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root / "certificates"],
                                     repo_root=repo_root)
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)
    for key, value in (("k", 4), ("q", 4), ("d_target", 4), ("distance_mode", "pure")):
        mutant = deepcopy(cert)
        mutant["parameters"][key] = value
        assert verify_certificate_math(mutant)
    mutant = deepcopy(cert)
    mutant["lp_farkas"]["encoding_profile"] = binary_lp.PROFILE
    assert verify_certificate_math(mutant)
    key = (14, 3, 5)
    coeff = refined_lp.CONGRUENCES[key]
    for i in (0, -1):
        changed = list(coeff)
        changed[i] += 1
        monkeypatch.setitem(refined_lp.CONGRUENCES, key, changed)
        assert verify_certificate_math(cert)


def test_projection_fibers_and_duals(repo_root, schema_bundle):
    from certbounds import projection_lp

    assert len(list(projection_lp._frames())) == 72
    assert projection_lp._check_three_sites() == (1, 1, 1)
    for k, d in ((3, 5), (5, 4)):
        path = repo_root / "cells/q=03/n=0011" / f"k={k:04d}.yaml"
        cell = yaml.safe_load(path.read_bytes())
        bound = cell["certified"]["d_upper"]
        assert bound["value"] == d-1
        key = bound["verification_id"].split(":")[1]
        cert = json.loads((repo_root / "certificates" / "sha256" / key[:2] / (key + ".cert.json")).read_bytes())
        assert not verify_certificate_math(cert)
        assert any(e["direction"] == "upper" and e["bound"]["trust_level"] == "L3"
                   and e["bound"]["value"] == d for e in cell["history"])
        cases = projection_lp.build_cases(11, k, d)
        assert len(cases) == (1 if k == 3 else 2)
        offset = 0
        for case in cases:
            mutant = deepcopy(cert)
            end = offset + len(case.eq_rows)
            mutant["lp_farkas"]["y_eq"][offset:end] = ["0"]*(end-offset)
            assert verify_certificate_math(mutant)
            offset = end
        bound["scope"]["code_family"] = "general_quantum"
        errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root / "certificates"],
                                         repo_root=repo_root)
        assert any(e.code == "nonexistence_family_mismatch" for e in errors)
        for field, value in (("q", 2), ("k", 2), ("n", 10), ("distance_mode", "pure")):
            mutant = deepcopy(cert)
            mutant["parameters"][field] = value
            assert verify_certificate_math(mutant)


def test_section_counts_and_mandatory_duals(repo_root, schema_bundle):
    from certbounds import sections

    assert sections.check_sections() == ((6, 123, 154), (3985, 360, 0))
    path, cell, cert = load(repo_root, 13, 5)
    assert cell["certified"]["d_upper"]["value"] == 3
    assert not verify_certificate_math(cert)
    cases = sections.build_cases(13, 5, 4)
    assert len(cases) == 7
    e = u = 0
    for case in cases:
        mutant = deepcopy(cert)
        a, b = len(case.eq_rows), len(case.ub_rows)
        mutant["lp_farkas"]["y_eq"][e:e+a] = ["0"]*a
        mutant["lp_farkas"]["y_ub"][u:u+b] = ["0"]*b
        assert verify_certificate_math(mutant)
        e, u = e+a, u+b
    cell["certified"]["d_upper"]["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root / "certificates"],
                                     repo_root=repo_root)
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)
    cert["parameters"]["k"] = 4
    assert verify_certificate_math(cert)
