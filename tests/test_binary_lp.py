"""Replay the binary-only proofs and reject partial or over-scoped use."""

from copy import deepcopy
import json

import pytest
import yaml

from certbounds import binary_lp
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
                                   (19, 13, 3), (22, 14, 4), (25, 0, 10)])
def test_every_case_essential(repo_root, n, k, d):
    _, cell, cert = load(repo_root, n, k)
    bound = cell["certified"]["d_upper"]
    assert bound["value"] == d - 1
    assert bound["verification_id"] == jcs_sha256(cert)
    assert bound["scope"]["code_family"] == "additive_stabilizer"
    assert any(h["direction"] == "upper" and h["bound"]["value"] == d for h in cell["history"])
    assert not verify_certificate_math(cert)
    cases = binary_lp.build_cases(n, k, d)
    assert len(cases) == (2 if k == 0 else 4)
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
