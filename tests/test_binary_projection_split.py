"""Replay the three binary (23,9) branches and check the character rows."""

from collections import Counter
from copy import deepcopy
from functools import cache
from itertools import product
import json

import pytest
import yaml

from certbounds import binary_projection_split as split
from certbounds.lrat import verify_certificate_math
from certbounds.semantics import jcs_sha256, validate_cell_semantics


def test_all_forced_weights(monkeypatch):
    assert split.forced_weights(23, 9, 6) == (1, 4, 5)
    rows = split._PARITY_ROWS
    for e in (0, 1):
        bad = list(rows)
        bad[e] = (bad[e][0] + 1, *bad[e][1:])
        monkeypatch.setattr(split, "_PARITY_ROWS", bad)
        with pytest.raises(ValueError, match="parity identity"):
            split.build_cases(23, 9, 6)


@cache
def _inside(word):
    # I, Z, X, Y correspond to 0, 1, 2, 3. Distinct nonzero Paulis anticommute.
    counts = Counter()
    for t in product(range(4), repeat=len(word)):
        sign = (-1)**sum(bool(u and v and u != v) for u, v in zip(word, t, strict=True))
        counts[t.count(1), t.count(2) + t.count(3)] += sign
    return counts


@cache
def _outside(length, weight):
    # Multiply one site at a time, independently of the Krawtchouk table.
    poly = [1] + [0] * 5
    for factor in [-1] * weight + [3] * (length - weight):
        for i in range(5, 0, -1):
            poly[i] += factor * poly[i - 1]
    return poly


def test_all_character_rows():
    for w, width, case in zip((1, 4, 5), (23, 120, 114), split.build_cases(23, 9, 6), strict=True):
        outputs = [(i, j, ell) for i, j, ell in product(range(6), repeat=3)
                   if i + j + ell <= 5 and j + ell <= w]
        assert case.width == width
        assert case.eq_names == ["identity_pair"] + [f"B_{i}_{j}_{ell}" for i, j, ell in outputs]
        assert case.ub_names == [f"C_{i}_{j}_{ell}" for i, j, ell in outputs]
        assert case.eq_rows[0] == [1] + [0] * (width - 1)
        assert case.eq_rhs == [1] + [0] * len(outputs)
        assert case.ub_rhs == [0] * len(outputs)
        # Check both members of each pair, including coincident types.
        pairs = [(a, b, c) for a, c, b in product(range(24 - w), range(w + 1), range(w + 1))
                 if c % 2 == 0 and b <= w - c - b]
        assert len(pairs) == width
        for col, (a, b, c) in enumerate(pairs):
            s = (1,) * b + (2,) * c + (0,) * (w - b - c)
            mate = tuple(u ^ 1 for u in s)
            for r, (i, j, ell) in enumerate(outputs):
                normalizer = shadow = 0
                for word in (s, mate):
                    f = _outside(23 - w, a)[i] * _inside(word)[j, ell]
                    matches = (a, word.count(1), word.count(2) + word.count(3)) == (i, j, ell)
                    normalizer += (1 << 14) * matches - f
                    shadow -= (-1)**(a + w - word.count(0)) * f
                assert case.eq_rows[1 + r][col] == normalizer
                assert case.ub_rows[r][col] == shadow


@pytest.fixture
def certificate(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_binary_projection_split import certificate

    return certificate()


def test_artifact_and_scope(repo_root, schema_bundle, certificate):
    path = repo_root / "cells/q=02/n=0023/k=0009.yaml"
    cell = yaml.safe_load(path.read_bytes())
    bound = cell["certified"]["d_upper"]
    digest = jcs_sha256(certificate)
    assert bound["verification_id"] == bound["certificate"]["artifact_id"] == digest
    key = digest.removeprefix("sha256:")
    file = repo_root / f"certificates/sha256/{key[:2]}/{key}.cert.json"
    assert file.read_bytes() == (json.dumps(certificate, indent=2) + "\n").encode()
    assert bound["value"] == cell["certified"]["d_lower"]["value"] == 5
    assert bound["scope"]["code_family"] == "additive_stabilizer"
    assert bound["scope"]["distance_mode"] == "degenerate"
    assert not verify_certificate_math(certificate)
    bound["scope"]["code_family"] = "general_quantum"
    errors = validate_cell_semantics(cell, str(path), schema_bundle, [repo_root / "certificates"],
                                     repo_root=repo_root)
    assert any(e.code == "nonexistence_family_mismatch" for e in errors)


def test_reject_wrong_envelope(certificate):
    for name, value in (("q", 3), ("n", 22), ("k", 8), ("d_target", 5), ("d_target", 6.0),
                        ("distance_mode", "pure")):
        mutant = deepcopy(certificate)
        mutant["parameters"][name] = value
        assert verify_certificate_math(mutant)
    certificate["lp_farkas"]["rows_sha256"] = "sha256:" + "0" * 64
    assert any(e.code == "lp_rows_hash_mismatch" for e in verify_certificate_math(certificate))


def test_every_dual_required(certificate):
    offset = 0
    for rows, origin in zip(split.build_cases(23, 9, 6), (1294368768, 1219543449600, 38502400), strict=True):
        mutant = deepcopy(certificate)
        eq = mutant["lp_farkas"]["y_eq"]
        assert eq[offset] == str(-origin)
        eq[offset] = "0"  # No strictly negative RHS in this case.
        assert verify_certificate_math(mutant)
        offset += len(rows.eq_rows)
    for key in ("y_eq", "y_ub"):
        for replacement in ([], ["0", "0"]):
            mutant = deepcopy(certificate)
            mutant["lp_farkas"][key][-1:] = replacement
            assert verify_certificate_math(mutant)
    certificate["lp_farkas"]["y_ub"][0] = "-1"
    assert verify_certificate_math(certificate)
