"""Finite replays for the elliptic puncture theorem and paired-site obstruction."""

from math import gcd
import subprocess

import pytest


@pytest.mark.parametrize("q", [2, 3, 4, 5, 7, 8])
def test_every_divisor_class(repo_root, monkeypatch, q):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.check_elliptic_punctures import check

    m = q+1
    expected = {}
    for x in range(m):
        for y in range(m):
            r = m // gcd(x, y, m)
            expected[r] = expected.get(r, 0) + 1
    assert check(q) == expected


def test_binary_maps(repo_root, tmp_path):
    source = repo_root / "scripts/check_paired_evaluations.cpp"
    executable = tmp_path / "paired"
    subprocess.run(["c++", "-std=c++17", "-O3", str(source), "-o", str(executable)], check=True)
    result = subprocess.run([str(executable)], check=True, capture_output=True, text=True)
    assert result.stdout.splitlines() == ["9810 300 70", "2610 1170 210"]


def test_positive_defect_classes(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.check_elliptic_defect import MODELS, check

    # Length followed by support size -> number of divisor classes.
    assert [check(*model) for model in MODELS] == [
        (24, {}), (31, {}), (35, {26: 35}), (34, {32: 17}), (33, {24: 11}),
        (32, {20: 8}), (30, {24: 5}), (27, {18: 3}), (24, {24: 2}), (18, {18: 1}),
    ]


@pytest.mark.parametrize("q,curves,pairs", [(3, 7, 39), (5, 16, 152), (7, 20, 332), (9, 28, 641)])
def test_positive_defect_counts(q, curves, pairs, repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.check_elliptic_counts import census

    counts = census(q)
    assert sum(counts.values()) == curves
    assert sum(((q+1)**2//d-1)*v for d, v in counts.items()) == pairs
