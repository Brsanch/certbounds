"""Replay scope and fail-closed support checks for the additional tableaux."""

from collections import Counter
import json
from types import SimpleNamespace

import pytest
import yaml

from certbounds import cut_rank
from certbounds.semantics import jcs_sha256


@pytest.mark.parametrize("width", (2, 4))
def test_packed_binary_backtracking_and_last_pair(width):
    # Binary expansion of four points of the GF(4) projective line.
    # Use a direct sum of two copies for four bits per site.
    cols = []
    for pair in [(1, 2), (4, 8), (5, 10), (9, 14)]:
        for shift in range(0, 2 * width, 4):
            cols.extend(v << shift for v in pair)
    rows = [[v >> i & 1 for v in cols] for i in range(2 * width)]
    for duplicate in [False, True]:
        if duplicate:
            for row in rows:
                row[-width:] = row[-2*width:-width]
        packed = tuple("".join(map(str, row)) for row in rows)
        expected = (2, 3) if duplicate else None
        assert cut_rank._binary_failure(rows, 4, width, 2) == expected
        result = cut_rank._binary_support_failure(4, 2, width, packed)
        if duplicate:
            assert "dependent" in result
        else:
            assert result is None


def test_top_row_and_bad_input():
    # The last column of each block needs bit 59. Truncation to 32 bits fails.
    rows = tuple("".join(str(int(i == j)) for j in (0, 1, 2, 59)) * 30 for i in range(60))
    check = cut_rank._binary_support_failure
    assert check(30, 1, 4, rows) is None
    assert "dependent" in check(30, 1, 4, rows[:-1])
    assert "incomplete" in check(30, 1, 4, (*rows[:-1], rows[-1][:-1] + "2"))
    assert "incomplete" in check(30, 1, 4, (*rows, rows[-1]))


def test_compiler_and_incomplete_output_fail_closed(monkeypatch):
    check = cut_rank._binary_support_failure.__wrapped__

    def missing(*args, **kwargs):
        raise FileNotFoundError("no compiler")

    monkeypatch.setattr(cut_rank.subprocess, "run", missing)
    assert "unavailable" in check(4, 2, 4, ())
    for status, text in [(0, "5"), (2, "6"), (0, "6 extra")]:
        result = SimpleNamespace(returncode=status, stdout=text)
        monkeypatch.setattr(cut_rank.subprocess, "run", lambda *a, **kw: result)
        assert "incomplete" in check(4, 2, 4, ())


def test_source_rows_and_certificates_agree(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_additional_rows import seeds
    from scripts.certify_cut_ranks import certificate

    cells = set()
    for seed, label in seeds():
        q, n, k, d, _ = seed
        cert = certificate(*seed)
        key = jcs_sha256(cert)
        digest = key.removeprefix("sha256:")
        data = repo_root / f"certificates/sha256/{digest[:2]}/{digest}.cert.json"
        assert json.loads(data.read_bytes()) == cert
        cell = yaml.safe_load((repo_root / f"cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml").read_bytes())
        bound = cell["certified"]["d_lower"]
        assert bound["scope"]["proves"].startswith(label)
        assert bound["scope"]["distance_mode"] == "pure"
        assert bound["scope"]["code_family"] == "fq_linear_stabilizer"
        assert bound["certificate"]["artifact_id"] == bound["verification_id"] == key
        assert bound["value"] == d and bound["trust_level"] == "L2"
        assert d == next(r["bound"]["value"] for r in reversed(cell["history"])
                         if r["direction"] == "lower") + 1
        assert (q, n, k) not in cells
        cells.add((q, n, k))
    assert Counter(q for q, n, k in cells) == {2: 4, 3: 11, 4: 14}


@pytest.mark.parametrize("n,k,d,rule,parent", [
    (23, 3, 8, "shortening", "q3-n24-k2"),
    (25, 2, 9, "subcode", "q3-n25-k3"),
    (26, 3, 9, "lengthening", "q3-n25-k3"),
])
def test_ternary_descendants(repo_root, n, k, d, rule, parent):
    cell = yaml.safe_load((repo_root / f"cells/q=03/n={n:04d}/k={k:04d}.yaml").read_bytes())
    bound = cell["certified"]["d_lower"]
    assert bound["value"] == d
    assert bound["scope"]["distance_mode"] == "degenerate"
    assert bound["certificate"]["propagation"] == dict(rule=rule, direction="lower", parent_cell_id=parent)
