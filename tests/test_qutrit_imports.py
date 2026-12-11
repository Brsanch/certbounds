"""Replay the qutrit imports, their minimum logicals and two shortened children."""

import json

import yaml

from certbounds.cut_rank import verify_cut_rank
from certbounds.semantics import jcs_sha256
from certbounds.stabilizer import rref_fp


def test_imported_qutrit_certificates_and_shortening(repo_root, monkeypatch):
    monkeypatch.syspath_prepend(str(repo_root))
    from scripts.certify_cut_ranks import certificate
    from scripts.certify_qutrit_imports import witnesses

    logicals = {
        (13, 1): ("2211000010000", "2020100000000"),
        (18, 10): ("212000010000000000", "201000000000000000"),
        (19, 9): ("0212000010000000000", "2201000000000000000"),
        (20, 10): ("21020000000000010000", "12210000000000000000"),
        (19, 11): ("1020000000000010000", "2210000000000000000"),
    }

    def check(proof):
        params = proof["parameters"]
        n, k, d = params["n"], params["k"], params["d_target"]
        bounds = yaml.safe_load((repo_root / f"cells/q=03/n={n:04d}/k={k:04d}.yaml").read_bytes())["certified"]
        lower, upper = bounds["d_lower"], bounds["d_upper"]
        assert lower["value"] == upper["value"] == d
        assert lower["trust_level"] == upper["trust_level"] == "L2"
        assert upper["certificate"]["certificate_kind"] == "lp_farkas_exact"
        assert not verify_cut_rank(proof, f"q3-n{n}-k{k}")
        rows = [g["x"] + g["z"] for g in proof["stabilizer"]["generators"]]
        x, z = (list(map(int, digits)) for digits in logicals.pop((n, k)))
        assert len(x) == len(z) == n
        assert sum(bool(a or b) for a, b in zip(x, z)) == d
        assert all(sum(x[i]*r[n+i] - z[i]*r[i] for i in range(n)) % 3 == 0 for r in rows)
        assert len(rref_fp(rows + [x + z], 3)[1]) == n-k+1
        return lower

    by_params = {}
    for seed, label, credit in witnesses():
        proof = certificate(*seed)
        lower = check(proof)
        assert lower["scope"]["proves"].startswith(label + ".")
        assert lower["credits"].get("construction") == ([credit] if credit else None)
        assert lower["credits"]["verification"] == [{"name": "Codex", "role": "agent"}]
        assert jcs_sha256(proof) == lower["verification_id"] == lower["certificate"]["artifact_id"]
        key = lower["verification_id"].split(":")[1]
        artifact = repo_root / "certificates" / "sha256" / key[:2] / f"{key}.cert.json"
        assert json.loads(artifact.read_bytes()) == proof
        by_params[seed[1:3]] = [r["x"] + r["z"] for r in seed[4]["generators"]]
    assert not logicals

    # Independently lift the child rows by inserting a zero pair. The parent
    # projects onto both site coordinates, so its kernel has dimension eight.
    for n, k in ((19, 9), (20, 10)):
        parent = by_params[n, k]
        assert len(rref_fp([[r[0], r[n]] for r in parent], 3)[1]) == 2
        lifts = [[0] + r[:n-1] + [0] + r[n-1:] for r in by_params[n-1, k+1]]
        assert len(rref_fp(lifts, 3)[1]) == 8
        assert len(rref_fp(parent + lifts, 3)[1]) == 10
