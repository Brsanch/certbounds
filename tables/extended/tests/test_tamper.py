#!/usr/bin/env python3
"""Comprehensive tamper-resistance and unit test suite for the minimal public bundle.

Pure Python 3 stdlib only. Uses temporary directories so the real bundle is never modified.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

TESTS_DIR = Path(__file__).resolve().parent
BUNDLE_ROOT = TESTS_DIR.parent
sys.path.insert(0, str(BUNDLE_ROOT))
import verify as v  # noqa: E402

CHECKER_BIN: str = ""
REAL_BUNDLE_DIR: Path = BUNDLE_ROOT
_REAL_LOWERS_CACHE: dict[tuple[int, int, int, int, bool], dict] | None = None
_REAL_LOWERS_BY_SPEC = {
    "w-0002": (2, 8, 0, 4, True),
    "w-0003": (2, 8, 3, 3, True),
    "w-0007": (2, 13, 1, 5, True),
    "w-0115": (3, 11, 1, 4, True),
    "w-0246": (4, 14, 3, 6, False),
    "w-0385": (5, 15, 7, 5, True),
    "w-0732": (9, 17, 5, 7, True),
    "w-0735": (9, 21, 5, 8, True),
    "w-1419": (32, 14, 0, 8, True),
}


def _get_real_lower(wid: str) -> dict | None:
    global _REAL_LOWERS_CACHE
    if _REAL_LOWERS_CACHE is None:
        lp = REAL_BUNDLE_DIR / "data" / "lower_witnesses.jsonl"
        _REAL_LOWERS_CACHE = {}
        if lp.is_file():
            target_specs = set(_REAL_LOWERS_BY_SPEC.values())
            with lp.open("r", encoding="utf-8") as f:
                for line in f:
                    if not line.strip():
                        continue
                    rec = json.loads(line)
                    spec = (rec["q"], rec["n"], rec["k"], rec["d"], bool(rec["pure"]))
                    if spec in target_specs:
                        _REAL_LOWERS_CACHE[spec] = rec
                        if len(_REAL_LOWERS_CACHE) == len(target_specs):
                            break
    spec = _REAL_LOWERS_BY_SPEC.get(wid)
    if spec is None:
        return None
    rec = _REAL_LOWERS_CACHE.get(spec)
    return copy.deepcopy(rec) if rec is not None else None


def _css_713_block() -> dict:
    """Canonical [[7, 1, 3]]_2 CSS code in block form H = [H_X | H_Z]."""
    h = [
        [1, 0, 1, 0, 1, 0, 1],
        [0, 1, 1, 0, 0, 1, 1],
        [0, 0, 0, 1, 1, 1, 1],
    ]
    z = [0] * 7
    hx = [list(r) for r in h] + [list(z) for _ in range(3)]
    hz = [list(z) for _ in range(3)] + [list(r) for r in h]
    return {
        "id": "w-0001", "q": 2, "p": 2, "m": 1, "n": 7, "k": 1, "d": 3, "pure": True,
        "H_X": hx, "H_Z": hz,
    }


def _five_qubit_513_block() -> dict:
    """Canonical [[5, 1, 3]]_2 perfect code in block form."""
    hx = [
        [1, 0, 0, 1, 0],
        [0, 1, 0, 0, 1],
        [1, 0, 1, 0, 0],
        [0, 1, 0, 1, 0],
    ]
    hz = [
        [0, 1, 1, 0, 0],
        [0, 0, 1, 1, 0],
        [0, 0, 0, 1, 1],
        [1, 0, 0, 0, 1],
    ]
    return {
        "id": "w-0001", "q": 2, "p": 2, "m": 1, "n": 5, "k": 1, "d": 3, "pure": True,
        "H_X": hx, "H_Z": hz,
    }


def _degenerate_613_block() -> dict:
    """Genuinely degenerate [[6, 1, 3]]_2 code (weight-1 stabilizer Z_0, distance 3)."""
    base = _five_qubit_513_block()
    hx = [[0] + r for r in base["H_X"]] + [[0] * 6]
    hz = [[0] + r for r in base["H_Z"]] + [[1, 0, 0, 0, 0, 0]]
    return {
        "id": "w-0001", "q": 2, "p": 2, "m": 1, "n": 6, "k": 1, "d": 3, "pure": False,
        "H_X": hx, "H_Z": hz,
    }


def _selfdual_604_block() -> dict:
    """Canonical [[6, 0, 4]]_2 wheel graph state in block form."""
    adj = [
        [0, 1, 1, 1, 1, 1],
        [1, 0, 1, 0, 0, 1],
        [1, 1, 0, 1, 0, 0],
        [1, 0, 1, 0, 1, 0],
        [1, 0, 0, 1, 0, 1],
        [1, 1, 0, 0, 1, 0],
    ]
    ghx = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    return {
        "id": "w-0001", "q": 2, "p": 2, "m": 1, "n": 6, "k": 0, "d": 4, "pure": True,
        "H_X": ghx, "H_Z": adj,
    }


def _q4_pure_202_block() -> dict:
    """Composite-q (q=4, p=2, m=2) [[2, 0, 2]]_4 graph state."""
    hx = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    hz = [
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
    ]
    return {
        "id": "w-0001", "q": 4, "p": 2, "m": 2, "n": 2, "k": 0, "d": 2, "pure": True,
        "H_X": hx, "H_Z": hz,
    }


def _lengthen_with_ancilla_z(rec: dict) -> dict:
    """Add one ancilla qudit stabilized by m independent Z checks -> degenerate with same d."""
    m = rec["m"]
    n = rec["n"]
    nm = m * n
    new_nm = nm + m
    hx = [[0] * m + list(row) for row in rec["H_X"]] + [[0] * new_nm for _ in range(m)]
    hz = [[0] * m + list(row) for row in rec["H_Z"]] + [
        [1 if j == o else 0 for j in range(new_nm)] for o in range(m)
    ]
    out = copy.deepcopy(rec)
    out["n"] = n + 1
    out["pure"] = False
    out["H_X"] = hx
    out["H_Z"] = hz
    return out


def _sample_real_farkas(bundle_dir: Path) -> dict | None:
    try:
        up = v._resolve_upper_path(bundle_dir)
    except ValueError:
        return None
    for line in v._read_text_or_gzip(up).splitlines():
        if line.strip():
            rec = json.loads(line)
            if rec["k"] >= 1:
                return rec
    return None


def _sample_tiny_farkas_k1() -> dict:
    return {
        "id": "u-0001", "q": 2, "n": 1, "k": 1, "d": 2, "pure": False,
        "dual": {
            "y_a0": -3,
            "y_macwilliams_eq": {"0": 2, "1": 1},
        },
    }


def _sample_tiny_farkas_k0() -> dict:
    return {
        "id": "u-0002", "q": 2, "n": 1, "k": 0, "d": 2, "pure": True,
        "dual": {
            "y_a0": -1,
            "y_pure_zero": {"1": 1},
            "y_macwilliams_eq": {"0": -1},
        },
    }


def _apply_random_symp_gauge(rec: dict, seed: int) -> dict:
    rng = random.Random(seed)
    p, m, n = rec["p"], rec["m"], rec["n"]
    nm = m * n
    r = len(rec["H_X"])
    hx = [list(row) for row in rec["H_X"]]
    hz = [list(row) for row in rec["H_Z"]]

    def omega(u: list[int], vv: list[int]) -> int:
        acc = 0
        for i in range(m):
            acc += u[i] * vv[m + i] - u[m + i] * vv[i]
        return acc % p

    def sample_sp2m() -> list[list[int]]:
        dim = 2 * m
        basis = [[1 if i == j else 0 for j in range(dim)] for i in range(dim)]
        es: list[list[int]] = []
        fs: list[list[int]] = []
        for _ in range(m):
            t = len(basis)
            while True:
                coeffs = [rng.randrange(p) for _ in range(t)]
                if any(coeffs):
                    break
            e = [sum(coeffs[a] * basis[a][c] for a in range(t)) % p for c in range(dim)]
            alphas = [omega(e, b) for b in basis]
            piv_i = next(i for i, al in enumerate(alphas) if al != 0)
            fc = [rng.randrange(p) for _ in range(t)]
            rem = (1 - sum(fc[a] * alphas[a] for a in range(t) if a != piv_i)) % p
            fc[piv_i] = (rem * pow(alphas[piv_i], p - 2, p)) % p
            f = [sum(fc[a] * basis[a][c] for a in range(t)) % p for c in range(dim)]
            es.append(e)
            fs.append(f)
            if t > 2:
                proj = []
                for b in basis:
                    bf = omega(b, f)
                    be = omega(b, e)
                    vec = [(b[c] - bf * e[c] + be * f[c]) % p for c in range(dim)]
                    proj.append(vec)
                rk = 0
                for c in range(dim):
                    pv = next((i for i in range(rk, len(proj)) if proj[i][c] != 0), -1)
                    if pv < 0:
                        continue
                    proj[rk], proj[pv] = proj[pv], proj[rk]
                    ip = pow(proj[rk][c], p - 2, p)
                    proj[rk] = [(x * ip) % p for x in proj[rk]]
                    for i in range(len(proj)):
                        if i != rk and proj[i][c]:
                            fac = proj[i][c]
                            proj[i] = [(proj[i][j] - fac * proj[rk][j]) % p for j in range(dim)]
                    rk += 1
                basis = [row for row in proj[:t - 2]]
        return es + fs

    perm = list(range(n))
    rng.shuffle(perm)
    nx = [[0] * nm for _ in range(r)]
    nz = [[0] * nm for _ in range(r)]
    for i in range(n):
        src = perm[i]
        Si = sample_sp2m()
        for row_i in range(r):
            vec = hx[row_i][src * m:(src + 1) * m] + hz[row_i][src * m:(src + 1) * m]
            out = [sum(vec[a] * Si[a][b] for a in range(2 * m)) % p for b in range(2 * m)]
            nx[row_i][i * m:(i + 1) * m] = out[:m]
            nz[row_i][i * m:(i + 1) * m] = out[m:]

    out_rec = dict(rec)
    out_rec["H_X"] = nx
    out_rec["H_Z"] = nz
    return out_rec


def _resign_manifest(bdir: Path) -> None:
    files = {
        fp.relative_to(bdir).as_posix(): hashlib.sha256(fp.read_bytes()).hexdigest()
        for fp in sorted(bdir.rglob("*")) if fp.is_file() and fp.name != "manifest.json"
    }
    (bdir / "manifest.json").write_text(json.dumps({"files": files}), encoding="utf-8")


def _make_mini_bundle(
    tmp: Path,
    lower_recs: list[dict],
    upper_recs: list[dict],
    dag_edges: list[dict],
    qs: list[int],
    max_n: int | dict[int, int],
) -> Path:
    bdir = tmp / "mini_bundle"
    (bdir / "data").mkdir(parents=True)
    (bdir / "data" / "lower_witnesses.jsonl").write_text(
        "".join(json.dumps(r) + "\n" for r in lower_recs), encoding="utf-8"
    )
    (bdir / "data" / "upper_certificates.jsonl").write_text(
        "".join(json.dumps(r) + "\n" for r in upper_recs), encoding="utf-8"
    )
    (bdir / "data" / "propagation_dag.jsonl").write_text(
        "".join(json.dumps(e) + "\n" for e in dag_edges), encoding="utf-8"
    )
    max_n_by_q = {q: max_n[q] for q in qs} if isinstance(max_n, dict) else {q: max_n for q in qs}
    lo_all, hi_all = v.replay_textbook_grid(
        qs, max_n_by_q,
        [{"q": r["q"], "n": r["n"], "k": r["k"], "d": r["d"], "pure": r["pure"]} for r in lower_recs],
        [{"q": r["q"], "n": r["n"], "k": r["k"], "d_hi": r["d"] - 1} for r in upper_recs],
    )
    cells = {
        f"q{q}-n{n}-k{k}": [lo_all[(q, n, k)], hi_all[(q, n, k)]]
        for q in qs
        for n in range(1, max_n_by_q[q] + 1)
        for k in range(0, n + 1)
    }
    exact = sum(1 for lo, hi in cells.values() if lo == hi)
    summary = {
        "qs": qs,
        "max_n": max(max_n_by_q.values()),
        "max_n_by_q": {str(q): max_n_by_q[q] for q in qs},
        "total_cells": len(cells),
        "exact_cells": exact,
        "open_cells": len(cells) - exact,
        "conflicts": 0,
        "lower_witnesses": len(lower_recs),
        "upper_certificates": len(upper_recs),
        "propagation_edges": len(dag_edges),
    }
    (bdir / "data" / "bounds_table.json").write_text(
        json.dumps({"summary": summary, "cells": cells}), encoding="utf-8"
    )
    _resign_manifest(bdir)
    return bdir


def _css_713_valid_dag() -> list[dict]:
    return [
        {"id": "e-00001", "dir": "lower", "q": 2, "n": 6, "k": 1, "cell": "q2-n6-k1", "rule": "puncturing", "value": 2, "pure_to": 2, "parents": ["w-0001"]},
        {"id": "e-00002", "dir": "lower", "q": 2, "n": 7, "k": 0, "cell": "q2-n7-k0", "rule": "subcode", "value": 3, "pure_to": 3, "parents": ["w-0001"]},
        {"id": "e-00003", "dir": "lower", "q": 2, "n": 6, "k": 2, "cell": "q2-n6-k2", "rule": "shortening", "value": 2, "pure_to": 2, "parents": ["w-0001"]},
        {"id": "e-00004", "dir": "lower", "q": 2, "n": 6, "k": 0, "cell": "q2-n6-k0", "rule": "subcode", "value": 2, "pure_to": 2, "parents": ["e-00001"]},
        {"id": "e-00005", "dir": "lower", "q": 2, "n": 7, "k": 2, "cell": "q2-n7-k2", "rule": "lengthening", "value": 2, "pure_to": 1, "parents": ["e-00003"]},
    ]


def _run_raw_cpp(payload: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [CHECKER_BIN],
        input=payload,
        capture_output=True,
        text=True,
        check=False,
    )


class TamperTests(unittest.TestCase):
    def _verify_lower(self, rec: dict, timeout_sec: float = 10.0) -> dict:
        parsed = v.validate_lower_record(v._load_strict_json(json.dumps(rec)))
        return v._check_chunk_with_cpp((CHECKER_BIN, [parsed], timeout_sec))[0]

    def test_01_manifest_tamper_and_extra_file(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = _make_mini_bundle(Path(td), [_css_713_block()], [], _css_713_valid_dag(), [2], 7)
            res = v.verify_bundle(bdir, CHECKER_BIN, 1, 10.0)
            self.assertTrue(res["ok"])

            bt = bdir / "data" / "bounds_table.json"
            orig = bt.read_text(encoding="utf-8")
            bt.write_text(orig + " ", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                v.verify_manifest(bdir)
            bt.write_text(orig, encoding="utf-8")

            (bdir / "sneaky.txt").write_text("hi", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Unhashed/extra"):
                v.verify_manifest(bdir)

    def test_02_broken_symplectic_isotropy(self) -> None:
        rec = _css_713_block()
        rec["H_Z"][3][0] = 0
        with self.assertRaisesRegex(ValueError, "isotropy"):
            self._verify_lower(rec)

    def test_03_wrong_rank_dims_entry_and_composite_p(self) -> None:
        rec = _css_713_block()
        rec["H_X"][2] = list(rec["H_X"][0])
        rec["H_Z"][2] = list(rec["H_Z"][0])
        with self.assertRaisesRegex(ValueError, "rank"):
            self._verify_lower(rec)

        rec_d = _css_713_block()
        rec_d["H_X"][0].append(0)
        with self.assertRaisesRegex(ValueError, "length"):
            self._verify_lower(rec_d)

        rec_e = _css_713_block()
        rec_e["H_X"][0][0] = 2
        with self.assertRaisesRegex(ValueError, "out of"):
            self._verify_lower(rec_e)

        rec_p = _css_713_block()
        rec_p["p"] = 4
        rec_p["q"] = 4
        with self.assertRaisesRegex(ValueError, "prime"):
            v.validate_lower_record(rec_p)

    def test_04_inflated_distance_pure_degenerate_and_selfdual(self) -> None:
        st = _css_713_block()
        self.assertTrue(self._verify_lower(st)["is_pure"])
        st_bad = copy.deepcopy(st)
        st_bad["d"] = 4
        with self.assertRaisesRegex(ValueError, "FAIL stage=dist"):
            self._verify_lower(st_bad)

        deg = _degenerate_613_block()
        self.assertFalse(self._verify_lower(deg)["is_pure"])
        st_len = _lengthen_with_ancilla_z(_css_713_block())
        self.assertFalse(self._verify_lower(st_len)["is_pure"])
        st_len["d"] = 4
        with self.assertRaisesRegex(ValueError, "FAIL stage=dist"):
            self._verify_lower(st_len)

        sd = _selfdual_604_block()
        self.assertTrue(self._verify_lower(sd)["is_pure"])
        adj8 = [[1 if (i - j) % 8 in (1, 7) else 0 for j in range(8)] for i in range(8)]
        sd8 = {
            "id": "w-0001", "q": 2, "p": 2, "m": 1, "n": 8, "k": 0, "d": 5, "pure": True,
            "H_X": [[1 if i == j else 0 for j in range(8)] for i in range(8)],
            "H_Z": adj8,
        }
        with self.assertRaisesRegex(ValueError, "FAIL stage=(dist|self_dual)"):
            self._verify_lower(sd8)

    def test_05_false_purity_claim_on_degenerate_code(self) -> None:
        deg = _degenerate_613_block()
        deg["pure"] = True
        with self.assertRaisesRegex(ValueError, "purity mismatch"):
            self._verify_lower(deg)

    def test_06_farkas_pure_true_at_k_ge_1_and_false_at_k0(self) -> None:
        cert = _sample_tiny_farkas_k1()
        self.assertEqual(v.verify_farkas_record(cert)["d_hi"], 1)
        bad = copy.deepcopy(cert)
        bad["pure"] = True
        with self.assertRaisesRegex(ValueError, "pure=true is forbidden"):
            v.verify_farkas_record(bad)

        bad0 = _sample_tiny_farkas_k0()
        bad0["pure"] = False
        with self.assertRaisesRegex(ValueError, "pure=false is forbidden"):
            v.verify_farkas_record(bad0)

    def test_07_farkas_float_bool_nan_and_rational_format(self) -> None:
        cert_f = _sample_tiny_farkas_k1()
        cert_f["dual"]["y_a0"] = -3.0
        with self.assertRaisesRegex(ValueError, "Floating-point"):
            v.verify_farkas_record(v._load_strict_json(json.dumps(cert_f)))

        cert_b = _sample_tiny_farkas_k1()
        cert_b["dual"]["y_sum"] = True
        with self.assertRaisesRegex(ValueError, "bool/float forbidden"):
            v.verify_farkas_record(cert_b)

        for bad_tok in ("NaN", "Infinity"):
            with self.assertRaisesRegex(ValueError, "Non-finite"):
                v._load_strict_json(f'{{"x": {bad_tok}}}')

        for bad_rat in ("2/4", "3/1", "1/0", "-0", "00"):
            c = _sample_tiny_farkas_k1()
            c["dual"]["y_sum"] = bad_rat
            with self.assertRaises(ValueError, msg=f"Should reject {bad_rat!r}"):
                v.verify_farkas_record(c)

        c_lz = _sample_tiny_farkas_k1()
        c_lz["dual"]["y_macwilliams_eq"] = {"01": 1}
        with self.assertRaisesRegex(ValueError, "invalid integer key"):
            v.verify_farkas_record(c_lz)

        c_zero = _sample_tiny_farkas_k1()
        c_zero["dual"]["y_macwilliams_eq"]["1"] = 0
        with self.assertRaisesRegex(ValueError, "zero entries"):
            v.verify_farkas_record(c_zero)

        c_unk = _sample_tiny_farkas_k1()
        c_unk["dual"]["mystery"] = 1
        with self.assertRaisesRegex(ValueError, "unknown dual keys"):
            v.verify_farkas_record(c_unk)

        # Explicitly verify integer 0 for y_a0 / y_sum is still accepted.
        c_zscalar = _sample_tiny_farkas_k1()
        c_zscalar["dual"]["y_sum"] = 0
        self.assertEqual(v.verify_farkas_record(c_zscalar)["d_hi"], 1)

    def test_08_farkas_negative_inequality_dual(self) -> None:
        cert = _sample_tiny_farkas_k1()
        cert["dual"]["y_macwilliams_ub"] = {"0": "-1/2"}
        with self.assertRaisesRegex(ValueError, "negative inequality dual"):
            v.verify_farkas_record(cert)

        cert2 = _sample_tiny_farkas_k1()
        cert2["dual"]["y_shadow_ub"] = {"0": -1}
        with self.assertRaisesRegex(ValueError, "negative inequality dual"):
            v.verify_farkas_record(cert2)

    def test_09_farkas_column_feasibility_and_rhs(self) -> None:
        cert = _sample_tiny_farkas_k1()
        cert["dual"]["y_a0"] = -4
        with self.assertRaisesRegex(ValueError, "column feasibility"):
            v.verify_farkas_record(cert)

        cert2 = _sample_tiny_farkas_k1()
        cert2["dual"]["y_a0"] = 0
        cert2["dual"]["y_sum"] = 1
        with self.assertRaisesRegex(ValueError, "strictly negative"):
            v.verify_farkas_record(cert2)

    def test_10_farkas_illegal_constraints(self) -> None:
        cert_n2 = {
            "id": "u-0003", "q": 2, "n": 2, "k": 1, "d": 2, "pure": False,
            "dual": {"y_a0": -1, "y_macwilliams_eq": {"2": 1}},
        }
        with self.assertRaisesRegex(ValueError, "illegal y_macwilliams_eq"):
            v.verify_farkas_record(cert_n2)

        cert_sh = _sample_tiny_farkas_k1()
        cert_sh["dual"]["y_shadow_eq"] = {"0": 1}
        with self.assertRaisesRegex(ValueError, "illegal y_shadow_eq"):
            v.verify_farkas_record(cert_sh)

        cert_pz_k1 = _sample_tiny_farkas_k1()
        cert_pz_k1["dual"]["y_pure_zero"] = {"1": 1}
        with self.assertRaisesRegex(ValueError, "illegal y_pure_zero"):
            v.verify_farkas_record(cert_pz_k1)

        cert_pz_0 = _sample_tiny_farkas_k0()
        cert_pz_0["dual"]["y_pure_zero"] = {"0": 1}
        with self.assertRaisesRegex(ValueError, "illegal y_pure_zero"):
            v.verify_farkas_record(cert_pz_0)

        cert_sh_even = {
            "id": "u-0004", "q": 2, "n": 2, "k": 0, "d": 2, "pure": True,
            "dual": {"y_a0": -1, "y_shadow_eq": {"0": 1}},
        }
        with self.assertRaisesRegex(ValueError, "illegal y_shadow_eq"):
            v.verify_farkas_record(cert_sh_even)

        real_c = _sample_real_farkas(REAL_BUNDLE_DIR)
        if real_c is not None:
            self.assertEqual(v.verify_farkas_record(real_c)["d_hi"], real_c["d"] - 1)
        self.assertEqual(v.verify_farkas_record(_sample_tiny_farkas_k0())["d_hi"], 1)

    def test_11_tampered_bounds_table_and_duplicates(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = _make_mini_bundle(Path(td), [_css_713_block()], [], _css_713_valid_dag(), [2], 7)
            bt_path = bdir / "data" / "bounds_table.json"
            orig_bt = json.loads(bt_path.read_text(encoding="utf-8"))

            bt = copy.deepcopy(orig_bt)
            bt["cells"]["q2-n7-k1"] = [4, 4]
            bt_path.write_text(json.dumps(bt), encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "DAG lower mismatch"):
                v.verify_bundle(bdir, CHECKER_BIN, 1, 10.0)

            bt_miss = copy.deepcopy(orig_bt)
            del bt_miss["cells"]["q2-n7-k1"]
            bt_path.write_text(json.dumps(bt_miss), encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "cell set mismatch"):
                v.verify_bundle(bdir, CHECKER_BIN, 1, 10.0)

            bt_sum = copy.deepcopy(orig_bt)
            bt_sum["summary"]["exact_cells"] += 1
            bt_path.write_text(json.dumps(bt_sum), encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "summary.exact_cells mismatch"):
                v.verify_bundle(bdir, CHECKER_BIN, 1, 10.0)

            bt_path.write_text(json.dumps(orig_bt), encoding="utf-8")
            lp = bdir / "data" / "lower_witnesses.jsonl"
            line = lp.read_text(encoding="utf-8")
            lp.write_text(line + line, encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "Duplicate lower witness id"):
                v.verify_bundle(bdir, CHECKER_BIN, 1, 10.0)

    def test_12_unsound_propagation_dag(self) -> None:
        # (a) Classical shortening.
        with tempfile.TemporaryDirectory() as td:
            bad_edge = {
                "id": "e-00001", "dir": "lower", "q": 2, "n": 6, "k": 2,
                "cell": "q2-n6-k2", "rule": "shortening", "value": 3, "pure_to": 2, "parents": ["w-0001"],
            }
            bdir = _make_mini_bundle(Path(td), [_css_713_block()], [], [bad_edge], [2], 7)
            with self.assertRaisesRegex(ValueError, "yields"):
                v.verify_bundle(bdir, CHECKER_BIN, 1, 10.0)

        # (b) Impure shortening.
        with tempfile.TemporaryDirectory() as td:
            bad_edge = {
                "id": "e-00001", "dir": "lower", "q": 2, "n": 5, "k": 2,
                "cell": "q2-n5-k2", "rule": "shortening", "value": 2, "pure_to": 2, "parents": ["w-0001"],
            }
            bdir = _make_mini_bundle(Path(td), [_degenerate_613_block()], [], [bad_edge], [2], 6)
            with self.assertRaisesRegex(ValueError, "shortening precondition failed"):
                v.verify_bundle(bdir, CHECKER_BIN, 1, 10.0)

        # (c) Impure k=1 -> k=0 subcode.
        with tempfile.TemporaryDirectory() as td:
            bad_edge = {
                "id": "e-00001", "dir": "lower", "q": 2, "n": 6, "k": 0,
                "cell": "q2-n6-k0", "rule": "subcode", "value": 3, "pure_to": 3, "parents": ["w-0001"],
            }
            bdir = _make_mini_bundle(Path(td), [_degenerate_613_block()], [], [bad_edge], [2], 6)
            with self.assertRaisesRegex(ValueError, "subcode precondition failed"):
                v.verify_bundle(bdir, CHECKER_BIN, 1, 10.0)

        # (d) Composite-q puncturing_upper (with real expected_bounds!).
        with tempfile.TemporaryDirectory() as td:
            bad_edge = {
                "id": "e-00001", "dir": "upper", "q": 4, "n": 3, "k": 1,
                "cell": "q4-n3-k1", "rule": "puncturing_upper", "value": 2, "pure_to": None, "parents": ["u-0001"],
            }
            dummy_u = {"id": "u-0001", "q": 4, "n": 2, "k": 1, "d": 2, "pure": False, "dual": {"y_a0": -1}}
            bdir = _make_mini_bundle(Path(td), [], [dummy_u], [bad_edge], [4], 3)
            exp = {(4, n, k): (1, v._quantum_singleton(n, k)) for n in range(1, 4) for k in range(0, n + 1)}
            exp[(4, 2, 1)] = (1, 1)
            with self.assertRaisesRegex(ValueError, "puncturing_upper precondition failed"):
                v.verify_dag(
                    bdir / "data" / "propagation_dag.jsonl", [4], 3,
                    {}, {"u-0001": {"q": 4, "n": 2, "k": 1, "d_hi": 1}}, exp,
                )

        # (e) Self-reference and forward-reference cycles.
        for pref in ("e-00001", "e-00002"):
            with tempfile.TemporaryDirectory() as td:
                cyc_edge = {
                    "id": "e-00001", "dir": "lower", "q": 2, "n": 8, "k": 1,
                    "cell": "q2-n8-k1", "rule": "lengthening", "value": 3, "pure_to": 1, "parents": [pref],
                }
                bdir = _make_mini_bundle(Path(td), [_css_713_block()], [], [cyc_edge], [2], 8)
                with self.assertRaisesRegex(ValueError, "unknown/future lower parent"):
                    v.verify_bundle(bdir, CHECKER_BIN, 1, 10.0)

        # (f) Additional precondition checks via verify_dag directly.
        with tempfile.TemporaryDirectory() as td:
            def run_bad(edge: dict, lseeds: dict, useeds: dict, qs: list[int], max_n: int, regex: str) -> None:
                p = Path(td) / "bad.jsonl"
                p.write_text(json.dumps(edge) + "\n", encoding="utf-8")
                exp = {(q, n, k): (1, v._quantum_singleton(n, k)) for q in qs for n in range(1, max_n + 1) for k in range(0, n + 1)}
                with self.assertRaisesRegex(ValueError, regex):
                    v.verify_dag(p, qs, max_n, lseeds, useeds, exp)

            run_bad(
                {"id": "e-00001", "dir": "lower", "q": 2, "n": 8, "k": 1, "cell": "q2-n8-k1", "rule": "lengthening", "value": 3, "pure_to": 1, "parents": ["w-0002"]},
                {"w-0002": {"q": 3, "n": 7, "k": 1, "d": 3, "pure": True}}, {}, [2, 3], 8, "cross-q parent",
            )
            run_bad(
                {"id": "e-00001", "dir": "lower", "q": 4, "n": 5, "k": 1, "cell": "q4-n5-k1", "rule": "puncturing", "value": 2, "pure_to": 1, "parents": ["w-0001"]},
                {"w-0001": {"q": 4, "n": 6, "k": 1, "d": 3, "pure": False}}, {}, [4], 6, "requires pt >= 2",
            )
            # Direct unit check for k == 0 puncturing with pt < d (since k == 0 seeds always have pt == d).
            with self.assertRaisesRegex(ValueError, "requires pure premise"):
                v._apply_lower_rule("puncturing", 2, 6, [(2, 6, 0, 3, 1)], (5, 0))
            run_bad(
                {"id": "e-00001", "dir": "lower", "q": 2, "n": 8, "k": 2, "cell": "q2-n8-k2", "rule": "direct_sum", "value": 3, "pure_to": 3, "parents": ["w-0001", "w-0002"]},
                {
                    "w-0001": {"q": 2, "n": 5, "k": 1, "d": 3, "pure": True},
                    "w-0002": {"q": 2, "n": 4, "k": 1, "d": 3, "pure": True},
                }, {}, [2], 9, "parameter mismatch",
            )
            run_bad(
                {"id": "e-00001", "dir": "lower", "q": 2, "n": 7, "k": 0, "cell": "q2-n7-k0", "rule": "lengthening", "value": 4, "pure_to": 1, "parents": ["w-0001"]},
                {"w-0001": {"q": 2, "n": 6, "k": 0, "d": 4, "pure": True}}, {}, [2], 7, "lengthening precondition failed",
            )
            run_bad(
                {"id": "e-00001", "dir": "lower", "q": 2, "n": 8, "k": 1, "cell": "q2-n8-k1", "rule": "lengthening", "value": 3, "pure_to": 3, "parents": ["w-0001"]},
                {"w-0001": {"q": 2, "n": 7, "k": 1, "d": 3, "pure": True}}, {}, [2], 8, "yields",
            )
            run_bad(
                {"id": "e-00001", "dir": "upper", "q": 2, "n": 3, "k": 1, "cell": "q2-n3-k1", "rule": "puncturing_upper", "value": 2, "pure_to": 1, "parents": ["u-0001"]},
                {}, {"u-0001": {"q": 2, "n": 2, "k": 1, "d_hi": 1}}, [2], 3, "pure_to must be null",
            )
            # Out-of-bounds upper cert raises descriptive ValueError, not KeyError.
            p_empty = Path(td) / "empty.jsonl"
            p_empty.write_text("", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "out of grid bounds"):
                v.verify_dag(
                    p_empty, [2], 2, {}, {"u-0009": {"q": 2, "n": 5, "k": 1, "d_hi": 2}},
                    {(2, n, k): (1, v._quantum_singleton(n, k)) for n in range(1, 3) for k in range(0, n + 1)},
                )

    def test_13_gauge_invariance_prime_and_composite_q(self) -> None:
        cases = [
            ("css_713_q2", _css_713_block()),
            ("degen_613_q2", _degenerate_613_block()),
            ("selfdual_604_q2", _selfdual_604_block()),
            ("selfdual_202_q4", _q4_pure_202_block()),
        ]
        for wid in ("w-0246", "w-0385", "w-0732"):
            rec = _get_real_lower(wid)
            if rec is not None:
                cases.append((wid, rec))
        for label, base in cases:
            orig = self._verify_lower(base)
            for seed in (101, 202):
                gauged = _apply_random_symp_gauge(base, seed)
                got = self._verify_lower(gauged)
                self.assertEqual(got["is_pure"], orig["is_pure"], f"{label} seed={seed}")

    def test_14_manifest_edge_cases_and_dup_json_keys(self) -> None:
        with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
            v._load_strict_json('{"a": 1, "a": 2}')

        with tempfile.TemporaryDirectory() as td:
            bdir = _make_mini_bundle(Path(td), [_css_713_block()], [], _css_713_valid_dag(), [2], 7)

            # Missing manifest.json.
            mp = bdir / "manifest.json"
            saved_m = mp.read_text(encoding="utf-8")
            mp.unlink()
            with self.assertRaisesRegex(ValueError, "missing"):
                v.verify_manifest(bdir)
            mp.write_text(saved_m, encoding="utf-8")

            # Hidden dotfile.
            dot = bdir / ".hidden"
            dot.write_text("x", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Unhashed/extra"):
                v.verify_manifest(bdir)
            dot.unlink()

            # Empty unhashed directory.
            edir = bdir / "empty_sub"
            edir.mkdir()
            with self.assertRaisesRegex(ValueError, "Empty directory"):
                v.verify_manifest(bdir)
            edir.rmdir()

            # Symlink file.
            outside = Path(td) / "outside.txt"
            outside.write_text("hi", encoding="utf-8")
            slf = bdir / "link.txt"
            slf.symlink_to(outside)
            with self.assertRaisesRegex(ValueError, "Symlink file"):
                v.verify_manifest(bdir)
            slf.unlink()

            # Symlink dir.
            out_dir = Path(td) / "out_dir"
            out_dir.mkdir()
            sld = bdir / "link_dir"
            sld.symlink_to(out_dir)
            with self.assertRaisesRegex(ValueError, "Symlink directory"):
                v.verify_manifest(bdir)
            sld.unlink()

            # Non-regular file (FIFO).
            fifo = bdir / "pipe.fifo"
            os.mkfifo(fifo)
            with self.assertRaisesRegex(ValueError, "Non-regular file"):
                v.verify_manifest(bdir)
            fifo.unlink()

            # Path traversal in manifest.json.
            mobj = json.loads(saved_m)
            mobj["files"]["../outside.txt"] = hashlib.sha256(b"hi").hexdigest()
            mp.write_text(json.dumps(mobj), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "missing"):
                v.verify_manifest(bdir)

    def test_15_checker_modes_and_c_guards(self) -> None:
        # Mode B (bz): w-0007 (q=2, n=13, k=1, d=5, singleton=7)
        w7 = _get_real_lower("w-0007")
        if w7 is not None:
            res = self._verify_lower(w7)
            self.assertEqual(res["mode"], "bz")
            self.assertTrue(res["is_pure"])
            w7_bad = copy.deepcopy(w7)
            w7_bad["d"] = 6
            with self.assertRaisesRegex(ValueError, "FAIL stage=dist mode=bz"):
                self._verify_lower(w7_bad)
            # Degenerate lengthened w-0007 checked in bz/subsets rejects pure=True.
            w7_deg = _lengthen_with_ancilla_z(w7)
            self.assertFalse(self._verify_lower(w7_deg)["is_pure"])
            w7_deg["pure"] = True
            with self.assertRaisesRegex(ValueError, "purity mismatch"):
                self._verify_lower(w7_deg)

        # Mode C p==2 (D_G <= 64): w-0003 (q=2, n=8, k=3, d=3) and degenerate w-0246 (q=4, n=14, k=3, d=6)
        w3 = _get_real_lower("w-0003")
        if w3 is not None:
            res = self._verify_lower(w3)
            self.assertEqual(res["mode"], "subsets")
            # Direct raw C++ test at d=4 (exceeds singleton=3, accepted by raw checker up to n+1).
            lines = [f"BLOCK_SYMP t_w3 2 1 8 3 4 10.0"]
            for i in range(len(w3["H_X"])):
                lines.append(" ".join(str(x) for x in w3["H_X"][i] + w3["H_Z"][i]))
            pr = _run_raw_cpp("\n".join(lines) + "\n")
            self.assertIn("FAIL stage=dist mode=subsets", pr.stdout)
            self.assertNotIn("msg=wt_-1", pr.stdout)

        w246 = _get_real_lower("w-0246")
        if w246 is not None:
            res = self._verify_lower(w246)
            self.assertEqual(res["mode"], "subsets")
            self.assertFalse(res["is_pure"])
            w246_bad = copy.deepcopy(w246)
            w246_bad["pure"] = True
            with self.assertRaisesRegex(ValueError, "purity mismatch"):
                self._verify_lower(w246_bad)

        # Mode C p==2 (D_G > 64 at depth=0): w-1419 (q=32, n=14, k=0, d=8, r_fp=70)
        w1419 = _get_real_lower("w-1419")
        if w1419 is not None:
            res = self._verify_lower(w1419)
            self.assertEqual(res["mode"], "subsets")
            self.assertTrue(res["is_pure"])
            lines = ["BLOCK_SYMP t_1419 2 5 14 0 9 10.0"]
            for i in range(len(w1419["H_X"])):
                lines.append(" ".join(str(x) for x in w1419["H_X"][i] + w1419["H_Z"][i]))
            pr = _run_raw_cpp("\n".join(lines) + "\n")
            self.assertIn("FAIL stage=self_dual mode=subsets", pr.stdout)

        # Mode C p>2 (m==1): w-0115 (q=3, n=11, k=1, claimed d=4, actual d=5, singleton=6)
        w115 = _get_real_lower("w-0115")
        if w115 is not None:
            res = self._verify_lower(w115)
            self.assertEqual(res["mode"], "subsets")
            w115_bad = copy.deepcopy(w115)
            w115_bad["d"] = 6
            with self.assertRaisesRegex(ValueError, "FAIL stage=dist mode=subsets"):
                self._verify_lower(w115_bad)

        # Mode C p>2 (m>=2): w-0735 (q=9, n=21, k=5, d=8, singleton=9)
        w735 = _get_real_lower("w-0735")
        if w735 is not None:
            res = self._verify_lower(w735)
            self.assertEqual(res["mode"], "subsets")
            w735_bad = copy.deepcopy(w735)
            w735_bad["d"] = 9
            with self.assertRaisesRegex(ValueError, "FAIL stage=dist mode=subsets"):
                self._verify_lower(w735_bad)

        # two_m == 64 (p=2, m=32, n=2, k=0, d=2): valid symmetric graph state in Mode B (bz), zero shift UB.
        hx64 = [[1 if i == j else 0 for j in range(64)] for i in range(64)]
        hz64 = [[1 if ((i < 32 and j == i + 32) or (i >= 32 and j == i - 32)) else 0 for j in range(64)] for i in range(64)]
        lines64 = ["BLOCK_SYMP t_64_ok 2 32 2 0 2 10.0"]
        for i in range(64):
            lines64.append(" ".join(str(x) for x in hx64[i] + hz64[i]))
        pr64 = _run_raw_cpp("\n".join(lines64) + "\n")
        self.assertEqual(pr64.returncode, 0, pr64.stdout + pr64.stderr)
        self.assertIn("PASS mode=bz is_pure=1", pr64.stdout)

        lines64_bad = ["BLOCK_SYMP t_64_bad 2 32 2 0 3 10.0"] + lines64[1:]
        pr64_bad = _run_raw_cpp("\n".join(lines64_bad) + "\n")
        self.assertEqual(pr64_bad.returncode, 0, pr64_bad.stdout + pr64_bad.stderr)
        self.assertIn("FAIL stage=self_dual mode=subsets", pr64_bad.stdout)
        self.assertIn("msg=wt_2", pr64_bad.stdout)

        # Huge finite timeout_sec (1e18) clamped cleanly without duration_cast UB.
        self.assertTrue(self._verify_lower(_css_713_block(), timeout_sec=1e18)["is_pure"])

        # Huge m causing 2*m*n signed 32-bit overflow rejected cleanly.
        pr_ovf = _run_raw_cpp("BLOCK_SYMP t_ovf 2 1073741824 2 0 2 10.0\n")
        self.assertEqual(pr_ovf.returncode, 2)
        self.assertIn("FAIL stage=bounds", pr_ovf.stdout)

        # Invalid d_target bounds rejected cleanly before allocation.
        for bad_d in (0, 9):
            pr_bd = _run_raw_cpp(f"BLOCK_SYMP t_bd 2 1 7 1 {bad_d} 10.0\n")
            self.assertEqual(pr_bd.returncode, 2)
            self.assertIn("FAIL stage=bounds", pr_bd.stdout)

        # verify.sh rejects --checker and --bundle-dir overrides.
        for bad_flag in ("--checker", "--checker=/bin/true", "--bundle-dir", "--bundle-dir=."):
            pr_sh = subprocess.run(
                ["/bin/bash", str(REAL_BUNDLE_DIR / "verify.sh"), bad_flag],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(pr_sh.returncode, 2, f"verify.sh should reject {bad_flag}")

    def test_16_shard_partition_and_validation(self) -> None:
        # Synthetic partition completeness & disjointness for N=1, 3, 8.
        synth = [
            {"id": f"w-{i:04d}", "q": 2 if i % 2 == 0 else 4, "m": 1 if i % 2 == 0 else 2, "n": 5 + (i % 15), "d": 2 + (i % 5)}
            for i in range(1, 38)
        ]
        for n_shards in (1, 3, 8):
            buckets = v.assign_shard_indices(synth, n_shards)
            self.assertEqual(len(buckets), n_shards)
            seen = [idx for b in buckets for idx in b]
            self.assertEqual(sorted(seen), list(range(len(synth))))
            self.assertEqual(len(seen), len(set(seen)))
            # Also check determinism across repeated calls.
            self.assertEqual(buckets, v.assign_shard_indices(synth, n_shards))

        # Partition completeness & disjointness on the real lower_witnesses.jsonl (if present).
        lp = REAL_BUNDLE_DIR / "data" / "lower_witnesses.jsonl"
        if lp.is_file():
            real_meta = []
            for line in lp.read_text(encoding="utf-8").splitlines():
                if line.strip():
                    rec = json.loads(line)
                    real_meta.append({"id": rec["id"], "q": rec["q"], "m": rec["m"], "n": rec["n"], "d": rec["d"]})
            for n_shards in (1, 3, 8):
                buckets = v.assign_shard_indices(real_meta, n_shards)
                seen = [idx for b in buckets for idx in b]
                self.assertEqual(sorted(seen), list(range(len(real_meta))))
                self.assertEqual(len(seen), len(set(seen)))

        # End-to-end only-lower sharded execution across 3 shards on a mini bundle.
        with tempfile.TemporaryDirectory() as td:
            w1 = _css_713_block()
            w1["id"] = "w-0001"
            w2 = _five_qubit_513_block()
            w2["id"] = "w-0002"
            w3 = _selfdual_604_block()
            w3["id"] = "w-0003"
            w4 = _q4_pure_202_block()
            w4["id"] = "w-0004"
            bdir = _make_mini_bundle(Path(td), [w1, w2, w3, w4], [], [], [2, 4], 7)
            checked_ids: list[str] = []
            for s_idx in (1, 2, 3):
                res = v.verify_bundle(bdir, CHECKER_BIN, 1, 10.0, only_lower=True, shard=(s_idx, 3))
                self.assertTrue(res["ok"])
                checked_ids.extend(res["checked_ids"])
            self.assertEqual(sorted(checked_ids), ["w-0001", "w-0002", "w-0003", "w-0004"])

        # Invalid shard strings rejected.
        for bad_spec in ("0/8", "9/8", "1/0", "01/8", "1/08", "abc", "-1/8", "1/2/3", "", "1/ 8"):
            with self.assertRaises(ValueError, msg=f"Should reject shard {bad_spec!r}"):
                v.parse_shard_spec(bad_spec)

        # CLI rejects --shard without --only-lower and mutually exclusive flags.
        verify_py = str(BUNDLE_ROOT / "verify.py")
        with tempfile.TemporaryDirectory() as td:
            bdir = _make_mini_bundle(Path(td), [_css_713_block()], [], _css_713_valid_dag(), [2], 7)
            for bad_argv in (
                ["--bundle-dir", str(bdir), "--checker", CHECKER_BIN, "--shard", "1/8"],
                ["--bundle-dir", str(bdir), "--checker", CHECKER_BIN, "--skip-lower", "--only-lower"],
                ["--bundle-dir", str(bdir), "--checker", CHECKER_BIN, "--skip-lower", "--shard", "1/8"],
                ["--bundle-dir", str(bdir), "--checker", CHECKER_BIN, "--only-lower", "--shard", "0/8"],
                ["--bundle-dir", str(bdir), "--checker", CHECKER_BIN, "--only-lower", "--shard", "9/8"],
                ["--bundle-dir", str(bdir), "--checker", CHECKER_BIN, "--only-lower", "--shard", "1/0"],
                ["--bundle-dir", str(bdir), "--checker", CHECKER_BIN, "--only-lower", "--shard", "abc"],
            ):
                pr = subprocess.run([sys.executable, "-B", verify_py, *bad_argv], capture_output=True, text=True, check=False)
                self.assertNotEqual(pr.returncode, 0, f"verify.py should reject {bad_argv}")

    def test_17_skip_lower_catches_tampers(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = _make_mini_bundle(Path(td), [_css_713_block()], [_sample_tiny_farkas_k1()], _css_713_valid_dag(), [2], 7)
            # Clean --skip-lower passes even without a checker binary.
            ok_res = v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)
            self.assertTrue(ok_res["ok"])
            self.assertEqual(ok_res["mode"], "skip_lower")

            # (a) Manifest tamper caught.
            bt_path = bdir / "data" / "bounds_table.json"
            orig_bt_text = bt_path.read_text(encoding="utf-8")
            bt_path.write_text(orig_bt_text + " ", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)
            bt_path.write_text(orig_bt_text, encoding="utf-8")

            # (b) Farkas tamper caught (even after re-signing manifest).
            up_path = bdir / "data" / "upper_certificates.jsonl"
            orig_up_text = up_path.read_text(encoding="utf-8")
            bad_u = _sample_tiny_farkas_k1()
            bad_u["dual"]["y_a0"] = -4
            up_path.write_text(json.dumps(bad_u) + "\n", encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "column feasibility"):
                v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)
            up_path.write_text(orig_up_text, encoding="utf-8")

            # (c) DAG tamper caught (even after re-signing manifest).
            dag_path = bdir / "data" / "propagation_dag.jsonl"
            orig_dag_text = dag_path.read_text(encoding="utf-8")
            bad_edge = {
                "id": "e-00001", "dir": "lower", "q": 2, "n": 6, "k": 2,
                "cell": "q2-n6-k2", "rule": "shortening", "value": 3, "pure_to": 2, "parents": ["w-0001"],
            }
            dag_path.write_text(json.dumps(bad_edge) + "\n", encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "yields"):
                v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)
            dag_path.write_text(orig_dag_text, encoding="utf-8")

            # (d) bounds_table.json tamper caught (even after re-signing manifest).
            bad_bt = json.loads(orig_bt_text)
            bad_bt["cells"]["q2-n7-k1"] = [4, 4]
            bt_path.write_text(json.dumps(bad_bt), encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "DAG lower mismatch"):
                v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)
            bt_path.write_text(orig_bt_text, encoding="utf-8")

            # (e) Lower witness schema tamper (bad key / duplicate id) still caught in --skip-lower.
            lp = bdir / "data" / "lower_witnesses.jsonl"
            orig_lp_text = lp.read_text(encoding="utf-8")
            lp.write_text(orig_lp_text + orig_lp_text, encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "Duplicate lower witness id"):
                v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)

    def test_18_per_q_max_n_concatenation_symbol_split_and_recurrences(self) -> None:
        # 1. Recurrences for _krawtchouk_q2 and _shadow_tilde_q match exact binomial sums.
        import math as _m

        for q in (2, 3, 4, 5, 8, 9):
            for n in (1, 5, 12):
                K = v._krawtchouk_q2(q, n)
                S = v._shadow_tilde_q(q, n)
                qm1, qp1 = q - 1, q + 1
                q2m1 = q * q - 1
                for j in range(n + 1):
                    for r in range(n + 1):
                        k_ref = sum(
                            (-1 if (b & 1) else 1) * _m.comb(r, b) * _m.comb(n - r, j - b) * (q2m1 ** (j - b))
                            for b in range(max(0, j - (n - r)), min(r, j) + 1)
                        )
                        s_ref = sum(
                            (-1 if (b & 1) else 1) * _m.comb(r, b) * _m.comb(n - r, j - b)
                            * (qm1 ** ((n - r) - (j - b))) * (qp1 ** (j - b))
                            for b in range(max(0, j - (n - r)), min(r, j) + 1)
                        )
                        self.assertEqual(K[j][r], k_ref)
                        self.assertEqual(S[j][r], s_ref)

        # 2. Concatenation: [[5,1,3]]_2 + [[5,1,3]]_2 -> [[25,1,9]]_2 with exact pure_to=3 (NOT 9!).
        d_new, pt_new = v._apply_lower_rule(
            "concatenation", 2, 25, [(2, 5, 1, 3, 3), (2, 5, 1, 3, 3)], (25, 1)
        )
        self.assertEqual((d_new, pt_new), (9, 3))
        # Cross-q concatenation: [[4,2,2]]_2 + [[5,1,3]]_4 -> [[20,2,6]]_2 with pure_to=min(2, 2*3)=2.
        d_cq, pt_cq = v._apply_lower_rule(
            "concatenation", 2, 25, [(2, 4, 2, 2, 2), (4, 5, 1, 3, 3)], (20, 2)
        )
        self.assertEqual((d_cq, pt_cq), (6, 2))
        # Reject wrong outer alphabet (q_out != q^k_in).
        with self.assertRaisesRegex(ValueError, "outer alphabet"):
            v._apply_lower_rule("concatenation", 2, 25, [(2, 4, 2, 2, 2), (2, 5, 1, 3, 3)], (20, 2))
        # Reject k_out == 0 (self-dual outer breaks d_in * d_out).
        with self.assertRaisesRegex(ValueError, "outer invalid"):
            v._apply_lower_rule("concatenation", 2, 30, [(2, 5, 1, 3, 3), (2, 6, 0, 4, 4)], (30, 0))

        # 3. symbol_split: [[2,0,2]]_4 -> [[4,0,2]]_2 with pure_to=2.
        ds, pts = v._apply_lower_rule("symbol_split", 2, 10, [(4, 2, 0, 2, 2)], (4, 0))
        self.assertEqual((ds, pts), (2, 2))
        # Reject mismatched alphabet q_out != q^r.
        with self.assertRaisesRegex(ValueError, "symbol_split precondition"):
            v._apply_lower_rule("symbol_split", 2, 10, [(3, 2, 0, 2, 2)], (4, 0))

        # 4. Per-q max_n_by_q mismatch and non-canonical leading-zero cell IDs rejected.
        with tempfile.TemporaryDirectory() as td:
            bdir = _make_mini_bundle(Path(td), [_css_713_block()], [], _css_713_valid_dag(), [2], {2: 7})
            bt_path = bdir / "data" / "bounds_table.json"
            orig_bt = bt_path.read_text(encoding="utf-8")
            bad_bt = json.loads(orig_bt)
            bad_bt["summary"]["max_n"] = 8
            bt_path.write_text(json.dumps(bad_bt), encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "max_n"):
                v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)

            # Non-canonical leading-zero alias q02-n1-k0 rejected.
            bad_alias = json.loads(orig_bt)
            bad_alias["cells"]["q02-n1-k0"] = bad_alias["cells"].pop("q2-n1-k0")
            bt_path.write_text(json.dumps(bad_alias), encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "Non-canonical cell id"):
                v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)

        # 5. Multi-alphabet ([2, 4], max_n_by_q={2: 12, 4: 4}) DAG + fixpoint replay for
        #    both symbol_split and concatenation, plus tamper checks on parent order & purity.
        with tempfile.TemporaryDirectory() as td:
            # Seed w-0001 = [[2, 0, 2]]_4 (pure), w-0002 = [[5, 1, 3]]_2 (pure).
            # In {2: 10, 4: 2}, symbol_split maps [[2, 0, 2]]_4 -> [[4, 0, 2]]_2 (pure_to=2).
            # In {2: 25, 4: 2}, concatenation maps [[5, 1, 3]]_2 + [[5, 1, 3]]_2 -> [[25, 1, 9]]_2 (pure_to=3).
            w_q4 = _q4_pure_202_block()
            w_q4["id"] = "w-0001"
            w_q2 = _five_qubit_513_block()
            w_q2["id"] = "w-0002"
            lo_all, _ = v.replay_textbook_grid(
                [2, 4], {2: 25, 4: 2},
                [{"q": 4, "n": 2, "k": 0, "d": 2, "pure": True}, {"q": 2, "n": 5, "k": 1, "d": 3, "pure": True}],
                [],
            )
            self.assertGreaterEqual(lo_all[(2, 4, 0)], 2)
            self.assertGreaterEqual(lo_all[(2, 25, 1)], 9)

            # Tampered DAG: inflated pure_to=9 on concatenation [[5,1,3]]_2 + [[5,1,3]]_2 -> [[25,1,9]]_2
            p_dag = Path(td) / "bad_concat_dag.jsonl"
            p_dag.write_text(json.dumps({
                "id": "e-00001", "dir": "lower", "q": 2, "n": 25, "k": 1,
                "cell": "q2-n25-k1", "rule": "concatenation", "value": 9, "pure_to": 9,
                "parents": ["w-0002", "w-0002"],
            }) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "yields"):
                v.verify_dag(
                    p_dag, [2, 4], {2: 25, 4: 2},
                    {"w-0002": {"q": 2, "n": 5, "k": 1, "d": 3, "pure": True}}, {},
                    {(q, n, k): (1, v._quantum_singleton(n, k)) for q, mn in ((2, 25), (4, 2)) for n in range(1, mn + 1) for k in range(n + 1)},
                )

            # Tampered DAG: swapped parent order [outer_q4, inner_q2] on cross-q concatenation rejected.
            p_swap = Path(td) / "swap_concat_dag.jsonl"
            p_swap.write_text(json.dumps({
                "id": "e-00001", "dir": "lower", "q": 2, "n": 20, "k": 2,
                "cell": "q2-n20-k2", "rule": "concatenation", "value": 6, "pure_to": 2,
                "parents": ["w-0003", "w-0004"],
            }) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "inner alphabet"):
                v.verify_dag(
                    p_swap, [2, 4], {2: 20, 4: 5},
                    {
                        "w-0003": {"q": 4, "n": 5, "k": 1, "d": 3, "pure": True},
                        "w-0004": {"q": 2, "n": 4, "k": 2, "d": 2, "pure": True},
                    }, {},
                    {(q, n, k): (1, v._quantum_singleton(n, k)) for q, mn in ((2, 20), (4, 5)) for n in range(1, mn + 1) for k in range(n + 1)},
                )

    def test_19_algebraic_witnesses_and_gzip_upper_certificates(self) -> None:
        import gzip as _gzip

        alg_steane_713 = {
            "id": "a-0001",
            "kind": "css_cyclic_bch",
            "q": 2,
            "p": 2,
            "m": 1,
            "n": 7,
            "k": 1,
            "d": 3,
            "pure": True,
            "n_cyc": 7,
            "extended": False,
            "Z_1": [1, 2, 4],
            "Z_2": [1, 2, 4],
            "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        }
        # DAG driven purely from algebraic seed a-0001 (same Steane [[7,1,3]]_2 closure as _css_713_valid_dag).
        alg_dag = []
        for edge in _css_713_valid_dag():
            e2 = dict(edge)
            e2["parents"] = ["a-0001" if p == "w-0001" else p for p in edge["parents"]]
            alg_dag.append(e2)

        with tempfile.TemporaryDirectory() as td:
            bdir = _make_mini_bundle(Path(td), [], [_sample_tiny_farkas_k1()], alg_dag, [2], 7)
            # Replace upper_certificates.jsonl with deterministic gzipped upper_certificates.jsonl.gz.
            up_plain = bdir / "data" / "upper_certificates.jsonl"
            up_gz = bdir / "data" / "upper_certificates.jsonl.gz"
            with up_gz.open("wb") as raw_f, _gzip.GzipFile(filename="", mode="wb", fileobj=raw_f, mtime=0) as gz:
                gz.write(up_plain.read_bytes())
            up_plain.unlink()

            # Write algebraic_witnesses.jsonl and update bounds_table.json summary + cells from replay.
            alg_path = bdir / "data" / "algebraic_witnesses.jsonl"
            alg_path.write_text(json.dumps(alg_steane_713) + "\n", encoding="utf-8")
            lo_all, hi_all = v.replay_textbook_grid(
                [2], 7, [alg_steane_713], [v.verify_farkas_record(_sample_tiny_farkas_k1())]
            )
            cells = {f"q2-n{n}-k{k}": [lo_all[(2, n, k)], hi_all[(2, n, k)]] for n in range(1, 8) for k in range(n + 1)}
            exact_c = sum(1 for a, b in cells.values() if a == b)
            bt = {
                "summary": {
                    "qs": [2],
                    "max_n": 7,
                    "max_n_by_q": {"2": 7},
                    "total_cells": len(cells),
                    "exact_cells": exact_c,
                    "open_cells": len(cells) - exact_c,
                    "conflicts": 0,
                    "lower_witnesses": 0,
                    "algebraic_witnesses": 1,
                    "upper_certificates": 1,
                    "propagation_edges": len(alg_dag),
                },
                "cells": cells,
            }
            bt_path = bdir / "data" / "bounds_table.json"
            bt_path.write_text(json.dumps(bt), encoding="utf-8")
            _resign_manifest(bdir)

            # 1. Clean verification passes with gzipped upper certs + algebraic witness.
            res = v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)
            self.assertTrue(res["ok"])
            self.assertEqual(res["algebraic_witnesses"], 1)
            self.assertEqual(res["upper_certificates"], 1)

            # 2. Tampering algebraic witness d (3 -> 4) rejected even with re-signed manifest.
            bad_alg = dict(alg_steane_713)
            bad_alg["d"] = 4
            alg_path.write_text(json.dumps(bad_alg) + "\n", encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaises(ValueError):
                v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)
            alg_path.write_text(json.dumps(alg_steane_713) + "\n", encoding="utf-8")

            # 3. Missing/wrong summary.algebraic_witnesses rejected.
            bad_bt = json.loads(json.dumps(bt))
            bad_bt["summary"]["algebraic_witnesses"] = 2
            bt_path.write_text(json.dumps(bad_bt), encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "algebraic_witnesses"):
                v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)
            bt_path.write_text(json.dumps(bt), encoding="utf-8")

            # 4. Ambiguous dual upper files (.jsonl AND .jsonl.gz) rejected fail-closed.
            up_plain.write_text(json.dumps(_sample_tiny_farkas_k1()) + "\n", encoding="utf-8")
            _resign_manifest(bdir)
            with self.assertRaisesRegex(ValueError, "Ambiguous upper certificates"):
                v.verify_bundle(bdir, None, 1, 10.0, skip_lower=True)

    def test_20_gen_concat_dag_and_tampers(self) -> None:
        # 1. Exact 2-parent gen_concat: [[5, 1, 3]]_2 + [[5, 1, 3]]_16 -> [[25, 9, 3]]_2 (pure_to=3)
        d_new, pt_new = v._apply_lower_rule(
            "gen_concat", 2, 30,
            [(2, 5, 1, 3, 3), (16, 5, 1, 3, 3)],
            (25, 9),
        )
        self.assertEqual((d_new, pt_new), (3, 3))

        # 2. Exact 3-parent gen_concat: [[4, 2, 2]]_2 + [[5, 1, 3]]_4 + [[5, 3, 2]]_4 -> [[20, 8, 3]]_2 (pure_to=3)
        d_new3, pt_new3 = v._apply_lower_rule(
            "gen_concat", 2, 30,
            [(2, 4, 2, 2, 2), (4, 5, 1, 3, 3), (4, 5, 3, 2, 2)],
            (20, 8),
        )
        self.assertEqual((d_new3, pt_new3), (3, 3))

        # 3. Degenerate outer_2 (pt_o2 = 1 < d_o2 = 2) with K_2 >= 1 yields pure_to = min(3, 2*1) = 2 < d = 3!
        d_deg, pt_deg = v._apply_lower_rule(
            "gen_concat", 2, 30,
            [(2, 4, 2, 2, 2), (4, 5, 1, 3, 3), (4, 5, 3, 2, 1)],
            (20, 8),
        )
        self.assertEqual((d_deg, pt_deg), (3, 2))

        # 4. Replay parity on multi-alphabet grid [2, 4, 16]:
        #    [[5, 1, 3]]_2 + [[5, 1, 3]]_16 -> [[25, 9, 3]]_2;
        #    [[4, 2, 2]]_2 + [[5, 1, 3]]_4 + [[5, 3, 2]]_4 -> [[20, 8, 3]]_2!
        lo_all, _ = v.replay_textbook_grid(
            [2, 4, 16], {2: 25, 4: 5, 16: 5},
            [
                {"q": 2, "n": 5, "k": 1, "d": 3, "pure": True},
                {"q": 2, "n": 4, "k": 2, "d": 2, "pure": True},
                {"q": 16, "n": 5, "k": 1, "d": 3, "pure": True},
                {"q": 4, "n": 5, "k": 1, "d": 3, "pure": True},
                {"q": 4, "n": 5, "k": 3, "d": 2, "pure": True},
            ],
            [],
        )
        self.assertGreaterEqual(lo_all[(2, 25, 9)], 3)
        self.assertGreaterEqual(lo_all[(2, 20, 8)], 3)

        # 4b. 2-parent gen_concat when q^{k_1} is NOT in qs (e.g. qs=[2, 4], inner [[6,4,2]]_2,
        #     r_1=2 -> q^{r_1}=4 in qs, while q^{k_1}=16 is absent): both rule and replay must yield [[18,14,2]]_2.
        d_2p_no_q2, pt_2p_no_q2 = v._apply_lower_rule(
            "gen_concat", 2, 18,
            [(2, 6, 4, 2, 2), (4, 3, 1, 2, 2)],
            (18, 14),
        )
        self.assertEqual((d_2p_no_q2, pt_2p_no_q2), (2, 2))
        lo_2p, _ = v.replay_textbook_grid(
            [2, 4], {2: 18, 4: 3},
            [
                {"q": 2, "n": 6, "k": 4, "d": 2, "pure": True},
                {"q": 4, "n": 3, "k": 1, "d": 2, "pure": True},
            ],
            [],
        )
        self.assertGreaterEqual(lo_2p[(2, 18, 14)], 2)

        # 5. Adversarial tampers:
        # A. Degenerate outer_1 (pt_o1 == 1) MUST be rejected!
        with self.assertRaisesRegex(ValueError, "outer_1 invalid"):
            v._apply_lower_rule(
                "gen_concat", 2, 30,
                [(2, 4, 2, 2, 2), (4, 5, 1, 3, 1), (4, 5, 3, 2, 2)],
                (20, 8),
            )
        # B. Wrong outer_1 alphabet (q_o1=8 instead of 2^(5-1)=16) rejected!
        with self.assertRaisesRegex(ValueError, "outer_1 alphabet"):
            v._apply_lower_rule(
                "gen_concat", 2, 30,
                [(2, 5, 1, 3, 3), (8, 5, 1, 3, 3)],
                (25, 9),
            )
        # C. Mismatched outer_2 length rejected!
        with self.assertRaisesRegex(ValueError, "outer_2 invalid"):
            v._apply_lower_rule(
                "gen_concat", 2, 30,
                [(2, 4, 2, 2, 2), (4, 5, 1, 3, 3), (4, 4, 2, 2, 2)],
                (20, 6),
            )
        # D. Wrong k_target rejected!
        with self.assertRaisesRegex(ValueError, "parameter mismatch"):
            v._apply_lower_rule(
                "gen_concat", 2, 30,
                [(2, 5, 1, 3, 3), (16, 5, 1, 3, 3)],
                (25, 10),
            )
        # E. Inflated pure_to in DAG rejected!
        with tempfile.TemporaryDirectory() as td:
            p_dag = Path(td) / "bad_gc_dag.jsonl"
            p_dag.write_text(json.dumps({
                "id": "e-00001", "dir": "lower", "q": 2, "n": 20, "k": 8,
                "cell": "q2-n20-k8", "rule": "gen_concat", "value": 3, "pure_to": 3,
                "parents": ["w-0001", "w-0002", "w-0003"],
            }) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "yields"):
                v.verify_dag(
                    p_dag, [2, 4], {2: 20, 4: 5},
                    {
                        "w-0001": {"q": 2, "n": 4, "k": 2, "d": 2, "pure": True},
                        "w-0002": {"q": 4, "n": 5, "k": 1, "d": 3, "pure": True},
                        "w-0003": {"q": 4, "n": 5, "k": 3, "d": 2, "pure": False},
                    },
                    {},
                    {(q, n, k): (1, v._quantum_singleton(n, k)) for q, mn in ((2, 20), (4, 5)) for n in range(1, mn + 1) for k in range(n + 1)},
                )

    def test_21_css_general_p_bz_and_verified_automorphisms(self) -> None:
        # 1. Exact CSS decoupling equivalence vs symplectic-gauge-scrambled non-CSS copies
        #    across pure, degenerate, k=0, k>=1, binary and non-binary codes.
        #    A. [[7, 1, 3]]_2 pure CSS (and its degenerate lengthened [[8, 1, 3]]_2).
        for base in (_css_713_block(), _lengthen_with_ancilla_z(_css_713_block())):
            r_css = self._verify_lower(base)
            r_gau = self._verify_lower(_apply_random_symp_gauge(base, seed=2101))
            self.assertEqual(r_css["is_pure"], base["pure"])
            self.assertEqual(r_gau["is_pure"], base["pure"])
            bad = copy.deepcopy(base)
            bad["d"] = 4
            with self.assertRaisesRegex(ValueError, "FAIL stage=dist"):
                self._verify_lower(bad)

        #    B. Non-binary p=3 CSS [[9, 1, 3]]_3? Use Shor-like / ternary Golay-subcode or
        #       self-dual CSS [[4, 0, 3]]_3 (tetracode [4, 2, 3]_3: H_X = H_Z = [[1,1,1,0],[0,1,2,1]]).
        tetra = [[1, 1, 1, 0], [0, 1, 2, 1]]
        z4 = [0, 0, 0, 0]
        rec_t4 = {
            "id": "w-0001", "q": 3, "p": 3, "m": 1, "n": 4, "k": 0, "d": 3, "pure": True,
            "H_X": [list(r) for r in tetra] + [list(z4) for _ in range(2)],
            "H_Z": [list(z4) for _ in range(2)] + [list(r) for r in tetra],
        }
        self.assertTrue(self._verify_lower(rec_t4)["is_pure"])
        self.assertTrue(self._verify_lower(_apply_random_symp_gauge(rec_t4, seed=2102))["is_pure"])
        # Direct raw C++ test at d=4 (exceeds Quantum Singleton 3, accepted by raw checker up to n+1).
        t4_lines = ["BLOCK_SYMP t_t4_bad 3 1 4 0 4 10.0"] + [
            " ".join(str(x) for x in rec_t4["H_X"][i] + rec_t4["H_Z"][i]) for i in range(4)
        ]
        pr_t4 = _run_raw_cpp("\n".join(t4_lines) + "\n")
        self.assertIn("FAIL stage=self_dual", pr_t4.stdout)

        #    C. Non-binary p=3 general-p multi-IS BZ test: [[12, 0, 6]]_3 extended ternary Golay CSS
        #       ([12, 6, 6]_3 Euclidean self-dual: H_X = H_Z = [I_6 | P_6] where P_6 is Paley circulant).
        paley_rows = [
            [0, 1, 1, 1, 1, 1],
            [1, 0, 1, 2, 2, 1],
            [1, 1, 0, 1, 2, 2],
            [1, 2, 1, 0, 1, 2],
            [1, 2, 2, 1, 0, 1],
            [1, 1, 2, 2, 1, 0],
        ]
        golay3 = [[1 if i == j else 0 for j in range(6)] + paley_rows[i] for i in range(6)]
        z12 = [0] * 12
        rec_g12 = {
            "id": "w-0001", "q": 3, "p": 3, "m": 1, "n": 12, "k": 0, "d": 6, "pure": True,
            "H_X": [list(r) for r in golay3] + [list(z12) for _ in range(6)],
            "H_Z": [list(z12) for _ in range(6)] + [list(r) for r in golay3],
        }
        res_g12 = self._verify_lower(rec_g12)
        self.assertTrue(res_g12["is_pure"])
        # Gauge-scrambled non-CSS [[12, 0, 6]]_3 forces non-CSS p=3 BZ or subsets!
        rec_g12_gau = _apply_random_symp_gauge(rec_g12, seed=2103)
        res_g12_gau = self._verify_lower(rec_g12_gau)
        self.assertTrue(res_g12_gau["is_pure"])
        rec_g12_bad = copy.deepcopy(rec_g12)
        rec_g12_bad["d"] = 7
        with self.assertRaisesRegex(ValueError, "FAIL stage=self_dual"):
            self._verify_lower(rec_g12_bad)

        #    D. Non-binary p=5 CSS self-dual [[12, 0, 6]]_5? Use [[6, 0, 4]]_5 ([6, 3, 4]_5 self-dual:
        #       G = [I_3 | A] with A^T A = -I_3 = 4 I_3 mod 5: A = [[0,2,2],[2,0,2],[2,2,0]] -> A^2 = [[3,4,4],...],
        #       use [[2, 1, 1], [1, 2, 4], [1, 4, 2]]? Check: 4+1+1=6=1, 2+2+4=8; use cyclic [[0,1,2],[2,0,1],[1,2,0]]?
        #       Actually [[2, 0, 0]]? Use exact [[6, 0, 4]]_5: rows [1,0,0, 1,2,2], [0,1,0, 2,4,1], [0,0,1, 2,1,4]:
        #       dot(r0,r0)=1+1+4+4=10=0; dot(r1,r1)=1+4+16+1=22!=0 -> use 1+4+1+4=10! [1,0,0, 2,2,1], [0,1,0, 2,3,4], [0,0,1, 4,2,3]?
        #       dot(r0,r0)=1+4+4+1=0, dot(r1,r1)=1+4+9+16=30=0, dot(r2,r2)=1+16+4+9=30=0,
        #       dot(r0,r1)=4+6+4=14!=0 -> flip signs: r0=[1,0,0, 1,2,2], r1=[0,1,0, 2,1,3], r2=[0,0,1, 2,3,1]:
        #       dot(r0,r0)=1+1+4+4=0, dot(r1,r1)=1+4+1+9=15=0, dot(r2,r2)=1+4+9+1=15=0,
        #       dot(r0,r1)=2+2+6=10=0, dot(r0,r2)=2+6+2=10=0, dot(r1,r2)=4+3+3=10=0! EXACT!)
        s6_p5 = [
            [1, 0, 0, 1, 2, 2],
            [0, 1, 0, 2, 1, 3],
            [0, 0, 1, 2, 3, 1],
        ]
        z6 = [0] * 6
        rec_p5 = {
            "id": "w-0001", "q": 5, "p": 5, "m": 1, "n": 6, "k": 0, "d": 4, "pure": True,
            "H_X": [list(r) for r in s6_p5] + [list(z6) for _ in range(3)],
            "H_Z": [list(z6) for _ in range(3)] + [list(r) for r in s6_p5],
        }
        self.assertTrue(self._verify_lower(rec_p5)["is_pure"])
        self.assertTrue(self._verify_lower(_apply_random_symp_gauge(rec_p5, seed=2104))["is_pure"])
        p5_lines = ["BLOCK_SYMP t_p5_bad 5 1 6 0 5 10.0"] + [
            " ".join(str(x) for x in rec_p5["H_X"][i] + rec_p5["H_Z"][i]) for i in range(6)
        ]
        pr_p5 = _run_raw_cpp("\n".join(p5_lines) + "\n")
        self.assertIn("FAIL stage=self_dual", pr_p5.stdout)

        # 2. BLOCK_SYMP_AUTO positive PERM & MONO tests + fail-closed adversarial tampers!
        #    [[5, 1, 3]]_2 has exact cyclic shift PERM [1, 2, 3, 4, 0] and exact symplectic MONO
        #    (cyclic shift + Hadamard [[0,1],[1,0]] on every qubit? Wait: [[5,1,3]] is cyclic in XZZXI,
        #    not Hadamard-invariant; use cyclic shift + identity L_s = [[1,0],[0,1]], AND on [[7,1,3]]_2
        #    CSS self-dual, global Hadamard L_s = [[0,1],[1,0]] on all 7 qubits IS a true MONO automorphism!)
        w5 = _five_qubit_513_block()
        w5_rows = [" ".join(str(x) for x in w5["H_X"][i] + w5["H_Z"][i]) for i in range(4)]

        # 2a. Valid PERM cyclic shift on [[5, 1, 3]]_2 -> PASS at d=3, FAIL at d=4.
        pr_ok = _run_raw_cpp("\n".join([
            "BLOCK_SYMP_AUTO t_perm_ok 2 1 5 1 3 10.0 1",
            *w5_rows,
            "PERM 1 2 3 4 0",
        ]) + "\n")
        self.assertEqual(pr_ok.returncode, 0, pr_ok.stdout + pr_ok.stderr)
        self.assertIn("PASS ", pr_ok.stdout)
        self.assertIn("is_pure=1", pr_ok.stdout)

        pr_fail_d = _run_raw_cpp("\n".join([
            "BLOCK_SYMP_AUTO t_perm_d4 2 1 5 1 4 10.0 1",
            *w5_rows,
            "PERM 1 2 3 4 0",
        ]) + "\n")
        self.assertEqual(pr_fail_d.returncode, 0, pr_fail_d.stdout + pr_fail_d.stderr)
        self.assertIn("FAIL stage=dist", pr_fail_d.stdout)

        # 2b. Valid MONO global Hadamard on [[7, 1, 3]]_2 CSS self-dual code (swaps X <-> Z on all 7 sites).
        w7 = _css_713_block()
        w7_rows = [" ".join(str(x) for x in w7["H_X"][i] + w7["H_Z"][i]) for i in range(6)]
        had7 = " ".join(["0 1 1 0"] * 7)
        pr_mono_ok = _run_raw_cpp("\n".join([
            "BLOCK_SYMP_AUTO t_mono_ok 2 1 7 1 3 10.0 1",
            *w7_rows,
            f"MONO 0 1 2 3 4 5 6 {had7}",
        ]) + "\n")
        self.assertEqual(pr_mono_ok.returncode, 0, pr_mono_ok.stdout + pr_mono_ok.stderr)
        self.assertIn("PASS ", pr_mono_ok.stdout)
        self.assertIn("is_pure=1", pr_mono_ok.stdout)

        # 2c. Valid PERM on degenerate [[6, 1, 3]]_2 (cyclic shift on sites 1..5 fixing ancilla 0).
        w6d = _degenerate_613_block()
        w6d_rows = [" ".join(str(x) for x in w6d["H_X"][i] + w6d["H_Z"][i]) for i in range(5)]
        pr_deg = _run_raw_cpp("\n".join([
            "BLOCK_SYMP_AUTO t_deg_auto 2 1 6 1 3 10.0 1",
            *w6d_rows,
            "PERM 0 2 3 4 5 1",
        ]) + "\n")
        self.assertEqual(pr_deg.returncode, 0, pr_deg.stdout + pr_deg.stderr)
        self.assertIn("PASS ", pr_deg.stdout)
        self.assertIn("is_pure=0", pr_deg.stdout)

        # 2d. Adversarial tampers on BLOCK_SYMP_AUTO MUST FAIL CLOSED with stage=automorphism!
        #     (i) Non-bijective permutation (duplicate target 0).
        pr_dup = _run_raw_cpp("\n".join([
            "BLOCK_SYMP_AUTO t_bad_dup 2 1 5 1 3 10.0 1",
            *w5_rows,
            "PERM 0 0 2 3 4",
        ]) + "\n")
        self.assertIn("FAIL stage=automorphism", pr_dup.stdout)

        #     (ii) Valid bijection that is NOT an automorphism of [[5, 1, 3]]_2 (swap 0 and 1).
        pr_notaut = _run_raw_cpp("\n".join([
            "BLOCK_SYMP_AUTO t_bad_perm 2 1 5 1 3 10.0 1",
            *w5_rows,
            "PERM 1 0 2 3 4",
        ]) + "\n")
        self.assertIn("FAIL stage=automorphism", pr_notaut.stdout)

        #     (iii) MONO with non-symplectic local matrix [[1, 0], [0, 0]] (singular).
        bad_local = "1 0 0 0 " + " ".join(["0 1 1 0"] * 6)
        pr_nonsymp = _run_raw_cpp("\n".join([
            "BLOCK_SYMP_AUTO t_bad_symp 2 1 7 1 3 10.0 1",
            *w7_rows,
            f"MONO 0 1 2 3 4 5 6 {bad_local}",
        ]) + "\n")
        self.assertIn("FAIL stage=automorphism", pr_nonsymp.stdout)

        #     (iv) MONO with symplectic local matrices that do NOT preserve rowspace(G)
        #          (Hadamard on qubit 0 only, identity on qubits 1..6 of [[7, 1, 3]]_2).
        bad_mono = "0 1 1 0 " + " ".join(["1 0 0 1"] * 6)
        pr_badmono = _run_raw_cpp("\n".join([
            "BLOCK_SYMP_AUTO t_bad_mono 2 1 7 1 3 10.0 1",
            *w7_rows,
            f"MONO 0 1 2 3 4 5 6 {bad_mono}",
        ]) + "\n")
        self.assertIn("FAIL stage=automorphism", pr_badmono.stdout)

        #     (v) Negative / excessive n_gens rejected at parse stage.
        pr_ng = _run_raw_cpp("BLOCK_SYMP_AUTO t_bad_ng 2 1 5 1 3 10.0 -1\n")
        self.assertEqual(pr_ng.returncode, 2)
        self.assertIn("FAIL stage=parse", pr_ng.stdout)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bundle-dir", type=Path, default=BUNDLE_ROOT)
    ap.add_argument("--checker", type=str, required=True)
    args = ap.parse_args()
    global CHECKER_BIN, REAL_BUNDLE_DIR, _REAL_LOWERS_CACHE
    CHECKER_BIN = args.checker
    REAL_BUNDLE_DIR = args.bundle_dir.resolve()
    _REAL_LOWERS_CACHE = None
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TamperTests)
    runner = unittest.TextTestRunner(verbosity=2)
    res = runner.run(suite)
    return 0 if res.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
