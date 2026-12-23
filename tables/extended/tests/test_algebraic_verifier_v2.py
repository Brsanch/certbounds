#!/usr/bin/env python3
"""Comprehensive positive, adversarial tamper-resistance, exact C++ distance_checker
cross-check, and Phase 2 / Grassl 0-conflict test suite for algebraic_verifier_v2.py.

Pure Python 3 stdlib only. Never modifies any bundle files on disk.
"""
from __future__ import annotations

import atexit
import copy
import html
import json
import math
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
BUNDLE_ROOT = HERE.parent
sys.path.insert(0, str(BUNDLE_ROOT))

import algebraic_verifier as av2  # noqa: E402
import verify as ext_verify  # noqa: E402

_ENV_CHECKER = os.environ.get("CERTBOUNDS_CHECKER", "").strip()
if _ENV_CHECKER and Path(_ENV_CHECKER).is_file():
    CHECKER_BIN = Path(_ENV_CHECKER)
else:
    _TMP_CHK_DIR = tempfile.TemporaryDirectory(prefix="certbounds-alg-v2-")
    atexit.register(_TMP_CHK_DIR.cleanup)
    CHECKER_BIN = Path(_TMP_CHK_DIR.name) / "distance_checker"
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
            str(BUNDLE_ROOT / "distance_checker.cpp"),
            "-o", str(CHECKER_BIN),
        ],
        check=True,
    )

PHASE2_BOUNDS_PATH = BUNDLE_ROOT / "data" / "bounds_table.json"
PHASE2_ALG_PATH = BUNDLE_ROOT / "data" / "algebraic_witnesses.jsonl"
_CACHE_ENV = os.environ.get("CERTBOUNDS_CODETABLES_CACHE", "").strip()
CODETABLES_CACHE_DIR = Path(_CACHE_ENV) if _CACHE_ENV else Path("__nonexistent_codetables_cache__")
PHASE3_SEEDS_PATH = PHASE2_ALG_PATH


# ---------------------------------------------------------------------------
# Small-matrix helpers for C++ distance_checker cross-checks (test-only)
# ---------------------------------------------------------------------------

def _run_cpp_checker(
    q: int, p: int, m: int, n: int, k: int, d: int, pure: bool,
    H_X: list[list[int]], H_Z: list[list[int]],
) -> tuple[bool, str]:
    rec = {
        "id": "w-9999", "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": pure,
        "H_X": H_X, "H_Z": H_Z,
    }
    ext_verify.validate_lower_record(rec, check_algebra=True)
    H_block = [rx + rz for rx, rz in zip(H_X, H_Z)]
    lines = [f"BLOCK_SYMP w-9999 {p} {m} {n} {k} {d} 15.000"]
    for row in H_block:
        lines.append(" ".join(str(x) for x in row))
    proc = subprocess.run(
        [str(CHECKER_BIN)],
        input="\n".join(lines) + "\n",
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    out = proc.stdout.strip()
    if proc.returncode != 0 or not out.startswith("w-9999 PASS "):
        raise AssertionError(f"C++ distance_checker failed: rc={proc.returncode} out={out!r} err={proc.stderr!r}")
    kv = dict(tok.split("=", 1) for tok in out.split()[2:] if "=" in tok)
    got_pure = kv.get("is_pure") == "1"
    if pure and not got_pure:
        raise AssertionError(f"Claimed pure=True but C++ measured is_pure=0: {out}")
    return got_pure, out


def _hermitian_to_fp_symp(F2: av2.FiniteFieldExt, q: int, p: int, m: int, H_q2: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
    deg = 2 * m
    def tr_fq_fp(u: int) -> int:
        acc = 0; cur = u
        for _ in range(m):
            acc = F2.add(acc, cur)
            cur = F2.pow(cur, p)
        return acc % p
    omega = next(x for x in range(1, F2.size) if F2.pow(x, q) != x)
    inv_denom = F2.inv(F2.sub(omega, F2.pow(omega, q)))
    def symp(x: int, y: int) -> int:
        diff = F2.sub(F2.mul(x, F2.pow(y, q)), F2.mul(F2.pow(x, q), y))
        return tr_fq_fp(F2.mul(diff, inv_denom))
    rem = [p ** j for j in range(deg)]
    e_bas: list[int] = []; f_bas: list[int] = []
    for _ in range(m):
        u = rem.pop(0)
        vi = next(i for i, c in enumerate(rem) if symp(u, c) != 0)
        v = rem.pop(vi)
        v = F2.scale_int(pow(symp(u, v), p - 2, p), v)
        nrem = []
        for w in rem:
            suw = symp(u, w); svw = symp(v, w)
            nrem.append(F2.add(F2.sub(w, F2.scale_int(suw, v)), F2.scale_int(svw, u)))
        e_bas.append(u); f_bas.append(v); rem = nrem
    cx = [[symp(elem, f_bas[a]) % p for a in range(m)] for elem in range(F2.size)]
    cz = [[symp(e_bas[a], elem) % p for a in range(m)] for elem in range(F2.size)]
    H_X: list[list[int]] = []; H_Z: list[list[int]] = []
    for row in H_q2:
        for mult in [p ** j for j in range(deg)]:
            rx: list[int] = []; rz: list[int] = []
            for val in row:
                pr = F2.mul(mult, val)
                rx.extend(cx[pr]); rz.extend(cz[pr])
            H_X.append(rx); H_Z.append(rz)
    return H_X, H_Z


def _fp_rref(mat: list[list[int]], p: int) -> tuple[list[list[int]], list[int]]:
    M = [[x % p for x in r] for r in mat]
    nrows = len(M); ncols = len(M[0]) if M else 0
    pivs: list[int] = []; rk = 0
    for c in range(ncols):
        if rk >= nrows: break
        piv = next((i for i in range(rk, nrows) if M[i][c] != 0), -1)
        if piv < 0: continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        M[rk] = [(v * inv) % p for v in M[rk]]
        for i in range(nrows):
            if i != rk and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [(M[i][j] - fac * M[rk][j]) % p for j in range(ncols)]
        pivs.append(c); rk += 1
    return M[:rk], pivs


def _fp_nullspace(mat: list[list[int]], p: int, ncols: int) -> list[list[int]]:
    if not mat:
        return [[1 if i == j else 0 for j in range(ncols)] for i in range(ncols)]
    R, pivs = _fp_rref(mat, p)
    pset = set(pivs)
    free = [c for c in range(ncols) if c not in pset]
    out = []
    for fc in free:
        v = [0] * ncols; v[fc] = 1
        for ri, pc in enumerate(pivs):
            v[pc] = (-R[ri][fc]) % p
        out.append(v)
    return out


def _fp_symp_ip(u: list[int], v: list[int], n_fp: int, p: int) -> int:
    return sum(u[i] * v[n_fp + i] - u[n_fp + i] * v[i] for i in range(n_fp)) % p


def _fp_symp_dual(S: list[list[int]], n_fp: int, p: int) -> list[list[int]]:
    eqs = [[(-row[n_fp + i]) % p for i in range(n_fp)] + [row[i] % p for i in range(n_fp)] for row in S]
    return _fp_nullspace(eqs, p, 2 * n_fp)


def _fp_intersect(A: list[list[int]], B: list[list[int]], p: int, ncols: int) -> list[list[int]]:
    return _fp_nullspace(_fp_nullspace(A, p, ncols) + _fp_nullspace(B, p, ncols), p, ncols)


def _symplectic_gs(vecs: list[list[int]], n_fp: int, p: int) -> tuple[list[list[int]], list[list[int]]]:
    rem = [list(v) for v in vecs]
    eb: list[list[int]] = []; fb: list[list[int]] = []
    while rem:
        u = rem.pop(0)
        vi = next(i for i, c in enumerate(rem) if _fp_symp_ip(u, c, n_fp, p) != 0)
        v = rem.pop(vi)
        inv = pow(_fp_symp_ip(u, v, n_fp, p), p - 2, p)
        v = [(x * inv) % p for x in v]
        nrem = []
        for w in rem:
            suw = _fp_symp_ip(u, w, n_fp, p); svw = _fp_symp_ip(v, w, n_fp, p)
            nrem.append([(w[i] - suw * v[i] + svw * u[i]) % p for i in range(2 * n_fp)])
        eb.append(u); fb.append(v); rem = nrem
    return eb, fb


def _cyclic_parity_fp(p: int, n: int, Z: list[int], F: av2.FiniteFieldExt, omega: int) -> list[list[int]]:
    raw = []
    for z in Z:
        vals = [F.pow(omega, (z * j) % n) for j in range(n)]
        for bit in range(F.deg):
            raw.append([(v // (p ** bit)) % p for v in vals])
    R, _ = _fp_rref(raw, p)
    return R


def _parse_grassl_html(raw: str, max_n: int) -> dict[tuple[int, int], tuple[int, int]]:
    out: dict[tuple[int, int], tuple[int, int]] = {}
    for tr_m in re.finditer(r"<TR>(.*?)</TR>", raw, re.S | re.I):
        tds = re.findall(r"<TD([^>]*)>(.*?)</TD>", tr_m.group(1), re.S | re.I)
        if not tds: continue
        first = html.unescape(re.sub(r"<[^>]+>", "", tds[0][1])).strip()
        if not first.isdigit(): continue
        n = int(first)
        if not (1 <= n <= max_n): continue
        for k, (_attrs, body) in enumerate(tds[1:]):
            if k > n: break
            txt = html.unescape(re.sub(r"<[^>]+>", "", body)).replace("\xa0", "").strip()
            m = re.fullmatch(r"(\d+)(?:-(\d+))?", txt)
            if not m: continue
            lo = int(m.group(1)); hi = int(m.group(2)) if m.group(2) else lo
            out[(n, k)] = (lo, hi)
    return out


# ---------------------------------------------------------------------------
# Canonical valid sample witnesses for all new families
# ---------------------------------------------------------------------------

def _sample_roos_css_21_3_4() -> dict:
    return {
        "id": "a-0501", "kind": "css_cyclic_bch",
        "q": 2, "p": 2, "m": 1, "n": 21, "k": 3, "d": 4, "pure": True,
        "n_cyc": 21, "extended": False,
        "Z_1": [1, 2, 3, 4, 6, 8, 11, 12, 16],
        "Z_2": [1, 2, 3, 4, 6, 8, 11, 12, 16],
        "ht1": {"z0": 1, "c1": 1, "c2": 5, "delta": 3, "J": [0, 2]},
        "ht2": {"z0": 1, "c1": 1, "c2": 5, "delta": 3, "J": [0, 2]},
    }


def _sample_elliptic_q3_15_9_3() -> dict:
    F9 = av2._get_field_ext(3, (2, 1, 1))
    sq9: dict[int, list[int]] = {}
    for y in range(9): sq9.setdefault(F9.mul(y, y), []).append(y)
    pts = []; curve = {}
    for a4 in range(1, 9):
        for a6 in range(9):
            pts = [[x, y] for x in range(9) for y in sq9.get(F9.add(F9.add(F9.pow(x, 3), F9.mul(a4, x)), a6), ())]
            if len(pts) == 15:
                curve = {"a1": 0, "a2": 0, "a3": 0, "a4": a4, "a6": a6}
                break
        if len(pts) == 15: break
    mons3 = av2._elliptic_weierstrass_monomials(3)
    H = [[F9.mul(F9.pow(x, i), F9.pow(y, j)) for x, y in pts] for (_, i, j) in mons3]
    Hq = [[F9.pow(v, 3) for v in row] for row in H]
    eqs = []
    for a in range(3):
        for b in range(a, 3):
            for bit in range(2):
                row = [((F9.mul(H[a][j], Hq[b][j])) // (3 ** bit)) % 3 for j in range(15)]
                if any(row): eqs.append(row)
    ns = _fp_nullspace(eqs, 3, 15)
    rng = random.Random(123)
    w = None
    for _ in range(500):
        vec = [0] * 15
        for bv in ns:
            c = rng.randrange(3)
            vec = [(vec[j] + c * bv[j]) % 3 for j in range(15)]
        if all(x != 0 for x in vec):
            w = vec; break
    assert w is not None
    return {
        "id": "a-0502", "kind": "elliptic_curve_ag",
        "q": 3, "p": 3, "m": 1, "n": 15, "k": 9, "d": 3, "pure": True,
        "t": 3, "mod_poly": [2, 1, 1], "curve": curve, "pts": pts, "w": w,
    }


def _sample_punctured_hermitian_q4() -> dict:
    F16 = av2._get_field_ext(2, (1, 1, 0, 0, 1))
    g16 = F16.exp_tbl[1]
    Z_p = [1, 2]
    u_punc = {(a + 4 * b) % 15 for a in Z_p for b in Z_p}
    eqs = [[(F16.pow(g16, (u * j) % 15) >> bit) & 1 for j in range(15)] for u in sorted(u_punc) for bit in range(4)]
    ns = _fp_nullspace(eqs, 2, 15)
    supp = None
    for mask in range(1, 1 << len(ns)):
        vec = [0] * 15
        for bi in range(len(ns)):
            if (mask >> bi) & 1: vec = [vec[j] ^ ns[bi][j] for j in range(15)]
        if 7 <= sum(vec) <= 13:
            supp = [j for j, v in enumerate(vec) if v]; break
    assert supp is not None
    return {
        "id": "a-0503", "kind": "punctured_hermitian_bch",
        "q": 4, "p": 2, "m": 2, "n": len(supp), "k": len(supp) - 4, "d": 3, "pure": True,
        "n_orig": 15, "r": 1, "Z": Z_p,
        "ht": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        "mod_poly": [1, 1, 0, 0, 1], "omega": g16, "support": supp, "w_vals": [1] * len(supp),
    }


def _sample_punctured_css_q2(steane: bool = False) -> dict:
    F16 = av2._get_field_ext(2, (1, 1, 0, 0, 1))
    g16 = F16.exp_tbl[1]
    Z_c = [1, 2, 4, 8]
    u_c = {(a + b) % 15 for a in Z_c for b in Z_c}
    eqs = [[(F16.pow(g16, (u * j) % 15) >> bit) & 1 for j in range(15)] for u in sorted(u_c) for bit in range(4)]
    ns = _fp_nullspace(eqs, 2, 15)
    supp = None
    for mask in range(1, 1 << len(ns)):
        vec = [0] * 15
        for bi in range(len(ns)):
            if (mask >> bi) & 1: vec = [vec[j] ^ ns[bi][j] for j in range(15)]
        if 8 <= sum(vec) <= 14:
            supp = [j for j, v in enumerate(vec) if v]; break
    assert supp is not None
    if steane:
        return {
            "id": "a-0504", "kind": "punctured_css_bch",
            "q": 2, "p": 2, "m": 1, "n": len(supp), "k": len(supp) - 4, "d": 2, "pure": True,
            "n_orig": 15, "Z_1": [], "Z_2": Z_c,
            "ht1": None, "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "mod_poly": [1, 1, 0, 0, 1], "omega": g16, "support": supp, "w_vals": None, "steane": True,
        }
    return {
        "id": "a-0505", "kind": "punctured_css_bch",
        "q": 2, "p": 2, "m": 1, "n": len(supp), "k": len(supp) - 8, "d": 3, "pure": True,
        "n_orig": 15, "Z_1": Z_c, "Z_2": Z_c,
        "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        "mod_poly": [1, 1, 0, 0, 1], "omega": g16, "support": supp, "w_vals": None, "steane": False,
    }


def _sample_catalytic_cx_herm() -> dict:
    return {
        "id": "a-0506", "kind": "catalytic_cx", "mode": "hermitian_constacyclic",
        "q": 3, "p": 3, "m": 1, "n": 17, "k": 2, "d": 5, "pure": False,
        "n_0": 8, "r": 1, "Z_0": [0, 1, 2, 3],
        "ht0": {"z0": 0, "c1": 1, "c2": 1, "delta": 5, "s": 0},
        "ht_clean": {"z0": 1, "c1": 1, "c2": 1, "delta": 2, "s": 0},
        "aux": {
            "aux_kind": "algebraic",
            "witness": {
                "id": "aux", "kind": "quantum_mds_grs", "submode": "hermitian_full",
                "q": 3, "p": 3, "m": 1, "n": 9, "k": 5, "d": 3, "pure": True, "r": 2,
            },
            "op": "none", "steps": 0,
        },
    }


def _sample_plotkin_q3() -> dict:
    return {
        "id": "a-0507", "kind": "plotkin_nested_cyclic",
        "q": 3, "p": 3, "m": 1, "n": 16, "k": 8, "d": 4, "pure": True,
        "n_base": 8, "r": 1, "Z_1": [1], "Z_2": [1, 2, 3],
        "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 2, "s": 0},
        "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 4, "s": 0},
    }


# ---------------------------------------------------------------------------
# Unit tests
# ---------------------------------------------------------------------------

class TestBackwardCompatibility(unittest.TestCase):
    def test_all_bundled_algebraic_witnesses_pass_v2(self) -> None:
        self.assertTrue(PHASE2_ALG_PATH.is_file(), f"Missing {PHASE2_ALG_PATH}")
        bt = json.loads(PHASE2_BOUNDS_PATH.read_text(encoding="utf-8"))
        expected_n = bt["summary"]["algebraic_witnesses"]
        res = av2.verify_algebraic_jsonl(PHASE2_ALG_PATH)
        self.assertGreaterEqual(len(res), 450)
        self.assertEqual(len(res), expected_n)
        self.assertEqual(res[0]["id"], "a-0001")
        self.assertEqual(res[-1]["id"], f"a-{expected_n:04d}")


class TestRoosCertificates(unittest.TestCase):
    def test_roos_positive_and_tamper(self) -> None:
        w = _sample_roos_css_21_3_4()
        res = av2.verify_algebraic_record(w)
        self.assertEqual((res["n"], res["k"], res["d"]), (21, 3, 4))

        # Tamper 1: too many gaps (J = [0, 3] has 2 gaps > delta - 2 = 1)
        bad = copy.deepcopy(w)
        bad["ht1"]["J"] = [0, 3]
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 2: J[0] != 0
        bad = copy.deepcopy(w)
        bad["ht1"]["J"] = [1, 2]
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 3: non-increasing J
        bad = copy.deepcopy(w)
        bad["ht1"]["J"] = [0, 2, 2]
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 4: gcd(c2, n) != 1
        bad = copy.deepcopy(w)
        bad["ht1"]["c2"] = 3
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 5: mixing s and J keys
        bad = copy.deepcopy(w)
        bad["ht1"]["s"] = 0
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 6: overclaimed d = 5
        bad = copy.deepcopy(w)
        bad["d"] = 5
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)


class TestQuantumMdsGrs(unittest.TestCase):
    def test_all_submodes_positive_and_tamper(self) -> None:
        valid = [
            {"id": "a-0601", "kind": "quantum_mds_grs", "submode": "euclidean_affine", "q": 5, "p": 5, "m": 1, "n": 5, "k": 1, "d": 3, "pure": True, "r": 2},
            {"id": "a-0602", "kind": "quantum_mds_grs", "submode": "euclidean_projective_odd", "q": 5, "p": 5, "m": 1, "n": 6, "k": 0, "d": 4, "pure": True, "r": 3},
            {"id": "a-0603", "kind": "quantum_mds_grs", "submode": "hermitian_full", "q": 4, "p": 2, "m": 2, "n": 16, "k": 10, "d": 4, "pure": True, "r": 3},
            {"id": "a-0604", "kind": "quantum_mds_grs", "submode": "hermitian_full", "q": 4, "p": 2, "m": 2, "n": 17, "k": 9, "d": 5, "pure": True, "r": 4},
            {"id": "a-0605", "kind": "quantum_mds_grs", "submode": "hermitian_norm_cosets", "q": 4, "p": 2, "m": 2, "n": 15, "k": 11, "d": 3, "pure": True, "r": 2, "s": 3, "include_zero": False},
            {"id": "a-0606", "kind": "quantum_mds_grs", "submode": "hermitian_norm_cosets", "q": 4, "p": 2, "m": 2, "n": 16, "k": 10, "d": 4, "pure": True, "r": 3, "s": 3, "include_zero": True},
            {"id": "a-0607", "kind": "quantum_mds_grs", "submode": "parity_d2", "q": 2, "p": 2, "m": 1, "n": 6, "k": 4, "d": 2, "pure": True, "r": 1},
            {"id": "a-0608", "kind": "quantum_mds_grs", "submode": "parity_d2", "q": 3, "p": 3, "m": 1, "n": 5, "k": 3, "d": 2, "pure": True, "r": 1},
        ]
        for rec in valid:
            av2.verify_algebraic_record(rec)

        # Reject binary [[3, 1, 2]]_2 on euclidean_affine and parity_d2!
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record({"id": "a-0609", "kind": "quantum_mds_grs", "submode": "euclidean_affine", "q": 2, "p": 2, "m": 1, "n": 3, "k": 1, "d": 2, "pure": True, "r": 1})
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record({"id": "a-0610", "kind": "quantum_mds_grs", "submode": "parity_d2", "q": 2, "p": 2, "m": 1, "n": 5, "k": 3, "d": 2, "pure": True, "r": 1})
        # Reject even q on euclidean_projective_odd
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record({"id": "a-0611", "kind": "quantum_mds_grs", "submode": "euclidean_projective_odd", "q": 4, "p": 2, "m": 2, "n": 5, "k": 1, "d": 3, "pure": True, "r": 2})
        # Reject r > s - 1 when include_zero=False
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record({"id": "a-0612", "kind": "quantum_mds_grs", "submode": "hermitian_norm_cosets", "q": 4, "p": 2, "m": 2, "n": 15, "k": 9, "d": 4, "pure": True, "r": 3, "s": 3, "include_zero": False})


class TestEllipticCurveAg(unittest.TestCase):
    def test_positive_and_tamper(self) -> None:
        w = _sample_elliptic_q3_15_9_3()
        res = av2.verify_algebraic_record(w)
        self.assertEqual((res["n"], res["k"], res["d"]), (15, 9, 3))

        # Tamper 1: singular curve (a4=0 in char 3 -> Delta=0)
        bad = copy.deepcopy(w)
        bad["curve"]["a4"] = 0
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 2: overclaimed d = 4 > t = 3
        bad = copy.deepcopy(w)
        bad["d"] = 4
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 3: non-F_3 weight
        bad = copy.deepcopy(w)
        bad["w"][0] = 3  # in F_9 \ F_3
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 4: flip one weight breaking orthogonality
        bad = copy.deepcopy(w)
        bad["w"][0] = 2 if bad["w"][0] == 1 else 1
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 5: duplicate point
        bad = copy.deepcopy(w)
        bad["pts"][1] = bad["pts"][0]
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)


class TestPuncturedCodes(unittest.TestCase):
    def test_punctured_hermitian_positive_and_tamper(self) -> None:
        w = _sample_punctured_hermitian_q4()
        av2.verify_algebraic_record(w)

        # Tamper 1: non-primitive omega = 1
        bad = copy.deepcopy(w); bad["omega"] = 1
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 2: change one coordinate in support -> breaks puncture orthogonality!
        bad = copy.deepcopy(w)
        missing = next(i for i in range(15) if i not in bad["support"])
        bad["support"] = sorted(bad["support"][:-1] + [missing])
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 3: weight outside F_4^*
        bad = copy.deepcopy(w)
        F16 = av2._get_field_ext(2, (1, 1, 0, 0, 1))
        non_f4 = next(u for u in range(1, 16) if F16.pow(u, 4) != u)
        bad["w_vals"][0] = non_f4
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

    def test_punctured_css_and_steane_positive_and_tamper(self) -> None:
        w = _sample_punctured_css_q2(steane=False)
        av2.verify_algebraic_record(w)
        ws = _sample_punctured_css_q2(steane=True)
        av2.verify_algebraic_record(ws)

        # Tamper: non-null w_vals for q=2
        bad = copy.deepcopy(w); bad["w_vals"] = [1] * w["n"]
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper: overclaimed d on Steane
        bad = copy.deepcopy(ws); bad["d"] = 3
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)


class TestCatalyticCxPlotkinQr(unittest.TestCase):
    def test_catalytic_cx_positive_and_tamper(self) -> None:
        w = _sample_catalytic_cx_herm()
        res = av2.verify_algebraic_record(w)
        self.assertEqual((res["n"], res["k"], res["d"], res["pure"]), (17, 2, 5, False))

        # Tamper 1: claim pure=True when d=5 > d_a=3!
        bad = copy.deepcopy(w); bad["pure"] = True
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 2: nested catalytic_cx inside aux forbidden!
        bad = copy.deepcopy(w); bad["aux"]["witness"] = copy.deepcopy(w)
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 3: auxiliary k_a < e (e=2, make aux k_a=1 by using r=4? Use q=3 n=4 r=1? No, n=3 r=1 -> k_a=1 < 2!)
        bad = copy.deepcopy(w)
        bad["aux"]["witness"] = {
            "id": "aux", "kind": "quantum_mds_grs", "submode": "euclidean_affine",
            "q": 3, "p": 3, "m": 1, "n": 3, "k": 1, "d": 2, "pure": True, "r": 1,
        }
        bad["n"] = 11; bad["d"] = 4
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 4: direct_sum aux works cleanly!
        w_ds = copy.deepcopy(w)
        p_unit = {
            "witness": {
                "id": "aux", "kind": "quantum_mds_grs", "submode": "euclidean_affine",
                "q": 3, "p": 3, "m": 1, "n": 3, "k": 1, "d": 2, "pure": True, "r": 1,
            },
            "op": "none", "steps": 0,
        }
        w_ds["aux"] = {"aux_kind": "direct_sum", "parts": [p_unit, copy.deepcopy(p_unit)]}
        w_ds["n"] = 14; w_ds["d"] = 4
        av2.verify_algebraic_record(w_ds)

        # Tamper 5: overclaim d=5 on direct_sum with d_a=2 (d_clean + d_a = 4 < 5)
        bad = copy.deepcopy(w_ds); bad["d"] = 5
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

    def test_plotkin_positive_and_tamper(self) -> None:
        w = _sample_plotkin_q3()
        av2.verify_algebraic_record(w)

        # Tamper 1: Z_2 contains element of -3*Z_1 = {5}
        bad = copy.deepcopy(w)
        bad["Z_2"] = [1, 2, 3, 5]; bad["k"] = 6
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 2: Z_1 not subset of Z_2
        bad = copy.deepcopy(w)
        bad["Z_2"] = [2, 3, 4]
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

        # Tamper 3: overclaimed d = 5 > min(2*2, 4) = 4
        bad = copy.deepcopy(w); bad["d"] = 5
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record(bad)

    def test_qr_extended_positive_and_tamper(self) -> None:
        av2.verify_algebraic_record({"id": "a-0701", "kind": "qr_extended_selfdual", "mode": "binary_ext_qr", "q": 2, "p": 2, "m": 1, "n": 24, "k": 0, "d": 8, "pure": True, "n_0": 23})
        av2.verify_algebraic_record({"id": "a-0702", "kind": "qr_extended_selfdual", "mode": "binary_ext_qr", "q": 2, "p": 2, "m": 1, "n": 48, "k": 0, "d": 12, "pure": True, "n_0": 47})
        av2.verify_algebraic_record({"id": "a-0703", "kind": "qr_extended_selfdual", "mode": "f4_hermitian_ext_qr", "q": 2, "p": 2, "m": 1, "n": 6, "k": 0, "d": 4, "pure": True, "n_0": 5})
        av2.verify_algebraic_record({"id": "a-0703", "kind": "qr_extended_selfdual", "mode": "f4_hermitian_ext_qr", "q": 2, "p": 2, "m": 1, "n": 14, "k": 0, "d": 6, "pure": True, "n_0": 13})
        av2.verify_algebraic_record({"id": "a-0703", "kind": "qr_extended_selfdual", "mode": "f4_hermitian_ext_qr", "q": 2, "p": 2, "m": 1, "n": 30, "k": 0, "d": 8, "pure": True, "n_0": 29})

        # Reject impossible [[4,0,3]]_2 and non-Hermitian n_0 == 3 mod 8 (n_0=3, 11)
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record({"id": "a-0703", "kind": "qr_extended_selfdual", "mode": "f4_hermitian_ext_qr", "q": 2, "p": 2, "m": 1, "n": 4, "k": 0, "d": 3, "pure": True, "n_0": 3})
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record({"id": "a-0703", "kind": "qr_extended_selfdual", "mode": "f4_hermitian_ext_qr", "q": 2, "p": 2, "m": 1, "n": 12, "k": 0, "d": 6, "pure": True, "n_0": 11})
        # Reject composite n_0 = 15 (7 mod 8) and n_0 = 21 (5 mod 8)
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record({"id": "a-0704", "kind": "qr_extended_selfdual", "mode": "binary_ext_qr", "q": 2, "p": 2, "m": 1, "n": 16, "k": 0, "d": 4, "pure": True, "n_0": 15})
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record({"id": "a-0704", "kind": "qr_extended_selfdual", "mode": "f4_hermitian_ext_qr", "q": 2, "p": 2, "m": 1, "n": 22, "k": 0, "d": 6, "pure": True, "n_0": 21})
        # Reject wrong residue mod 8
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record({"id": "a-0705", "kind": "qr_extended_selfdual", "mode": "binary_ext_qr", "q": 2, "p": 2, "m": 1, "n": 12, "k": 0, "d": 4, "pure": True, "n_0": 11})
        # Reject overclaimed d (16 at n_0=47 binary; 8 at n_0=13 f4_hermitian)
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record({"id": "a-0706", "kind": "qr_extended_selfdual", "mode": "binary_ext_qr", "q": 2, "p": 2, "m": 1, "n": 48, "k": 0, "d": 16, "pure": True, "n_0": 47})
        with self.assertRaises(ValueError):
            av2.verify_algebraic_record({"id": "a-0706", "kind": "qr_extended_selfdual", "mode": "f4_hermitian_ext_qr", "q": 2, "p": 2, "m": 1, "n": 14, "k": 0, "d": 8, "pure": True, "n_0": 13})


class TestCppDistanceCheckerCrossChecks(unittest.TestCase):
    """Verify explicit check matrices of every new algebraic family with C++ distance_checker."""

    @unittest.skipUnless(CHECKER_BIN.is_file(), "distance_checker binary not found")
    def test_exact_cpp_crosschecks(self) -> None:
        # 1. Roos CSS [[21, 3, 4]]_2
        w_r = _sample_roos_css_21_3_4()
        av2.verify_algebraic_record(w_r)
        F64 = av2._get_field_ext(2, (1, 1, 0, 0, 0, 0, 1))
        g21 = F64.pow(F64.exp_tbl[1], 3)
        H21 = _cyclic_parity_fp(2, 21, w_r["Z_1"], F64, g21)
        z21 = [0] * 21
        _run_cpp_checker(2, 2, 1, 21, 3, 4, True, H21 + [z21] * len(H21), [z21] * len(H21) + H21)

        # 2. Elliptic Curve AG [[15, 9, 3]]_3
        w_e = _sample_elliptic_q3_15_9_3()
        av2.verify_algebraic_record(w_e)
        F9 = av2._get_field_ext(3, (2, 1, 1))
        norm_lift9 = {F9.pow(v, 4): v for v in range(1, 9)}
        mons3 = av2._elliptic_weierstrass_monomials(3)
        H_e = [[F9.mul(norm_lift9[w_e["w"][j]], F9.mul(F9.pow(x, i), F9.pow(y, jj))) for j, (x, y) in enumerate(w_e["pts"])] for (_, i, jj) in mons3]
        hx, hz = _hermitian_to_fp_symp(F9, 3, 3, 1, H_e)
        _run_cpp_checker(3, 3, 1, 15, 9, 3, True, hx, hz)

        # 3. Punctured Hermitian BCH [[8, 4, 3]]_4
        w_ph = _sample_punctured_hermitian_q4()
        av2.verify_algebraic_record(w_ph)
        F16 = av2._get_field_ext(2, (1, 1, 0, 0, 1))
        H_ph = [[F16.pow(w_ph["omega"], (z * j) % 15) for j in w_ph["support"]] for z in w_ph["Z"]]
        hx, hz = _hermitian_to_fp_symp(F16, 4, 2, 2, H_ph)
        _run_cpp_checker(4, 2, 2, w_ph["n"], w_ph["k"], w_ph["d"], True, hx, hz)

        # 4. Twisted Hermitian Plotkin (odd q=3!) [[16, 8, 4]]_3
        w_pl = _sample_plotkin_q3()
        av2.verify_algebraic_record(w_pl)
        g9 = F9.exp_tbl[1]
        alpha_tw = next(x for x in range(1, 9) if F9.pow(x, 4) == 2)
        neg_aq = F9.neg(F9.pow(alpha_tw, 3))
        H1 = [[F9.pow(g9, (z * j) % 8) for j in range(8)] for z in w_pl["Z_1"]]
        H2 = [[F9.pow(g9, (z * j) % 8) for j in range(8)] for z in w_pl["Z_2"]]
        H_pl = [r + [0] * 8 for r in H1] + [[F9.mul(neg_aq, v) for v in r] + list(r) for r in H2]
        hx, hz = _hermitian_to_fp_symp(F9, 3, 3, 1, H_pl)
        _run_cpp_checker(3, 3, 1, 16, 8, 4, True, hx, hz)

        # 5. Catalytic CX Hermitian (odd k_a - e = 3!) [[17, 2, 5]]_3
        w_cx = _sample_catalytic_cx_herm()
        av2.verify_algebraic_record(w_cx)
        H_c0 = [[F9.pow(g9, (z * j) % 8) for j in range(8)] for z in [0, 1, 2, 3]]
        hx0, hz0 = _hermitian_to_fp_symp(F9, 3, 3, 1, H_c0)
        C0_s = _fp_symp_dual([rx + rz for rx, rz in zip(hx0, hz0)], 8, 3)
        C0_d = _fp_symp_dual(C0_s, 8, 3)
        H0 = _fp_intersect(C0_s, C0_d, 3, 16)
        Rh, _ = _fp_rref(H0, 3)
        comp1 = []; span1 = list(Rh)
        for v in C0_d:
            Rt, _ = _fp_rref(span1 + [v], 3)
            if len(Rt) > len(span1): comp1.append(v); span1 = Rt
        e1, f1 = _symplectic_gs(comp1, 8, 3)
        w_bas = e1 + f1
        H_aux9 = [[F9.pow(x, a) for x in range(9)] for a in range(2)]
        hxa, hza = _hermitian_to_fp_symp(F9, 3, 3, 1, H_aux9)
        SA9 = [rx + rz for rx, rz in zip(hxa, hza)]
        SA9_d = _fp_symp_dual(SA9, 9, 3)
        Rsa, _ = _fp_rref(SA9, 3)
        comp2 = []; span2 = list(Rsa)
        for v in SA9_d:
            Rt, _ = _fp_rref(span2 + [v], 3)
            if len(Rt) > len(span2): comp2.append(v); span2 = Rt
        e2, f2 = _symplectic_gs(comp2, 9, 3)
        SA_p = SA9 + e2[2:]
        b_bas = e2[:2] + [[(-x) % 3 for x in r] for r in f2[:2]]
        def cat_s(v0, va): return v0[:8] + va[:9] + v0[8:] + va[9:]
        P_gens = [cat_s(v0, [0] * 18) for v0 in C0_s] + [cat_s([0] * 16, va) for va in SA_p] + [cat_s(w, b) for w, b in zip(w_bas, b_bas)]
        Pb, _ = _fp_rref(P_gens, 3)
        Sb = _fp_symp_dual(Pb, 17, 3)
        got_pure, _ = _run_cpp_checker(3, 3, 1, 17, 2, 5, False, [r[:17] for r in Sb], [r[17:] for r in Sb])
        self.assertFalse(got_pure)  # Confirm genuine degenerate stabilizer witness!

        # 6. F_4 Hermitian extended QR codes (n_0 == 5 mod 8): n_0=5 -> [[6,0,4]]_2, n_0=13 -> [[14,0,6]]_2
        for n0, d_exp, deg_ext, irred_poly in (
            (5, 4, 4, (1, 1, 0, 0, 1)),
            (13, 6, 12, (1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1)),
        ):
            Fext = av2._get_field_ext(2, irred_poly)
            ord_f = (1 << deg_ext) - 1
            alpha = next(Fext.pow(x, ord_f // n0) for x in range(2, 1 << deg_ext) if Fext.pow(x, ord_f // n0) != 1)
            omega = next(Fext.pow(x, ord_f // 3) for x in range(2, 1 << deg_ext) if Fext.pow(x, ord_f // 3) != 1)
            f4_map = {0: (0, 0), 1: (1, 0), omega: (0, 1), Fext.add(1, omega): (1, 1)}
            Q_set = {(x * x) % n0 for x in range(1, n0)}
            poly = [1]
            for j in sorted(Q_set):
                rt = Fext.pow(alpha, j)
                newp = [0] * (len(poly) + 1)
                for idx_c, c in enumerate(poly):
                    newp[idx_c + 1] = Fext.add(newp[idx_c + 1], c)
                    newp[idx_c] = Fext.add(newp[idx_c], Fext.mul(c, rt))
                poly = newp
            ev_poly = [0] * (len(poly) + 1)
            for idx_c, c in enumerate(poly):
                ev_poly[idx_c + 1] = Fext.add(ev_poly[idx_c + 1], c)
                ev_poly[idx_c] = Fext.add(ev_poly[idx_c], c)
            H4_qr = [[0] * (n0 + 1) for _ in range((n0 - 1) // 2)]
            for sh in range((n0 - 1) // 2):
                for idx_c, c in enumerate(ev_poly):
                    H4_qr[sh][idx_c + sh] = c
            H4_qr.append([1] * (n0 + 1))
            hx_qr, hz_qr = [], []
            for row in H4_qr:
                for mult in (1, omega):
                    rx, rz = [], []
                    for c in row:
                        bx, bz = f4_map[Fext.mul(mult, c)]
                        rx.append(bx); rz.append(bz)
                    hx_qr.append(rx); hz_qr.append(rz)
            av2.verify_algebraic_record({
                "id": "a-0709", "kind": "qr_extended_selfdual", "mode": "f4_hermitian_ext_qr",
                "q": 2, "p": 2, "m": 1, "n": n0 + 1, "k": 0, "d": d_exp, "pure": True, "n_0": n0,
            })
            got_p, _ = _run_cpp_checker(2, 2, 1, n0 + 1, 0, d_exp, True, hx_qr, hz_qr)
            self.assertTrue(got_p)


class TestPhase3SeedsZeroConflicts(unittest.TestCase):
    @unittest.skipUnless(PHASE3_SEEDS_PATH.is_file(), "data/algebraic_witnesses.jsonl not present")
    def test_verify_all_phase3_seeds_and_zero_conflicts(self) -> None:
        items = av2.verify_algebraic_jsonl(PHASE3_SEEDS_PATH)
        self.assertGreater(len(items), 0)
        # Check canonical IDs start at a-0001 and are contiguous
        for idx, res in enumerate(items, 1):
            self.assertEqual(res["id"], f"a-{idx:04d}")

        bt = json.loads(PHASE2_BOUNDS_PATH.read_text(encoding="utf-8"))
        cells = bt["cells"]
        grassl_files = {2: 256, 3: 100, 4: 100, 5: 100, 7: 100, 8: 100}
        grassl = {}
        for q, mx in grassl_files.items():
            fp = CODETABLES_CACHE_DIR / f"ct_q{q}_n{mx}.html"
            if fp.is_file():
                grassl[q] = _parse_grassl_html(fp.read_text(encoding="utf-8", errors="replace"), mx)

        for res in items:
            q, n, k, d = res["q"], res["n"], res["k"], res["d"]
            p2_hi = cells[f"q{q}-n{n}-k{k}"][1]
            self.assertLessEqual(d, p2_hi, f"Phase 2 d_hi conflict on {res['id']} {(q,n,k)}: {d} > {p2_hi}")
            if q in grassl and (n, k) in grassl[q]:
                g_hi = grassl[q][(n, k)][1]
                self.assertLessEqual(d, g_hi, f"Grassl d_hi conflict on {res['id']} {(q,n,k)}: {d} > {g_hi}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
