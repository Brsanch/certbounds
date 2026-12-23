#!/usr/bin/env python3
"""Comprehensive positive, adversarial tamper-resistance, and cross-table test suite
for algebraic_verifier.py.

Pure Python 3 stdlib only. Never modifies any Phase 1 bundle files.
"""

from __future__ import annotations

import copy
import html
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

THIS_DIR = Path(__file__).resolve().parent
BUNDLE_ROOT = THIS_DIR.parent
sys.path.insert(0, str(BUNDLE_ROOT))
import algebraic_verifier as av  # noqa: E402

PHASE1_BOUNDS_PATH = BUNDLE_ROOT / "data" / "bounds_table.json"
_CACHE_ENV = os.environ.get("CERTBOUNDS_CODETABLES_CACHE", "").strip()
CODETABLES_CACHE_DIR = Path(_CACHE_ENV) if _CACHE_ENV else Path("__nonexistent_codetables_cache__")


# ---------------------------------------------------------------------------
# Test-only witness construction helpers (never part of verifier TCB)
# ---------------------------------------------------------------------------

def _cyclotomic_cosets(modulus: int, mult: int, residue_mod: tuple[int, int] | None = None) -> list[list[int]]:
    seen: set[int] = set()
    cosets: list[list[int]] = []
    for x in range(modulus):
        if x in seen:
            continue
        if residue_mod is not None and x % residue_mod[0] != residue_mod[1]:
            continue
        orbit: list[int] = []
        cur = x
        while cur not in seen:
            seen.add(cur)
            orbit.append(cur)
            cur = (cur * mult) % modulus
        cosets.append(sorted(orbit))
    return cosets


def _find_best_ht_cert(zeros: set[int], n_len: int, step: int = 1) -> tuple[int, dict[str, int]]:
    """Find a strong valid Hartmann-Tzeng certificate (z0, c1, c2, delta, s) for test witnesses."""
    n_mod = step * n_len
    best_d = 0
    best_cert: dict[str, int] = {}
    c1_cands = [c for c in range(1, min(n_len, 12)) if math.gcd(c, n_len) == 1]
    c2_cands = [c for c in range(1, min(n_len, 16)) if math.gcd(c, n_len) == 1]
    for c1 in c1_cands:
        for z0 in sorted(zeros):
            # Only start at the beginning of a run in direction c1 (unless full).
            if ((z0 - c1 * step) % n_mod) in zeros and len(zeros) < n_len:
                continue
            run = 1
            while ((z0 + run * c1 * step) % n_mod) in zeros and run < n_len:
                run += 1
            delta = run + 1
            if delta > best_d and delta <= min(n_len, len(zeros) + 1):
                best_d = delta
                best_cert = {"z0": z0, "c1": c1, "c2": 1, "delta": delta, "s": 0}
            if run >= 2:
                for c2 in c2_cands:
                    if c2 == c1:
                        continue
                    s = 0
                    while delta + s + 1 <= min(n_len, len(zeros) + 1):
                        ok = True
                        base = (z0 + (s + 1) * c2 * step) % n_mod
                        for i in range(run):
                            if ((base + i * c1 * step) % n_mod) not in zeros:
                                ok = False
                                break
                        if not ok:
                            break
                        s += 1
                    if s >= 1 and delta + s > best_d:
                        best_d = delta + s
                        best_cert = {"z0": z0, "c1": c1, "c2": c2, "delta": delta, "s": s}
    if not best_cert:
        raise RuntimeError("Failed to find HT cert")
    return best_d, best_cert


def _hermitian_affine_points(F2: av.FiniteFieldExt, q: int) -> list[list[int]]:
    Q = F2.size
    pts: list[list[int]] = []
    for x in range(Q):
        rhs = F2.pow(x, q + 1)
        for y in range(Q):
            if F2.add(F2.pow(y, q), y) == rhs:
                pts.append([x, y])
    return pts


def _parse_grassl_html(raw: str, max_n: int) -> dict[tuple[int, int], tuple[int, int]]:
    out: dict[tuple[int, int], tuple[int, int]] = {}
    for tr_m in re.finditer(r"<TR>(.*?)</TR>", raw, re.S | re.I):
        tds = re.findall(r"<TD([^>]*)>(.*?)</TD>", tr_m.group(1), re.S | re.I)
        if not tds:
            continue
        first = html.unescape(re.sub(r"<[^>]+>", "", tds[0][1])).strip()
        if not first.isdigit():
            continue
        n = int(first)
        if not (1 <= n <= max_n):
            continue
        for k, (_attrs, body) in enumerate(tds[1:]):
            if k > n:
                break
            txt = html.unescape(re.sub(r"<[^>]+>", "", body)).replace("\xa0", "").strip()
            if not txt:
                continue
            m = re.fullmatch(r"(\d+)(?:-(\d+))?", txt)
            if not m:
                continue
            lo = int(m.group(1))
            hi = int(m.group(2)) if m.group(2) else lo
            out[(n, k)] = (lo, hi)
    return out


# ---------------------------------------------------------------------------
# Canonical valid sample witnesses (one per kind)
# ---------------------------------------------------------------------------

def _sample_css_steane_713() -> dict:
    return {
        "id": "a-0001",
        "kind": "css_cyclic_bch",
        "q": 2, "p": 2, "m": 1,
        "n": 7, "k": 1, "d": 3, "pure": True,
        "n_cyc": 7, "extended": False,
        "Z_1": [1, 2, 4],
        "Z_2": [1, 2, 4],
        "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
    }


def _sample_css_ext_804() -> dict:
    return {
        "id": "a-0002",
        "kind": "css_cyclic_bch",
        "q": 2, "p": 2, "m": 1,
        "n": 8, "k": 0, "d": 4, "pure": True,
        "n_cyc": 7, "extended": True,
        "Z_1": [1, 2, 4],
        "Z_2": [1, 2, 4],
        "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
    }


def _sample_hermitian_q3_1044() -> dict:
    # [[10, 4, 4]]_3 QMDS Hermitian constacyclic code (r = 4 | q + 1, N = 40)
    return {
        "id": "a-0003",
        "kind": "hermitian_constacyclic_bch",
        "q": 3, "p": 3, "m": 1,
        "n": 10, "k": 4, "d": 4, "pure": True,
        "r": 4,
        "Z": [1, 5, 9],
        "ht": {"z0": 1, "c1": 1, "c2": 1, "delta": 4, "s": 0},
    }


def _sample_steane_31_16_5() -> dict:
    # Steane's headline [[31, 16, 5]]_2 enlargement: Z_1 = C_1, Z_2 = C_1 U C_3
    return {
        "id": "a-0004",
        "kind": "steane_enlargement_cyclic",
        "q": 2, "p": 2, "m": 1,
        "n": 31, "k": 16, "d": 5, "pure": True,
        "Z_1": [1, 2, 4, 8, 16],
        "Z_2": [1, 2, 3, 4, 6, 8, 12, 16, 17, 24],
        "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 5, "s": 0},
    }


def _sample_rm_q2_16_6_4() -> dict:
    return {
        "id": "a-0005",
        "kind": "reed_muller_css",
        "q": 2, "p": 2, "m": 1,
        "n": 16, "k": 6, "d": 4, "pure": True,
        "s": 4, "r1": 2, "r2": 2,
    }


def _sample_hermitian_ag_full_q3() -> dict:
    # [[27, 17, 3]]_3 full unweighted Hermitian curve AG code (t = 5, m_deg = 7 = q^2 - 2)
    return {
        "id": "a-0006",
        "kind": "hermitian_curve_ag",
        "submode": "full_unweighted",
        "q": 3, "p": 3, "m": 1,
        "n": 27, "k": 17, "d": 3, "pure": True,
        "t": 5,
    }


def _sample_hermitian_ag_weighted_q3() -> dict:
    # Explicit weighted_points verification for [[27, 17, 3]]_3 over F_9 = F_3[x]/(x^2 + 1)
    mod_poly = [1, 0, 1]
    F2 = av._get_field_ext(3, tuple(mod_poly))
    pts = _hermitian_affine_points(F2, 3)
    assert len(pts) == 27
    # Uniform scalar weight 2 in F_3^* (still orthogonal since scaling by constant preserves 0).
    return {
        "id": "a-0007",
        "kind": "hermitian_curve_ag",
        "submode": "weighted_points",
        "q": 3, "p": 3, "m": 1,
        "n": 27, "k": 17, "d": 3, "pure": True,
        "t": 5,
        "mod_poly": mod_poly,
        "pts": pts,
        "w": [2] * 27,
    }


def _find_nonuniform_weighted_hermitian_q3() -> dict:
    """Build a genuinely non-uniformly weighted punctured Hermitian AG code over F_9 (q=3).

    Uses a 24-point subset (puncturing one x-fiber of 3 points, wait: actually take x in F_9*
    of size 8 -> 24 points!) where for fixed x, sum_{y^3+y=x^4} y^j is 0 for j<2 and -1 for j=2;
    and for x in F_9*, sum_{x in F_9*} x^i == 0 iff 8 does not divide i (and i != 0)!
    Wait: for i == 0, sum_{x in F_9*} x^0 = 8 = 2 != 0 mod 3, so we solve for non-uniform
    F_3^* weights w(x) (constant on each x-fiber) so that sum_x w(x) * x^i = 0 for relevant i!
    Actually even cleaner: pick any fiber-constant weights w_x in {1, 2} = F_3^* on 24 or 18 points!
    """
    mod_poly = [1, 0, 1]  # F_9 = F_3[x]/(x^2 + 1)
    F2 = av._get_field_ext(3, tuple(mod_poly))
    # Group the 27 affine points by x in F_9.
    fibers: dict[int, list[list[int]]] = {x: [] for x in range(9)}
    for x, y in _hermitian_affine_points(F2, 3):
        fibers[x].append([x, y])
    # For x != 0 (8 fibers), x^4 in {1, 2} = F_3^*: 4 elements have x^4 = 1, 4 have x^4 = 2.
    # Take the 4 fibers with x^4 = 1 (12 points) plus the 4 fibers with x^4 = 2 (12 points),
    # or take 6 fibers (18 points) + solve exact orthogonality on t = 5 (m_deg = 7, d = 3, [[18, 8, 3]]_3)!
    #Wait: for t = 5 (mons: 1, x, y, x^2, xy), max y-degree in H_a * H_b^3 is 2, wait:
    # y^3 = x^4 - y, so y * y^3 = x^4 y - y^2 -> y^2 coeff is -1 -> fiber sum is +1!
    # Therefore we need sum_{x in S} w_x * x^k = 0 for all k in {0, 1, 2, 3, 4, 5, 6, 7}!
    # Actually let's check t = 6 (m_deg = 8, d_goppa = 4!) on 27 points with fiber weights w_x in {1, 2}!
    # Wait: for t = 6 (1, x, y, x^2, xy, y^2), y^2 * (y^2)^3 = y^2(x^4 - y)^2 has x^8 y^2 term,
    # and sum_{x in F_9} w_x * x^8 = sum_{x != 0} w_x! If we set w_x = 1 for x in S1 (3 fibers),
    # w_x = 2 for x in S2 (3 fibers)... let's search small fiber-weight patterns over F_3^*!
    # On 27 points: x in F_9 (9 fibers). Let's check if any w_x in {1, 2}^9 makes t = 6 orthogonal!
    # For a fixed x, fiber sum of x^a y^b (y^3)^c is only a polynomial in x; let's check directly!
    all_pts = _hermitian_affine_points(F2, 3)
    # Try punctured 18-point subset (6 fibers of x where x^2 in F_3? No, x in F_9 \ F_3 has 6 elements!):
    # Wait: sum_{x in F_9 \ F_3} x^k:
    # For k = 0: 6 = 0 mod 3!
    # For k = 1..7: sum_{F_9} x^k - sum_{F_3} x^k = 0 - sum_{F_3} x^k!
    # sum_{F_3} x^k is 0 unless k in {2, 4, 6}! So we can weight F_3 fibers by 2 and F_9\F_3 by 1?
    # Check: 2 * sum_{F_3} x^k + 1 * sum_{F_9\F_3} x^k = sum_{F_9} x^k + sum_{F_3} x^k != 0 at k=2.
    # Instead, take ALL 27 points and test non-uniform weights w in {1, 2}^27 for t = 5, OR
    # take the 9 fibers with non-uniform weights within each fiber!
    # Wait: for ANY fixed x, the 3 points (x, y_0), (x, y_1), (x, y_2) satisfy y_i^3 + y_i = x^4.
    # Even simpler: multiply EVERY fiber by 1 EXCEPT we drop a subset of 3 points?
    # Let's just solve linear equations for w in F_3^{27} or check all 2^9 fiber patterns for t=5,6!
    basis_6 = av._hermitian_weierstrass_monomials(3, 6)
    basis_5 = av._hermitian_weierstrass_monomials(3, 5)
    for t_try, basis in ((6, basis_6), (5, basis_5)):
        # Test subsets of fibers of size 9 (27 pts) or 6 (18 pts) with non-uniform fiber weights {1, 2}.
        for mask in range(1, 3**9):
            # Ternary digits: 0 = omit fiber, 1 = weight 1, 2 = weight 2.
            tmp = mask
            fw = []
            for _ in range(9):
                fw.append(tmp % 3)
                tmp //= 3
            if 1 not in fw or 2 not in fw:
                continue  # require genuinely non-uniform weights!
            pts = []
            w_vec = []
            for x in range(9):
                if fw[x] != 0:
                    for pt in fibers[x]:
                        pts.append(pt)
                        w_vec.append(fw[x])
            n = len(pts)
            m_deg = basis[-1][0]
            if n <= m_deg or 2 * t_try > n:
                continue
            H = [[F2.mul(F2.pow(x, i), F2.pow(y, j)) for x, y in pts] for (_, i, j) in basis]
            H_q = [[F2.pow(v, 3) for v in row] for row in H]
            ok = True
            for a in range(t_try):
                for b in range(a, t_try):
                    acc = 0
                    for j_idx in range(n):
                        term = F2.mul(w_vec[j_idx], F2.mul(H[a][j_idx], H_q[b][j_idx]))
                        if term:
                            acc = F2.add(acc, term)
                    if acc != 0:
                        ok = False
                        break
                if not ok:
                    break
            if ok and F2.rank(H) == t_try:
                g = 3
                d_goppa = m_deg - (2 * g - 2)
                return {
                    "id": "a-0008",
                    "kind": "hermitian_curve_ag",
                    "submode": "weighted_points",
                    "q": 3, "p": 3, "m": 1,
                    "n": n, "k": n - 2 * t_try, "d": d_goppa, "pure": True,
                    "t": t_try,
                    "mod_poly": mod_poly,
                    "pts": pts,
                    "w": w_vec,
                }
    raise RuntimeError("Could not construct non-uniform weighted Hermitian code")


# ---------------------------------------------------------------------------
# Unit tests
# ---------------------------------------------------------------------------

class TestStrictJsonAndHeader(unittest.TestCase):
    def test_reject_floats_and_nonfinite_and_duplicate_keys(self) -> None:
        base = json.dumps(_sample_css_steane_713())
        self.assertIsInstance(av.load_strict_json(base), dict)

        for bad_json in (
            '{"a": 1.0}',
            '{"a": 1e2}',
            '{"a": NaN}',
            '{"a": Infinity}',
            '{"a": -Infinity}',
            '{"d": 3, "d": 5}',
        ):
            with self.assertRaises(ValueError, msg=bad_json):
                av.load_strict_json(bad_json)

    def test_reject_bool_in_int_and_int_in_bool(self) -> None:
        w = _sample_css_steane_713()
        for field in ("q", "p", "m", "n", "k", "d", "n_cyc"):
            bad = copy.deepcopy(w)
            bad[field] = True
            with self.assertRaises(ValueError, msg=field):
                av.verify_algebraic_record(bad)
        for field in ("pure", "extended"):
            bad = copy.deepcopy(w)
            bad[field] = 1
            with self.assertRaises(ValueError, msg=field):
                av.verify_algebraic_record(bad)
        # Bool inside nested ht dict and Z_1 list
        bad_ht = copy.deepcopy(w)
        bad_ht["ht1"]["c1"] = True
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_ht)
        bad_z = copy.deepcopy(w)
        bad_z["Z_1"] = [True, 2, 4]
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_z)

    def test_reject_extra_missing_keys_and_bad_ids(self) -> None:
        w = _sample_css_steane_713()
        extra = copy.deepcopy(w)
        extra["note"] = "sneaky"
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(extra)

        missing = copy.deepcopy(w)
        del missing["ht2"]
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(missing)

        extra_ht = copy.deepcopy(w)
        extra_ht["ht1"]["extra"] = 0
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(extra_ht)

        for bad_id in ("w-0001", "u-0001", "a-001", "a-0001x", "", 123):
            bad = copy.deepcopy(w)
            bad["id"] = bad_id
            with self.assertRaises(ValueError, msg=repr(bad_id)):
                av.verify_algebraic_record(bad)

        bad_kind = copy.deepcopy(w)
        bad_kind["kind"] = "bogus_kind"
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_kind)

    def test_reject_bad_prime_power_and_singleton_and_k0_impure(self) -> None:
        w = _sample_css_steane_713()
        # Composite p = 4, m = 1, q = 4
        bad_p = copy.deepcopy(w)
        bad_p.update({"p": 4, "m": 1, "q": 4})
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_p)

        # Mismatched q != p**m
        bad_q = copy.deepcopy(w)
        bad_q["q"] = 4
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_q)

        # DoS huge m
        dos_m = copy.deepcopy(w)
        dos_m["m"] = 10**9
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(dos_m)

        # d = 1 forbidden
        bad_d1 = copy.deepcopy(w)
        bad_d1["d"] = 1
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_d1)

        # d > quantum Singleton
        bad_ds = copy.deepcopy(w)
        bad_ds["d"] = 5
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_ds)

        # k == 0 with pure=False forbidden
        ext = _sample_css_ext_804()
        ext["pure"] = False
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(ext)


class TestCssCyclicBch(unittest.TestCase):
    def test_positive_symmetric_asymmetric_extended_and_ht(self) -> None:
        # [[7, 1, 3]]_2 symmetric
        r1 = av.verify_algebraic_record(_sample_css_steane_713())
        self.assertEqual((r1["q"], r1["n"], r1["k"], r1["d"], r1["pure"]), (2, 7, 1, 3, True))

        # [[7, 1, 3]]_2 conservative pure=False allowed for k >= 1
        w_cons = _sample_css_steane_713()
        w_cons["pure"] = False
        r_cons = av.verify_algebraic_record(w_cons)
        self.assertFalse(r_cons["pure"])
        self.assertTrue(r_cons["derived"]["pure_certified"])

        # [[8, 0, 4]]_2 binary extended with odd-distance +1 parity lift
        r2 = av.verify_algebraic_record(_sample_css_ext_804())
        self.assertEqual((r2["q"], r2["n"], r2["k"], r2["d"], r2["pure"]), (2, 8, 0, 4, True))
        self.assertEqual(r2["derived"]["d1_ht"], 3)
        self.assertEqual(r2["derived"]["d1_eff"], 4)

        # [[7, 0, 3]]_2 asymmetric self-dual: Z_1 = {0,1,2,4}, Z_2 = {1,2,4}
        w_asym = {
            "id": "a-0010", "kind": "css_cyclic_bch",
            "q": 2, "p": 2, "m": 1, "n": 7, "k": 0, "d": 3, "pure": True,
            "n_cyc": 7, "extended": False,
            "Z_1": [0, 1, 2, 4], "Z_2": [1, 2, 4],
            "ht1": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        }
        r_asym = av.verify_algebraic_record(w_asym)
        self.assertEqual(r_asym["derived"]["d_bound"], 3)

        # [[32, 10, 6]]_2 extended binary BCH (n_cyc = 31, Z = C_1 U C_3)
        z31 = sorted([1, 2, 4, 8, 16, 3, 6, 12, 24, 17])
        w_32 = {
            "id": "a-0011", "kind": "css_cyclic_bch",
            "q": 2, "p": 2, "m": 1, "n": 32, "k": 10, "d": 6, "pure": True,
            "n_cyc": 31, "extended": True,
            "Z_1": z31, "Z_2": z31,
            "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 5, "s": 0},
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 5, "s": 0},
        }
        r_32 = av.verify_algebraic_record(w_32)
        self.assertEqual(r_32["d"], 6)

        # Genuine Hartmann-Tzeng (s >= 1) strictly beating plain BCH (across all coprime c1):
        # q=2, n_cyc=63, Z=[5,9,10,17,18,20,34,36,40]: max plain BCH is 3, HT(9, 1, 8, 3, 1) -> 4!
        # ({9, 10} and {17, 18} with gcd(8, 63) == 1)
        w_ht_q2 = {
            "id": "a-0012", "kind": "css_cyclic_bch",
            "q": 2, "p": 2, "m": 1, "n": 63, "k": 45, "d": 4, "pure": True,
            "n_cyc": 63, "extended": False,
            "Z_1": [5, 9, 10, 17, 18, 20, 34, 36, 40],
            "Z_2": [5, 9, 10, 17, 18, 20, 34, 36, 40],
            "ht1": {"z0": 9, "c1": 1, "c2": 8, "delta": 3, "s": 1},
            "ht2": {"z0": 9, "c1": 1, "c2": 8, "delta": 3, "s": 1},
        }
        r_ht2 = av.verify_algebraic_record(w_ht_q2)
        self.assertEqual((r_ht2["q"], r_ht2["n"], r_ht2["k"], r_ht2["d"]), (2, 63, 45, 4))

        # q=3, n_cyc=40, Z=[2,5,6,14,15,18]: max plain BCH is 3, HT(5, 1, 9, 3, 1) -> 4!
        w_ht_q3 = {
            "id": "a-0018", "kind": "css_cyclic_bch",
            "q": 3, "p": 3, "m": 1, "n": 40, "k": 28, "d": 4, "pure": True,
            "n_cyc": 40, "extended": False,
            "Z_1": [2, 5, 6, 14, 15, 18],
            "Z_2": [2, 5, 6, 14, 15, 18],
            "ht1": {"z0": 5, "c1": 1, "c2": 9, "delta": 3, "s": 1},
            "ht2": {"z0": 5, "c1": 1, "c2": 9, "delta": 3, "s": 1},
        }
        r_ht3 = av.verify_algebraic_record(w_ht_q3)
        self.assertEqual((r_ht3["q"], r_ht3["n"], r_ht3["k"], r_ht3["d"]), (3, 40, 28, 4))

        # Non-binary q=3 CSS cyclic: n=13, 3-cosets: {1,3,9}, -{1,3,9}={12,10,4}
        # Z = {1,3,9} has c1=2 (gcd(2,13)=1): 1,3 (len 2 -> d=3), [[13, 7, 3]]_3!
        w_q3 = {
            "id": "a-0013", "kind": "css_cyclic_bch",
            "q": 3, "p": 3, "m": 1, "n": 13, "k": 7, "d": 3, "pure": True,
            "n_cyc": 13, "extended": False,
            "Z_1": [1, 3, 9], "Z_2": [1, 3, 9],
            "ht1": {"z0": 1, "c1": 2, "c2": 1, "delta": 3, "s": 0},
            "ht2": {"z0": 1, "c1": 2, "c2": 1, "delta": 3, "s": 0},
        }
        r_q3 = av.verify_algebraic_record(w_q3)
        self.assertEqual((r_q3["q"], r_q3["n"], r_q3["k"], r_q3["d"]), (3, 13, 7, 3))

    def test_adversarial_tampers(self) -> None:
        base = _sample_css_steane_713()

        # 1. gcd(n_cyc, p) != 1
        bad = copy.deepcopy(base)
        bad.update({"n": 6, "n_cyc": 6, "k": 0, "Z_1": [1, 2, 4], "Z_2": [1, 2, 4]})
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 2. Non-closed cyclotomic set (drop 4 from {1, 2, 4})
        bad = copy.deepcopy(base)
        bad.update({"k": 3, "Z_1": [1, 2], "Z_2": [1, 2]})
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 3. CSS dual containment violation (Z_1 cap (-Z_2) != empty)
        bad = copy.deepcopy(base)
        bad["Z_2"] = [3, 5, 6]  # -Z_2 == {4, 2, 1} == Z_1!
        bad["ht2"] = {"z0": 5, "c1": 1, "c2": 1, "delta": 3, "s": 0}
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 4. 0 in both Z_1 and Z_2 violates dual containment
        bad = copy.deepcopy(base)
        bad.update({"n": 15, "n_cyc": 15, "k": 5, "Z_1": [0, 1, 2, 4, 8], "Z_2": [0, 1, 2, 4, 8]})
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 5. extended=True with q != 2
        bad_q3 = {
            "id": "a-0014", "kind": "css_cyclic_bch",
            "q": 3, "p": 3, "m": 1, "n": 14, "k": 6, "d": 3, "pure": True,
            "n_cyc": 13, "extended": True,
            "Z_1": [1, 3, 9], "Z_2": [1, 3, 9],
            "ht1": {"z0": 1, "c1": 2, "c2": 1, "delta": 3, "s": 0},
            "ht2": {"z0": 1, "c1": 2, "c2": 1, "delta": 3, "s": 0},
        }
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_q3)

        # 6. extended=True with 0 in Z_1
        bad_ext0 = {
            "id": "a-0015", "kind": "css_cyclic_bch",
            "q": 2, "p": 2, "m": 1, "n": 16, "k": 6, "d": 4, "pure": True,
            "n_cyc": 15, "extended": True,
            "Z_1": [0, 1, 2, 4, 8], "Z_2": [1, 2, 4, 8],
            "ht1": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        }
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_ext0)

        # 7. extended=True claiming +1 distance lift when d_ht is EVEN (d_ht=4 -> still 4, NOT 5!)
        # Use q=2, n_cyc=15, Z_1=Z_2={1,2,4,8}: d_ht=3 -> lifts to 4; try d=5 (invalid!)
        bad_ext_d = _sample_css_ext_804()
        bad_ext_d["d"] = 5
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_ext_d)

        # Specifically test EVEN d_ht = 4 with extended=True trying to claim d = 5:
        # Take n_cyc=31, Z = C_1 U C_3 (d_ht can be claimed as delta=4, s=0 -> even 4!)
        z31 = sorted([1, 2, 4, 8, 16, 3, 6, 12, 24, 17])
        bad_even_lift = {
            "id": "a-0016", "kind": "css_cyclic_bch",
            "q": 2, "p": 2, "m": 1, "n": 32, "k": 10, "d": 5, "pure": True,
            "n_cyc": 31, "extended": True,
            "Z_1": z31, "Z_2": z31,
            "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 4, "s": 0},  # even d_ht=4 -> NO +1 lift!
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 4, "s": 0},
        }
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_even_lift)

        # 8. extended=True forgetting -1 in k
        bad_ext_k = _sample_css_ext_804()
        bad_ext_k["k"] = 1
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_ext_k)

        # 9. Forged HT cert: gcd(c1, n_cyc) != 1, gcd(c2, n_cyc) != 1, missing root, DoS delta
        w15 = {
            "id": "a-0017", "kind": "css_cyclic_bch",
            "q": 2, "p": 2, "m": 1, "n": 15, "k": 7, "d": 3, "pure": True,
            "n_cyc": 15, "extended": False,
            "Z_1": [1, 2, 4, 8], "Z_2": [1, 2, 4, 8],
            "ht1": {"z0": 1, "c1": 3, "c2": 1, "delta": 3, "s": 0},  # gcd(3, 15) == 3!
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        }
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(w15)

        # Surgical gcd(c2, n_cyc) != 1 counterexample:
        # Over F_4, n_cyc=15, Z={1,2,4,5,8} has an ACTUAL weight-3 codeword c(x)=1+x^5+x^10
        # (since 3 does not divide 5*z/5 = z for any z in {1,2,4,5,8}), so d(C) == 3 < 4.
        # Yet ALL 4 grid points {1,2,4,5} of (z0=1, c1=1, c2=3, delta=3, s=1) lie in Z!
        # Only gcd(c2=3, n=15) == 3 != 1 blocks this genuinely unsound d=4 claim!
        w15_bad_c2 = {
            "id": "a-0019", "kind": "css_cyclic_bch",
            "q": 4, "p": 2, "m": 2, "n": 15, "k": 5, "d": 4, "pure": True,
            "n_cyc": 15, "extended": False,
            "Z_1": [1, 2, 4, 5, 8], "Z_2": [1, 2, 4, 5, 8],
            "ht1": {"z0": 1, "c1": 1, "c2": 3, "delta": 3, "s": 1},
            "ht2": {"z0": 1, "c1": 1, "c2": 3, "delta": 3, "s": 1},
        }
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(w15_bad_c2)

        bad_miss = copy.deepcopy(base)
        bad_miss["ht1"]["delta"] = 4  # 3 not in {1, 2, 4}!
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_miss)

        bad_dos = copy.deepcopy(base)
        bad_dos["ht1"]["delta"] = 10**9
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_dos)


class TestHermitianConstacyclicBch(unittest.TestCase):
    def test_positive_cyclic_constacyclic_and_selfdual(self) -> None:
        # [[5, 1, 3]]_2 cyclic (r = 1, non-unit c1 = 2!)
        w5_cyc = {
            "id": "a-0020", "kind": "hermitian_constacyclic_bch",
            "q": 2, "p": 2, "m": 1, "n": 5, "k": 1, "d": 3, "pure": True,
            "r": 1, "Z": [1, 4],
            "ht": {"z0": 4, "c1": 2, "c2": 1, "delta": 3, "s": 0},
        }
        r1 = av.verify_algebraic_record(w5_cyc)
        self.assertEqual((r1["n"], r1["k"], r1["d"]), (5, 1, 3))

        # [[5, 1, 3]]_2 constacyclic (r = 3 | q + 1, N = 15)
        w5_con = {
            "id": "a-0021", "kind": "hermitian_constacyclic_bch",
            "q": 2, "p": 2, "m": 1, "n": 5, "k": 1, "d": 3, "pure": True,
            "r": 3, "Z": [1, 4],
            "ht": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        }
        r2 = av.verify_algebraic_record(w5_con)
        self.assertEqual((r2["n"], r2["k"], r2["d"]), (5, 1, 3))

        # [[10, 4, 4]]_3 QMDS constacyclic (r = 4)
        r3 = av.verify_algebraic_record(_sample_hermitian_q3_1044())
        self.assertEqual((r3["q"], r3["n"], r3["k"], r3["d"]), (3, 10, 4, 4))

        # [[10, 0, 4]]_3 self-dual constacyclic (r = 4, Z = {1, 5, 9, 17, 33})
        w10_sd = {
            "id": "a-0022", "kind": "hermitian_constacyclic_bch",
            "q": 3, "p": 3, "m": 1, "n": 10, "k": 0, "d": 4, "pure": True,
            "r": 4, "Z": [1, 5, 9, 17, 33],
            "ht": {"z0": 1, "c1": 1, "c2": 1, "delta": 4, "s": 0},
        }
        r4 = av.verify_algebraic_record(w10_sd)
        self.assertEqual((r4["k"], r4["d"], r4["pure"]), (0, 4, True))

        # Negacyclic (r = 2) over q = 5 (2 | 6), n = 13 (N = 26):
        # 25-cosets on odd residues mod 26: {1, 25}? -5*1 = 21 not in {1, 25}!
        # Wait: 25 = -1 mod 26, so cosets are {x, 26-x}; {1, 25} has consecutive step 2: 25+2=1!
        # Wait: {25, 1} -> delta = 3, [[13, 9, 3]]_5!
        # Add {3, 23}: -5*3 = 11, -5*23 = 15 (disjoint from {1,3,23,25}!).
        # {23, 25, 1, 3} is 4 consecutive odd residues -> d = 5, [[13, 5, 5]]_5 QMDS!
        w_q5_neg = {
            "id": "a-0023", "kind": "hermitian_constacyclic_bch",
            "q": 5, "p": 5, "m": 1, "n": 13, "k": 5, "d": 5, "pure": True,
            "r": 2, "Z": [1, 3, 23, 25],
            "ht": {"z0": 23, "c1": 1, "c2": 1, "delta": 5, "s": 0},
        }
        r5 = av.verify_algebraic_record(w_q5_neg)
        self.assertEqual((r5["q"], r5["n"], r5["k"], r5["d"]), (5, 13, 5, 5))

        # Composite prime power q = 4 (p=2, m=2), r = 5 | q + 1, n = 17 (N = 85):
        # 16-cosets on z == 1 mod 5 in Z_85: {1, 16}, {6, 11}, {21, 81}...
        # Check {1, 16, 6, 11}: -4 * {1,6,11,16} mod 85 = {81, 61, 41, 21} (disjoint!).
        # {1, 6, 11, 16} = 4 consecutive (step 5) -> d = 5, [[17, 9, 5]]_4 QMDS!
        w_q4_mds = {
            "id": "a-0024", "kind": "hermitian_constacyclic_bch",
            "q": 4, "p": 2, "m": 2, "n": 17, "k": 9, "d": 5, "pure": True,
            "r": 5, "Z": [1, 6, 11, 16],
            "ht": {"z0": 1, "c1": 1, "c2": 1, "delta": 5, "s": 0},
        }
        r6 = av.verify_algebraic_record(w_q4_mds)
        self.assertEqual((r6["q"], r6["n"], r6["k"], r6["d"]), (4, 17, 9, 5))

    def test_adversarial_tampers(self) -> None:
        base = _sample_hermitian_q3_1044()

        # 1. r does not divide q + 1 (r = 3 for q = 3)
        bad = copy.deepcopy(base)
        bad["r"] = 3
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 2. gcd(n, p) != 1 (n = 9, p = 3)
        bad = copy.deepcopy(base)
        bad.update({"n": 9, "k": 3})
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 3. Element violating z % r == 1 % r
        bad = copy.deepcopy(base)
        bad["Z"] = [2, 6, 10]
        bad["ht"]["z0"] = 2
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 4. Not closed under q^2 = 9 mod 40 (drop 9 from {1, 9})
        bad = copy.deepcopy(base)
        bad.update({"k": 6, "d": 3, "Z": [1, 5], "ht": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0}})
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 5. Hermitian mate collision: -3 * 1 = 37 mod 40; add coset {37, 13} -> collides!
        bad = copy.deepcopy(base)
        bad.update({"k": 0, "Z": [1, 5, 9, 13, 37]})
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 6. Overclaim distance d = 5 when HT bound is 4
        bad = copy.deepcopy(base)
        bad["d"] = 5
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)


class TestSteaneEnlargementCyclic(unittest.TestCase):
    def test_positive_binary_empty_z1_and_qary(self) -> None:
        # Steane's [[31, 16, 5]]_2
        r1 = av.verify_algebraic_record(_sample_steane_31_16_5())
        self.assertEqual((r1["q"], r1["n"], r1["k"], r1["d"], r1["pure"]), (2, 31, 16, 5, True))
        self.assertEqual(r1["derived"]["d_enlarged"], 5)

        # Empty Z_1 case: [[15, 11, 2]]_2
        w_empty = {
            "id": "a-0030", "kind": "steane_enlargement_cyclic",
            "q": 2, "p": 2, "m": 1, "n": 15, "k": 11, "d": 2, "pure": True,
            "Z_1": [], "Z_2": [1, 2, 4, 8],
            "ht1": None,
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        }
        r2 = av.verify_algebraic_record(w_empty)
        self.assertEqual((r2["n"], r2["k"], r2["d"]), (15, 11, 2))

        # Non-binary q = 3 Steane enlargement: n = 13, 3-cosets {1,3,9} and {2,6,5}
        # Check -{1,3,9} = {12,10,4}, -{2,5,6} = {11,8,7} -> Z_2 = {1,2,3,5,6,9} is Euclidean dual-containing!
        # Z_2 = {1,2,3,5,6,9}: consecutive {1,2,3} -> d2 = 4! (Wait: also {1,2,3} + 4 = {5,6,7 no}; check HT -> d2 >= 4!)
        # Z_1 = {1,3,9}: c1=2 -> {1,3} -> d1 = 3!
        # Exact Hamada q=3 factor: ceil((3+1)/3 * 3) = ceil(4) = 4!
        # k = 13 - 3 - 6 = 4 -> [[13, 4, 4]]_3!
        w_q3 = {
            "id": "a-0031", "kind": "steane_enlargement_cyclic",
            "q": 3, "p": 3, "m": 1, "n": 13, "k": 4, "d": 4, "pure": True,
            "Z_1": [1, 3, 9],
            "Z_2": [1, 2, 3, 5, 6, 9],
            "ht1": {"z0": 1, "c1": 2, "c2": 1, "delta": 3, "s": 0},
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 4, "s": 0},
        }
        r3 = av.verify_algebraic_record(w_q3)
        self.assertEqual((r3["q"], r3["n"], r3["k"], r3["d"]), (3, 13, 4, 4))
        self.assertEqual(r3["derived"]["d_enlarged"], 4)

    def test_adversarial_hamada_qary_factor_and_gap_tampers(self) -> None:
        # 1. CRITICAL: binary 3/2 factor attack on q = 3!
        # Find q = 3 with d2 >= 5, d1 = 3: Hamada gives ceil(4/3 * 3) = 4, whereas bogus binary 3/2 gives 5!
        # n = 26, q = 3: 3-cosets mod 26:
        # C_1 = {1,3,9}, C_2 = {2,6,18}, C_4 = {4,12,10}
        # Negatives: -C_1 = {25,23,17}, -C_2 = {24,20,8}, -C_4 = {22,14,16} -> all disjoint!
        # Z_2 = C_1 U C_2 U C_4 = {1,2,3,4,6,9,10,12,18} (|Z_2|=9) has {1,2,3,4} -> d2 = 5!
        # Z_1 = C_1 = {1,3,9} (|Z_1|=3) has c1=2? gcd(2,26)=2! Use c1=3? gcd(3,26)=1 -> {1,4 no}, c1=1 -> d1=2.
        # Better: use Z_1 = C_1 U C_2 = {1,2,3,6,9,18} (|Z_1|=6): {1,2,3} -> d1 = 4? No, want d1 = 3!
        # Use q = 3, n = 40: 3-cosets: C_1={1,3,9,27}, C_2={2,6,18,14}, C_4={4,12,36,28}
        # Check -C_1={39,37,31,13}, -C_2={38,34,22,26}, -C_4={36,28,4,12} (C_4 self-neg!).
        # Use q = 3, n = 26 with Z_1 = {1,2,3,6,9,18} -> wait, {1,2} has delta=3 (d1=3)!
        # Then d2 = 5, d1 = 3: Hamada ceil(4/3 * 3) = 4, bogus binary ceil(3/2 * 3) = 5!
        bogus_hamada = {
            "id": "a-0032", "kind": "steane_enlargement_cyclic",
            "q": 3, "p": 3, "m": 1, "n": 26, "k": 11, "d": 5, "pure": True,
            "Z_1": [1, 2, 3, 6, 9, 18],
            "Z_2": [1, 2, 3, 4, 6, 9, 10, 12, 18],
            "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},  # d1_lb = 3 -> Hamada gives 4, NOT 5!
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 5, "s": 0},  # d2_lb = 5
        }
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bogus_hamada)
        # Same witness with exact Hamada d = 4 passes!
        valid_hamada = copy.deepcopy(bogus_hamada)
        valid_hamada["d"] = 4
        r = av.verify_algebraic_record(valid_hamada)
        self.assertEqual(r["derived"]["d_bound"], 4)

        # 2. Enlargement gap |Z_2| - |Z_1| == 1 MUST fail!
        # q = 5, n = 4 (gcd(4,5)=1): 5 = 1 mod 4 so every singleton is a 5-coset!
        # Z_2 = {1, 2}? -2 = 2 collides! Take q = 7, n = 6: 7 = 1 mod 6, Z_2 = {1, 2}, Z_1 = {1} -> gap = 1!
        bad_gap1 = {
            "id": "a-0033", "kind": "steane_enlargement_cyclic",
            "q": 7, "p": 7, "m": 1, "n": 6, "k": 3, "d": 2, "pure": True,
            "Z_1": [1], "Z_2": [1, 2],
            "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 2, "s": 0},
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        }
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_gap1)

        # 3. Z_1 not a strict subset of Z_2
        base = _sample_steane_31_16_5()
        bad_sub = copy.deepcopy(base)
        bad_sub["Z_1"] = list(base["Z_2"])
        bad_sub["k"] = 11
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_sub)

        # 4. Z_2 collides with -Z_2 (n=15, Z_2 = C_1 U C_3 where -3=12 in C_3)
        bad_orth = {
            "id": "a-0034", "kind": "steane_enlargement_cyclic",
            "q": 2, "p": 2, "m": 1, "n": 15, "k": 3, "d": 4, "pure": True,
            "Z_1": [1, 2, 4, 8],
            "Z_2": [1, 2, 3, 4, 6, 8, 9, 12],
            "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 5, "s": 0},
        }
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_orth)

        # 5. Non-null ht1 when Z_1 is empty, or null ht1 when Z_1 is non-empty
        bad_ht1 = {
            "id": "a-0035", "kind": "steane_enlargement_cyclic",
            "q": 2, "p": 2, "m": 1, "n": 15, "k": 11, "d": 2, "pure": True,
            "Z_1": [], "Z_2": [1, 2, 4, 8],
            "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 2, "s": 0},
            "ht2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        }
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_ht1)

        bad_null_ht1 = copy.deepcopy(base)
        bad_null_ht1["ht1"] = None
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_null_ht1)


class TestReedMullerCss(unittest.TestCase):
    def test_positive_binary_and_qary_symmetric_and_asymmetric(self) -> None:
        cases = [
            # (q, p, m, s, r1, r2, n, k, d)
            (2, 2, 1, 3, 1, 1, 8, 0, 4),
            (2, 2, 1, 4, 2, 2, 16, 6, 4),
            (2, 2, 1, 4, 2, 1, 16, 0, 4),   # asymmetric self-dual
            (2, 2, 1, 5, 2, 2, 32, 0, 8),
            (2, 2, 1, 5, 3, 2, 32, 10, 4),  # asymmetric k=10
            (2, 2, 1, 6, 3, 3, 64, 20, 8),
            (2, 2, 1, 7, 3, 3, 128, 0, 16),
            (2, 2, 1, 8, 4, 4, 256, 70, 16),
            (3, 3, 1, 2, 2, 2, 9, 3, 3),
            (3, 3, 1, 2, 2, 1, 9, 0, 3),
            (4, 2, 2, 2, 3, 3, 16, 4, 4),
            (4, 2, 2, 1, 2, 1, 4, 1, 2),    # s = 1 RS case: k1=3, k2=2 -> k=1, d=min(2,3)=2
            (5, 5, 1, 2, 4, 4, 25, 5, 5),   # k(4,2,5)=15 -> 30-25=5, a=1,b=0 -> d=5
        ]
        for idx, (q, p, m, s, r1, r2, n, k, d) in enumerate(cases, start=100):
            rec = {
                "id": f"a-{idx:04d}", "kind": "reed_muller_css",
                "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": True,
                "s": s, "r1": r1, "r2": r2,
            }
            res = av.verify_algebraic_record(rec)
            self.assertEqual((res["q"], res["n"], res["k"], res["d"]), (q, n, k, d))

    def test_adversarial_tampers(self) -> None:
        base = _sample_rm_q2_16_6_4()

        # 1. r1 + r2 < s*(q - 1) - 1 (breaks dual containment)
        bad = copy.deepcopy(base)
        bad.update({"r1": 1, "r2": 1, "k": 0})
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 2. r1 >= s*(q - 1)
        bad = copy.deepcopy(base)
        bad.update({"r1": 4, "k": 11})
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 3. Overclaim d = 5 > 4
        bad = copy.deepcopy(base)
        bad["d"] = 5
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 4. Wrong k
        bad = copy.deepcopy(base)
        bad["k"] = 7
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)

        # 5. DoS huge s
        bad = copy.deepcopy(base)
        bad["s"] = 10**6
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad)


class TestHermitianCurveAg(unittest.TestCase):
    def test_positive_full_unweighted_and_weighted_points(self) -> None:
        # Full unweighted: q = 2, 3, 4, 5
        for idx, (q, p, m, t, d) in enumerate((
            (2, 2, 1, 2, 2),
            (3, 3, 1, 5, 3),
            (4, 2, 2, 9, 4),
            (5, 5, 1, 14, 5),
        ), start=200):
            n = q ** 3
            rec = {
                "id": f"a-{idx:04d}", "kind": "hermitian_curve_ag",
                "submode": "full_unweighted",
                "q": q, "p": p, "m": m, "n": n, "k": n - 2 * t, "d": d, "pure": True,
                "t": t,
            }
            res = av.verify_algebraic_record(rec)
            self.assertEqual((res["q"], res["n"], res["k"], res["d"]), (q, n, n - 2 * t, d))

        # Weighted points: q = 3 uniform scalar w=2
        r_w3 = av.verify_algebraic_record(_sample_hermitian_ag_weighted_q3())
        self.assertEqual((r_w3["q"], r_w3["n"], r_w3["k"], r_w3["d"]), (3, 27, 17, 3))

        # Weighted points: q = 3 genuinely non-uniform F_3^* weights
        w_nonunif = _find_nonuniform_weighted_hermitian_q3()
        self.assertEqual(set(w_nonunif["w"]), {1, 2})
        r_nu = av.verify_algebraic_record(w_nonunif)
        self.assertTrue(r_nu["derived"]["pure_certified"])

        # Weighted points: composite q = 4 (p = 2, m = 2, F_16 = F_2[x]/(x^4 + x + 1))
        mod_q4 = [1, 1, 0, 0, 1]
        F16 = av._get_field_ext(2, tuple(mod_q4))
        pts_q4 = _hermitian_affine_points(F16, 4)
        self.assertEqual(len(pts_q4), 64)
        # Pick a nontrivial element of F_4^* subset F_16^* (order 3: exp_tbl[5] since 15/3 = 5)
        w_f4 = F16.exp_tbl[5]
        self.assertEqual(F16.pow(w_f4, 4), w_f4)
        self.assertNotEqual(w_f4, 1)
        rec_q4 = {
            "id": "a-0210", "kind": "hermitian_curve_ag",
            "submode": "weighted_points",
            "q": 4, "p": 2, "m": 2, "n": 64, "k": 46, "d": 4, "pure": True,
            "t": 9, "mod_poly": mod_q4, "pts": pts_q4, "w": [w_f4] * 64,
        }
        r_q4 = av.verify_algebraic_record(rec_q4)
        self.assertEqual((r_q4["q"], r_q4["n"], r_q4["k"], r_q4["d"]), (4, 64, 46, 4))

    def test_adversarial_tampers(self) -> None:
        # 1. full_unweighted sharp threshold attack: t = 6 (m_deg = 8 = q^2 - 1 > q^2 - 2 = 7!)
        bad_full = _sample_hermitian_ag_full_q3()
        bad_full.update({"t": 6, "k": 15, "d": 4})
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_full)

        # 2. full_unweighted wrong n != q^3
        bad_n = _sample_hermitian_ag_full_q3()
        bad_n.update({"n": 26, "k": 16})
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_n)

        # 3. weighted_points reducible mod_poly (linear factors: x^2 - 1 = [2, 0, 1] over F_3)
        base_w = _sample_hermitian_ag_weighted_q3()
        bad_mod = copy.deepcopy(base_w)
        bad_mod["mod_poly"] = [2, 0, 1]
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_mod)

        # 4. Rabin test specifically rejects (x^2 + x + 1)^2 = x^4 + x^2 + 1 over F_2 (no roots in F_2!)
        self.assertFalse(av._is_irreducible_monic_fp([1, 0, 1, 0, 1], 2))
        self.assertTrue(av._is_irreducible_monic_fp([1, 1, 0, 0, 1], 2))

        # 5. Point not on curve
        bad_pt = copy.deepcopy(base_w)
        x0, y0 = bad_pt["pts"][0]
        bad_pt["pts"][0] = [x0, (y0 + 1) % 9]
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_pt)

        # 6. Duplicate point
        bad_dup = copy.deepcopy(base_w)
        bad_dup["pts"][1] = list(bad_dup["pts"][0])
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_dup)

        # 7. Weight w[j] in F_9^* \ F_3^* (not a norm! e.g. element 3 = x has x^3 != x)
        bad_w_nonnorm = copy.deepcopy(base_w)
        bad_w_nonnorm["w"][0] = 3
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_w_nonnorm)

        # 8. Weight w[j] == 0
        bad_w0 = copy.deepcopy(base_w)
        bad_w0["w"][0] = 0
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_w0)

        # 9. Tampered valid F_3^* weight breaking weighted Hermitian orthogonality
        bad_orth = copy.deepcopy(base_w)
        bad_orth["w"][0] = 1  # all others are 2 -> sum of w_j != 0 mod 3 -> row (0, 0) fails!
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_orth)

        # 10. Overclaim d = 4 when d_goppa = 3
        bad_d = copy.deepcopy(base_w)
        bad_d["d"] = 4
        with self.assertRaises(ValueError):
            av.verify_algebraic_record(bad_d)


class TestJsonlAndCli(unittest.TestCase):
    def test_jsonl_duplicate_id_and_cli(self) -> None:
        samples = [
            _sample_css_steane_713(),
            _sample_css_ext_804(),
            _sample_hermitian_q3_1044(),
            _sample_steane_31_16_5(),
            _sample_rm_q2_16_6_4(),
            _sample_hermitian_ag_full_q3(),
            _sample_hermitian_ag_weighted_q3(),
        ]
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            jsonl_p = td_p / "alg.jsonl"
            jsonl_p.write_text("\n".join(json.dumps(s) for s in samples) + "\n", encoding="utf-8")
            res = av.verify_algebraic_jsonl(jsonl_p)
            self.assertEqual(len(res), len(samples))

            # CLI --verify-jsonl passes
            proc = subprocess.run(
                [sys.executable, "-B", str(BUNDLE_ROOT / "algebraic_verifier.py"), "--verify-jsonl", str(jsonl_p)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            out = json.loads(proc.stdout)
            self.assertTrue(out["ok"])
            self.assertEqual(out["count"], len(samples))

            # Duplicate ID rejected
            dup_p = td_p / "dup.jsonl"
            dup_p.write_text(json.dumps(samples[0]) + "\n" + json.dumps(samples[0]) + "\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                av.verify_algebraic_jsonl(dup_p)

            # CLI --verify-json fails closed on tampered JSON
            bad_p = td_p / "bad.json"
            bad = copy.deepcopy(samples[0])
            bad["d"] = 4
            bad_p.write_text(json.dumps(bad), encoding="utf-8")
            proc_bad = subprocess.run(
                [sys.executable, "-B", str(BUNDLE_ROOT / "algebraic_verifier.py"), "--verify-json", str(bad_p)],
                capture_output=True, text=True, check=False,
            )
            self.assertNotEqual(proc_bad.returncode, 0)


class TestCrossCheckPhase1AndGrassl(unittest.TestCase):
    """Generate a broad sweep across all 5 algebraic families and verify ZERO conflicts
    against Phase 1's bounds_table.json AND Grassl's codetables.de cache."""

    def test_zero_conflicts_against_phase1_and_grassl(self) -> None:
        phase1_cells: dict[str, list[int]] = {}
        if PHASE1_BOUNDS_PATH.is_file():
            phase1_cells = json.loads(PHASE1_BOUNDS_PATH.read_text(encoding="utf-8"))["cells"]

        grassl: dict[int, dict[tuple[int, int], tuple[int, int]]] = {}
        if CODETABLES_CACHE_DIR.is_dir():
            for q, mx in ((2, 256), (3, 100), (4, 100), (5, 100), (7, 100), (8, 100)):
                fp = CODETABLES_CACHE_DIR / f"ct_q{q}_n{mx}.html"
                if fp.is_file():
                    grassl[q] = _parse_grassl_html(fp.read_text(encoding="utf-8", errors="replace"), mx)

        witnesses: list[dict] = []
        wid_counter = 1000

        def next_id() -> str:
            nonlocal wid_counter
            wid_counter += 1
            return f"a-{wid_counter:04d}"

        # 1. CSS cyclic + binary extended sweep
        for q, p, m, ns in (
            (2, 2, 1, [7, 15, 23, 31, 63, 127]),
            (3, 3, 1, [13, 26, 40]),
            (4, 2, 2, [15, 17, 21]),
            (5, 5, 1, [12, 24, 31]),
        ):
            for n_cyc in ns:
                cosets = _cyclotomic_cosets(n_cyc, q)
                # Build greedy self-orthogonal defining sets (skipping self-reciprocal cosets)
                z_cur: set[int] = set()
                for cs in cosets:
                    if 0 in cs:
                        continue
                    cs_set = set(cs)
                    neg_cs = {(-x) % n_cyc for x in cs_set}
                    if cs_set & neg_cs:
                        continue
                    if (z_cur | cs_set) & {(-x) % n_cyc for x in (z_cur | cs_set)}:
                        continue
                    z_cur |= cs_set
                    k = n_cyc - 2 * len(z_cur)
                    if k < 0:
                        break
                    d_ht, ht = _find_best_ht_cert(z_cur, n_cyc, step=1)
                    if d_ht >= 2:
                        witnesses.append({
                            "id": next_id(), "kind": "css_cyclic_bch",
                            "q": q, "p": p, "m": m, "n": n_cyc, "k": k, "d": d_ht, "pure": True,
                            "n_cyc": n_cyc, "extended": False,
                            "Z_1": sorted(z_cur), "Z_2": sorted(z_cur),
                            "ht1": ht, "ht2": ht,
                        })
                        if q == 2 and k >= 1:
                            d_ext = d_ht + (d_ht & 1)
                            witnesses.append({
                                "id": next_id(), "kind": "css_cyclic_bch",
                                "q": 2, "p": 2, "m": 1, "n": n_cyc + 1, "k": k - 1, "d": d_ext, "pure": True,
                                "n_cyc": n_cyc, "extended": True,
                                "Z_1": sorted(z_cur), "Z_2": sorted(z_cur),
                                "ht1": ht, "ht2": ht,
                            })

        # 2. Hermitian constacyclic sweep
        for q, p, m, r_list, n_list in (
            (2, 2, 1, [1, 3], [5, 7, 13, 17, 21, 31, 63]),
            (3, 3, 1, [1, 2, 4], [5, 10, 13, 20, 26, 40]),
            (4, 2, 2, [1, 5], [7, 13, 15, 17, 21, 35]),
            (5, 5, 1, [1, 2, 3, 6], [7, 13, 24, 26]),
            (7, 7, 1, [1, 2, 4, 8], [10, 15, 25]),
            (8, 2, 3, [1, 3, 9], [7, 9, 13, 21]),
        ):
            for r in r_list:
                for n in n_list:
                    if math.gcd(n, p) != 1:
                        continue
                    n_mod = r * n
                    cosets = _cyclotomic_cosets(n_mod, q * q, residue_mod=(r, 1 % r))
                    z_cur = set()
                    for cs in cosets:
                        cs_set = set(cs)
                        cand = z_cur | cs_set
                        if cand & {(-q * x) % n_mod for x in cand}:
                            continue
                        z_cur = cand
                        k = n - 2 * len(z_cur)
                        if k < 0:
                            break
                        d_ht, ht = _find_best_ht_cert(z_cur, n, step=r)
                        if d_ht >= 2:
                            witnesses.append({
                                "id": next_id(), "kind": "hermitian_constacyclic_bch",
                                "q": q, "p": p, "m": m, "n": n, "k": k, "d": d_ht, "pure": True,
                                "r": r, "Z": sorted(z_cur), "ht": ht,
                            })

        # 3. Steane enlargement sweep
        for q, p, m, ns in (
            (2, 2, 1, [15, 31, 63, 127]),
            (3, 3, 1, [13, 26]),
            (4, 2, 2, [15, 21]),
            (5, 5, 1, [12, 24]),
        ):
            for n in ns:
                cosets = _cyclotomic_cosets(n, q)
                valid_cs = [
                    set(cs) for cs in cosets
                    if 0 not in cs and not (set(cs) & {(-x) % n for x in cs})
                ]
                chain: list[set[int]] = []
                z_cur = set()
                for cs_set in valid_cs:
                    cand = z_cur | cs_set
                    if cand & {(-x) % n for x in cand}:
                        continue
                    z_cur = cand
                    chain.append(set(z_cur))
                for idx_big in range(1, len(chain)):
                    Z2 = chain[idx_big]
                    Z1 = chain[idx_big - 1]
                    if len(Z2) - len(Z1) < 2:
                        continue
                    d2, ht2 = _find_best_ht_cert(Z2, n, step=1)
                    d1, ht1 = _find_best_ht_cert(Z1, n, step=1)
                    d_steane = min(d2, av._ceil_steane_factor(q, d1))
                    k = n - len(Z1) - len(Z2)
                    if d_steane >= 2 and k >= 2:
                        witnesses.append({
                            "id": next_id(), "kind": "steane_enlargement_cyclic",
                            "q": q, "p": p, "m": m, "n": n, "k": k, "d": d_steane, "pure": True,
                            "Z_1": sorted(Z1), "Z_2": sorted(Z2), "ht1": ht1, "ht2": ht2,
                        })

        # 4. Reed-Muller CSS sweep
        for q, p, m, s_list in (
            (2, 2, 1, [3, 4, 5, 6, 7, 8]),
            (3, 3, 1, [2, 3, 4]),
            (4, 2, 2, [2, 3]),
            (5, 5, 1, [2]),
            (7, 7, 1, [2]),
            (8, 2, 3, [2]),
        ):
            for s in s_list:
                n = q ** s
                max_deg = s * (q - 1)
                for r1 in range(max_deg):
                    for r2 in range(max(0, max_deg - 1 - r1), r1 + 1):
                        k = av._rm_dim(q, s, r1) + av._rm_dim(q, s, r2) - n
                        d = min(av._rm_klp_distance(q, s, r1), av._rm_klp_distance(q, s, r2))
                        if d >= 2 and k >= 0:
                            witnesses.append({
                                "id": next_id(), "kind": "reed_muller_css",
                                "q": q, "p": p, "m": m, "n": n, "k": k, "d": d, "pure": True,
                                "s": s, "r1": r1, "r2": r2,
                            })

        # 5. Hermitian curve AG sweep (full_unweighted + weighted_points)
        for q, p, m in ((2, 2, 1), (3, 3, 1), (4, 2, 2), (5, 5, 1)):
            n = q ** 3
            g = q * (q - 1) // 2
            for t in range(1, q * q):
                mons = av._hermitian_weierstrass_monomials(q, t)
                m_deg = mons[-1][0]
                if m_deg > q * q - 2:
                    break
                d_goppa = m_deg - (2 * g - 2)
                if d_goppa >= 2 and 2 * t <= n:
                    witnesses.append({
                        "id": next_id(), "kind": "hermitian_curve_ag",
                        "submode": "full_unweighted",
                        "q": q, "p": p, "m": m, "n": n, "k": n - 2 * t, "d": d_goppa, "pure": True,
                        "t": t,
                    })
        witnesses.append(_sample_hermitian_ag_weighted_q3())
        witnesses.append(_find_nonuniform_weighted_hermitian_q3())

        self.assertGreater(len(witnesses), 150)

        checked_phase1 = 0
        checked_grassl = 0
        phase1_improvements = 0
        for w in witnesses:
            res = av.verify_algebraic_record(w)
            q, n, k, d = res["q"], res["n"], res["k"], res["d"]
            cid = f"q{q}-n{n}-k{k}"
            if cid in phase1_cells:
                p_lo, p_hi = phase1_cells[cid]
                checked_phase1 += 1
                self.assertLessEqual(
                    d, p_hi,
                    f"CONFLICT with Phase 1 upper bound at {cid} ({res['kind']}): d={d} > p_hi={p_hi}",
                )
                if d > p_lo:
                    phase1_improvements += 1
            if q in grassl and (n, k) in grassl[q]:
                g_lo, g_hi = grassl[q][(n, k)]
                checked_grassl += 1
                self.assertLessEqual(
                    d, g_hi,
                    f"CONFLICT with Grassl upper bound at {cid} ({res['kind']}): d={d} > g_hi={g_hi}",
                )

        if PHASE1_BOUNDS_PATH.is_file():
            self.assertGreater(checked_phase1, 100)
        if CODETABLES_CACHE_DIR.is_dir():
            self.assertGreater(checked_grassl, 100)
        print(
            f"\n[Cross-check] Verified {len(witnesses)} algebraic witnesses across all 5 kinds: "
            f"checked {checked_phase1} vs Phase 1 (0 conflicts, {phase1_improvements} strict d_lo improvements), "
            f"checked {checked_grassl} vs Grassl codetables.de (0 conflicts).",
            flush=True,
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
