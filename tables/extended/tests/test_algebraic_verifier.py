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


# ---------------------------------------------------------------------------
# Milestone 2 Tests: Roos, van Lint-Wilson, Feng-Rao & One-Point AG,
# Extended QR, Construction X / X3, Plotkin, Generalized Concatenation,
# and Direct C++ distance_checker Ground-Truth Cross-Checks
# ---------------------------------------------------------------------------

def _sample_hermitian_513_q2() -> dict:
    # [[5, 1, 3]]_2 perfect code: Hermitian cyclic n=5, r=1, Z={1, 4} -> not dual-containing!
    # Instead r=3 (q+1=3), n=5, n_mod=15, Z={1, 4} (1*4=4, 4*4=1 mod 15):
    # -2*{1, 4} = {13, 7} disjoint from {1, 4}! k = 5 - 4 = 1, d = 3 (z0=1, c1=1, delta=3 -> 1, 4)!
    return {
        "id": "a-9001",
        "kind": "hermitian_constacyclic_bch",
        "q": 2, "p": 2, "m": 1,
        "n": 5, "k": 1, "d": 3, "pure": True,
        "r": 3, "Z": [1, 4],
        "ht": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
    }


def _sample_hermitian_q16_17_15_3() -> dict:
    # [[17, 15, 3]]_16 pure QMDS Hermitian constacyclic: q=16, r=17 | 17, n=17? No, gcd(17,2)=1!
    # r=1, n=17, q^2=256 == 1 mod 17! So every singleton {z} is a 256-coset!
    # Wait: -16*z = z mod 17, so r=1 has Z cap (-16 Z) = Z! Instead use r=17 (17 | q+1=17)!
    #Wait: n_mod = 17*17 = 289, Z = {1, 18}? Check 1*256 mod 289 = 256 != 1!
    # Even simpler: n = 5, r = 17, q = 16 -> 16^2 = 256 == 1 mod 85 -> {1, 18} -> -16*{1, 18} = {69, 52} disjoint!
    # That gives [[5, 1, 3]]_16 pure! And for [[5, 3, 2]]_16: Z={1} -> d=2!
    # For [[17, 15, 3]]_16: n=17, r=17 -> 256 = -33 mod 289; wait use n=15, r=17? 16^2-1=255=15*17!
    # For q=16, r=17, n=15: n_mod = 255 = q^2 - 1, so EVERY {z} with z==1 mod 17 is a singleton coset!
    # Z = {1, 18} -> -16*{1, 18} = {239, 222} (239 % 17 = 1, 222 % 17 = 1), disjoint from {1, 18}!
    # Gives [[15, 11, 3]]_16 pure!
    return {
        "id": "a-9002",
        "kind": "hermitian_constacyclic_bch",
        "q": 16, "p": 2, "m": 4,
        "n": 15, "k": 11, "d": 3, "pure": True,
        "r": 17, "Z": [1, 18],
        "ht": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
    }


def _sample_hermitian_q4_532() -> dict:
    # q=4, r=5 | 5, n=3 -> n_mod = 15 = q^2 - 1! Z={1} -> -4*1 = 11 mod 15 != 1 -> [[3, 1, 2]]_4 pure!
    # Better: n=5, r=3? 3 does not divide 5. n=5, r=5 -> n_mod=25; 16^1=16; check n=5, r=1: 16 == 1 mod 5, -4=1 overlap.
    # For q=4, n=15, r=1: -4*{1} = {11}, Z={1, 2}? 1*16=1, 2*16=2, -4*{1,2}={11,7} disjoint -> [[15, 11, 3]]_4 pure!
    return {
        "id": "a-9003",
        "kind": "hermitian_constacyclic_bch",
        "q": 4, "p": 2, "m": 2,
        "n": 15, "k": 11, "d": 3, "pure": True,
        "r": 1, "Z": [1, 2],
        "ht": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
    }


class TestRoosAndVlwBounds(unittest.TestCase):
    def test_roos_positive_beats_ht_and_tampers(self) -> None:
        # Length 15 cyclic over F_2: Z = C_1 U C_5 = {1, 2, 4, 8, 5, 10} (6 roots).
        # Wait: check gaps on {1, 2, 4, 5, 8, 10}:
        # With z0=1, c1=1, delta=3 (i in {0, 1}: {0, 1}), c2=1, b_list=[0, 3]:
        # b_s = 3 > s + delta - 2 = 1 + 3 - 2 = 2 (invalid!).
        # Take n=21 cyclic over F_2: C_1={1,2,4,8,16,11}, C_3={3,6,12}, C_5={5,10,20,19,17,13}:
        # Z = C_1 U C_3 = {1,2,3,4,6,8,11,12,16} (self-orthogonal? -Z = {20,19,18,17,15,13,10,9,5} DISJOINT!).
        # Max consecutive run in Z: {1,2,3,4} (delta=5, i in {0,1,2,3}).
        # Now check Roos with c1=1, c2=2, delta=4 (i in {0,1,2}):
        # b=0 -> {1,2,3} in Z; b=1 (+2) -> {3,4,5} no; try c2=1, b_list=[0,1] -> {1,2,3,4} (delta+s=5).
        # Better: z0=1, c1=1, delta=4 ({0,1,2}), c2=5 (gcd(5,21)=1):
        # b=0 -> {1,2,3} in Z; b=1 (+5) -> {6,7,8} no; b=2 (+10) -> {11,12,13} no.
        # Direct Roos example with genuine gap b_list=[0, 2]:
        # Z = C_1 U C_3 U {0}? Wait take Hermitian constacyclic q=4, n=15, r=1 (all singletons!):
        # Z = {1, 2, 3, 5, 6, 7} (size 6; -4*Z = {11, 7, 3, 10, 6, 2} overlaps, so pick Z disjoint from -4*Z):
        # Pairs {z, -4z mod 15}: {0}, {1,11}, {2,7}, {3}, {4,14}, {5,10}, {6,9}, {8,13}, {12}.
        # Take Z = {1, 2, 4, 5, 8} (no! 1->11, 2->7, 4->14, 5->10, 8->13 -> ALL disjoint from Z!).
        #Wait: take c1=1, delta=3 ({0,1}): b_list=[0, 3]? gap=2 > delta-2=1.
        # Take Z = {1, 2, 4, 5, 6, 8} (6->9 disjoint too!). Look at Z = {1, 2, 4, 5, 6, 8}:
        # Consecutive runs in Z: {1,2} (len 2 -> BCH=3), {4,5,6} (len 3 -> BCH=4).
        # Check Roos with z0=4, c1=1, delta=4 (i in {0,1,2} -> {4,5,6}), c2=11 (gcd(11,15)=1):
        # b=0: {4,5,6} in Z; b=1 (+11=-4): {0,1,2} no; b=2 (+22=+7): {11,12,13} no.
        # Check Roos with z0=1, c1=4 (gcd(4,15)=1 -> {1,5,9}? no), c1=1, delta=3 ({0,1}), c2=4 (gcd(4,15)=1):
        # b=0: {1,2} in Z; b=1 (+4): {5,6} in Z -> HT gives 3+1=4.
        # What about Roos WITH A GAP b_list=[0, 2] (s=1, gap=1 <= delta-2 requires delta >= 3)?
        # Need {z0+0, z0+1, z0+2} AND {z0+2*c2, z0+2*c2+1, z0+2*c2+2} in Z (while b=1 is NOT in Z)!
        # Take q=7, n=16, r=1 (q^2=49==1 mod 16; -7=9 mod 16): pairs {1,9},{2,2!} no; take n=15, q=4, r=1:
        # Take Z = {1, 2, 4, 5, 6, 8, 12} (12 -> -48=12 self-paired! Skip 12).
        # Take q=8, n=21, r=1 (q^2=64==1 mod 21, -8=13 mod 21):
        # Orbits of *13 mod 21: {1,13},{2,5},{3,18},{4,10},{6,15},{7,7!},{8,20},{9,12},{11,17},{14,14!},{16,19}.
        # Pick Z = {1, 2, 3, 6, 8, 9, 11}: -8*Z = {13, 5, 18, 15, 20, 12, 17} DISJOINT!
        # Let's include {1,2,3} (delta=4, i in {0,1,2}) and shift by 2*c2 = 8 (c2=4, gcd(4,21)=1):
        # {9,10,11} -> need 10 in Z (10's mate is 4, not in Z!). So Z = {1, 2, 3, 9, 10, 11} (size 6)!
        # Check -8*Z = {13, 5, 18, 12, 4, 17} DISJOINT from Z!
        # Notice {1,2,3} and {9,10,11} with c1=1, c2=4, z0=1, delta=4, b_list=[0, 2]:
        # b=1 gives {5,6,7} (NOT in Z!), so HT at c2=4 CANNOT get s=1, while Roos with b_list=[0, 2]
        # has s=1, b_s=2 <= s + delta - 2 = 1 + 4 - 2 = 3 -> certifies d >= delta + s = 5!
        w_roos = {
            "id": "a-9101",
            "kind": "hermitian_constacyclic_bch",
            "q": 8, "p": 2, "m": 3,
            "n": 21, "k": 9, "d": 5, "pure": True,
            "r": 1,
            "Z": [1, 2, 3, 9, 10, 11],
            "ht": {"bound": "roos", "z0": 1, "c1": 1, "c2": 4, "delta": 4, "b_list": [0, 2]},
        }
        res = av.verify_algebraic_record(w_roos)
        self.assertEqual(res["derived"]["d_ht"], 5)

        # Typed HT cert also works
        w_ht_typed = copy.deepcopy(_sample_hermitian_513_q2())
        w_ht_typed["ht"] = {"bound": "ht", "z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0}
        self.assertEqual(av.verify_algebraic_record(w_ht_typed)["d"], 3)

        # Adversarial Roos tampers:
        # 1. Gap violation: delta=3, b_list=[0, 2] has b_s=2 > s + delta - 2 = 1 + 3 - 2 = 2? No, 2<=2 ok!
        #    Use b_list=[0, 3] with delta=3 -> b_s=3 > 1 + 3 - 2 = 2 -> REJECTED!
        bad_gap = copy.deepcopy(w_roos)
        bad_gap["Z"] = [1, 2, 8, 9]  # -8*Z = {13, 5, 20, 12} disjoint; z0=1, c1=1, delta=3, c2=1, b_list=[0,7] -> gap!
        bad_gap["k"] = 13
        bad_gap["d"] = 4
        bad_gap["ht"] = {"bound": "roos", "z0": 1, "c1": 1, "c2": 1, "delta": 3, "b_list": [0, 7]}
        with self.assertRaisesRegex(ValueError, "gap"):
            av.verify_algebraic_record(bad_gap)

        # 2. b_list[0] != 0
        bad_b0 = copy.deepcopy(w_roos)
        bad_b0["ht"]["b_list"] = [1, 2]
        with self.assertRaisesRegex(ValueError, "b_list\\[0\\]"):
            av.verify_algebraic_record(bad_b0)

        # 3. Non-increasing b_list
        bad_mono = copy.deepcopy(w_roos)
        bad_mono["ht"]["b_list"] = [0, 2, 2]
        with self.assertRaisesRegex(ValueError, "strictly increasing"):
            av.verify_algebraic_record(bad_mono)

        # 4. gcd(c2, n) != 1 (c2 = 3 divides 21)
        bad_c2 = copy.deepcopy(w_roos)
        bad_c2["ht"]["c2"] = 3
        with self.assertRaisesRegex(ValueError, "gcd"):
            av.verify_algebraic_record(bad_c2)

    def test_vlw_shifting_decision_tree_positive_and_tampers(self) -> None:
        # Classic van Lint-Wilson shifting proof on binary [[7, 1, 3]]_2 (Z = {1, 2, 4}):
        # Start (Z={1,2,4}, I=empty).
        # 1. branch a=0 (not in Z, I={}<=Z):
        #    - z branch: Z becomes {0,1,2,4} (has consecutive {0,1,2} -> HT leaf delta=4 >= 3!).
        #    - nz branch: I={0}.
        #      shift c=1 -> I={1} <= Z.
        #      branch a=3 (not in Z, I={1}<=Z):
        #        - z branch: adds C_2(3)={3,5,6} -> Z={1,2,3,4,5,6} -> HT leaf delta=7 >= 3!
        #        - nz branch: I={1, 3}.
        #          shift c=1 -> I={2, 4} <= Z!
        #          branch a=0 (not in Z, I={2,4}<=Z):
        #            - z branch: Z={0,1,2,4} -> HT leaf delta=4 >= 3!
        #            - nz branch: I={0, 2, 4} -> indep leaf |I|=3 >= 3!
        ht_012 = {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0}
        ht_1to6 = {"z0": 1, "c1": 1, "c2": 1, "delta": 7, "s": 0}
        vlw_tree = {
            "op": "branch", "a": 0,
            "z": {"op": "leaf", "reason": "ht", "cert": ht_012},
            "nz": {
                "op": "shift", "c": 1,
                "next": {
                    "op": "branch", "a": 3,
                    "z": {"op": "leaf", "reason": "ht", "cert": ht_1to6},
                    "nz": {
                        "op": "shift", "c": 1,
                        "next": {
                            "op": "branch", "a": 0,
                            "z": {"op": "leaf", "reason": "ht", "cert": ht_012},
                            "nz": {"op": "leaf", "reason": "indep"},
                        },
                    },
                },
            },
        }
        w_vlw = _sample_css_steane_713()
        w_vlw["ht1"] = {"bound": "vlw", "d_target": 3, "tree": vlw_tree}
        res = av.verify_algebraic_record(w_vlw)
        self.assertEqual(res["derived"]["d1_ht"], 3)

        # Also test VLW with all_zeros leaf on constacyclic [[5, 1, 3]]_2 (r=3, Z={1, 4} -> J={0, 1}, n=5):
        # Z_j = {0, 1}. Remaining j: {2, 3, 4} with z={7, 10, 13}:
        # 4-cosets mod 15: {1,4} (J={0,1}), {7,13} (J={2,4}), {10} (J={3}).
        # Branch a=2 (J-coset {2,4}, adds {7,13} -> Z={1,4,7,13} -> branch a=3 -> adds {10} -> all_zeros!).
        vlw_consta = {
            "op": "branch", "a": 2,
            "z": {
                "op": "branch", "a": 3,
                "z": {"op": "leaf", "reason": "all_zeros"},
                "nz": {
                    # Z_cur = {1, 4, 7, 13} (J={0, 1, 2, 4}), I_cur={3}; shift c=1 -> I={4}<=J,
                    # actually HT on {1,4,7} already gives delta=4 >= 3!
                    "op": "leaf", "reason": "ht",
                    "cert": {"z0": 1, "c1": 1, "c2": 1, "delta": 4, "s": 0},
                },
            },
            "nz": {
                # I={2}; shift c=3 -> I={0}<=J={0,1}; branch a=2 -> nz: I={0,2}, shift c=4 -> I={4,1}
                # Easier: shift c=4 -> I={1}<=J; branch a=2 -> nz: I={1,2}, shift c=4 -> I={0,1}<=J;
                # branch a=2 -> nz: I={0,1,2} -> indep!
                "op": "shift", "c": 4,
                "next": {
                    "op": "branch", "a": 2,
                    "z": {"op": "leaf", "reason": "ht", "cert": {"z0": 1, "c1": 1, "c2": 1, "delta": 4, "s": 0}},
                    "nz": {
                        "op": "shift", "c": 4,
                        "next": {
                            "op": "branch", "a": 2,
                            "z": {"op": "leaf", "reason": "ht", "cert": {"z0": 1, "c1": 1, "c2": 1, "delta": 4, "s": 0}},
                            "nz": {"op": "leaf", "reason": "indep"},
                        },
                    },
                },
            },
        }
        w_consta = _sample_hermitian_513_q2()
        w_consta["ht"] = {"bound": "vlw", "d_target": 3, "tree": vlw_consta}
        self.assertEqual(av.verify_algebraic_record(w_consta)["d"], 3)

        # Adversarial VLW tampers:
        # 1. Violate I_cur <= J(Z_cur) on branch (skip shift c=1 so I={0} not in J={1,2,4})
        bad_subset = copy.deepcopy(w_vlw)
        bad_subset["ht1"]["tree"]["nz"] = bad_subset["ht1"]["tree"]["nz"]["next"]
        with self.assertRaisesRegex(ValueError, "I_cur <= J"):
            av.verify_algebraic_record(bad_subset)

        # 2. Branch on a already in J(Z_cur)
        bad_in_j = copy.deepcopy(w_vlw)
        bad_in_j["ht1"]["tree"]["a"] = 1
        with self.assertRaisesRegex(ValueError, "already in J"):
            av.verify_algebraic_record(bad_in_j)

        # 3. Missing z branch (extra/missing keys)
        bad_no_z = copy.deepcopy(w_vlw)
        del bad_no_z["ht1"]["tree"]["z"]
        with self.assertRaisesRegex(ValueError, "keys mismatch"):
            av.verify_algebraic_record(bad_no_z)

        # 4. Invalid all_zeros leaf when |Z_cur| < n_len
        bad_allz = copy.deepcopy(w_vlw)
        bad_allz["ht1"]["tree"]["z"] = {"op": "leaf", "reason": "all_zeros"}
        with self.assertRaisesRegex(ValueError, "all_zeros"):
            av.verify_algebraic_record(bad_allz)

        # 5. Indep leaf with |I_cur| < d_target
        bad_indep = copy.deepcopy(w_vlw)
        bad_indep["ht1"]["tree"]["nz"] = {"op": "leaf", "reason": "indep"}
        with self.assertRaisesRegex(ValueError, "d_target"):
            av.verify_algebraic_record(bad_indep)


class TestFengRaoAndOnePointAg(unittest.TestCase):
    def test_feng_rao_beats_goppa_on_hermitian_curve(self) -> None:
        # Hermitian q=3 (n=27, g=3, 2g-2=4): t=3 -> m_deg=4 (Goppa=0!), Feng-Rao d_FR=3!
        w = {
            "id": "a-9201",
            "kind": "hermitian_curve_ag",
            "submode": "full_unweighted",
            "q": 3, "p": 3, "m": 1,
            "n": 27, "k": 21, "d": 3, "pure": True,
            "t": 3,
        }
        res = av.verify_algebraic_record(w)
        self.assertEqual(res["derived"]["d_goppa"], 0)
        self.assertEqual(res["derived"]["d_fr"], 3)
        # Claiming d=4 must still fail closed!
        bad = copy.deepcopy(w)
        bad["d"] = 4
        with self.assertRaisesRegex(ValueError, "Feng-Rao"):
            av.verify_algebraic_record(bad)

    def test_one_point_ag_artin_schreier_and_kummer_positive_and_tampers(self) -> None:
        # 1. Smooth Artin-Schreier over F_16 (q=4): y^2 + y = x^3 -> n=8, t=4, k=0, d=4!
        mod_f16 = [1, 1, 0, 0, 1]
        F16 = av._get_field_ext(2, tuple(mod_f16))
        pts_as = [[x, y] for x in range(16) for y in range(16) if F16.add(F16.pow(y, 2), y) == F16.pow(x, 3)]
        self.assertEqual(len(pts_as), 8)
        w_as = {
            "id": "a-9202",
            "kind": "one_point_ag",
            "submode": "artin_schreier",
            "q": 4, "p": 2, "m": 2,
            "n": 8, "k": 0, "d": 4, "pure": True,
            "t": 4,
            "mod_poly": mod_f16,
            "L_coeffs": [1, 1],        # y + y^2
            "f_coeffs": [0, 0, 0, 1],  # x^3
            "pts": pts_as,
            "w": [1] * 8,
        }
        res_as = av.verify_algebraic_record(w_as)
        self.assertEqual(res_as["derived"]["genus"], 1)
        self.assertEqual(res_as["derived"]["d_fr"], 4)

        # 2. Smooth Kummer over F_16 (q=4): y^5 = x^2 + x (a=5, b=2, g=2) -> n=32, t=4, k=24, d_fr=4 (Goppa=3)!
        pts_kum = [[x, y] for x in range(16) for y in range(16) if F16.pow(y, 5) == F16.add(F16.pow(x, 2), x)]
        self.assertEqual(len(pts_kum), 32)
        w_kum = {
            "id": "a-9203",
            "kind": "one_point_ag",
            "submode": "kummer",
            "q": 4, "p": 2, "m": 2,
            "n": 32, "k": 24, "d": 4, "pure": True,
            "t": 4,
            "mod_poly": mod_f16,
            "a": 5,
            "f_coeffs": [0, 1, 1],  # x + x^2 (squarefree since f'=1)
            "pts": pts_kum,
            "w": [1] * 32,
        }
        res_kum = av.verify_algebraic_record(w_kum)
        self.assertEqual(res_kum["derived"]["d_goppa"], 3)
        self.assertEqual(res_kum["derived"]["d_fr"], 4)

        # Adversarial tampers:
        # A. Singular Artin-Schreier (L_coeffs[0] == 0 -> dL/dy == 0)
        bad_L = copy.deepcopy(w_as)
        bad_L["L_coeffs"] = [0, 1]
        with self.assertRaisesRegex(ValueError, "smoothness"):
            av.verify_algebraic_record(bad_L)

        # B. Singular Kummer (f(x) = x^2 has repeated root -> not squarefree!)
        bad_sq = copy.deepcopy(w_kum)
        bad_sq["f_coeffs"] = [0, 0, 1]
        with self.assertRaisesRegex(ValueError, "squarefree"):
            av.verify_algebraic_record(bad_sq)

        # C. Inseparable Kummer (p | a)
        bad_a = copy.deepcopy(w_kum)
        bad_a["a"] = 2
        with self.assertRaisesRegex(ValueError, "not dividing"):
            av.verify_algebraic_record(bad_a)

        # D. gcd(a, b) > 1 on Kummer (a=3, f_coeffs degree 3)
        bad_gcd = copy.deepcopy(w_kum)
        bad_gcd["a"] = 3
        bad_gcd["f_coeffs"] = [0, 1, 0, 1]
        with self.assertRaisesRegex(ValueError, "gcd"):
            av.verify_algebraic_record(bad_gcd)

        # E. Weight outside F_4^* (e.g. w[0] = 2 in F_16 \ F_4, where 2^4 != 2)
        bad_w = copy.deepcopy(w_as)
        bad_w["w"][0] = 2
        with self.assertRaisesRegex(ValueError, "not in F_4"):
            av.verify_algebraic_record(bad_w)

        # F. Off-curve point
        bad_pt = copy.deepcopy(w_as)
        bad_pt["pts"][0] = [0, 2]
        with self.assertRaisesRegex(ValueError, "curve equation"):
            av.verify_algebraic_record(bad_pt)


class TestExtendedQrSelfDual(unittest.TestCase):
    def test_all_three_submodes_positive_and_tampers(self) -> None:
        # 1. Hermitian extended QR: [[6,0,4]]_2, [[14,0,6]]_2, [[198,0,16]]_2, [[12,0,5]]_3
        for q, p, m, ell, d_exp in (
            (2, 2, 1, 5, 4),
            (2, 2, 1, 7, 4),
            (2, 2, 1, 13, 6),
            (2, 2, 1, 23, 8),
            (2, 2, 1, 197, 16),
            (3, 3, 1, 11, 5),
        ):
            w = {
                "id": "a-9301", "kind": "extended_qr_self_dual", "submode": "hermitian",
                "q": q, "p": p, "m": m, "n": ell + 1, "k": 0, "d": d_exp, "pure": True,
                "ell": ell, "cyc_cert": None,
            }
            res = av.verify_algebraic_record(w)
            self.assertEqual(res["derived"]["d_bound"], d_exp)

        # 2. Binary doubly-even CSS QR: [[24,0,8]]_2, [[48,0,12]]_2, [[200,0,16]]_2, [[224,0,20]]_2
        for ell, d_exp in ((7, 4), (23, 8), (47, 12), (199, 16), (223, 20)):
            w = {
                "id": "a-9302", "kind": "extended_qr_self_dual", "submode": "css_binary_doubly_even",
                "q": 2, "p": 2, "m": 1, "n": ell + 1, "k": 0, "d": d_exp, "pure": True,
                "ell": ell, "cyc_cert": None,
            }
            self.assertEqual(av.verify_algebraic_record(w)["derived"]["d_bound"], d_exp)

        # 3. Ternary self-dual CSS QR: [[12,0,6]]_3, [[24,0,9]]_3, [[60,0,12]]_3
        for ell, d_exp in ((11, 6), (23, 9), (59, 12), (83, 12)):
            w = {
                "id": "a-9303", "kind": "extended_qr_self_dual", "submode": "css_ternary_self_dual",
                "q": 3, "p": 3, "m": 1, "n": ell + 1, "k": 0, "d": d_exp, "pure": True,
                "ell": ell, "cyc_cert": None,
            }
            self.assertEqual(av.verify_algebraic_record(w)["derived"]["d_bound"], d_exp)

        # 4. Optional cyclic HT cert on Q_set (ell=23, Q has consecutive {1,2,3,4} -> delta=5)
        w_cyc = {
            "id": "a-9304", "kind": "extended_qr_self_dual", "submode": "css_binary_doubly_even",
            "q": 2, "p": 2, "m": 1, "n": 24, "k": 0, "d": 8, "pure": True,
            "ell": 23,
            "cyc_cert": {"z0": 1, "c1": 1, "c2": 1, "delta": 5, "s": 0},
        }
        self.assertEqual(av.verify_algebraic_record(w_cyc)["derived"]["d_cyc"], 5)

        # Adversarial tampers:
        # A. Wrong Legendre symbol: (-2 / 17) = +1 (17 == 1 mod 8)
        with self.assertRaisesRegex(ValueError, "Legendre"):
            av.verify_algebraic_record({
                "id": "a-9305", "kind": "extended_qr_self_dual", "submode": "hermitian",
                "q": 2, "p": 2, "m": 1, "n": 18, "k": 0, "d": 6, "pure": True,
                "ell": 17, "cyc_cert": None,
            })

        # B. Composite ell=9
        with self.assertRaisesRegex(ValueError, "odd prime"):
            av.verify_algebraic_record({
                "id": "a-9306", "kind": "extended_qr_self_dual", "submode": "hermitian",
                "q": 2, "p": 2, "m": 1, "n": 10, "k": 0, "d": 4, "pure": True,
                "ell": 9, "cyc_cert": None,
            })

        # C. False even-weight lift at q=3 Hermitian (ell=11 -> raw=5, NOT lifted to 6!)
        with self.assertRaisesRegex(ValueError, "exceeds verified extended QR"):
            av.verify_algebraic_record({
                "id": "a-9307", "kind": "extended_qr_self_dual", "submode": "hermitian",
                "q": 3, "p": 3, "m": 1, "n": 12, "k": 0, "d": 6, "pure": True,
                "ell": 11, "cyc_cert": None,
            })

        # D. Wrong mod class for binary doubly-even CSS (ell=13 == 5 mod 8 != 7 mod 8)
        with self.assertRaisesRegex(ValueError, "ell == 7"):
            av.verify_algebraic_record({
                "id": "a-9308", "kind": "extended_qr_self_dual", "submode": "css_binary_doubly_even",
                "q": 2, "p": 2, "m": 1, "n": 14, "k": 0, "d": 4, "pure": True,
                "ell": 13, "cyc_cert": None,
            })

        # E. Wrong mod class for ternary CSS (ell=7 != 11 mod 12)
        with self.assertRaisesRegex(ValueError, "ell == 11"):
            av.verify_algebraic_record({
                "id": "a-9309", "kind": "extended_qr_self_dual", "submode": "css_ternary_self_dual",
                "q": 3, "p": 3, "m": 1, "n": 8, "k": 0, "d": 3, "pure": True,
                "ell": 7, "cyc_cert": None,
            })


class TestConstructionXAndX3(unittest.TestCase):
    def test_hermitian_x_x3_css_x_x3_and_auxiliary_purity(self) -> None:
        # 1. Hermitian Construction X: q=2, n_cyc=7, r=1, Z={0,1,2,4} (E={0}, e=1) -> [[8, 0, 4]]_2 pure!
        w_hx = {
            "id": "a-9401", "kind": "construction_x_cyclic", "submode": "hermitian_x",
            "q": 2, "p": 2, "m": 1, "n": 8, "k": 0, "d": 4, "pure": True,
            "n_cyc": 7, "r": 1, "Z": [0, 1, 2, 4],
            "cert_z": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "cert_big": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "aux": None,
        }
        self.assertEqual(av.verify_algebraic_record(w_hx)["derived"]["d_bound"], 4)

        # 2. Hermitian Construction X with inline verified auxiliary [[5, 1, 3]]_2:
        #    q=2, n_cyc=7, r=1, Z={0,1,2,4} (e=1) + aux=[[5,1,3]]_2 -> [[12, 0, 3]]_2 pure!
        #    Note: [[5,1,3]]_2 has minimum nonzero stabilizer weight 4, while the verifier
        #    conservatively bounds auxiliary purity by pure_to = d_a = 3, so pure=True at d=4
        #    is conservatively rejected (pure_to=3 < 4).
        w_hx_aux = copy.deepcopy(w_hx)
        w_hx_aux["id"] = "a-9402"
        w_hx_aux["n"] = 12
        w_hx_aux["aux"] = _sample_hermitian_513_q2()
        with self.assertRaisesRegex(ValueError, "pure_to=3 < d=4"):
            av.verify_algebraic_record(w_hx_aux)
        w_hx_aux["d"] = 3
        self.assertEqual(av.verify_algebraic_record(w_hx_aux)["derived"]["d_a"], 3)
        #    And for k >= 1 (pure=False), d=4 > pure_to=3 IS valid (degenerate code)!
        w_hx_aux_k6 = {
            "id": "a-9412", "kind": "construction_x_cyclic", "submode": "hermitian_x",
            "q": 2, "p": 2, "m": 1, "n": 20, "k": 6, "d": 4, "pure": False,
            "n_cyc": 15, "r": 1, "Z": [0, 1, 2, 4, 8],
            "cert_z": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "cert_big": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "aux": _sample_hermitian_513_q2(),
        }
        res_k6 = av.verify_algebraic_record(w_hx_aux_k6)
        self.assertEqual(res_k6["derived"]["d_bound"], 4)
        self.assertEqual(res_k6["derived"]["pure_to"], 3)

        # 3. Hermitian Construction X3 beating Construction X!
        #    q=2, n_cyc=15, r=1, Z={0,1,2,3,4,6,8,9,12} (|Z|=9), E={0,3,6,9,12} (e=5).
        #    Split E_a={0} (e_a=1), E_b={3,6,9,12} (e_b=4) -> [[20, 2, 5]]_2 pure (vs plain X giving 4)!
        w_hx3 = {
            "id": "a-9403", "kind": "construction_x_cyclic", "submode": "hermitian_x3",
            "q": 2, "p": 2, "m": 1, "n": 20, "k": 2, "d": 5, "pure": True,
            "n_cyc": 15, "r": 1,
            "Z": [0, 1, 2, 3, 4, 6, 8, 9, 12],
            "E_a": [0],
            "cert_z": {"z0": 0, "c1": 1, "c2": 1, "delta": 6, "s": 0},       # {0,1,2,3,4} -> 6
            "cert_no_a": {"z0": 1, "c1": 1, "c2": 1, "delta": 5, "s": 0},    # {1,2,3,4} -> 5 (+1=6)
            "cert_no_b": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},    # {0,1,2} -> 4 (+1=5)
            "cert_big": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},     # {1,2} -> 3 (+2=5)
            "aux_a": None,
            "aux_b": None,
        }
        self.assertEqual(av.verify_algebraic_record(w_hx3)["derived"]["d_bound"], 5)

        # 4. CSS Construction X: q=2, n_cyc=7, Z_1=Z_2={0,1,2,4}, E={0} -> [[8, 0, 4]]_2 pure!
        w_cx = {
            "id": "a-9404", "kind": "construction_x_cyclic", "submode": "css_x",
            "q": 2, "p": 2, "m": 1, "n": 8, "k": 0, "d": 4, "pure": True,
            "n_cyc": 7, "Z_1": [0, 1, 2, 4], "Z_2": [0, 1, 2, 4],
            "cert_1": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "cert_2": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "cert_1_big": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "cert_2_big": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "aux": None,
        }
        self.assertEqual(av.verify_algebraic_record(w_cx)["derived"]["d_bound"], 4)

        # 5. CSS Construction X3: q=2, n_cyc=15, Z_1=Z_2={0,1,2,3,4,6,8,9,12}, E_a={0} -> [[20, 2, 5]]_2 pure!
        w_cx3 = {
            "id": "a-9405", "kind": "construction_x_cyclic", "submode": "css_x3",
            "q": 2, "p": 2, "m": 1, "n": 20, "k": 2, "d": 5, "pure": True,
            "n_cyc": 15,
            "Z_1": [0, 1, 2, 3, 4, 6, 8, 9, 12],
            "Z_2": [0, 1, 2, 3, 4, 6, 8, 9, 12],
            "E_a": [0],
            "cert_1": {"z0": 0, "c1": 1, "c2": 1, "delta": 6, "s": 0},
            "cert_2": {"z0": 0, "c1": 1, "c2": 1, "delta": 6, "s": 0},
            "cert_1_no_a": {"z0": 1, "c1": 1, "c2": 1, "delta": 5, "s": 0},
            "cert_1_no_b": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "cert_1_big": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "cert_2_no_a": {"z0": 1, "c1": 1, "c2": 1, "delta": 5, "s": 0},
            "cert_2_no_b": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "cert_2_big": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "aux_a": None, "aux_b": None,
        }
        self.assertEqual(av.verify_algebraic_record(w_cx3)["derived"]["d_bound"], 5)

        # 6. Degenerate auxiliary code MUST reject pure=True and accept pure=False!
        #    Take q=2, n_cyc=15, Z={0,1,2,4,8} (|Z|=5, E={0}, e=1) -> k = 15 - 10 + 1 = 6;
        #    plug in degenerate aux (pure=False) [[5, 1, 3]]_2 -> pure_to = min(4, 1) = 1 < d = 4!
        deg_aux = _sample_hermitian_513_q2()
        deg_aux["pure"] = False
        w_deg = {
            "id": "a-9406", "kind": "construction_x_cyclic", "submode": "hermitian_x",
            "q": 2, "p": 2, "m": 1, "n": 20, "k": 6, "d": 4, "pure": True,
            "n_cyc": 15, "r": 1, "Z": [0, 1, 2, 4, 8],
            "cert_z": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "cert_big": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "aux": deg_aux,
        }
        with self.assertRaisesRegex(ValueError, "pure_to=1 < d=4"):
            av.verify_algebraic_record(w_deg)
        w_deg["pure"] = False
        res_deg = av.verify_algebraic_record(w_deg)
        self.assertEqual(res_deg["derived"]["pure_to"], 1)

        # Adversarial tampers:
        # A. e == 0 (already dual-containing) rejected in hermitian_x
        bad_e0 = copy.deepcopy(w_hx)
        bad_e0["Z"] = [1, 2, 4]
        with self.assertRaisesRegex(ValueError, "hull deficit"):
            av.verify_algebraic_record(bad_e0)

        # B. Non-(-q)-invariant E_a in hermitian_x3 (q=4, n=15, r=1: Z={0, 1, 11, 2, 7}, E=Z, E_a={1} != -4*{1}={11})
        bad_x3 = {
            "id": "a-9407", "kind": "construction_x_cyclic", "submode": "hermitian_x3",
            "q": 4, "p": 2, "m": 2, "n": 20, "k": 10, "d": 2, "pure": True,
            "n_cyc": 15, "r": 1, "Z": [0, 1, 2, 7, 11], "E_a": [1],
            "cert_z": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "cert_no_a": {"z0": 0, "c1": 1, "c2": 1, "delta": 2, "s": 0},
            "cert_no_b": {"z0": 1, "c1": 1, "c2": 1, "delta": 2, "s": 0},
            "cert_big": None, "aux_a": None, "aux_b": None,
        }
        with self.assertRaisesRegex(ValueError, "orthogonal splitting"):
            av.verify_algebraic_record(bad_x3)


class TestPlotkinCyclic(unittest.TestCase):
    def test_char2_and_odd_char_hermitian_and_css_positive_and_tampers(self) -> None:
        # 1. Char-2 Hermitian Plotkin where Z_2 is NOT self-dual-containing (Z_2 cap (-2 Z_2) = C_3 != empty)
        #    YET Z_2 cap (-2 Z_1) == empty! n_cyc=15, Z_1=C_1, Z_2=C_1 U C_3 -> [[30, 6, 5]]_2 pure!
        w_p2 = {
            "id": "a-9501", "kind": "plotkin_cyclic", "submode": "hermitian",
            "q": 2, "p": 2, "m": 1, "n": 30, "k": 6, "d": 5, "pure": True,
            "n_cyc": 15, "r": 1,
            "Z_1": [1, 2, 4, 8],
            "Z_2": [1, 2, 3, 4, 6, 8, 9, 12],
            "cert_1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "cert_2": {"z0": 1, "c1": 1, "c2": 1, "delta": 5, "s": 0},
        }
        self.assertEqual(av.verify_algebraic_record(w_p2)["derived"]["d_bound"], 5)

        # 2. Odd-char Hermitian Plotkin (q=3, n_cyc=10, r=4, Z_1={1,9}, Z_2={1,5,9} -> [[20, 10, 4]]_3 pure!)
        w_p3 = {
            "id": "a-9502", "kind": "plotkin_cyclic", "submode": "hermitian",
            "q": 3, "p": 3, "m": 1, "n": 20, "k": 10, "d": 4, "pure": True,
            "n_cyc": 10, "r": 4,
            "Z_1": [1, 9],
            "Z_2": [1, 5, 9],
            "cert_1": {"z0": 1, "c1": 1, "c2": 1, "delta": 2, "s": 0},
            "cert_2": {"z0": 1, "c1": 1, "c2": 1, "delta": 4, "s": 0},
        }
        self.assertEqual(av.verify_algebraic_record(w_p3)["derived"]["d_bound"], 4)

        # 3. Char-2 CSS Plotkin (q=2, n_cyc=7, Z_1=W_1=[], Z_2=W_2={1,2,4} -> [[14, 8, 2]]_2 pure)
        #    and non-empty Z_1=W_1={1,2,4}, Z_2=W_2={0,1,2,4} (Z_2 cap (-W_1) = {0,1,2,4} cap {3,5,6} = empty!)
        #    -> [[14, 0, 4]]_2 pure!
        w_pcss = {
            "id": "a-9503", "kind": "plotkin_cyclic", "submode": "css",
            "q": 2, "p": 2, "m": 1, "n": 14, "k": 0, "d": 4, "pure": True,
            "n_cyc": 7,
            "Z_1": [1, 2, 4], "Z_2": [0, 1, 2, 4],
            "W_1": [1, 2, 4], "W_2": [0, 1, 2, 4],
            "cert_z1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "cert_z2": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "cert_w1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "cert_w2": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
        }
        self.assertEqual(av.verify_algebraic_record(w_pcss)["derived"]["d_bound"], 4)

        # Adversarial tampers:
        # A. Odd-char Plotkin MUST REJECT Z_2 cap (-q Z_2) != empty (even if Z_2 cap (-q Z_1) == empty)!
        #    q=3, n_cyc=10, r=4: -3*{1} = {37}, -3*{13} = {1}? No: 13*9=117=37 mod 40, -3*{1,9} = {37,13};
        #    {5, 25} has -3*5 = 25, -3*25 = 5 -> self-paired! So Z_1={1}, Z_2={1, 5, 25} has
        #    Z_2 cap (-3 Z_1) = {1,5,25} cap {37} = empty, YET Z_2 cap (-3 Z_2) = {5, 25} != empty!
        bad_odd = {
            "id": "a-9504", "kind": "plotkin_cyclic", "submode": "hermitian",
            "q": 3, "p": 3, "m": 1, "n": 20, "k": 8, "d": 3, "pure": True,
            "n_cyc": 10, "r": 4,
            "Z_1": [1, 9],
            "Z_2": [1, 5, 9, 25],
            "cert_1": {"z0": 1, "c1": 1, "c2": 1, "delta": 2, "s": 0},
            "cert_2": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        }
        with self.assertRaisesRegex(ValueError, "odd-char Plotkin"):
            av.verify_algebraic_record(bad_odd)

        # B. Inflated distance > min(2*d_1, d_2)
        bad_d = copy.deepcopy(w_p2)
        bad_d["d"] = 6
        with self.assertRaisesRegex(ValueError, "Plotkin bound"):
            av.verify_algebraic_record(bad_d)


class TestGenConcatCyclic(unittest.TestCase):
    def test_hermitian_and_css_gen_concat_and_degenerate_purity(self) -> None:
        # 1. Trivial Z_0=[], Z_1={1,4} ([[5,1,3]]_2, r_1=4 -> q^4=16) + outer_1=[[15,11,3]]_16 + trivial outer_2=None:
        #    -> [[75, 4*11 + 1*15 = 59, 3]]_2 pure!
        w_gc_pure = {
            "id": "a-9601", "kind": "gen_concat_cyclic", "submode": "hermitian",
            "q": 2, "p": 2, "m": 1, "n": 75, "k": 59, "d": 3, "pure": True,
            "n_in": 5, "r": 3,
            "Z_0": [], "Z_1": [1, 4],
            "cert_0": None,
            "cert_1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "outer_1": _sample_hermitian_q16_17_15_3(),
            "outer_2": None,
        }
        res_p = av.verify_algebraic_record(w_gc_pure)
        self.assertEqual(res_p["derived"]["d_bound"], 3)
        self.assertEqual(res_p["derived"]["pure_to"], 3)

        # 2. Non-trivial inner chain Q_0 > Q_1 (CSS q=2, n_in=15: Z_0=W_0=C_1 ([[15,7,3]]_2),
        #    Z_1=W_1=C_1 U C_5? Wait C_5={5,10} has -C_5=C_5! Instead use Hermitian q=2, n_in=15, r=3 (n_mod=45):
        #    4-cosets == 1 mod 3 mod 45:
        #      {1,4,16,19,31,34}? Wait 16*4=64=19, 19*4=76=31, 31*4=124=34, 34*4=136=1 (size 6),
        #      {7,28,22,43,37,13} (size 6), {10,40,25} (size 3).
        #    Even cleaner: Hermitian q=4, n_in=5, r=5 -> n_mod=25; or Hermitian q=2, n_in=7, r=3 (n_mod=21):
        #    4-cosets == 1 mod 3 mod 21: {1,4,16}, {7}, {10,19,13}.
        #    -2*{1,4,16} = {19,13,10}, -2*{7} = {7}!
        #    Take CSS q=2, n_in=7: Z_0=[], W_0={1,2,4} (|Z_0|+|W_0|=3 -> k_0=4, d_0=1, pt_0=1!) -> degenerate!
        #    Z_1={1,2,4}, W_1={1,2,4} (k_1=1, d_1=3): r_1 = 3 -> q^3=8, r_2 = 1 -> q=2!
        #    Even better: non-trivial inner Hermitian q=4, n_in=15, r=1 (all singletons!):
        #    Z_0={1} (k_0=13, d_0=2, pt_0=2), Z_1={1, 2} (k_1=11, d_1=3):
        #    r_1 = k_0 - k_1 = 2 -> q^2 = 16! outer_1 = [[15, 11, 3]]_16 (d_o1=3, pt_o1=3), outer_2 = None!
        #    N = 15*15 = 225, K = 2*11 + 11*15 = 187, d_bound = min(2*3, 3*1) = 3,
        #    AND pure_to = min(pt_0=2, 2*3=6, inf) = 2 < d = 3 -> MUST REJECT pure=True!
        w_gc_deg = {
            "id": "a-9602", "kind": "gen_concat_cyclic", "submode": "hermitian",
            "q": 4, "p": 2, "m": 2, "n": 225, "k": 187, "d": 3, "pure": True,
            "n_in": 15, "r": 1,
            "Z_0": [1], "Z_1": [1, 2],
            "cert_0": {"z0": 1, "c1": 1, "c2": 1, "delta": 2, "s": 0},
            "cert_1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "outer_1": _sample_hermitian_q16_17_15_3(),
            "outer_2": None,
        }
        with self.assertRaisesRegex(ValueError, "pure_to=2 < d=3"):
            av.verify_algebraic_record(w_gc_deg)
        w_gc_deg["pure"] = False
        res_d = av.verify_algebraic_record(w_gc_deg)
        self.assertEqual(res_d["derived"]["pure_to"], 2)
        self.assertFalse(res_d["derived"]["pure_certified"])

        # 3. CSS gen_concat with 3-code (non-trivial outer_2) and pure_to check:
        #    q=2, n_in=7, Z_0=W_0=[], Z_1=W_1={1,2,4} (k_0=7, k_1=1, d_1=3 -> r_1=6, r_2=1):
        #    Actually use smaller r_1=2, r_2=2 via q=2, n_in=5? No CSS on 5; use q=2, n_in=7,
        #    Z_0=[1,2,4], W_0=[] (k_0=4, d_0=1, pt_0=1), Z_1=[1,2,4], W_1=[1,2,4] (k_1=1, d_1=3):
        #    r_1=3 (q^3=8), outer_1=[[9, 3, 4]]_8 (Hermitian r=9, n=9? 8+1=9 -> n_mod=81; use r=3, n=7 -> n_mod=21, 64==1 mod 21 -> Z={1,4,7}? -8*{1,4,7}={13,10,7} overlaps at 7; Z={1,4} -> -8*{1,4}={13,10} disjoint -> [[7,3,3]]_8 pure!),
        #    outer_2=[[7, 1, 3]]_2 (Steane)!
        outer_q8_733 = {
            "id": "a-9699", "kind": "hermitian_constacyclic_bch",
            "q": 8, "p": 2, "m": 3, "n": 7, "k": 3, "d": 3, "pure": True,
            "r": 3, "Z": [1, 4],
            "ht": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        }
        w_gc_css = {
            "id": "a-9603", "kind": "gen_concat_cyclic", "submode": "css",
            "q": 2, "p": 2, "m": 1, "n": 49, "k": 10, "d": 3, "pure": False,
            "n_in": 7,
            "Z_0": [1, 2, 4], "Z_1": [1, 2, 4],
            "W_0": [], "W_1": [1, 2, 4],
            "cert_z0": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "cert_z1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "cert_w0": None,
            "cert_w1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "outer_1": outer_q8_733,
            "outer_2": _sample_css_steane_713(),
        }
        res_css = av.verify_algebraic_record(w_gc_css)
        self.assertEqual(res_css["derived"]["d_bound"], 3)
        self.assertEqual(res_css["derived"]["pure_to"], 1)
        # Claiming pure=True must fail closed because W_0=[] while Z_0!=[], so S_0 != {0} has pt_0=1!
        bad_pure = copy.deepcopy(w_gc_css)
        bad_pure["pure"] = True
        with self.assertRaisesRegex(ValueError, "pure_to=1 < d=3"):
            av.verify_algebraic_record(bad_pure)


class TestGroundTruthCppDistanceCrossCheck(unittest.TestCase):
    """Cross-check new Milestone 2 algebraic constructions directly against distance_checker.cpp
    on explicitly constructed F_p symplectic stabilizer matrices (H_X, H_Z).
    """

    def test_explicit_symplectic_ground_truth_for_new_families(self) -> None:
        cpp_src = BUNDLE_ROOT / "distance_checker.cpp"
        if not cpp_src.is_file():
            self.skipTest("distance_checker.cpp not present")
        with tempfile.TemporaryDirectory() as td:
            checker = str(Path(td) / "distance_checker")
            subprocess.run(
                ["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", str(cpp_src), "-o", checker],
                check=True,
            )

            def check_matrix(p: int, m: int, n: int, k: int, d_claim: int, pure: bool, hx: list[list[int]], hz: list[list[int]]) -> None:
                # Verify exact F_p isotropy first
                r = len(hx)
                self.assertEqual(r, m * (n - k))
                for i in range(r):
                    for j in range(i, r):
                        acc = sum(hx[i][c] * hz[j][c] - hz[i][c] * hx[j][c] for c in range(m * n)) % p
                        self.assertEqual(acc, 0, f"Isotropy failed at ({i},{j})")
                lines = [f"BLOCK_SYMP w-9999 {p} {m} {n} {k} {d_claim} 30.000"]
                for i in range(r):
                    lines.append(" ".join(str(x) for x in (hx[i] + hz[i])))
                proc = subprocess.run(
                    [checker], input="\n".join(lines) + "\n",
                    capture_output=True, text=True, check=True,
                )
                out_ln = proc.stdout.strip()
                toks = out_ln.split()
                self.assertGreaterEqual(len(toks), 2, f"Malformed C++ output: {out_ln!r}")
                self.assertEqual(toks[1], "PASS", f"C++ checker rejected [[{n},{k},{d_claim}]]_{p**m}: {out_ln}")
                kv = dict(tok.split("=", 1) for tok in toks[2:] if "=" in tok)
                self.assertEqual(kv.get("is_pure") == "1", pure, f"Purity mismatch: {out_ln}")

            def f4_hermitian_to_symp(gen_f4: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
                # Map F_4 = {0, 1, w=2, w^2=3} row c -> two binary symplectic rows (c, w*c)
                # using standard isometric trace map: 0->(0,0), 1->(1,0), w->(0,1), w^2->(1,1).
                mul_w = {0: 0, 1: 2, 2: 3, 3: 1}
                to_xz = {0: (0, 0), 1: (1, 0), 2: (0, 1), 3: (1, 1)}
                hx, hz = [], []
                for row in gen_f4:
                    for scaled in (row, [mul_w[v] for v in row]):
                        rx, rz = [], []
                        for v in scaled:
                            x, z = to_xz[v]
                            rx.append(x)
                            rz.append(z)
                        hx.append(rx)
                        hz.append(rz)
                return hx, hz

            # 1. Extended QR Hermitian [[6, 0, 4]]_2 (Hexacode over F_4, ell=5)
            #    Verify algebraic witness AND raw symplectic matrix with C++!
            av.verify_algebraic_record({
                "id": "a-9701", "kind": "extended_qr_self_dual", "submode": "hermitian",
                "q": 2, "p": 2, "m": 1, "n": 6, "k": 0, "d": 4, "pure": True,
                "ell": 5, "cyc_cert": None,
            })
            hexacode = [
                [1, 0, 0, 1, 2, 2],
                [0, 1, 0, 2, 1, 2],
                [0, 0, 1, 2, 2, 1],
            ]
            hx, hz = f4_hermitian_to_symp(hexacode)
            check_matrix(2, 1, 6, 0, 4, True, hx, hz)

            # 2. Extended QR Ternary CSS [[12, 0, 6]]_3 (Ternary Golay, ell=11)
            av.verify_algebraic_record({
                "id": "a-9702", "kind": "extended_qr_self_dual", "submode": "css_ternary_self_dual",
                "q": 3, "p": 3, "m": 1, "n": 12, "k": 0, "d": 6, "pure": True,
                "ell": 11, "cyc_cert": None,
            })
            # Extended ternary QR generator: (1,..,1, 2) + shifts of idempotent on Q={1,3,4,5,9}
            # Standard [12, 6, 6]_3 Golay generator G = [I_6 | P]
            golay3 = [
                [1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
                [0, 1, 0, 0, 0, 0, 1, 0, 1, 2, 2, 1],
                [0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 2, 2],
                [0, 0, 0, 1, 0, 0, 1, 2, 1, 0, 1, 2],
                [0, 0, 0, 0, 1, 0, 1, 2, 2, 1, 0, 1],
                [0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 0],
            ]
            z12 = [0] * 12
            check_matrix(3, 1, 12, 0, 6, True, golay3 + [z12] * 6, [z12] * 6 + golay3)

            # 3. Char-2 CSS Plotkin [[14, 0, 4]]_2 from Steane (Z_1={1,2,4}, Z_2={0,1,2,4}):
            #    C_1 = [7,4,3] Hamming, C_2 = [7,3,4] Simplex -> C_P = {(u, u+v)} is [14,7,4] self-dual!
            #    Wait: C_1^perp = Simplex (dim 3), C_2^perp = Hamming (dim 4):
            #    C_P^perp = {(a+b, b) : a in Simplex, b in Hamming} = C_P!
            ham = [
                [1, 0, 0, 0, 1, 1, 0],
                [0, 1, 0, 0, 1, 0, 1],
                [0, 0, 1, 0, 0, 1, 1],
                [0, 0, 0, 1, 1, 1, 1],
            ]
            simp = [
                [1, 1, 0, 1, 1, 0, 0],
                [1, 0, 1, 1, 0, 1, 0],
                [0, 1, 1, 1, 0, 0, 1],
            ]
            plotkin_14 = [u + u for u in ham] + [[0] * 7 + v for v in simp]
            z14 = [0] * 14
            check_matrix(2, 1, 14, 0, 4, True, plotkin_14 + [z14] * 7, [z14] * 7 + plotkin_14)

            # 4. CSS Construction X [[8, 0, 4]]_2 from [7,3,4] (Z={0,1,2,4}, e=1):
            #    H = Simplex (dim 3, all even weight) + a_1 = (1,1,1,1,1,1,1) repaired with 1 bit -> [8,4,4] RM(1,3)!
            cx_8 = [r + [0] for r in simp] + [[1] * 8]
            z8 = [0] * 8
            check_matrix(2, 1, 8, 0, 4, True, cx_8 + [z8] * 4, [z8] * 4 + cx_8)

            # 5. One-point AG Artin-Schreier [[8, 0, 4]]_4 (y^2+y=x^3 over F_16, t=4 -> F_2^{32} symplectic):
            #    Convert H over F_16 (4 x 8) into F_2 symplectic matrix (16 x 16) via F_4-trace basis!
            #    Since q=4 (m=2), Hermitian self-dual C of dim 4 over F_16 maps to 16 F_2-rows on 8 ququads!
            mod_f16 = (1, 1, 0, 0, 1)
            F16 = av._get_field_ext(2, mod_f16)
            pts_as = [[x, y] for x in range(16) for y in range(16) if F16.add(F16.pow(y, 2), y) == F16.pow(x, 3)]
            mons_4 = av._weierstrass_semigroup_monomials(2, 3, 4)
            H_f16 = [[F16.mul(F16.pow(x, i), F16.pow(y, j)) for x, y in pts_as] for (_, i, j) in mons_4]
            # Find F_2-basis of F_16 with Tr_{F_16/F_2}(u * v^4) = standard symplectic form on F_2^4!
            # Simpler: pick any alpha in F_16 \ F_4 (alpha^4 != alpha), then {1, beta} is F_4-basis of F_16
            # and {e_0, e_1} is self-dual F_2-basis of F_4 under Tr_{F_4/F_2}.
            # Specifically, w = x^5 in F_16 satisfies w^2 + w + 1 = 0 (generates F_4 = {0, 1, w, w^2}).
            w_f4 = F16.exp_tbl[5]
            assert F16.add(F16.pow(w_f4, 2), F16.add(w_f4, 1)) == 0
            # Trace-orthogonal F_2-basis of F_4: {w, w^2} has Tr_2(w*w)=1, Tr_2(w^2*w^2)=1, Tr_2(w*w^2)=0!
            # Pick gamma in F_16 with gamma + gamma^4 = 1 (exists since Tr_{16/4} is surjective).
            gam = next(g for g in range(1, 16) if F16.add(g, F16.pow(g, 4)) == 1)
            # Basis B = [w, w^2, gam*w, gam*w^2] of F_16 over F_2:
            # Compute exact symplectic pairing omega(a, b) = Tr_{F_16/F_2}(a * b^4) on (a, b) in F_16!
            def tr_f16_f2(v: int) -> int:
                s = v
                cur = v
                for _ in range(3):
                    cur = F16.pow(cur, 2)
                    s = F16.add(s, cur)
                return s  # 0 or 1

            # Build symplectic basis (X0, X1, Z0, Z1) of F_16 wrt omega(u, v) = tr_f16_f2(u * v^4 + v * u^4)?
            # Wait: for Hermitian inner product sum u_j v_j^4 = 0, pick lambda in F_16^* with lambda^4 = lambda (no)
            # Pick lambda with lambda^4 + lambda = 1 (gam): wait we need lambda^4 = lambda + 1? No, Tr(lam * (u v^4 + v u^4)):
            # For ANY c in F_16 with c^4 == c (c in F_4): (c u v^4)^4 = c u^4 v -> Tr_{16/4}(c u v^4) = c(u v^4 + u^4 v)
            # is SYMMETRIC (vanishes on u=v in char 2? Wait: u^5 + u^5 = 0 in char 2!).
            # So omega(u, v) = Tr_{F_16/F_2}(u * v^4) IS ALREADY AN ALTERNATING NON-DEGENERATE SYMPLECTIC FORM ON F_16!
            # Check: omega(u, u) = Tr_{16/2}(u^5) = Tr_{4/2}(Tr_{16/4}(u^5)) = Tr_{4/2}(u^5 + u^5) = 0!!
            # And omega(u, v) + omega(v, u) = Tr_{16/2}(u v^4 + v u^4) = Tr_{16/2}(u v^4 + (u v^4)^4) = 0!
            # So omega(u, v) = tr_f16_f2(F16.mul(u, F16.pow(v, 4))) IS exact alternating symplectic!
            basis_elems = [1, 2, 4, 8]
            # Find Darboux symplectic basis (e0, e1, f0, f1) of F_16 for omega:
            def om(u: int, v: int) -> int:
                return tr_f16_f2(F16.mul(u, F16.pow(v, 4)))
            e0 = 1
            f0 = next(v for v in range(1, 16) if om(e0, v) == 1)
            orth = [v for v in range(1, 16) if om(e0, v) == 0 and om(f0, v) == 0]
            e1 = orth[0]
            f1 = next(v for v in orth if om(e1, v) == 1)
            # Coordinates of any v in F_16 in Darboux basis:
            # x0 = om(v, f0), x1 = om(v, f1), z0 = om(e0, v), z1 = om(e1, v)
            hx_ag, hz_ag = [], []
            for row in H_f16:
                for sc in basis_elems:
                    rx, rz = [], []
                    for val in row:
                        sv = F16.mul(sc, val)
                        rx.extend([om(sv, f0), om(sv, f1)])
                        rz.extend([om(e0, sv), om(e1, sv)])
                    hx_ag.append(rx)
                    hz_ag.append(rz)
            # 7. Exact symplectic ground-truth checks for orthogonal-split Construction X3
            #    (css_x3 [[11, 3, 3]]_2 pure) and generalized concatenation (self-dual
            #    gen_concat_cyclic [[8, 0, 2]]_3 pure + degenerate-outer [[16, 2, 2]]_2 pure).
            w_x3 = {
                "id": "a-9901", "kind": "construction_x_cyclic", "submode": "css_x3",
                "q": 2, "p": 2, "m": 1, "n": 11, "k": 3, "d": 3, "pure": True,
                "n_cyc": 7, "Z_1": [0, 1, 2, 4], "Z_2": [0, 3, 5, 6], "E_a": [0],
                "cert_1": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
                "cert_2": {"z0": 3, "c1": 2, "c2": 1, "delta": 4, "s": 0},
                "cert_1_no_a": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
                "cert_1_no_b": {"z0": 0, "c1": 1, "c2": 1, "delta": 2, "s": 0},
                "cert_1_big": None,
                "cert_2_no_a": {"z0": 5, "c1": 1, "c2": 1, "delta": 3, "s": 0},
                "cert_2_no_b": {"z0": 0, "c1": 1, "c2": 1, "delta": 2, "s": 0},
                "cert_2_big": None,
                "aux_a": None, "aux_b": None,
            }
            self.assertEqual(av.verify_algebraic_record(w_x3)["derived"]["d_bound"], 3)
            # Removing a required subcertificate (optional None fallback -> 1) weakens bound and rejects d=3.
            w_x3_weak = copy.deepcopy(w_x3)
            w_x3_weak["cert_1_no_b"] = None
            with self.assertRaisesRegex(ValueError, "exceeds CSS Construction X3 bound"):
                av.verify_algebraic_record(w_x3_weak)

            def _rot(vec: list[int], sh: int) -> list[int]:
                return vec[-sh:] + vec[:-sh]

            a0 = [1, 1, 1, 1, 1, 1, 1]
            a1 = [_rot([1, 0, 0, 1, 0, 1, 1], i) for i in range(3)]
            b1 = [_rot([1, 1, 1, 0, 1, 0, 0], i) for i in range(3)]
            # Invert (A1 B1^T)^T over F_2 so A1 B1'^T == I_3.
            g_mat = [[sum(x * y for x, y in zip(ra, rb)) % 2 for rb in b1] for ra in a1]
            aug = [[g_mat[j][i] for j in range(3)] + [1 if i == j else 0 for j in range(3)] for i in range(3)]
            for c in range(3):
                piv = next(r for r in range(c, 3) if aug[r][c])
                aug[c], aug[piv] = aug[piv], aug[c]
                for r in range(3):
                    if r != c and aug[r][c]:
                        aug[r] = [x ^ y for x, y in zip(aug[r], aug[c])]
            gt_inv = [row[3:] for row in aug]
            b1p = [[sum(gt_inv[i][j] * b1[j][t] for j in range(3)) % 2 for t in range(7)] for i in range(3)]
            hx_x3_half = [a0 + [1, 0, 0, 0]] + [a1[i] + [0] + [1 if i == j else 0 for j in range(3)] for i in range(3)]
            hz_x3_half = [a0 + [1, 0, 0, 0]] + [b1p[i] + [0] + [1 if i == j else 0 for j in range(3)] for i in range(3)]
            z11 = [0] * 11
            check_matrix(2, 1, 11, 3, 3, True, hx_x3_half + [z11] * 4, [z11] * 4 + hz_x3_half)

            # 8. Self-dual gen_concat_cyclic [[8, 0, 2]]_3 pure (q=3, n_in=4 [[4,2,2]]_3 + O_1=O_2=[[2,0,2]]_9).
            w_gc3 = {
                "id": "a-9902", "kind": "gen_concat_cyclic", "submode": "css",
                "q": 3, "p": 3, "m": 1, "n": 8, "k": 0, "d": 2, "pure": True,
                "n_in": 4, "Z_0": [], "Z_1": [0], "W_0": [], "W_1": [2],
                "cert_z0": None, "cert_z1": {"z0": 0, "c1": 1, "c2": 1, "delta": 2, "s": 0},
                "cert_w0": None, "cert_w1": {"z0": 2, "c1": 1, "c2": 1, "delta": 2, "s": 0},
                "outer_1": {
                    "id": "aux", "kind": "quantum_mds_grs", "submode": "parity_d2",
                    "q": 9, "p": 3, "m": 2, "n": 2, "k": 0, "d": 2, "pure": True, "r": 1,
                },
                "outer_2": {
                    "id": "aux", "kind": "quantum_mds_grs", "submode": "parity_d2",
                    "q": 9, "p": 3, "m": 2, "n": 2, "k": 0, "d": 2, "pure": True, "r": 1,
                },
            }
            self.assertEqual(av.verify_algebraic_record(w_gc3)["derived"]["d_bound"], 2)
            # Symplectic encoder for [[4,2,2]]_3: Register A (XA0,ZA0,XA1,ZA1) + Register B (XB0,ZB0,XB1,ZB1).
            # Outer [[2,0,2]]_9 on Register A (blocks 0,1): XA_b(0)+XA_b(1) and ZA_b(0)+2*ZA_b(1) mod 3 (Wait:
            # for symplectic self-orthogonality of X0+X1 and Z0+2Z1: <X0+X1, Z0+2Z1> = 1 + 2 = 0 mod 3!).
            hx_gc3: list[list[int]] = []
            hz_gc3: list[list[int]] = []
            reg_pairs_3 = [
                (([1, 1, 1, 1], [0, 0, 0, 0]), ([0, 0, 0, 0], [1, 0, 0, 0])),
                (([0, 2, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [1, 2, 1, 2])),
                (([0, 1, 1, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [2, 0, 1, 0])),
                (([0, 1, 0, 2], [0, 0, 0, 0]), ([0, 0, 0, 0], [1, 0, 0, 2])),
            ]
            for (xv, _), (_, zv) in reg_pairs_3:
                hx_gc3.append(xv + xv)
                hz_gc3.append([0] * 8)
                hx_gc3.append([0] * 8)
                hz_gc3.append(zv + [(2 * c) % 3 for c in zv])
            check_matrix(3, 1, 8, 0, 2, True, hx_gc3, hz_gc3)

            # 9. Generalized concatenation with DEGENERATE outer O_2 = [[4, 1, 2]]_4 (weight-1 ancilla
            #    stabilizer on block 3, pt_o2 = 1) + inner [[4, 2, 2]]_2 (d_1 = 2) + O_1 = [[4, 0, 2]]_4:
            #    yields [[16, 2, 2]]_2 with pure = True (confirming d_1 * pt_o2 = 2 purity lift!).
            reg_a_2 = [
                ([1, 1, 1, 1], [1, 0, 0, 0]),
                ([0, 1, 0, 0], [1, 1, 1, 1]),
            ]
            reg_b_2 = [
                ([0, 1, 1, 0], [1, 0, 1, 0]),
                ([0, 1, 0, 1], [1, 0, 0, 1]),
            ]
            hx_gc2: list[list[int]] = []
            hz_gc2: list[list[int]] = []

            def _put_blocks(blocks: list[int], vec4: list[int]) -> list[int]:
                out = [0] * 16
                for blk in blocks:
                    out[4 * blk:4 * blk + 4] = vec4
                return out

            # O_1 = [[2,0,2]]_4 (+) [[2,0,2]]_4 on Register A (blocks {0,1} and {2,3}): 8 rows
            for pair in ([0, 1], [2, 3]):
                for xv, zv in reg_a_2:
                    hx_gc2.append(_put_blocks(pair, xv))
                    hz_gc2.append([0] * 16)
                    hx_gc2.append([0] * 16)
                    hz_gc2.append(_put_blocks(pair, zv))
            # Degenerate O_2 = [[3,1,2]]_4 (CSS over F_4: H_X=[1,w,w^2], H_Z=M*H_X on blocks {0,1,2})
            # lengthened with a weight-1 Z-ancilla on block 3 (d_o2=2, pt_o2=1): 6 rows total.
            # Encode F_4 basis vectors (c0, c1) via reg_b_2[0], reg_b_2[1] on blocks {0,1,2}:
            f4_hx_rows = [
                [(1, 0), (0, 1), (1, 1)],  # 1 * [1, w, w^2]
                [(0, 1), (1, 1), (1, 0)],  # w * [1, w, w^2]
            ]
            f4_hz_rows = [
                [(0, 1), (1, 1), (1, 0)],  # M * (1 * [1, w, w^2])
                [(1, 1), (1, 0), (0, 1)],  # M * (w * [1, w, w^2])
            ]
            for f4_row in f4_hx_rows:
                row16 = [0] * 16
                for blk, (c0, c1) in enumerate(f4_row):
                    v4 = [(c0 * a ^ c1 * b) for a, b in zip(reg_b_2[0][0], reg_b_2[1][0])]
                    row16[4 * blk:4 * blk + 4] = v4
                hx_gc2.append(row16)
                hz_gc2.append([0] * 16)
            for f4_row in f4_hz_rows:
                row16 = [0] * 16
                for blk, (c0, c1) in enumerate(f4_row):
                    v4 = [(c0 * a ^ c1 * b) for a, b in zip(reg_b_2[0][1], reg_b_2[1][1])]
                    row16[4 * blk:4 * blk + 4] = v4
                hx_gc2.append([0] * 16)
                hz_gc2.append(row16)
            for _xv, zv in reg_b_2:
                hx_gc2.append([0] * 16)
                hz_gc2.append(_put_blocks([3], zv))
            check_matrix(2, 1, 16, 2, 2, True, hx_gc2, hz_gc2)


class TestReviewHardeningRegressions(unittest.TestCase):
    def test_catalytic_cx_full_defining_set_legacy_compatibility(self) -> None:
        # Legacy catalytic_cx with full defining set Z_0=[0,1,2] (n_0=3, zero classical component)
        # must remain accepted as pure [[6, 0, 2]]_2.
        w = {
            "id": "a-9910", "kind": "catalytic_cx", "mode": "hermitian_constacyclic",
            "q": 2, "p": 2, "m": 1, "n": 6, "k": 0, "d": 2, "pure": True,
            "n_0": 3, "r": 1, "Z_0": [0, 1, 2],
            "ht0": {"z0": 0, "c1": 1, "c2": 1, "delta": 2, "s": 0},
            "ht_clean": None,
            "aux": {"aux_kind": "identity", "e": 3},
        }
        self.assertEqual(av.verify_algebraic_record(w)["d"], 2)

    def test_depth_reset_via_nested_catalytic_cx_rejected(self) -> None:
        nested_cat = {
            "id": "aux", "kind": "catalytic_cx", "mode": "hermitian_constacyclic",
            "q": 2, "p": 2, "m": 1, "n": 6, "k": 0, "d": 2, "pure": True,
            "n_0": 3, "r": 1, "Z_0": [0, 1, 2],
            "ht0": {"z0": 0, "c1": 1, "c2": 1, "delta": 2, "s": 0},
            "ht_clean": None,
            "aux": {"aux_kind": "identity", "e": 3},
        }
        w = {
            "id": "a-9911", "kind": "construction_x_cyclic", "submode": "hermitian_x",
            "q": 2, "p": 2, "m": 1, "n": 13, "k": 0, "d": 2, "pure": True,
            "n_cyc": 7, "r": 1, "Z": [0, 1, 2, 4],
            "cert_z": {"z0": 0, "c1": 1, "c2": 1, "delta": 4, "s": 0},
            "cert_big": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "aux": nested_cat,
        }
        with self.assertRaisesRegex(ValueError, "Nested catalytic_cx is forbidden"):
            av.verify_algebraic_record(w)

    def test_unbounded_allocation_guards_fail_fast(self) -> None:
        # 1. one_point_ag with huge n/t fails fast on Weierstrass / matrix budget before allocation.
        with self.assertRaisesRegex(ValueError, "invalid t=|exceeds budget"):
            av.verify_algebraic_record({
                "id": "a-9912", "kind": "one_point_ag", "submode": "artin_schreier",
                "q": 64, "p": 2, "m": 6, "n": 262144, "k": 0, "d": 2, "pure": True,
                "t": 131072, "mod_poly": [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
                "L_coeffs": [1, 1], "f_coeffs": [0, 0, 0, 1],
                "pts": [], "w": [],
            })
        # 1b. one_point_ag within t cap (t=2000) but t*n > MAX_AG_MATRIX_ENTRIES fails before H allocation.
        with self.assertRaisesRegex(ValueError, "AG matrix size"):
            av.verify_algebraic_record({
                "id": "a-9916", "kind": "one_point_ag", "submode": "artin_schreier",
                "q": 64, "p": 2, "m": 6, "n": 4000, "k": 0, "d": 2, "pure": True,
                "t": 2000, "mod_poly": [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
                "L_coeffs": [1, 1], "f_coeffs": [0, 0, 0, 1],
                "pts": [], "w": [],
            })

        # 2. extended_qr_self_dual rejects ell > 10^7 and rejects ell > 10^5 when cyc_cert is provided.
        with self.assertRaisesRegex(ValueError, r"10\^7"):
            av.verify_algebraic_record({
                "id": "a-9913", "kind": "extended_qr_self_dual", "submode": "css_binary_doubly_even",
                "q": 2, "p": 2, "m": 1, "n": 10**7 + 20, "k": 0, "d": 4, "pure": True,
                "ell": 10**7 + 19, "cyc_cert": None,
            })
        # Prime ell = 100103 is 7 mod 8.
        with self.assertRaisesRegex(ValueError, r"10\^5"):
            av.verify_algebraic_record({
                "id": "a-9914", "kind": "extended_qr_self_dual", "submode": "css_binary_doubly_even",
                "q": 2, "p": 2, "m": 1, "n": 100104, "k": 0, "d": 4, "pure": True,
                "ell": 100103, "cyc_cert": {"z0": 1, "c1": 1, "c2": 1, "delta": 2, "s": 0},
            })

        # 3. gen_concat_cyclic rejects huge alphabet power q**r_2 before computing it.
        #    n_in = 500001 = 3 * 166667 -> Z_1=[0], W_1=[166667, 333334] (r_1=3, r_2=499998).
        with self.assertRaisesRegex(ValueError, "alphabet q="):
            av.verify_algebraic_record({
                "id": "a-9915", "kind": "gen_concat_cyclic", "submode": "css",
                "q": 2, "p": 2, "m": 1, "n": 1000002, "k": 0, "d": 2, "pure": True,
                "n_in": 500001, "Z_0": [], "Z_1": [0], "W_0": [], "W_1": [166667, 333334],
                "cert_z0": None, "cert_z1": None, "cert_w0": None, "cert_w1": None,
                "outer_1": {
                    "id": "aux", "kind": "quantum_mds_grs", "submode": "parity_d2",
                    "q": 8, "p": 2, "m": 3, "n": 2, "k": 0, "d": 2, "pure": True, "r": 1,
                },
                "outer_2": {"id": "aux", "kind": "quantum_mds_grs", "q": 4, "n": 2},
            })

        # 4. gen_concat_cyclic validates raw outer_1.n and outer_2.n == n // n_in BEFORE recursive dispatch,
        #    so oversized Hermitian outers are rejected in O(1).
        z1_17 = [1, 2, 4, 8, 16, 15, 13, 9]
        w1_17 = [3, 6, 12, 7, 14, 11, 5, 10]
        with self.assertRaisesRegex(ValueError, "outer_1 length"):
            av.verify_algebraic_record({
                "id": "a-9917", "kind": "gen_concat_cyclic", "submode": "css",
                "q": 2, "p": 2, "m": 1, "n": 34, "k": 2, "d": 2, "pure": True,
                "n_in": 17, "Z_0": [], "Z_1": z1_17, "W_0": [], "W_1": w1_17,
                "cert_z0": None, "cert_z1": None, "cert_w0": None, "cert_w1": None,
                "outer_1": {
                    "id": "aux", "kind": "hermitian_curve_ag", "submode": "full_unweighted",
                    "q": 65536, "p": 2, "m": 16, "n": 65536**3, "k": 65536**3 - 2, "d": 2, "pure": True,
                    "t": 1,
                },
                "outer_2": None,
            })
        # 4b. Mismatched outer_2 length rejected BEFORE recursive dispatch.
        with self.assertRaisesRegex(ValueError, "outer_2 length"):
            av.verify_algebraic_record({
                "id": "a-9918", "kind": "gen_concat_cyclic", "submode": "css",
                "q": 3, "p": 3, "m": 1, "n": 8, "k": 0, "d": 2, "pure": True,
                "n_in": 4, "Z_0": [], "Z_1": [0], "W_0": [], "W_1": [2],
                "cert_z0": None, "cert_z1": {"z0": 0, "c1": 1, "c2": 1, "delta": 2, "s": 0},
                "cert_w0": None, "cert_w1": {"z0": 2, "c1": 1, "c2": 1, "delta": 2, "s": 0},
                "outer_1": {
                    "id": "aux", "kind": "quantum_mds_grs", "submode": "parity_d2",
                    "q": 9, "p": 3, "m": 2, "n": 2, "k": 0, "d": 2, "pure": True, "r": 1,
                },
                "outer_2": {
                    "id": "aux", "kind": "hermitian_curve_ag", "submode": "full_unweighted",
                    "q": 9, "p": 3, "m": 2, "n": 729, "k": 727, "d": 2, "pure": True, "t": 1,
                },
            })

        # 5. Hermitian curve AG direct caps: full_unweighted q > 64 and weighted_points matrix budget.
        with self.assertRaisesRegex(ValueError, "supports q <="):
            av.verify_algebraic_record({
                "id": "a-9919", "kind": "hermitian_curve_ag", "submode": "full_unweighted",
                "q": 128, "p": 2, "m": 7, "n": 128**3, "k": 128**3 - 2, "d": 2, "pure": True,
                "t": 1,
            })
        with self.assertRaisesRegex(ValueError, "AG matrix size"):
            av.verify_algebraic_record({
                "id": "a-9920", "kind": "hermitian_curve_ag", "submode": "weighted_points",
                "q": 64, "p": 2, "m": 6, "n": 4000, "k": 0, "d": 2, "pure": True,
                "t": 2000, "mod_poly": [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
                "pts": [], "w": [],
            })

    def test_29_frobenius_pfaffian_css_ag_and_constacyclic_css(self) -> None:
        """Positive, tamper-resistance, and C++ ground-truth tests for Phase 2 M3 families."""
        # 1. quantum_mds_grs submode='frobenius_pfaffian':
        #    (a) q=4 (p=2, m=2) over F_16 = F_2[x]/(x^4 + x + 1): [[16, 6, 6]]_4 and [[17, 5, 7]]_4!
        #        c = alpha (= 2) has ord 15 -> 2^5 != 1 -> exact F_2 Frobenius-Pfaffian rank == 4.
        w_fp16 = {
            "id": "a-9930", "kind": "quantum_mds_grs", "submode": "frobenius_pfaffian",
            "q": 4, "p": 2, "m": 2, "n": 16, "k": 6, "d": 6, "pure": True,
            "t": 5, "mod_poly": [1, 1, 0, 0, 1],
            "pts": list(range(16)), "c": [2] * 16,
        }
        res_fp16 = av.verify_algebraic_record(w_fp16)
        self.assertEqual(res_fp16["derived"]["d_mds"], 6)
        self.assertTrue(res_fp16["derived"]["pure_certified"])

        w_fp17 = {
            "id": "a-9931", "kind": "quantum_mds_grs", "submode": "frobenius_pfaffian",
            "q": 4, "p": 2, "m": 2, "n": 17, "k": 5, "d": 7, "pure": True,
            "t": 6, "mod_poly": [1, 1, 0, 0, 1],
            "pts": list(range(16)) + ["inf"], "c": [2] * 17,
        }
        self.assertEqual(av.verify_algebraic_record(w_fp17)["derived"]["d_mds"], 7)

        #    (b) q=8 (p=2, m=3) over F_64 = F_2[x]/(x^6 + x + 1): [[65, 21, 23]]_8 pure QMDS!
        w_fp65 = {
            "id": "a-9932", "kind": "quantum_mds_grs", "submode": "frobenius_pfaffian",
            "q": 8, "p": 2, "m": 3, "n": 65, "k": 21, "d": 23, "pure": True,
            "t": 22, "mod_poly": [1, 1, 0, 0, 0, 0, 1],
            "pts": list(range(64)) + ["inf"], "c": [2] * 65,
        }
        self.assertEqual(av.verify_algebraic_record(w_fp65)["derived"]["d_mds"], 23)

        #    (c) Tamper checks on frobenius_pfaffian:
        #        - Degenerate multiplier c = 1 (1^5 == 1 in F_16 -> rank 2 != 4) MUST fail!
        w_fp_bad_c = copy.deepcopy(w_fp16)
        w_fp_bad_c["c"] = [1] * 16
        with self.assertRaisesRegex(ValueError, "degenerate F_2 Frobenius-Pfaffian rank"):
            av.verify_algebraic_record(w_fp_bad_c)
        #        - Non-vanishing moment (t=6 on n=16 without inf: sum x^15 = 1 != 0) MUST fail!
        w_fp_bad_mom = copy.deepcopy(w_fp16)
        w_fp_bad_mom.update({"t": 6, "k": 4, "d": 7})
        with self.assertRaisesRegex(ValueError, "Frobenius-Pfaffian moment 15 failed"):
            av.verify_algebraic_record(w_fp_bad_mom)
        #        - Prime q (m == 1) MUST fail!
        with self.assertRaisesRegex(ValueError, "m >= 2"):
            av.verify_algebraic_record({
                "id": "a-9933", "kind": "quantum_mds_grs", "submode": "frobenius_pfaffian",
                "q": 3, "p": 3, "m": 1, "n": 4, "k": 2, "d": 2, "pure": True,
                "t": 1, "mod_poly": [1, 0, 1], "pts": [0, 1, 2, 3], "c": [1, 1, 1, 1],
            })

        # 2. one_point_ag Euclidean CSS submodes ('kummer_css' and 'artin_schreier_css'):
        #    (a) kummer_css over F_7 (p=7, m=1, mod_poly=[0, 1]): elliptic y^2 = x^3 + 2 (a=2, b=3, g=1).
        #        Points over F_7: x=0: y^2=2 -> y=3,4; x=3: y^2=29=1 -> y=1,6; x=5: y^2=127=1 -> y=1,6;
        #        x=6: y^2=218=1 -> y=1,6 (8 affine points!).
        #        With t=3 (basis {1, x, y}, m_deg=3, d_FR=3): sum_{P} w_P f_a(P) f_b(P) == 0 over F_7!
        #        Using equal weights w_P = 1 on all 8 points:
        #        x values are {0, 3, 5, 6} (2 pts each, +-y).
        #        sum 1 = 8 = 1 != 0; use weights on x in {0, 3, 5, 6}: w(x,y)=w_x (same for +-y):
        #        then sum w y = 0, sum w x y = 0 automatically! Remaining eqs:
        #        sum w_x = 0, sum w_x x = 0, sum w_x x^2 = 0, sum w_x y^2 = sum w_x (x^3 + 2) = 0 ->
        #        4 linear eqs in 4 weights? Notice x^3 = 1 for x in {3,5,6} and 0 for x=0!
        #        Solve on {0,3,5,6} for w_x: w0 + w3 + w5 + w6 = 0; 3w3 + 5w5 + 6w6 = 0;
        #        2w3 + 4w5 + w6 = 0 -> unique up to scale: w3=1, w5=2, w6=4 ->
        #        sum x = 3+10+24=37=2!=0 -> Lagrange weights 1/prod(x_i-x_j) on {0,3,5,6}:
        #        for 0: 1/(-3*-5*-6)=1/(-90)=1/1=1;
        #        for 3: 1/(3*-2*-3)=1/18=1/4=2;
        #        for 5: 1/(5*2*-1)=1/(-10)=1/4=2;
        #        for 6: 1/(6*3*1)=1/18=1/4=2!
        #        Check: sum w = 1+2+2+2=7=0! sum wx = 0+6+10+12=28=0! sum wx^2 = 0+18+50+72=140=0!
        #        AND sum w y^2 = sum w(x^3+2) = 1*2 + 2*3 + 2*3 + 2*3 = 20 = 6 != 0 ->
        #        so for t=2 (basis {1, x}, m_deg=2, d_FR=2): sum w = 0, sum wx = 0, sum wx^2 = 0 ALL HOLD!
        #        Check [[8, 4, 2]]_7 pure (or t=3 on 10 pts of y^2 = x^3 + x + 1 over F_7? Even simpler:
        #        for y^2 = x^3 + 2 on 8 pts, t=2 has m_deg=2, d_FR=2, k=4 -> [[8, 4, 2]]_7 pure!).
        pts_k7 = [[0, 3], [0, 4], [3, 1], [3, 6], [5, 1], [5, 6], [6, 1], [6, 6]]
        w_k7 = [1, 1, 2, 2, 2, 2, 2, 2]
        w_ag_kcss = {
            "id": "a-9934", "kind": "one_point_ag", "submode": "kummer_css",
            "q": 7, "p": 7, "m": 1, "n": 8, "k": 4, "d": 2, "pure": True,
            "t": 2, "mod_poly": [0, 1], "a": 2, "f_coeffs": [2, 0, 0, 1],
            "pts": pts_k7, "w": w_k7,
        }
        self.assertEqual(av.verify_algebraic_record(w_ag_kcss)["derived"]["d_fr"], 2)

        #    (b) artin_schreier_css over F_4 (p=2, m=2, mod_poly=[1, 1, 1]): Hermitian curve y^2 + y = x^3
        #        has 8 affine points over F_4, g=1, unweighted w=[1]*8, t=3 (basis {1, x, y}, m_deg=3, d_FR=3)!
        #        Wait: check sum_{8 pts} x^i y^j: x in {0,1,2,3}, x^3=0 for x=0 and x^3=1 for x in {1,2,3}.
        #        For x=0: y in {0,1}; for x in {1,2,3}: y in {2,3}.
        #        sum 1=0, sum x=0, sum y=0+1+3*(2+3)=1+3=0, sum x^2=0, sum xy=(1+2+3)*(2+3)=0,
        #        sum y^2 = (0+1) + 3*(3+2) = 1 + 3 = 0! ALL 6 INNER PRODUCTS VANISH -> [[8, 2, 3]]_4 PURE!!
        pts_as4 = [[0, 0], [0, 1], [1, 2], [1, 3], [2, 2], [2, 3], [3, 2], [3, 3]]
        w_ag_ascss = {
            "id": "a-9935", "kind": "one_point_ag", "submode": "artin_schreier_css",
            "q": 4, "p": 2, "m": 2, "n": 8, "k": 2, "d": 3, "pure": True,
            "t": 3, "mod_poly": [1, 1, 1], "L_coeffs": [1, 1], "f_coeffs": [0, 0, 0, 1],
            "pts": pts_as4, "w": [1] * 8,
        }
        self.assertEqual(av.verify_algebraic_record(w_ag_ascss)["derived"]["d_fr"], 3)

        #    (c) Tamper checks on CSS one_point_ag:
        w_ag_bad_w = copy.deepcopy(w_ag_ascss)
        w_ag_bad_w["w"] = [2] + [1] * 7
        with self.assertRaisesRegex(ValueError, "weighted Euclidean CSS orthogonality failed"):
            av.verify_algebraic_record(w_ag_bad_w)
        w_ag_bad_sq = copy.deepcopy(w_ag_kcss)
        w_ag_bad_sq["f_coeffs"] = [0, 0, 0, 1]  # x^3 is not squarefree!
        with self.assertRaisesRegex(ValueError, "squarefree"):
            av.verify_algebraic_record(w_ag_bad_sq)

        # 3. css_constacyclic_bch (Kind 18):
        #    q=3, n=4, r=2 (negacyclic over F_3: n_mod = 8, odd residues {1, 3, 5, 7}, mult=3):
        #    3-cosets of odd mod 8: {1, 3} and {5, 7}. Notice -{1, 3} = {7, 5}!
        #    Take Z_1 = {1, 3} (size 2, HT delta=3 -> d1=3!) and Z_2 = {1, 3} (so -Z_2 = {5, 7}, disjoint from Z_1!):
        #    k = 4 - 2 - 2 = 0, d = 3 -> [[4, 0, 3]]_3 pure (tetracode CSS!!)!
        w_cc3 = {
            "id": "a-9936", "kind": "css_constacyclic_bch",
            "q": 3, "p": 3, "m": 1, "n": 4, "k": 0, "d": 3, "pure": True,
            "r": 2, "Z_1": [1, 3], "Z_2": [1, 3],
            "ht1": {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0},
            "ht2": {"z0": 5, "c1": 1, "c2": 1, "delta": 3, "s": 0},
        }
        self.assertEqual(av.verify_algebraic_record(w_cc3)["derived"]["d_bound"], 3)

        #    Tamper checks on css_constacyclic_bch:
        #    - Overlap Z_1 cap (-Z_2) != empty (Z_1={1,3}, Z_2={5,7} -> -Z_2={1,3} overlaps!) MUST fail!
        w_cc3_ov = copy.deepcopy(w_cc3)
        w_cc3_ov["Z_2"] = [5, 7]
        w_cc3_ov["ht2"] = {"z0": 1, "c1": 1, "c2": 1, "delta": 3, "s": 0}
        with self.assertRaisesRegex(ValueError, "dual containment"):
            av.verify_algebraic_record(w_cc3_ov)
        #    - Twist r not dividing q - 1 (r=3 for q=3) MUST fail!
        w_cc3_r = copy.deepcopy(w_cc3)
        w_cc3_r["r"] = 3
        with self.assertRaisesRegex(ValueError, "divide q - 1"):
            av.verify_algebraic_record(w_cc3_r)

        # 4. Direct C++ distance_checker ground-truth cross-checks for frobenius_pfaffian [[16, 6, 6]]_4
        #    and artin_schreier_css [[8, 2, 3]]_4!
        cpp_src = BUNDLE_ROOT / "distance_checker.cpp"
        if cpp_src.is_file():
            with tempfile.TemporaryDirectory() as td:
                checker = str(Path(td) / "distance_checker")
                subprocess.run(
                    ["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", str(cpp_src), "-o", checker],
                    check=True, capture_output=True, text=True,
                )

                def _check_cpp(p: int, m: int, n: int, k: int, d_claim: int, exp_pure: bool, hx: list[list[int]], hz: list[list[int]]) -> None:
                    lines = [f"BLOCK_SYMP w-9999 {p} {m} {n} {k} {d_claim} 30.000"]
                    for a_row, b_row in zip(hx, hz):
                        lines.append(" ".join(str(x) for x in a_row + b_row))
                    pr = subprocess.run([checker], input="\n".join(lines) + "\n", text=True, capture_output=True, check=False)
                    self.assertEqual(pr.returncode, 0, pr.stdout + pr.stderr)
                    self.assertIn(f"PASS ", pr.stdout, pr.stdout)
                    self.assertIn(f"is_pure={1 if exp_pure else 0}", pr.stdout, pr.stdout)

                # 4a. artin_schreier_css [[8, 2, 3]]_4 over F_4 (p=2, m=2):
                #     Basis {1, x, y} on 8 points -> 3 rows over F_4 -> 6 F_2 rows for H_X and 6 for H_Z
                #     using trace-dual F_2 basis (1, w) of F_4 where Tr(a*b) = [[0,1],[1,1]]? Use self-dual
                #     F_2 basis of F_4: {w, w^2} satisfies Tr(w*w)=1, Tr(w*w^2)=0, Tr(w^2*w^2)=1!
                F4 = av._get_field_ext(2, (1, 1, 1))
                # In F_4 = {0, 1, 2=w, 3=w^2}, decompose z = c0*2 + c1*3 -> c0 = (z>>1)^(z&1)...
                # Wait: 0=(0,0), 1=2+3=(1,1), 2=(1,0), 3=(0,1)! Check Tr: Tr(1)=0, Tr(2)=1, Tr(3)=1.
                sd4 = {0: (0, 0), 1: (1, 1), 2: (1, 0), 3: (0, 1)}
                H_as4_f4 = [
                    [1 for _ in pts_as4],
                    [x for x, _ in pts_as4],
                    [y for _, y in pts_as4],
                ]
                hx_as4: list[list[int]] = []
                for row in H_as4_f4:
                    for sc in (1, 2):
                        bits: list[int] = []
                        for val in row:
                            bits.extend(sd4[F4.mul(sc, val)])
                        hx_as4.append(bits)
                z16 = [0] * 16
                _check_cpp(2, 2, 8, 2, 3, True, hx_as4 + [z16] * 6, [z16] * 6 + hx_as4)

                # 4b. frobenius_pfaffian [[16, 12, 3]]_4 (t=2 on F_16, c=2, pure QMDS) via exact Darboux
                #     symplectic basis of B_2(x, y) = Tr_{F_16/F_2}(2*(x*y^2 + x^2*y))!
                F16 = av._get_field_ext(2, (1, 1, 0, 0, 1))

                def tr16(z: int) -> int:
                    acc, cur = 0, z
                    for _ in range(4):
                        acc = F16.add(acc, cur)
                        cur = F16.pow(cur, 2)
                    return acc

                def b2(u: int, v: int) -> int:
                    return tr16(F16.mul(2, F16.add(F16.mul(u, F16.pow(v, 2)), F16.mul(F16.pow(u, 2), v))))

                # Build exact Darboux basis (e0, f0, e1, f1) of (F_16, b2)
                e0 = 1
                f0 = next(x for x in range(1, 16) if b2(e0, x) == 1)
                orth = [x for x in range(1, 16) if b2(e0, x) == 0 and b2(f0, x) == 0]
                e1 = orth[0]
                f1 = next(x for x in orth if b2(e1, x) == 1)
                hx_fp, hz_fp = [], []
                for row in ([1] * 16, list(range(16))):
                    for sc in (1, 2, 4, 8):
                        rx, rz = [], []
                        for val in row:
                            sv = F16.mul(sc, val)
                            rx.extend([b2(sv, f0), b2(sv, f1)])
                            rz.extend([b2(e0, sv), b2(e1, sv)])
                        hx_fp.append(rx)
                        hz_fp.append(rz)
                _check_cpp(2, 2, 16, 12, 3, True, hx_fp, hz_fp)


if __name__ == "__main__":
    unittest.main(verbosity=2)
