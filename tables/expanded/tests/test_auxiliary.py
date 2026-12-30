"""Positive controls and mutations for the auxiliary construction witnesses."""

from __future__ import annotations

import copy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from horizon import auxiliary
from horizon.common import decode
from horizon.propagation import Horizon, MAX_N_BY_Q


class AuxiliaryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = decode(auxiliary._DATA.read_bytes())

    def test_checked_roots_and_promoted_parents(self):
        grid = {q: n for q, n in MAX_N_BY_Q.items() if q >= 7}
        e = Horizon(grid)
        self.assertEqual(auxiliary.verify_auxiliary(e), 411)
        e.close()
        targets = [(16, 17, k) for k in (0, 1, 2, 3, 5)]
        targets.extend([(16, 18, 2), (16, 18, 4)])
        targets.extend((16, 19, k) for k in range(1, 6))
        targets.extend((q, n, 1) for q in (17, 19, 23)
                       for n in range(29 if q == 23 else 27, 34, 2))
        for q, n, k in targets:
            with self.subTest(q=q, n=n, k=k):
                d = 1 + (n-k)//2
                self.assertIsNotNone(e.lower(q, n, k, d, d, True))
        e.verify(e.cells(), e.trace())

    def test_conflicting_or_malformed_headers(self):
        row = self.records["w2779"]
        self.assertEqual(auxiliary.check_record(row), (13, 49, 31, 10))
        for changes in (dict(k=30), dict(q=11), dict(d=11), dict(n=49.0), dict(t=True),
                        dict(p=1), dict(m=100000000), dict(id="extra"), dict(kind="bad")):
            with self.assertRaises(ValueError):
                auxiliary.check_record(dict(row, **changes))

    def test_hermitian_matrices(self):
        for key in ("w2779", "w0523", "w0618", "w2473", "q16-n20-k2"):
            row = self.records[key]
            pts, weights = row["pts"], row["w"]
            with self.subTest(key=key):
                self.assertGreater(auxiliary.check_record(row)[3], 1)
                for changes in (
                    dict(pts=pts[:-1]), dict(pts=[pts[1], *pts[1:]]),
                    dict(w=[True, *weights[1:]]), dict(w=[0, *weights[1:]]),
                    dict(w=[1 if weights[0] != 1 else 2, *weights[1:]]),
                ):
                    with self.assertRaises(ValueError):
                        auxiliary.check_record(dict(row, **changes))
        # The genus-one Goppa argument by itself proves d >= t.
        self.assertEqual(auxiliary.check_record(self.records["w2473"]), (7, 56, 40, 8))

    def test_elliptic_pole_and_divisor(self):
        row = self.records["w0618"]
        with self.assertRaisesRegex(ValueError, "pole"):
            auxiliary.check_record(dict(row, Q_pt=row["pts"][0]))
        with self.assertRaisesRegex(ValueError, "singular"):
            auxiliary.check_record(dict(row, coeffs_2=[0]*5))
        # Two of these four points are inverses, so the first pair sums
        # to O. A degree-two divisor at infinity cannot certify MDS here.
        g1 = self.records["w2473"]
        bad = dict(g1, kind="elliptic_hermitian", Q_pt=None, t=2, n=4,
                   pts=g1["pts"][:4], w=g1["w"][:4])
        with self.assertRaisesRegex(ValueError, "separation"):
            auxiliary.check_record(bad)

    def test_hyperelliptic_geometry_and_css(self):
        for key in ("w0242", "w0849", "w2284", "w2295", "w2793"):
            row = self.records[key]
            with self.subTest(key=key):
                self.assertGreater(auxiliary.check_record(row)[3], 1)
                for changes in (
                    dict(is_char2=not row["is_char2"]), dict(genus=0), dict(twist=0),
                    dict(w=[1 if row["w"][0] != 1 else 2, *row["w"][1:]]),
                    dict(poly=[*row["poly"][:-1], 0]),
                ):
                    with self.assertRaises(ValueError):
                        auxiliary.check_record(dict(row, **changes))
        with self.assertRaisesRegex(ValueError, "singular"):
            auxiliary.check_record(dict(self.records["w0849"], poly=[0]*5 + [1]))

    def test_paired_projection(self):
        row = copy.deepcopy(self.records["w2322"])
        self.assertEqual(auxiliary.check_record(row), (17, 34, 0, 18))
        for changes in (dict(alpha=1), dict(b=[0, 0]), dict(fq_linear=False)):
            with self.assertRaises(ValueError):
                auxiliary.check_record(dict(row, **changes))
        row["rows"][0][0] = (row["rows"][0][0] + 1) % 17
        with self.assertRaises(ValueError):
            auxiliary.check_record(row)

    def test_incomplete_or_invalid_batch_admits_nothing(self):
        e = Horizon()
        for rows in ({}, dict(self.records, **{"q16-n18-k0": {}})):
            with patch.object(auxiliary, "decode", return_value=rows), self.assertRaises(ValueError):
                auxiliary.verify_auxiliary(e)
            self.assertEqual(list(e.trace()), [])


if __name__ == "__main__":
    unittest.main()
