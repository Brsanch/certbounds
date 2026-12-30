"""Standalone checks of the field-linear witnesses used for descent to q=4."""

from __future__ import annotations

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from horizon import q16
from horizon.propagation import Horizon


class Q16Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = json.loads(q16._DATA.read_bytes())

    def test_constructions_and_descent(self):
        engine = Horizon({16: 64, 4: 120})
        self.assertEqual(q16.verify_q16(engine), 27)
        engine.close()
        for n, k, d in ((9, 7, 2), (15, 13, 2), (24, 2, 12), (24, 4, 11),
                        (27, 19, 5), (28, 14, 8), (32, 0, 15), (59, 1, 24),
                        (60, 40, 11)):
            with self.subTest(n=n, k=k):
                self.assertTrue(engine.lower(16, n, k, d, d, True))
                self.assertTrue(engine.lower(4, 2*n, 2*k, d, d, True))
        engine.verify(engine.cells(), engine.trace())

    def test_site_and_weight_mutations(self):
        families = {record["kind"]: record for record in self.records.values()}
        self.assertEqual(len(families), 4)
        for kind, record in families.items():
            with self.subTest(kind=kind):
                self.assertGreater(q16.check_record(record)[2], 1)
                pts, weights = record["pts"], record["w"]
                altered = 1 if weights[0] != 1 else weights[1] if weights[1] != 1 else 2
                for edits in (
                    dict(pts=[pts[1], *pts[1:]]), dict(pts=pts[:-1]),
                    dict(w=[0, *weights[1:]]), dict(w=[True, *weights[1:]]),
                    dict(w=[altered, *weights[1:]]), dict(n=float(record["n"])),
                    dict(t=True), dict(m=8), dict(kind="unknown"), dict(d=32),
                ):
                    with self.assertRaises(ValueError):
                        q16.check_record(dict(record, **edits))
                if kind != "hermitian_grs":
                    x, y = pts[0]
                    with self.assertRaises(ValueError):
                        q16.check_record(dict(record, pts=[[x, y ^ 2], *pts[1:]]))

    def test_curve_parameters(self):
        for wid, edits in (
            ("elliptic-24-2", {"Q_pt": [0, 196]}),
            ("elliptic-24-4", {"coeffs_2": [0, 0, 1, 0, 11]}),
            ("w0228", {"genus": 1}), ("w0230", {"is_char2": 1}),
            ("w0239", {"poly": [False, 0, 0, 0, 0, 1]}),
            ("w0399", {"r": 2}),
        ):
            with self.subTest(wid=wid), self.assertRaises(ValueError):
                q16.check_record(dict(self.records[wid], **edits))

    def test_elliptic_subset_at_infinity(self):
        field = q16.get_field(2, 8)
        x, y = self.records["elliptic-24-2"]["pts"][0]
        points = [(x, y), (x, field.add(y, 1))]
        with self.assertRaisesRegex(ValueError, "divisor test"):
            q16._elliptic(field, points, 2)

    def test_malformed_archive_admits_nothing(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "witnesses.json"
            rows = self.records.copy()
            rows.pop("w0399")
            bad = dict(self.records, w2785=dict(self.records["w2785"], t=0))
            for s in ('{"a": 1, "a": 2}', '{"n": 1.5}', '{"n": NaN}',
                      json.dumps(rows), json.dumps(bad)):
                engine = Horizon({16: 100})
                path.write_text(s, encoding="utf-8")
                with patch.object(q16, "_DATA", path), self.assertRaises(ValueError):
                    q16.verify_q16(engine)
                self.assertFalse(list(engine.trace()))


if __name__ == "__main__":
    unittest.main()
