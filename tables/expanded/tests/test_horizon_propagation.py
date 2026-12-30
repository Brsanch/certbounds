"""Mutation and implication tests for the additive stabilizer closure."""

from __future__ import annotations

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from horizon.propagation import Horizon


class PropagationTests(unittest.TestCase):
    def test_frontier_preserves_joint_guarantees(self):
        e = Horizon({4: 10})
        e.add_lower(4, 9, 1, 4, 1, True, "linear")
        e.add_lower(4, 9, 1, 4, 2, False, "partial")
        e.add_lower(4, 9, 1, 3, 3, False, "pure")
        self.assertEqual(len(e.frontier(4, 9, 1)), 3)
        self.assertIsNone(e.lower(4, 9, 1, 4, 3))
        self.assertIsNone(e.lower(4, 9, 1, 4, 2, True))
        self.assertEqual(e.lower(4, 9, 1, 3, 3).source, "pure")
        e.close()
        self.assertEqual(e.lower(4, 9, 0).value, 3)
        self.assertEqual(e.lower(4, 8, 2).rule, "shortening")
        self.assertEqual(e.lower(4, 10, 1).pure_to, 1)
        self.assertIsNone(e.lower(4, 8, 2, 3))
        self.assertIsNone(e.lower(4, 9, 0, 4))
        e.verify(e.cells(), e.trace())

    def test_puncture_needs_linearity_or_purity_two(self):
        e = Horizon({4: 10, 3: 10})
        for q in (4, 3):
            e.add_lower(q, 9, 1, 4, 1, False, "additive")
        e.close()
        self.assertTrue(e.lower(3, 8, 1, 3, linear=True))
        self.assertIsNone(e.lower(4, 8, 1, 3))
        self.assertEqual(e.lower(4, 9, 1, linear=True).rule, "trivial")
        e.add_lower(4, 9, 1, 4, 2, False, "partial")
        e.close()
        self.assertEqual(e.lower(4, 8, 1).pure_to, 1)
        self.assertIsNone(e.lower(4, 7, 1, 2))
        e.add_lower(4, 9, 1, 4, 3, False, "stronger")
        e.close()
        self.assertEqual(e.lower(4, 8, 1).pure_to, 2)
        self.assertEqual(e.lower(4, 7, 1).pure_to, 1)
        self.assertIsNone(e.lower(4, 9, 0, 2))
        e.verify(e.cells(), e.trace())

    def test_composition_order(self):
        def compute(reverse):
            e = Horizon({4: 20, 16: 5})
            for q, n, k in ((16, 5, 1), (4, 4, 2))[::(-1 if reverse else 1)]:
                e.add_lower(q, n, k, 2, 2, q == 16, "witness")
                e.close()
            return e

        a, b = compute(False), compute(True)
        self.assertEqual(a.cells(), b.cells())
        for e in (a, b):
            self.assertTrue(e.lower(4, 10, 2, 2, 2, True))
            self.assertEqual(e.lower(4, 20, 2, 4, 2).rule, "concatenation")
            self.assertFalse(e.lower(4, 20, 2, 4, 2, True))
            self.assertFalse(e.lower(4, 20, 2, 4, 3))
            self.assertEqual(e.lower(4, 8, 4, 2, 2).rule, "direct_sum")
            e.verify(e.cells(), e.trace())

    def test_upper_coverage_and_parity(self):
        e = Horizon({3: 10, 4: 10})
        for q in (3, 4):
            e.add_upper(q, 8, 2, 2, "exclusion")
        e.close()
        self.assertEqual(e.upper(3, 7, 2).rule, "lengthening_upper")
        self.assertEqual(e.upper(3, 8, 3).rule, "subcode_upper")
        self.assertEqual(e.upper(3, 9, 2).rule, "puncturing_upper")
        self.assertEqual(e.upper(4, 9, 2).rule, "singleton")
        self.assertEqual(e.upper(4, 9, 1).rule, "qmds_shortening_upper")
        self.assertEqual(e.upper(4, 9, 1).value, 4)
        e.verify(e.cells(), e.trace())

        e = Horizon({4: 8})
        e.add_upper(4, 6, 1, 2, "odd")
        e.add_upper(4, 6, 0, 2, "state")
        e.close()
        self.assertEqual(e.upper(4, 7, 0).rule, "singleton")
        self.assertEqual(e.upper(4, 5, 0).rule, "singleton")
        # The even-redundancy subcode upper at (6, 2) can still shorten.
        self.assertEqual(e.upper(4, 7, 1).value, 3)

    def test_inputs_are_strict_and_conflicts_fail(self):
        e = Horizon({4: 10})
        for args in ((4, 9, 1, 3, 4), (4, 9, 0, 3, 1), (4, 9, 1, 6, 1),
                     (4, 11, 1, 2), (4, 9, True, 2), (4, 9, 1, 3.0),
                     (4, 9, 1, 3, True), (4, 9, 1, 2, 1, 1)):
            with self.assertRaises(ValueError):
                e.add_lower(*args, source="malformed")
        with self.assertRaises(ValueError):
            e.add_upper(4, 9, 1, 2)
        e.add_upper(4, 8, 1, 2, "upper")
        with self.assertRaisesRegex(ValueError, "conflict"):
            e.add_lower(4, 8, 1, 3, source="conflicting lower")
        e.add_lower(4, 9, 1, 3, source="lower")
        with self.assertRaisesRegex(ValueError, "conflict"):
            e.add_upper(4, 9, 1, 2, "conflicting upper")
        for p in (-1, True, 1.0, 3):
            with self.assertRaises(ValueError):
                e.add_lower(4, 10, 1, 2, source="bad premise", parents=(p,))

    def test_superseded_and_default_premises_retained(self):
        e = Horizon({4: 9})
        old = e.add_lower(4, 8, 2, 2, 2, False, "first")
        base = e.lower(4, 2, 2)
        limit = e.upper(4, 8, 2)
        e.add_lower(4, 9, 3, 3, 3, True, "second", parents=(old.id, base.id, limit.id))
        e.add_lower(4, 8, 2, 3, 3, True, "third")
        self.assertNotIn(old, e.frontier(4, 8, 2))
        proof = list(e.trace())
        self.assertTrue({old.id, base.id, limit.id} <= {w["id"] for w in proof})
        e.verify(e.cells(), proof)

    def test_table_and_trace_mutations(self):
        def build():
            e = Horizon({4: 8})
            e.add_lower(4, 7, 2, 3, 3, False, "proof")
            return e

        e = build()
        table, trace = e.cells(), list(e.trace())
        build().verify(table, trace)
        self.assertEqual(list(e.trace()), trace)
        cid = "q4-n7-k2"
        self.assertEqual(table[cid], [3, 3])
        for edits in ({cid: [2, 3]}, {cid: [3, 3.0]}, {"q4-n1-k1": [True, 1]},
                      {"q4-n9-k0": [1, 4]}):
            with self.assertRaises(ValueError):
                e.verify({**table, **edits}, trace)
        with self.assertRaises(ValueError):
            e.verify({k: v for k, v in table.items() if k != cid}, trace)
        for changed in (trace[:-1], trace[1:], trace[::-1], trace + trace[:1]):
            with self.assertRaises(ValueError):
                e.verify(table, changed)
        for edits in (dict(id=True), dict(q=3), dict(k=3), dict(pure_to=1),
                      dict(value=2), dict(linear=0), dict(source="invented"),
                      dict(rule="unknown"), dict(dir="upper"), dict(extra=1)):
            with self.assertRaises(ValueError):
                e.verify(table, [dict(trace[0], **edits), *trace[1:]])
        self.assertEqual(trace[1]["parents"], [1])
        for parent in (True, 1.0, 0, trace[1]["id"]):
            with self.assertRaises(ValueError):
                e.verify(table, [trace[0], dict(trace[1], parents=[parent]), *trace[2:]])
        node = e.lower(4, 8, 2)
        with self.assertRaisesRegex(ValueError, "invalid lengthening"):
            e._check_step(node._replace(pure_to=2))

    def test_seed_table_precedes_published_bounds(self):
        # Minimal transport fixture representing a previously checked archive.
        cells = Horizon({4: 5}).cells()
        cells["q4-n5-k1"] = [2, 3]
        table = dict(cells=cells, summary={"max_n_by_q": {"4": 5}})
        with TemporaryDirectory() as tmp:
            data = Path(tmp) / "data"
            data.mkdir()
            row = dict(id="a", q=4, n=5, k=1, d=2, pure=True)
            (data / "lower_witnesses.jsonl").write_text(json.dumps(row), encoding="utf-8")
            (data / "algebraic_witnesses.jsonl").touch()
            (data / "propagation_dag.jsonl").touch()
            seed = data / "seed_bounds_table.json"
            seed.write_text(json.dumps(table), encoding="utf-8")
            public = data / "bounds_table.json"
            public.write_text("{}", encoding="utf-8")
            e = Horizon({4: 5})
            e.add_archive(Path(tmp))
            self.assertFalse(e.lower(4, 5, 1).linear)
            self.assertEqual(e.lower(4, 5, 1).source, "seed/a")
            seed.replace(public)
            other = Horizon({4: 5})
            other.add_archive(Path(tmp))
            self.assertEqual(other.cells(), e.cells())
            cells["q4-n5-k1"] = [3, 3]
            public.write_text(json.dumps(table), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "lower mismatch"):
                Horizon({4: 5}).add_archive(Path(tmp))


if __name__ == "__main__":
    unittest.main()
