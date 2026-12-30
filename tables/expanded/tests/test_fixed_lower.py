"""Standalone mutation checks for the fixed lower construction proofs."""

from __future__ import annotations

import copy
from importlib import import_module
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from horizon import fixed
from horizon.fixed import verify_w2_track3
from horizon.propagation import Horizon


def _hypothesis(cid):
    """Test a conditional implication at its strongest permissible input.

    These are hypothetical Singleton parameters used only in a unit test of
    the implication. No such assumption is ever inserted in the proof DAG.
    """
    q, n, k = fixed._coords(cid)
    d = 1 + (n - k) // 2
    return dict(cell_id=cid, q=q, n=n, k=k, d_lo=d, lo_pure_to=d, lo_mode="pure",
                lo_fam="fq_linear_stabilizer")


class FixedProofTests(unittest.TestCase):
    def test_all_witness_kinds(self):
        seen = set()
        for name, verifier, count in fixed.PACKS:
            rows, aux = fixed._load(name, count)
            module = import_module("horizon.fixed." + verifier)
            options = fixed._options(module, aux)
            for row in rows:
                w = row["witness"]
                case = verifier, w["kind"], bool(row["parents"])
                if case in seen:
                    continue
                seen.add(case)
                with self.subTest(case=case):
                    # Positive control, followed by mutations of exactly the
                    # same witness with the same conditional premises.
                    cells = {cid: _hypothesis(cid) for cid in row["parents"]}
                    result = fixed._check(module, w, cells, options)
                    fixed._match(row, result)
                    with self.assertRaises(ValueError):
                        fixed._match(dict(row, value=result["d"] + 1), result)
                    damaged = dict(w, d=False) if "d" in w else dict(w, params={})
                    with self.assertRaises(ValueError):
                        fixed._check(module, damaged, cells, options)
                    with self.assertRaises(ValueError):
                        fixed._check(module, dict(w, kind="unregistered"), cells, options)
                    if w["kind"] == "hermitian_fq2_stabilizer":
                        bad_matrix = copy.deepcopy(w)
                        bad_matrix["H"][0][0] ^= 1
                        with self.assertRaises(ValueError):
                            fixed._check(module, bad_matrix, {}, options)
                    if cells:
                        with self.assertRaises((ValueError, KeyError)):
                            fixed._check(module, w, {}, options)
        self.assertEqual(len(seen), 152)
        self.assertEqual(len({kind for _, kind, _ in seen}), 95)

    def test_altered_certificate_entries(self):
        fields = {
            "w3_track1_d456_zippers": "H1",
            "w4_track3_q38_qt_ag": "g_polys",
            "w6_track1_3d_hotspots": "H",
            "w8_track2_ps_ag_subspace": "pts",
            "w8_track4_exact_selfdual": "v1_hex",
        }
        for name, verifier, count in fixed.PACKS:
            if name not in fields:
                continue
            with self.subTest(pack=name):
                rows, aux = fixed._load(name, count)
                module = import_module("horizon.fixed." + verifier)
                options = fixed._options(module, aux)
                wit = rows[0]["witness"]
                fixed._match(rows[0], fixed._check(module, wit, {}, options))
                field = fields[name]
                if field == "v1_hex":
                    wit[field] = format(int(wit[field], 16) ^ 1, "x")
                elif field == "pts":
                    wit[field][0] = wit[field][1]
                else:
                    wit[field][0][0] ^= 1
                with self.assertRaises(ValueError):
                    fixed._check(module, wit, {}, options)

    def test_auxiliary_corruption(self):
        for name, verifier, count in fixed.PACKS:
            if name not in fixed.AUXILIARIES:
                continue
            _, aux = fixed._load(name, count)
            module = import_module("horizon.fixed." + verifier)
            for category in aux:
                with self.subTest(pack=name, table=category):
                    broken = copy.deepcopy(aux)
                    table = broken[category]
                    obj = table[0] if type(table) is list else next(iter(table.values()))
                    field = {
                        "gqcc_chains": "deltas", "css_gcc_chains": "deltas",
                        "qt_parents": "gens", "curves": "all_pts", "inner_flags": "B0",
                    }[category]
                    obj[field] = []
                    with self.assertRaises(ValueError):
                        fixed._options(module, broken)

    def test_incompatible_parent_guarantees(self):
        # The same code must justify both the distance and the purity.
        engine = Horizon()
        engine.add_lower(16, 10, 2, 4, 1, True, "conditional-a")
        engine.add_lower(16, 10, 2, 3, 3, True, "conditional-b")
        parents = ["q16-n10-k2", "q4-n2-k2"]
        witness = dict(id="unit-001", kind="cross_q_basis_expand", stage=1, q=4, n=20,
                       k=4, d=4, pure_to=3, mode="degenerate", outer=parents[0], inner=parents[1])
        row = dict(q=4, n=20, k=4, value=4, pure_to=3, mode="degenerate", cell_id="q4-n20-k4",
                   parents=parents, witness=witness, family="fq_linear_stabilizer", method="basis")
        fixed._validate(row)
        options = fixed._options(verify_w2_track3, {})
        with self.assertRaises(ValueError):
            fixed._replay(engine, verify_w2_track3, options, row)
        engine.add_lower(16, 10, 2, 4, 4, False, "conditional-c")
        with self.assertRaisesRegex(ValueError, "linearity"):
            fixed._replay(engine, verify_w2_track3, options, row)
        linear = engine.add_lower(16, 10, 2, 4, 4, True, "conditional-d")
        actual = fixed._replay(engine, verify_w2_track3, options, row)
        self.assertEqual(actual[0], linear.id)
        for change in ({"k": True}, {"q": 4.0}, {"value": 10}, {"mode": "pure"},
                       {"cell_id": "q04-n20-k4"}, {"parents": ["q4-n0-k0"]}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                fixed._validate(dict(row, **change))
        with self.assertRaises(ValueError):
            fixed._replay(engine, verify_w2_track3, options, dict(row, family="css"))

    def test_projected_family_cannot_be_raised(self):
        # A three-site generalized GHZ state detects each one-site error.
        # Use only its additive guarantee. The concatenation then has no
        # premise proving linearity over the full extension field.
        engine = Horizon()
        engine.add_lower(9, 3, 0, 2, 2, source="three-site GHZ")
        name, _, count = next(p for p in fixed.PACKS if p[0] == "w2_track3_gc_qc_cx")
        rows, aux = fixed._load(name, count)
        row = next(r for r in rows if r["witness"]["id"] == "t3-006445")
        self.assertEqual((row["family"], row["value"], row["pure_to"]),
                         ("additive_stabilizer", 2, 2))
        options = fixed._options(verify_w2_track3, aux)
        self.assertEqual(len(fixed._replay(engine, verify_w2_track3, options, row)), 2)
        with self.assertRaisesRegex(ValueError, "linearity"):
            fixed._replay(engine, verify_w2_track3, options,
                          dict(row, family="fq_linear_stabilizer"))

    def test_missing_parent_stops_replay(self):
        name, verifier, count = fixed.PACKS[1]
        rows, _ = fixed._load(name, count)
        # The first bundle needs a distance-two inner code. Without it the
        # conclusion cannot be used as a premise for its own proof.
        engine = Horizon()
        with patch.object(fixed, "PACKS", ((name, verifier, 1),)), \
             patch.object(fixed, "_load", return_value=([rows[0]], {})):
            with self.assertRaisesRegex(ValueError, "unverified lower"):
                fixed.verify_fixed(engine)
            # X^6 and Z^6 commute and detect every single-qubit error.
            inner = engine.add_lower(2, 6, 4, 2, 2, source="all-X/all-Z")
            checked = fixed.verify_fixed(engine)
            self.assertEqual(len(checked), 1)
            self.assertIn(inner.id, checked[0]["parent_ids"])


if __name__ == "__main__":
    unittest.main()
