"""Adversarial checks of catalogue dispatch, exact proof kernels and native partitions."""

from collections import Counter, defaultdict
from copy import deepcopy
from pathlib import Path
import gzip
import os
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from horizon import native, upper, support
from horizon.common import DATA, decode, parse_cell, records
from horizon.construction import check_construction, verify_groups
from horizon.extra import check_paired_state, logical_records
from horizon.atlas_extra import atlas_records, check_extra
from horizon.propagation import Horizon
from horizon.checks import verify_w17_sym_bz as orbit
from horizon.checks.odd_spread import verify_odd_spread_pairing
from horizon.checks.structured import validate
from horizon.shadow import verify as paper


def representatives(group):
    seen = set()
    for _, row in records(group):
        cert = row[-1]
        key = (row[0], cert["kind"], cert.get("subkind"))
        if key not in seen:
            seen.add(key)
            yield key, row


def zeros(x):
    if type(x) is dict:
        return {k: zeros(v) for k, v in x.items()}
    if type(x) is list:
        return [zeros(v) for v in x]
    return "0" if type(x) is str else 0


class HorizonMutations(unittest.TestCase):
    def test_json(self):
        for bad in ('{"x":0,"x":1}', '[1.0]', '[-Infinity]', '[NaN]', '1e10'):
            with self.assertRaises(ValueError):
                decode(bad)

    def test_exclusions(self):
        families = 0
        for group in ("upper", "split"):
            for key, row in representatives(group):
                families += 1
                engine = Horizon()
                cert = row[-1]
                premise = cert.get("pure_proof", cert)
                if "parent_cell" in premise:
                    engine.add_upper(*parse_cell(premise["parent_cell"]), premise["parent_d_hi"],
                                     source="test premise")
                upper.check_upper(row, engine)
                with self.subTest(key=key, part="parameters"):
                    bad = deepcopy(row)
                    bad[-1]["k"] = -1
                    with self.assertRaises((KeyError, ValueError)):
                        upper.check_upper(bad, engine)
                    bad = deepcopy(row)
                    bad[4] += 1
                    with self.assertRaises(ValueError):
                        upper.check_upper(bad, engine)
                for field in ("dual", "branches", "degen_dual"):
                    if field not in cert:
                        continue
                    with self.subTest(key=key, part=field):
                        bad = deepcopy(row)
                        bad[-1][field] = zeros(cert[field])
                        with self.assertRaises((KeyError, ValueError)):
                            upper.check_upper(bad, engine)
                if group == "split":
                    bad = deepcopy(row)
                    bad[-1].get("pure_proof", bad[-1])["parent_cell"] = "q2-n1-k1"
                    with self.assertRaises((KeyError, ValueError)):
                        upper.check_upper(bad, engine)
        self.assertEqual(families, 18)

    def test_pairing_and_paper(self):
        cert = decode((DATA / "odd-spread.json").read_bytes())
        self.assertTrue(verify_odd_spread_pairing(cert)["ok"])
        cert["outside_nonzero"] -= 1
        self.assertFalse(verify_odd_spread_pairing(cert)["ok"])
        for wave in (31, 32, 33):
            with gzip.open(paper.ROOT / f"{wave}-q2.jsonl.gz") as stream:
                proof = paper.decode(next(stream))
            paper.upper(proof, wave)
            proof["branches"] = {}
            with self.assertRaises((ValueError, KeyError)):
                paper.upper(proof, wave)
        with gzip.open(paper.ROOT / "matrices.jsonl.gz") as stream:
            matrix = paper.decode(next(stream))
        paper.lower(matrix)
        matrix["n"] = 0
        with self.assertRaises((ValueError, KeyError)):
            paper.lower(matrix)

    def test_promoted_constructions(self):
        groups = verify_groups()
        count = 0
        for key, row in representatives("construction"):
            count += 1
            # An invalid field or length must be rejected inside the checker,
            # including when a parent premise is syntactically available.
            ctx = {}
            for label in row[8]:
                q, n, k = parse_cell(label)
                d = (n-k)//2 + 1
                ctx[label] = dict(cell_id=label, q=q, n=n, k=k, d_lo=d, d_hi=d, lo_pure_to=d,
                                  lo_mode="pure", lo_trust="local-verified", lo_fam="css")
            with self.subTest(key=key):
                bad = deepcopy(row)
                bad[-1]["n"] = 0
                with self.assertRaises((ValueError, KeyError)):
                    check_construction(bad, groups, ctx)
                bad = deepcopy(row)
                bad[-1]["d"] = -1
                with self.assertRaises((ValueError, KeyError)):
                    check_construction(bad, groups, ctx)
                if row[8]:
                    with self.assertRaises((ValueError, KeyError)):
                        check_construction(row, groups, {})
        self.assertGreaterEqual(count, 42)

    def test_support(self):
        witnesses = decode((DATA / "trace-and-frobenius.json").read_bytes())
        first = {}
        for key, w in witnesses.items():
            first.setdefault(w.get("theorem", w["kind"]), (key, w))
        for name, (key, w) in first.items():
            with self.subTest(name=name), self.assertRaises(ValueError):
                validate({key: dict(w, n=-1)})
        self.assertGreaterEqual(len(first), 3)
        key, w = next(iter(decode((DATA / "quaternary.json").read_bytes()).items()))
        w["g"][0] = [0] * (w["n"] * 2)
        with self.assertRaises(ValueError):
            support.quaternary(key, w)
        with self.assertRaises(ValueError):
            support.css_code(4, 7, 3)

    def test_states(self):
        seen = set()
        for key, w in logical_records():
            seen.add(w["proof"])
            w["matrix"][0] = [0] * (2*w["n"])
            with self.subTest(key=key), self.assertRaises(ValueError):
                check_paired_state(w)
        self.assertEqual(len(seen), 6)
        for key, w in atlas_records():
            with self.subTest(key=key), self.assertRaises(ValueError):
                check_extra(dict(w, k=-1))

    def test_native_parameters(self):
        count = 0
        for key, row in representatives("native"):
            count += 1
            row[-1]["n"] = 0
            with self.subTest(key=key), self.assertRaises((ValueError, KeyError)):
                native.check_native(row, threads=1)
        self.assertEqual(count, 26)

    def test_generation_and_thread_limit(self):
        import verify as verifier
        from horizon import pipeline
        with patch.object(verifier, "_verify_seed", return_value={}) as seed, \
             patch.object(pipeline, "verify_horizon", return_value={}) as structural, \
             patch.object(native, "verify_native") as distance, \
             patch.object(verifier, "_confirm_generation", side_effect=ValueError("mixed revision")):
            with self.assertRaisesRegex(ValueError, "mixed revision"):
                verifier.verify_bundle(Path(verifier.__file__).parent, "unused", 8, 30)
            self.assertEqual(seed.call_args.args[2], 8)
            self.assertIs(structural.call_args.args[0], distance.call_args.args[0])
            self.assertEqual(distance.call_args.args[1], 6)

    def test_lease_required_before_seed_replay(self):
        import verify as verifier
        with patch.object(verifier, "_verify_seed") as seed:
            for lease in ("", "cpu:6,gpu:0"):
                with patch.dict(os.environ, {"RESLOCK_HELD": lease}):
                    with self.assertRaisesRegex(ValueError, "GPU lease"):
                        verifier.verify_bundle(Path(verifier.__file__).parent, "unused", 4, 30, metal=True)
            seed.assert_not_called()

    def test_partition(self):
        tasks = native.catalogue()
        bins = native.plan(tasks)
        self.assertEqual(len(bins), 224)
        observed = defaultdict(list)
        for bucket in bins:
            self.assertTrue(bucket)
            for item in bucket:
                observed[item.source].append(item.part)
        self.assertEqual(set(observed), {t.source for t in tasks})
        for pieces in observed.values():
            if pieces != [None]:
                self.assertEqual(sorted(pieces), [(i, len(pieces)) for i in range(len(pieces))])
        hints = decode((DATA / "work.json").read_bytes())
        for bad in [0, 257, True, 2]:
            forged = dict(hints)
            forged[tasks[0].source] = [100, bad]
            with patch.object(native, "decode", return_value=forged), self.assertRaises(ValueError):
                native.plan(tasks)
        hints.pop(tasks[0].source)
        with patch.object(native, "decode", return_value=hints), self.assertRaises(ValueError):
            native.plan(tasks)

    def test_complete_vs_split(self):
        ids = {"w20_q2_n40_k6_qc8_l5_s1_d9", "w24_whales_symbz_cx_q2_n41_k13_d8",
               "w17_q2_n62_k0_d18"}
        for _, row in records("native"):
            w = row[-1]
            if w["id"] not in ids:
                continue
            ids.remove(w["id"])
            full = orbit.verify_witness(w, threads=1, force_cpu=True)
            scalar = orbit.verify_witness(w, threads=1, force_scalar=True)
            self.assertEqual(scalar["ops"], full["ops"])
            parts = [orbit.verify_piece(w, i, 3, threads=1) for i in range(3)]
            self.assertEqual([r["partial"] for r in parts], [(i, 3) for i in range(3)])
            self.assertEqual(sum(r["claim"]["ops"] for r in parts), full["ops"])
            self.assertTrue(all(0 < r["claim"]["ops"] < full["ops"] for r in parts))
            with self.assertRaises(ValueError):
                orbit.verify_piece(w, 3, 3)
        self.assertFalse(ids)

    def test_q9_wide_rcols_neon_matches_scalar(self):
        # 1) Real archive q=3 witnesses with r_cols > 32 exercising both the
        #    16-bit prefix (need_other <= 9) and 32-bit prefix (10 <= need_other <= 20,
        #    both t_cnt=64 and t_cnt=512) ARM64 NEON branches against --force-scalar.
        targets = {}
        for _, row in records("native"):
            wid = row[-1].get("id")
            if wid in ("w28_gpu_012_q3_n68_k0_d20", "w31_gpu_offensive_002_q3_n76_k0_d22"):
                targets[wid] = deepcopy(row[-1])
        self.assertEqual(len(targets), 2)

        w68 = deepcopy(targets["w28_gpu_012_q3_n68_k0_d20"])
        w68["d"] = w68["pure_to"] = 10
        self.assertEqual(
            orbit.verify_witness(w68, threads=1, force_cpu=True)["ops"],
            orbit.verify_witness(w68, threads=1, force_scalar=True)["ops"],
        )

        w76 = deepcopy(targets["w31_gpu_offensive_002_q3_n76_k0_d22"])
        w76["d"] = w76["pure_to"] = 14
        self.assertEqual(
            orbit.verify_witness(w76, threads=1, force_cpu=True)["ops"],
            orbit.verify_witness(w76, threads=1, force_scalar=True)["ops"],
        )
        w76_d16 = deepcopy(targets["w31_gpu_offensive_002_q3_n76_k0_d22"])
        w76_d16["d"] = w76_d16["pure_to"] = 16
        self.assertEqual(
            orbit.verify_piece(w76_d16, 0, 8, threads=1)["claim"]["ops"],
            orbit.verify_piece(w76_d16, 0, 8, threads=1, force_scalar=True)["claim"]["ops"],
        )

        # 2) Exact 64-bit Q=9 path, upper-bit soundness (r_cols=64, bit 63 = 1ULL << 63),
        #    and w=4 low-weight rejections inside all three Fast Path 2 sub-branches:
        #    use_prefix16_q9 (p16=1), use_prefix32_q9 (p32=1), and exact 64-bit else.
        def kron(a, b):
            return [[(x * y) % 3 for x in ra for y in rb] for ra in a for rb in b]

        h4 = [[1, 1, 1, 1], [1, 2, 1, 2], [1, 1, 2, 2], [1, 2, 2, 1]]
        h16 = kron(h4, h4)
        h64_mat = kron(h16, h4)
        # Reversed columns place the weight-16 block support onto the upper bits including bit 63.
        a64_h = [list(reversed([4 if x == 1 else 8 for x in row])) for row in h64_mat]
        h_full64 = [[1 if j == i else 0 for j in range(64)] + a64_h[i] for i in range(64)]
        cert_h64 = {
            "schema": "w17_sym_bz_v1", "id": "test_q9_h64", "kind": "hermitian_orbit_bz",
            "q": 3, "p": 3, "m": 1, "n": 128, "k": 0, "d": 21, "pure_to": 21,
            "mode": "pure", "family": "fq2_hermitian",
            "payload": {"H": h_full64, "mod_poly": [1, 0, 1], "info_sets": [list(range(64))],
                        "cover_gens": [], "stab_gens": [[]]},
        }
        # d=21: w=1(65), w=2(34), w=3(>=35) pass; w=4 (need_other=17 <= 20, use_prefix32_q9) rejects wt=20.
        # d=26: w=1..3 pass; w=4 (need_other=22 > 20, exact 64-bit else) rejects wt=20.
        for d_bad in (21, 26):
            c_bad = deepcopy(cert_h64)
            c_bad["d"] = c_bad["pure_to"] = d_bad
            for force_scalar in (False, True):
                with self.assertRaisesRegex(ValueError, "FAIL LOW_WEIGHT wt=20"):
                    orbit.verify_witness(c_bad, threads=1, force_cpu=not force_scalar, force_scalar=force_scalar)

        # 4x[32,16,8]_9 at r_cols=64: w=1(17), w=2(10), w=3(>=11) pass; w=4 (need_other=5 <= 9,
        # use_prefix16_q9 with r_cols=64 > 16) rejects wt=8.
        a16 = [[4 if x == 1 else 8 for x in row] for row in h16]
        a_4x16 = [[0] * 64 for _ in range(64)]
        for blk in range(4):
            for r in range(16):
                for c in range(16):
                    a_4x16[16 * blk + r][16 * blk + c] = a16[r][c]
        h_4x16 = [[1 if j == i else 0 for j in range(64)] + a_4x16[i] for i in range(64)]
        perm_4x16 = [((i + 16) % 64) for i in range(64)] + [64 + ((i + 16) % 64) for i in range(64)]
        cert_4x16 = {
            "schema": "w17_sym_bz_v1", "id": "test_q9_4x16", "kind": "hermitian_orbit_bz",
            "q": 3, "p": 3, "m": 1, "n": 128, "k": 0, "d": 9, "pure_to": 9,
            "mode": "pure", "family": "fq2_hermitian",
            "payload": {"H": h_4x16, "mod_poly": [1, 0, 1], "info_sets": [list(range(64))],
                        "cover_gens": [], "stab_gens": [[{"perm": perm_4x16, "scale": [1] * 128, "frob_exp": 0}]]},
        }
        for force_scalar in (False, True):
            with self.assertRaisesRegex(ValueError, "FAIL LOW_WEIGHT wt=8"):
                orbit.verify_witness(cert_4x16, threads=1, force_cpu=not force_scalar, force_scalar=force_scalar)

        # Passing r_cols=64 boundary test (bit 63 active, exact 64-bit else path at w_eff=3).
        m4_rot = [[4, 4, 4, 4], [8, 4, 8, 4], [4, 8, 8, 4], [8, 8, 4, 4]]
        a_blk = [[0] * 64 for _ in range(64)]
        for blk in range(16):
            for r in range(4):
                for c in range(4):
                    a_blk[4 * blk + r][4 * blk + c] = m4_rot[r][c]
        h_blk = [[1 if j == i else 0 for j in range(64)] + a_blk[i] for i in range(64)]
        perm_blk = [((i + 4) % 64) for i in range(64)] + [64 + ((i + 4) % 64) for i in range(64)]
        cert_r64_pass = {
            "schema": "w17_sym_bz_v1", "id": "test_q9_r64_pass", "kind": "hermitian_orbit_bz",
            "q": 3, "p": 3, "m": 1, "n": 128, "k": 0, "d": 4, "pure_to": 4,
            "mode": "pure", "family": "fq2_hermitian",
            "payload": {"H": h_blk, "mod_poly": [1, 0, 1], "info_sets": [list(range(64))],
                        "cover_gens": [], "stab_gens": [[{"perm": perm_blk, "scale": [1] * 128, "frob_exp": 0}]]},
        }
        self.assertEqual(
            orbit.verify_witness(cert_r64_pass, threads=1, force_cpu=True)["ops"],
            orbit.verify_witness(cert_r64_pass, threads=1, force_scalar=True)["ops"],
        )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        os.environ["CERTBOUNDS_NATIVE_CACHE"] = scratch
        unittest.main(verbosity=2)
