"""Replay all fixed lower constructions from exact certificates and earlier proofs.

Each archive contains statements paired with their witnesses. The small auxiliary
tables are checked before use. No precomputed parent distances are read.
"""

from __future__ import annotations

from functools import lru_cache
import gzip
from importlib import import_module
from inspect import signature
from itertools import product
from pathlib import Path

from ..common import decode, parse_cell
from ..propagation import Horizon, MAX_N_BY_Q
from .verify_w2_track3 import FQ_LINEAR_FAMILIES, _is_prime


DATA = Path(__file__).resolve().parent / "data"
FIELDS = {"cell_id", "q", "n", "k", "value", "pure_to", "mode",
          "family", "method", "parents", "witness"}

# This inventory is part of the verifier. In particular a file cannot select
# its own checker. Lane C uses the same four cross-alphabet rules as Track 3.
PACKS = (
    ('lane_a_algebraic_lower', 'verify_horizon_lower', 18028),
    ('lane_c_cross_q_lower', 'verify_w2_track3', 9078),
    ('w2_track1_prestige', 'verify_w2_track1', 1),
    ('w2_track2_ag_curves', 'verify_w2_track2', 2008),
    ('w2_track3_gc_qc_cx', 'verify_w2_track3', 13316),
    ('w2_track4_gap1_zipper', 'verify_w2_track4', 897),
    ('w3_track1_d456_zippers', 'verify_w3_track1', 196),
    ('w3_track2_comp_qmds', 'verify_w3_track2', 470),
    ('w3_track3_q2_bch_gqcc', 'verify_w3_track3', 1871),
    ('w3_track4_fq2_hermitian_ag', 'verify_w3_track4', 2370),
    ('w4_track2_q2_highlen_gcc_qr', 'verify_w4_track2', 167),
    ('w4_track3_q38_qt_ag', 'verify_w4_track3', 463),
    ('w4_track4_highq_exact', 'verify_w4_track4', 131),
    ('w5_track5b_bridges', 'verify_w5_bridges', 26),
    ('w6_track1_3d_hotspots', 'verify_w6_track1', 162),
    ('w6_track2_selfdual_mp', 'verify_w6_track2', 1081),
    ('w6_track3_q2_deep', 'verify_w6_track3', 115),
    ('w6_track4_q357_chimneys', 'verify_w6_track4', 3845),
    ('w6_post_bridges', 'verify_w5_bridges', 4),
    ('w7_track1_q8_sweep', 'verify_w7_track1', 710),
    ('w7_track2_pure_k0', 'verify_w7_track2', 3308),
    ('w7_track3_qary_rains', 'verify_w7_track3', 448),
    ('w7_track4_zipper_q2mid', 'verify_w7_track4', 198),
    ('w7_post_bridges', 'verify_w5_bridges', 13),
    ('w8_track1_ssrs_twisted', 'verify_w8_track1', 3616),
    ('w8_track2_ps_ag_subspace', 'verify_w8_track2', 603),
    ('w8_track3_allq_proj_ag', 'verify_w8_track3', 751),
    ('w8_track4_exact_selfdual', 'verify_w8_track4', 29),
    ('w9_track1_hyperbolic_gcqc', 'verify_w9_track1', 986),
    ('w9_track2_ssrs_cx', 'verify_w9_track2', 660),
)

# Number and type of independently checked auxiliary entries per pack.
AUXILIARIES = {
    "w2_track3_gc_qc_cx": {"gqcc_chains": 27},
    "w3_track3_q2_bch_gqcc": {"gqcc_chains": 55},
    "w4_track2_q2_highlen_gcc_qr": {"css_gcc_chains": 2},
    "w6_track4_q357_chimneys": {"gqcc_chains": 53},
    "w7_track4_zipper_q2mid": {"qt_parents": 2},
    "w9_track1_hyperbolic_gcqc": {"curves": 8, "inner_flags": 29},
}


def _coords(cid):
    if type(cid) is not str:
        raise ValueError("invalid parent reference")
    q, n, k = parse_cell(cid)
    if not 0 <= k <= n <= MAX_N_BY_Q.get(q, 0):
        raise ValueError(f"outside horizon {cid!r}")
    return q, n, k


def _validate(row):
    if type(row) is not dict or set(row) != FIELDS:
        raise ValueError("invalid fixed lower statement")
    q, n, k = _coords(row["cell_id"])
    for key in ("q", "n", "k", "value", "pure_to"):
        if type(row[key]) is not int:
            raise ValueError(f"noninteger {key}")
    if (q, n, k) != (row["q"], row["n"], row["k"]):
        raise ValueError("statement coordinates disagree")
    d, pt, mode = row["value"], row["pure_to"], row["mode"]
    if not 1 <= pt <= d <= (n - k) // 2 + 1:
        raise ValueError("invalid bound or purity")
    if mode not in ("pure", "degenerate") or (mode == "pure" and pt != d):
        raise ValueError("invalid purity mode")
    if k == 0 and mode != "pure":
        raise ValueError("a state must be pure")
    if row["family"] not in ("additive_stabilizer", "fq_linear_stabilizer", "css", "fq2_hermitian"):
        raise ValueError("unknown stabilizer family")
    if row["family"] == "fq2_hermitian" and (n - k) % 2:
        raise ValueError("impossible Hermitian dimension")
    if type(row["method"]) is not str or not row["method"].strip():
        raise ValueError("missing method")
    if type(row["parents"]) is not list:
        raise ValueError("invalid parent list")
    for cid in row["parents"]:
        _coords(cid)
    wit = row["witness"]
    if type(wit) is not dict or any(type(wit.get(a)) is not str or not wit[a] for a in ("id", "kind")):
        raise ValueError("invalid fixed witness")


def _load(name, count):
    obj = decode(gzip.decompress((DATA / (name + ".json.gz")).read_bytes()))
    if type(obj) is not dict or set(obj) != {"aux", "rows"}:
        raise ValueError(f"{name} invalid contents")
    rows, aux = obj["rows"], obj["aux"]
    if type(rows) is not list or len(rows) != count:
        raise ValueError(f"{name} expected {count} records")
    if type(aux) is not dict or {key: len(v) for key, v in aux.items()} != AUXILIARIES.get(name, {}):
        raise ValueError(f"{name} invalid auxiliary inventory")
    for row in rows:
        _validate(row)
    if len({r["cell_id"] for r in rows}) != count or len({r["witness"]["id"] for r in rows}) != count:
        raise ValueError(f"{name} duplicate cell or witness")
    return rows, aux


def _table(records, check, key):
    table = {}
    for record in records:
        result = check(record)
        label = result[key]
        if label in table:
            raise ValueError(f"duplicate {key} {label!r}")
        table[label] = result
    return table


def _options(module, aux):
    """Verify shared chains and flags once, then supply only checked results."""
    kwargs = {}
    if any(hasattr(module, attr) for attr in
           ("verify_gqcc_inner_chain", "verify_css_gcc_chain", "verify_gqcc_hermitian_chain")):
        chains = {}
        if "css_gcc_chains" in aux:
            chains = _table(aux["css_gcc_chains"], module.verify_css_gcc_chain, "chain_id")
        elif "gqcc_chains" in aux:
            check = (module.verify_gqcc_inner_chain if hasattr(module, "verify_gqcc_inner_chain")
                     else module.verify_gqcc_hermitian_chain)
            chains = _table(aux["gqcc_chains"], check, "chain_id")
        kwargs["verified_chains"] = chains
    if "qt_parents" in aux:
        # Each subset witness also checks the polynomial and reconstructs
        # its parent matrix before testing weighted orthogonality.
        parents = _table(aux["qt_parents"], lambda obj: obj, "parent_id")
        for pid, parent in parents.items():
            module._qt_parent_verify_and_matrix(parent, pid)
        kwargs["qt_parents"] = parents
    if "curves" in aux:
        flags, curves = {}, {}
        for label, spec in aux["inner_flags"].items():
            flags[label] = module.verify_inner_flag(spec)
            if label != flags[label]["flag_id"]:
                raise ValueError("inner flag key mismatch")
        for label, spec in aux["curves"].items():
            curves[label] = module.VerifiedCurve(spec)
            if label != curves[label].curve_id:
                raise ValueError("curve key mismatch")
        kwargs.update(verified_flags=flags, verified_curves=curves)
    return kwargs


@lru_cache(maxsize=None)
def _needs_cells(check):
    return "available_cells" in signature(check).parameters


def _check(module, wit, cells, options):
    if hasattr(module, "verify_stage1_witness"):
        if wit.get("stage") == 1:
            return module.verify_stage1_witness(wit)
        if type(wit.get("stage")) is not int or wit["stage"] != 2:
            raise ValueError("invalid witness stage")
        lookup = {cid: (c["d_lo"], c["lo_pure_to"], c["lo_fam"]) for cid, c in cells.items()}
        if wit["kind"] == "gqcc_rs":
            return module._verify_gqcc_rs(wit, lookup)
        if wit["kind"] == "cx_constacyclic":
            return module._verify_cx_constacyclic(wit, lookup)
        raise ValueError("unknown dependent witness")
    check = module.verify_witness_record
    if _needs_cells(check):
        return check(wit, available_cells=cells, **options)
    return check(wit, **options)


def _match(row, result):
    """Bind each published claim to the independent checker output."""
    if any(row[k] != result[k] for k in ("q", "n", "k")) or row["value"] > result["d"]:
        raise ValueError("incorrect coordinates or inflated distance")
    if sorted(row["parents"]) != sorted(result.get("parents", [])):
        raise ValueError("incorrect parent cells")
    if "family_default" in result:
        family = result["family_default"]
        pure = result["pure"] and result["pure_certified"]
        pt = result["d"] if pure else 1
    else:
        family, pt = result["family"], result["pure_to"]
        pure = result["mode"] == "pure"
    if row["pure_to"] > pt or (row["mode"] == "pure" and not pure):
        raise ValueError(f"inflated purity {row['pure_to']} from {pt}")
    claimed = row["family"]
    if claimed == "fq_linear_stabilizer":
        if family not in FQ_LINEAR_FAMILIES and not _is_prime(row["q"]):
            raise ValueError("linearity is unproved over the extension field")
    elif claimed != "additive_stabilizer" and claimed != family:
        raise ValueError(f"family {claimed} unavailable from {family}")


def _parent(cid, node):
    return dict(cell_id=cid, q=node.q, n=node.n, k=node.k, d_lo=node.value,
                lo_pure_to=node.pure_to,
                lo_mode="pure" if node.pure_to == node.value else "degenerate",
                lo_fam="fq_linear_stabilizer" if node.linear else "additive_stabilizer")


def _replay(engine, module, options, row):
    """Try whole parent codes. Never combine purity and distance across codes."""
    ids = list(dict.fromkeys(row["parents"]))
    alternatives = [engine.frontier(*_coords(cid)) for cid in ids]
    first = None
    for nodes in product(*alternatives):
        cells = {cid: _parent(cid, node) for cid, node in zip(ids, nodes)}
        try:
            result = _check(module, row["witness"], cells, options)
            _match(row, result)
        except ValueError as exc:
            if first is None:
                first = exc
            continue
        by_id = dict(zip(ids, nodes))
        return [by_id[cid].id for cid in row["parents"]]
    raise ValueError(f"{row['cell_id']} {row['witness']['id']}: {first}") from first


def _admit(engine, name, row, parents):
    witness = row["witness"]
    source = f"fixed/{name}/{witness['id']}"
    linear = row["family"] in FQ_LINEAR_FAMILIES
    engine.add_lower(row["q"], row["n"], row["k"], row["value"], row["pure_to"],
                     linear=linear, source=source, parents=parents)
    record = {k: v for k, v in row.items() if k != "witness"}
    record.update(direction="lower", source=source, pack=name, id=witness["id"],
                  kind=witness["kind"], parent_ids=parents)
    return record


def verify_fixed(engine: Horizon) -> list[dict]:
    """Replay in pack order, deferring unsatisfied premises to later passes.

    Every successful row is admitted only after its parents. A missing proof
    or circular dependency therefore fails the whole replay.
    """
    engine.close()
    checked, pending = [], []
    for name, verifier, count in PACKS:
        module = import_module("." + verifier, __name__)
        rows, aux = _load(name, count)
        options = _options(module, aux)
        for row in rows:
            if row["parents"]:
                pending.append((name, module, options, row))
            else:
                parents = _replay(engine, module, options, row)
                checked.append(_admit(engine, name, row, parents))
        engine.close()
    while pending:
        unresolved = []
        for name, module, options, row in pending:
            try:
                parents = _replay(engine, module, options, row)
            except ValueError as exc:
                if not unresolved:
                    reason = f"{name} {exc}"
                unresolved.append((name, module, options, row))
            else:
                checked.append(_admit(engine, name, row, parents))
        if len(unresolved) == len(pending):
            raise ValueError(f"{len(unresolved)} unverified lower constructions, first {reason}")
        engine.close()
        pending = unresolved
    return checked
