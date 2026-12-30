"""Replay the staged finite-field constructions using proved parent witnesses."""

from functools import lru_cache
import importlib
from itertools import product

from .common import DATA, check_lower, decode, ensure, parse_cell, records

LINEAR = {"fq_linear_stabilizer", "fq2_hermitian", "css", "graph_state"}
FIXED = {
    "verify_w2_track2", "verify_w6_track1", "verify_w6_track2", "verify_w6_track3",
    "verify_w6_track4", "verify_w7_track2", "verify_w7_track3", "verify_w8_track3",
    "verify_w9_track1", "verify_w9_track2",
}
ADDITIONAL = {
    "verify_w10_ps_ag_cx", "verify_w13_subsymbol_rains", "verify_w29_frob_ag_cx",
    "verify_w30_css_ag", "verify_w31_ag_tower", "verify_w32_ag_fiber",
    "verify_w33_elliptic_tower",
}


@lru_cache(maxsize=None)
def kernel(name):
    ensure(name in FIXED | ADDITIONAL, "unknown construction checker")
    path = ".fixed." if name in FIXED else ".checks."
    return importlib.import_module(path + name, __package__)


def verify_groups():
    mod = kernel("verify_w9_track1")
    groups = []
    for batch in decode((DATA / "curves.json").read_bytes()):
        ensure(set(batch) <= {"inner_flags", "curves"}, "curve batch")
        flags, curves = {}, {}
        for key, value in batch.get("inner_flags", {}).items():
            flag = mod.verify_inner_flag(value)
            ensure(flag["flag_id"] == key, "flag ID")
            flags[key] = flag
        for key, value in batch.get("curves", {}).items():
            curve = mod.VerifiedCurve(value)
            ensure(curve.curve_id == key, "curve ID")
            curves[key] = curve
        groups.append((flags, curves))
    ensure(len(groups) == 4, "curve coverage")
    return groups


def _context(key, node):
    return dict(cell_id=key, q=node.q, n=node.n, k=node.k, d_lo=node.value,
                d_hi=(node.n - node.k)//2 + 1, lo_trust="local-verified",
                lo_pure_to=node.pure_to, lo_mode="pure" if node.pure_to == node.value else "degenerate",
                lo_fam=("css" if node.source.startswith("css.json#") else
                        "fq_linear_stabilizer" if node.linear else "additive_stabilizer"))


def check_construction(row, groups, context):
    name, q, n, k, d, mode, pt, family, parents, batch, cert = row
    mod = kernel(name)
    ensure((batch is not None) == (name == "verify_w9_track1"), "unexpected group")
    if name == "verify_w6_track1":
        cells = {key: (a["d_lo"], a["lo_pure_to"], a["lo_fam"]) for key, a in context.items()}
        check = {"gqcc_rs": mod._verify_gqcc_rs,
                 "cx_constacyclic": mod._verify_cx_constacyclic}[cert["kind"]]
        result = check(cert, cells)
        ensure(family in mod.ALLOWED_RECORD_FAMILIES[result["family"]], "code family")
        result = dict(result, family=family)
    elif name == "verify_w2_track2":
        result = mod.verify_witness_record(cert)
        ensure(result["pure"] is True and result["pure_certified"] is True, "unproved purity")
        result = dict(result, family=result["family_default"], mode="pure", pure_to=result["d"])
    elif name == "verify_w13_subsymbol_rains":
        result = mod.verify_witness_record(cert)
    else:
        kwargs = {"available_cells": context}
        if name == "verify_w9_track1":
            kwargs["verified_flags"], kwargs["verified_curves"] = groups[batch]
        if name in ("verify_w6_track3", "verify_w6_track4", "verify_w7_track3"):
            kwargs["verified_chains"] = {}
        result = mod.verify_witness_record(cert, **kwargs)
    if family == "additive_stabilizer" and result["family"] in LINEAR:
        result = dict(result, family=family)
    check_lower(row, result)
    ensure(sorted(parents) == sorted(result.get("parents", [])), f"premise mismatch {name}")


def add_construction(engine, source, row, groups, css=None):
    name, q, n, k, d, mode, pt, family, parents, batch, cert = row
    # Purity, distance and linearity must hold for a single witness per parent.
    # Tied endpoints can have different purity. Never splice two witnesses.
    unique = list(dict.fromkeys(parents))
    frontiers = [(css[key],) if family == "css" and css and key in css else
                 engine.frontier(*parse_cell(key)) for key in unique]
    error = None
    for nodes in product(*frontiers):
        ctx = {key: _context(key, node) for key, node in zip(unique, nodes)}
        try:
            check_construction(row, groups, ctx)
        except (KeyError, ValueError) as exc:
            error = exc
            continue
        engine.add_lower(q, n, k, d, pt, family in LINEAR, source,
                         parents=[dict(zip(unique, nodes))[key].id for key in parents])
        return
    raise ValueError(f"{source} {name} {cert.get('id')} {parents}: {error}") from error


def independent(engine):
    groups = verify_groups()
    dependent = []
    for source, row in records("construction"):
        if row[8]:
            dependent.append((source, row))
        else:
            add_construction(engine, source, row, groups)
    return groups, dependent


def linked(engine, groups, dependent, css):
    engine.close()
    for source, row in dependent:
        add_construction(engine, source, row, groups, css)
    engine.close()
