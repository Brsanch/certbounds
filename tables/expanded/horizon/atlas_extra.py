"""Exact matrix and state checks for additional public atlas premises."""

import os
import tempfile

from .checks.atlas.logical_reference import verify_reference
from .checks.atlas.raw import verify_raw_witness_native
from .checks.atlas.weighted_cyclic import verify_weighted_cyclic
from .checks.fields import get_field, rank_fp
from .common import DATA, decode, ensure


def atlas_records():
    items = decode((DATA / "atlas-extra.json").read_bytes())
    ensure(len(items) == 41, "additional atlas inventory")
    return sorted(items.items())


def conclusion(w):
    ensure(all(type(w[x]) is int for x in ("p", "m", "n", "k", "d")), "atlas parameters")
    p, m, n, k, d = (w[x] for x in ("p", "m", "n", "k", "d"))
    ensure(p in (2, 3, 5, 7, 11, 13, 17, 19, 23) and 1 <= m <= 5, "atlas field")
    q = p**m
    ensure(q <= 32 and 0 <= k <= n <= 60 and 2 <= d <= (n-k)//2+1, "atlas range")
    return q, n, k, d


def check_extra(w):
    q, n, k, d = conclusion(w)
    kind = w["kind"]
    if kind == "native_cayley_graph":
        subkind = w["subkind"]
        rows = w["matrix"]
        ensure(subkind in ("HERM", "GRAPH"), "matrix kind")
        if subkind == "HERM":
            ensure(2*len(rows) == n-k, "Hermitian dimension")
        else:
            ensure(len(rows) == n and k == 0, "graph dimension")
        order = q*q if subkind == "HERM" else q
        ensure(all(len(r) == n and all(type(x) is int and 0 <= x < order for x in r)
                   for r in rows), "matrix entries")
        result = verify_raw_witness_native(dict(w, kind=subkind))
        ensure(result["ok"] is True, "matrix rank, orthogonality or distance")
        return result["layer2_subsets_checked"]
    if kind == "logical_reference":
        result = verify_reference(w, get_field=get_field, rank_fp=rank_fp)
    else:
        ensure(kind == "weighted_cyclic", "atlas family")
        result = verify_weighted_cyclic(w)
    ensure(result["ok"] is True, str(result.get("failure")))
    derived = result["derived"]
    ensure(derived["is_pure"] is True and derived["fq_linear"] is True, "pure, linear code required")
    ensure((q, n, k, d) == tuple(derived[x] for x in ("q", "n", "k", "d")), "atlas conclusion")
    return derived.get("parent_subsets_checked")


def verify_additional(engine):
    saved = os.environ.get("CERTBOUNDS_NATIVE_CACHE")
    try:
        with tempfile.TemporaryDirectory(prefix="atlas-checks-") as scratch:
            os.environ["CERTBOUNDS_NATIVE_CACHE"] = scratch
            for key, witness in atlas_records():
                check_extra(witness)
                q, n, k, d = conclusion(witness)
                engine.add_lower(q, n, k, d, d, True, "atlas-extra.json#" + key)
    finally:
        if saved is None:
            os.environ.pop("CERTBOUNDS_NATIVE_CACHE", None)
        else:
            os.environ["CERTBOUNDS_NATIVE_CACHE"] = saved
