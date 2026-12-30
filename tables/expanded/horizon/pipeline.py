"""Reconstruct the horizon from its proof inputs. No lookup in the proposed output."""

import gzip
import json
from pathlib import Path
import time

from .common import COUNTS, ROOT, decode, ensure
from .construction import independent, linked
from .extra import verify_atlas
from .fixed import verify_fixed
from .auxiliary import verify_auxiliary, check_record
from .support import verify_support
from .atlas_extra import verify_additional
from .native import bind_native, catalogue, plan
from .propagation import Horizon, MAX_N_BY_Q
from .q16 import verify_q16
from .upper import verify_upper

DAG = "data/horizon_dag.jsonl.gz"
TABLE = "data/bounds_table.json"


def reconstruct(tasks):
    """Native records are separate obligations. This pass proves their consequences."""
    t0 = time.monotonic()

    def progress(text):
        print(f"[horizon {time.monotonic()-t0:.1f}s] {text}", flush=True)

    engine = Horizon()
    bundle = ROOT.parent
    engine.add_archive(bundle)
    verify_atlas(engine)
    plan(tasks)
    bind_native(engine, tasks)
    ensure(verify_q16(engine) == 27, "q=16 premise count")
    ensure(verify_auxiliary(engine) == 411, "auxiliary coverage")
    q7 = check_record(decode((ROOT / "data/elliptic-53.json").read_bytes()))
    ensure(q7 == (7, 53, 39, 7), "elliptic premise")
    engine.add_lower(*q7, 7, True, "elliptic-53.json")
    css = verify_support(engine)
    progress("Seed imports, atlas, field-linear supports and native premises")
    verify_additional(engine)
    progress("41 additional atlas proofs")
    groups, dependent = independent(engine)
    engine.close()
    progress("Independent constructions")
    fixed = verify_fixed(engine)
    ensure(len(fixed) == 65551, "fixed coverage")
    progress("65,551 fixed witnesses")
    linked(engine, groups, dependent, css)
    progress("12,670 additional constructions")
    table = verify_upper(engine)
    engine.close()
    cells = engine.cells()
    ensure(len(cells) == 169672, "horizon coverage")
    for (q, n, k), (_, _, _, hi, exact) in table.items():
        lo, u = cells[f"q{q}-n{n}-k{k}"]
        ensure(u == hi and (not exact or lo == hi), "shadow quotient alignment")
    progress("33,855 pack exclusions, one spread proof and the 82-row paper")
    return engine, cells


def summary(cells, trace_size):
    seeds = decode((ROOT.parent / "data/seed_bounds_table.json").read_bytes())["summary"]
    exact = sum(lo == hi for lo, hi in cells.values())
    ensure(all(lo <= hi for lo, hi in cells.values()), "standalone totals")
    return dict(
        qs=sorted(MAX_N_BY_Q), max_n=max(MAX_N_BY_Q.values()),
        max_n_by_q={str(q): n for q, n in MAX_N_BY_Q.items()},
        total_cells=len(cells), exact_cells=exact, open_cells=len(cells)-exact, conflicts=0,
        lower_witnesses=seeds["lower_witnesses"] + COUNTS["native"] - 47 + 31 + 32 + 41 + 24,
        algebraic_witnesses=seeds["algebraic_witnesses"] + 65551 + COUNTS["construction"] + 47 + 6 + 27
                              + 411 + 1 + 207 + len(decode((ROOT / "data/css.json").read_bytes())),
        upper_certificates=seeds["upper_certificates"] + COUNTS["upper"] + COUNTS["split"] + 1 + 82,
        propagation_edges=seeds["propagation_edges"] + trace_size,
    )


def _line(record):
    return (json.dumps(record, separators=(",", ":")) + "\n").encode("ascii")


def generate(stage: Path):
    """Write proposed derivatives only to staging. Publish after full verification."""
    engine, cells = reconstruct(catalogue())
    count = 0
    with (stage / DAG).open("wb") as raw:
        with gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0, compresslevel=6) as stream:
            for count, node in enumerate(engine.trace(), 1):
                stream.write(_line(node))
    (stage / TABLE).write_bytes(_line({"summary": summary(cells, count), "cells": cells}))
    for name in (TABLE, DAG):
        ensure((stage / name).stat().st_size < 45_000_000, "shard required")


def verify_horizon(tasks):
    engine, cells = reconstruct(tasks)
    doc = decode((ROOT.parent / TABLE).read_bytes())
    ensure(set(doc) == {"summary", "cells"}, "table schema")
    count = 0

    def trace():
        nonlocal count
        with gzip.open(ROOT.parent / DAG, "rb") as stream:
            for count, raw in enumerate(stream, 1):
                yield decode(raw)

    engine.verify(doc["cells"], trace())
    expected = summary(cells, count)
    ensure(json.dumps(doc["summary"], sort_keys=True) == json.dumps(expected, sort_keys=True),
           "horizon summary mismatch")
    print(f"Verified {count} horizon proof nodes and all {len(cells)} standalone intervals.", flush=True)
    return expected
