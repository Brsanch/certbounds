"""Strict input formats for the horizon catalogue."""

import gzip
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
COUNTS = {"upper": 33700, "split": 155, "native": 982, "construction": 12670}


def ensure(ok, message):
    if not ok:
        raise ValueError(message)


def _reject(token):
    raise ValueError(f"noninteger JSON token {token!r}")


def _unique(pairs):
    result = {}
    for key, value in pairs:
        ensure(key not in result, f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def decode(raw):
    return json.loads(raw, object_pairs_hook=_unique, parse_constant=_reject, parse_float=_reject)


def parse_cell(key):
    match = re.fullmatch(r"q([1-9][0-9]*)-n([1-9][0-9]*)-k(0|[1-9][0-9]*)", key)
    ensure(match, f"invalid cell {key!r}")
    return tuple(map(int, match.groups()))


def records(group):
    """Text order and line numbers are part of the public source identifiers."""
    name = f"{group}-01.jsonl.gz"
    count = 0
    with gzip.open(DATA / name, "rb") as stream:
        for count, raw in enumerate(stream, 1):
            record = decode(raw)
            src = f"{name}#{count}"
            length = 7 if group in ("upper", "split") else 11
            ensure(type(record) is list and len(record) == length, f"invalid record {src}")
            verifier, q, n, k, d, mode, *fields, cert = record
            ensure(type(verifier) is str and type(cert) is dict, f"invalid proof {src}")
            ensure(all(type(x) is int for x in (q, n, k, d)), f"noninteger bound {src}")
            ensure(mode in ("pure", "degenerate"), f"invalid mode {src}")
            if fields:
                pt, family, parents, group_id = fields
                ensure(type(pt) is int and 1 <= pt <= d and type(family) is str, src)
                ensure(type(parents) is list and all(type(p) is str for p in parents), src)
                ensure(group_id is None or (type(group_id) is int and group_id >= 0), src)
            yield src, record
    ensure(count == COUNTS[group], f"incomplete {name}")


def check_lower(row, result):
    v, q, n, k, d, mode, pt, family, parents, batch, cert = row
    actual = [result[field] for field in ("q", "n", "k", "mode", "family")]
    ensure(actual == [q, n, k, mode, family], f"wrong lower conclusion {v} at {(q,n,k)}")
    ensure(result["d"] >= d and result["pure_to"] >= pt, f"unproved lower or purity {v}")
    ensure((mode == "pure") == (pt == d), f"mode and purity disagree {v}")
