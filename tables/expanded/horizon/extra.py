"""Additional independent pure-state and atlas proofs."""

from .common import DATA, decode, ensure
from .checks.fields import rank_fp
from .checks.higher_norm import DEGREES
from .checks.paired_places import LENGTHS, check_paired, parent_length
from .checks.structured import validate

ATLAS_IDS = {"w2349", "w2358", "w2476", "w2477", "w2520", "w2729"}


def verify_atlas(engine):
    selected = decode((DATA / "atlas.json").read_bytes())
    ensure(set(selected) == ATLAS_IDS, "atlas witness coverage")
    for key, fact in sorted(validate(selected).items()):
        engine.add_lower(fact["q"], fact["n"], fact["k"], fact["d"],
                         fact["d"] if fact["is_pure"] else 1, fact["fq_linear"],
                         "atlas.json#" + key)


def logical_records():
    states = decode((DATA / "paired.json").read_bytes())
    ensure(len(states) == 31, "paired-state coverage")
    return sorted(states.items())


def check_paired_state(w):
    """A dimension-one state. Both projection ranks and all residues are checked."""
    required = {"p", "m", "q", "n", "k", "d"}
    ensure(set(w) == required | {"kind", "pure", "proof", "basis", "sites", "weights", "matrix"},
           "paired-state schema")
    ensure(all(type(w[x]) is int for x in required), "noninteger parameter")
    q, n, d = w["q"], w["n"], w["d"]
    ensure((w["p"], w["m"], w["k"]) == (q, 1, 0) and n in LENGTHS.get(q, ()), "field or length")
    ensure(w["proof"] in ("paired_places", "paired_quartic", *DEGREES), "unsupported norm proof")
    ensure(w["kind"] == "logical_reference" and w["pure"] is True, "state and purity")

    def matrix(a, rows, cols, order):
        return type(a) is list and len(a) == rows and all(
            type(row) is list and len(row) == cols
            and all(type(x) is int and 0 <= x < order for x in row) for row in a)

    width = n - parent_length(q)
    ensure(matrix(w["matrix"], n, 2*n, q) and matrix(w["basis"], width, width, q*q),
           "invalid paired-place matrix or basis")
    distance, _ = check_paired(w, rank_fp, [])
    ensure(distance == d, "norm proof distance")
    return q, n, 0, d
