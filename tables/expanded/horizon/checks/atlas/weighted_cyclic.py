"""Exact lower bounds from constacyclic parents and norm-weighted restrictions."""

from functools import lru_cache
import math
from pathlib import Path
import subprocess
import tempfile

KIND = "weighted_cyclic"
# (q, parent k) -> (p, m, length, certified distance)
PARENTS = {(4, k): (2, 2, 51, d) for k, d in
           ((13, 14), (15, 13), (21, 11), (25, 10), (27, 9), (33, 7))}
PARENTS[7, 26] = (7, 1, 50, 10)


@lru_cache(maxsize=1)
def _compiled():
    tmp = tempfile.TemporaryDirectory(prefix="atlas-weighted-cyclic-")
    exe = Path(tmp.name) / "check"
    src = Path(__file__).with_suffix(".cpp")
    subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", str(src), "-o", str(exe)],
                   check=True, capture_output=True, timeout=90)
    return tmp, exe


def _run(values, expected):
    tmp, exe = _compiled()
    proc = subprocess.run([str(exe)], input=" ".join(map(str, values)) + "\n",
                          text=True, capture_output=True, timeout=600)
    if proc.returncode or proc.stdout != expected + "\n":
        raise ValueError(proc.stderr.strip() or "Unexpected native replay result")


@lru_cache(maxsize=16)
def _parent(q, k, generator):
    # Each distinct parent is checked once in this run.
    _, _, n, d = PARENTS[q, k]
    total = math.comb(n, d-1)
    _run((q, k, -1, *generator), f"PARENT {n} {k} {d} {total}")
    return total


def _symbols(values, length, order):
    return (isinstance(values, list) and len(values) == length and
            all(type(x) is int and 0 <= x < order for x in values))


def verify_weighted_cyclic(w):
    """Validate all parameters, the complete parent proof and any restricted matrix."""
    def fail(stage, message):
        return {"ok": False, "kind": KIND, "category": "witness", "derived": None,
                "checks_passed": [], "failure": {"stage": stage, "message": message, "detail": {}}}

    keys = ("q", "p", "m", "n", "k", "d", "parent_k", "shortened")
    if (not isinstance(w, dict) or w.get("kind") != KIND or w.get("pure") is not True
            or any(type(w.get(key)) is not int for key in keys)):
        return fail("params", "Expected a pure code with integer parameters")
    q, pk, h = w["q"], w["parent_k"], w["shortened"]
    if (q, pk) not in PARENTS:
        return fail("params", "Unsupported parent")
    p, m, length, distance = PARENTS[q, pk]
    rank = (length-pk)//2
    g, v = w.get("generator"), w.get("norms")
    if not _symbols(g, length-rank+1, q*q):
        return fail("generator", "Invalid generator length or field symbol")
    if v == [] and h == 0:
        n = length
    elif q == 7 and h in (0, 1, 2) and _symbols(v, length-h, q):
        n = sum(x != 0 for x in v)
    else:
        return fail("norms", "Expected the parent or a GF(7) norm vector after 0 to 2 shortenings")
    k, d = n-2*(rank-h), distance-h
    if k < 0 or (w["p"], w["m"], w["n"], w["k"], w["d"]) != (p, m, n, k, d):
        return fail("params", "Claim disagrees with the parent and restriction")
    checks = ["generator", "matrix_rank", "hermitian_commutation", "parent_site_rank", "purity"]
    try:
        total = _parent(q, pk, tuple(g))
        if v:
            _run((q, pk, h, *g, *v), f"CHILD {n} {k} {d}")
            checks.extend(["norm_lifts", "restricted_gram", "restricted_rank"])
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        return fail("replay", str(exc))
    return {"ok": True, "kind": KIND, "category": "witness", "failure": None,
            "checks_passed": checks,
            "derived": {"q": q, "n": n, "k": k, "d": d, "value": d, "direction": "lower",
                        "mode": "pure", "is_pure": True, "fq_linear": True,
                        "family": "fq2_hermitian", "parent_subsets_checked": total}}
