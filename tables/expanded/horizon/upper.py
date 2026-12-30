"""Verify universal integer and rational exclusions, with explicit premises."""

import importlib

from .common import DATA, decode, ensure, parse_cell, records
from .checks.odd_spread import verify_odd_spread_pairing
from .shadow import verify as paper

CHECKS = {
    "verify_horizon_stronger_upper": "verify_single_certificate",
    "verify_horizon_farkas": "verify_farkas_dual_exact",
    "verify_w2_track1": "verify_single_cert",
    "verify_w4_track1": "verify_farkas_rains_shadow",
    "verify_w9_track3": "verify_farkas_rains_shadow",
    "verify_w29_proj_upper": "verify_certificate",
    "verify_w31_binary_shadow_upper": "verify_certificate",
    "verify_w32_binary_shadow_upper": "verify_certificate",
    "verify_w33_quotient_hyperplane_upper": "verify_certificate",
}


class _Premises:
    """Every queried upper must be established before the current check."""

    def __init__(self, engine):
        self.engine = engine
        self.ids = []

    def __contains__(self, key):
        parse_cell(key)
        return True

    def __getitem__(self, key):
        q, n, k = parse_cell(key)
        node = self.engine.upper(q, n, k)
        self.ids.append(node.id)
        return node.value, "additive_stabilizer", "pure" if k == 0 else "degenerate"

    get = __getitem__


def check_upper(row, engine):
    name, q, n, k, d, mode, cert = row
    method = CHECKS[name]
    module = importlib.import_module(".checks." + name, __package__)
    check = getattr(module, method)
    parents = _Premises(engine)
    if name in {"verify_horizon_stronger_upper", "verify_w29_proj_upper"}:
        derived = check(cert, verified_uppers=parents)
    else:
        derived = check(cert)
    if method == "verify_single_certificate":
        ensure(derived["ok"] is True, str(derived["failure"]))
        derived = derived["derived"]
        ensure(derived["universal_upper"] is True, "conditional conclusion")
        value = derived["d_hi_proved"]
    elif method == "verify_farkas_dual_exact":
        value = derived["d_hi"]
    else:
        value = derived["value"]
    ensure(derived.get("direction", "upper") == "upper", "wrong direction")
    proved = derived.get("mode", "pure" if derived.get("pure") else "degenerate")
    ensure((q, n, k, d, mode) == (derived["q"], derived["n"], derived["k"], value, proved),
           f"{name} upper does not match its claim")
    ensure(k == 0 or mode == "degenerate", "must cover degenerate codes")
    return tuple(parents.ids)


def verify_upper(engine):
    for group in ("upper", "split"):
        for source, row in records(group):
            try:
                parents = check_upper(row, engine)
                engine.add_upper(*row[1:5], source=source, parents=parents)
            except Exception as exc:
                raise ValueError(f"{source} failed: {exc}") from exc
        for name in CHECKS:
            module = importlib.import_module(".checks." + name, __package__)
            for item in vars(module).values():
                if hasattr(item, "cache_clear"):
                    item.cache_clear()

    proof = verify_odd_spread_pairing(decode((DATA / "odd-spread.json").read_bytes()))
    ensure(proof["ok"] is True, "odd spread")
    w = proof["derived"]
    ensure((w["q"], w["n"], w["k"], w["value"]) == (7, 51, 45, 3), "odd spread claim")
    engine.add_upper(7, 51, 45, 3, source="odd-spread.json")

    # The released checker independently validates all branches and matrices.
    _, margins = paper.replay()
    ensure(len(margins) == 459, "paper branch coverage")
    table = paper.catalogue((paper.ROOT / "comparison.csv").read_bytes())
    ensure(len(table) == 82 and sum(r[4] for r in table.values()) == 32, "paper coverage")
    for (q, n, k), (_, _, _, value, matched) in table.items():
        source = f"shadow/q{q}-n{n}-k{k}"
        engine.add_upper(q, n, k, value, source=source)
        if matched:
            engine.add_lower(q, n, k, value, source=source + "/matrix")
    return table
