"""Basis expansion and same-alphabet bundled concatenation for fixed packs."""

from __future__ import annotations

from .verify_w2_track3 import FQ_LINEAR_FAMILIES, _is_power_of, _is_prime


def verify_witness_record(wit, *, available_cells):
    """Recompute the construction from two already checked parent codes."""
    if set(wit) != {"id", "kind", "parents", "params"} or len(wit["parents"]) != 2:
        raise ValueError("invalid bridge witness")
    outer, inner = (available_cells[cid] for cid in wit["parents"])
    q, n, k = inner["q"], outer["n"], outer["k"]
    params = wit["params"]
    if type(params) is not dict or any(type(v) is not int for v in params.values()):
        raise ValueError("bridge needs integer parameters")
    linear = outer["lo_fam"] in FQ_LINEAR_FAMILIES
    if wit["kind"] == "bridge_basis_expand":
        m = _is_power_of(outer["q"], q)
        if m is None or m < 2 or params != {"m": m}:
            raise ValueError("invalid basis extension degree")
        if inner["n"] != m or inner["k"] != m or inner["d_lo"] < 1 or outer["d_lo"] < 2:
            raise ValueError("invalid basis expansion parents")
        n, k = m * n, m * k
        d, pt = outer["d_lo"], outer["lo_pure_to"]
    elif wit["kind"] == "bridge_same_q_bundled_concat":
        r = params.get("r_bundle", 0)
        if r < 2 or outer["q"] != q or k < 1 or n < 2 * r or n % r:
            raise ValueError("invalid outer code for bundled concatenation")
        if inner["k"] != r or inner["n"] <= r or inner["d_lo"] < 2:
            raise ValueError("invalid inner code for bundled concatenation")
        if params != {"a": n // r, "b": inner["n"], "r_bundle": r}:
            raise ValueError("invalid block dimensions")
        n = (n // r) * inner["n"]
        # A nonzero outer word of weight w touches at least ceil(w/r) blocks.
        d = ((outer["d_lo"] + r - 1) // r) * inner["d_lo"]
        blocks = (outer["lo_pure_to"] + r - 1) // r
        pt = min(inner["lo_pure_to"], blocks * inner["d_lo"], d)
        linear = linear and inner["lo_fam"] in FQ_LINEAR_FAMILIES
    else:
        raise ValueError("unknown bridge rule")
    family = "fq_linear_stabilizer" if _is_prime(q) or linear else "additive_stabilizer"
    return dict(q=q, n=n, k=k, d=d, pure_to=pt, family=family,
                mode="pure" if pt == d else "degenerate", parents=wit["parents"])
