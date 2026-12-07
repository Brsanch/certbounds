"""Mandatory soundness mutant suite M-01 .. M-22 (spec §4.2, plus Release-asset pins).

Every mutant represents a broken certificate, encoder defect, or unsound derivation;
every test asserts that the mutant is caught and rejected fail-closed.
"""

from __future__ import annotations

import copy
import json
from pathlib import Path
from typing import Any

import pytest

from certbounds.cnf import (
    _CnfBuilder,
    build_quotient_basis,
    generate_distance_cnf,
    scale_onehot,
)
from certbounds.lrat import (
    verify_certificate_math,
    verify_unsat_with_cake_lpr,
)
from certbounds.propagation import validate_propagation_graph
from certbounds.schemas import SchemaBundle, validate_record_schema
from certbounds.semantics import validate_record_semantics
from certbounds.stabilizer import (
    ValidatedStabilizer,
    default_field_spec,
    validate_stabilizer_tableau,
)

from conftest import make_5qubit_stabilizer

M2_CERTS_ROOT = Path(__file__).resolve().parent / "fixtures" / "m2" / "certificates"
REPO_ROOT = Path(__file__).resolve().parents[1]


def _eval_dimacs_assignment(cnf_bytes: bytes, assignment: dict[int, bool]) -> bool:
    """Return True iff `assignment` satisfies every clause of a DIMACS CNF."""
    lines = cnf_bytes.decode("ascii").splitlines()
    for line in lines[1:]:
        lits = [int(tok) for tok in line.split()[:-1]]
        sat = False
        for lit in lits:
            val = assignment[abs(lit)]
            if (lit > 0 and val) or (lit < 0 and not val):
                sat = True
                break
        if not sat:
            return False
    return True


def _make_cell(
    *,
    q: int,
    n: int,
    k: int,
    certified: dict[str, Any] | None = None,
    subfamily_bounds: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    cell: dict[str, Any] = {
        "schema_version": "1.2",
        "record_type": "cell",
        "cell_id": f"q{q}-n{n}-k{k}",
        "parameters": {"q": q, "n": n, "k": k},
        "default_family": "additive_stabilizer",
        "history": [],
        "disputes": [],
    }
    if certified is not None:
        cell["certified"] = certified
    if subfamily_bounds is not None:
        cell["subfamily_bounds"] = subfamily_bounds
    return cell


def _direct_lower(
    value: int,
    *,
    code_family: str = "additive_stabilizer",
    distance_mode: str = "degenerate",
    trust_level: str = "L2",
) -> dict[str, Any]:
    return {
        "value": value,
        "trust_level": trust_level,
        "verification_id": "sha256:" + "1" * 64 if trust_level == "L2" else "lean:QuantumBounds.example",
        "scope": {
            "code_family": code_family,
            "distance_mode": distance_mode,
            "assumptions": [],
            "proves": "Direct certified lower bound fixture for propagation mutant tests.",
        },
        "certificate": (
            {
                "certificate_kind": "stabilizer_and_lrat",
                "artifact_id": "sha256:" + "1" * 64,
                "lrat_sha256": "sha256:" + "2" * 64,
            }
            if trust_level == "L2"
            else {
                "certificate_kind": "lean_theorem",
                "lean_decl": "QuantumBounds.example",
                "lean_commit": "a" * 40,
            }
        ),
        "credits": {"verification": [{"name": "Test Checker", "role": "system"}]},
        "verified_at": "2026-12-01T14:00:00Z",
    }


def _direct_upper(
    value: int,
    *,
    code_family: str = "additive_stabilizer",
    distance_mode: str = "degenerate",
    trust_level: str = "L2",
    subfamily: str | None = None,
) -> dict[str, Any]:
    scope: dict[str, Any] = {
        "code_family": code_family,
        "distance_mode": distance_mode,
        "assumptions": [],
        "proves": "Direct certified upper bound fixture for propagation mutant tests.",
    }
    if subfamily is not None:
        scope["subfamily"] = subfamily
    return {
        "value": value,
        "trust_level": trust_level,
        "verification_id": "sha256:" + "3" * 64 if trust_level == "L2" else "lean:QuantumBounds.singleton_bound",
        "scope": scope,
        "certificate": (
            {
                "certificate_kind": "class_nonexistence_lrat",
                "artifact_id": "sha256:" + "3" * 64,
            }
            if trust_level == "L2"
            else {
                "certificate_kind": "closed_form_bound",
                "bound_formula": "quantum_singleton",
                "lean_decl": "QuantumBounds.singleton_bound",
            }
        ),
        "credits": {"verification": [{"name": "Test Checker", "role": "system"}]},
        "verified_at": "2026-12-01T14:00:00Z",
    }


def _prop_bound(
    value: int,
    *,
    rule: str,
    direction: str,
    parent_cell_id: str,
    code_family: str = "additive_stabilizer",
    distance_mode: str = "degenerate",
    trust_level: str = "L2",
    subfamily: str | None = None,
) -> dict[str, Any]:
    scope: dict[str, Any] = {
        "code_family": code_family,
        "distance_mode": distance_mode,
        "assumptions": [],
        "proves": f"Propagated {direction} bound via {rule} from premise {parent_cell_id}.",
    }
    if subfamily is not None:
        scope["subfamily"] = subfamily
    return {
        "value": value,
        "trust_level": trust_level,
        "verification_id": f"prop:{rule}-{direction}-{parent_cell_id}",
        "scope": scope,
        "certificate": {
            "certificate_kind": "propagation_step",
            "propagation": {
                "rule": rule,
                "direction": direction,
                "parent_cell_id": parent_cell_id,
            },
        },
        "credits": {"verification": [{"name": "Test Checker", "role": "system"}]},
        "verified_at": "2026-12-01T14:00:00Z",
    }


def _emit_mutated_p2_xnor_cnf(validated: ValidatedStabilizer, distance_mode: str, d_target: int) -> bytes:
    """Mutant M-01 encoder: uses XNOR polarity z <-> NOT(acc XOR b) instead of XOR."""
    basis, u_nontriv = build_quotient_basis(validated, distance_mode)
    dim_n = len(basis)
    n, m = validated.n, validated.field.m
    cols = 2 * m * n
    bldr = _CnfBuilder()
    u_vars = [bldr.alloc_var() for _ in range(dim_n)]
    bldr.emit([u_vars[t] for t in u_nontriv])
    coords: list[int | None] = []
    for c in range(cols):
        j_c = [t for t in range(dim_n) if basis[t][c] == 1]
        if not j_c:
            coords.append(None)
        elif len(j_c) == 1:
            coords.append(u_vars[j_c[0]])
        else:
            acc = u_vars[j_c[0]]
            for idx in range(1, len(j_c)):
                b = u_vars[j_c[idx]]
                z = bldr.alloc_var()
                # BUG (M-01): XNOR polarity (negated z in all 4 clauses)
                bldr.emit((-acc, -b, z))
                bldr.emit((acc, b, z))
                bldr.emit((acc, -b, -z))
                bldr.emit((-acc, b, -z))
                acc = z
            coords.append(acc)
    w_vars = [bldr.alloc_var() for _ in range(n)]
    for i in range(n):
        a_i = [coords[c] for c in range(2 * m * i, 2 * m * (i + 1)) if coords[c] is not None]
        if not a_i:
            bldr.emit((-w_vars[i],))
        else:
            for v in a_i:
                bldr.emit((-v, w_vars[i]))
            bldr.emit((-w_vars[i], *a_i))
    bldr.emit_sinz_counter(w_vars, d_target - 1)
    raw, _, _ = bldr.serialize()
    return raw


def _emit_mutated_odd_p_cnf(
    validated: ValidatedStabilizer,
    distance_mode: str,
    d_target: int,
    *,
    use_forward_scale: bool = False,
    omit_intermediate_amo: bool = False,
) -> tuple[bytes, dict[str, Any]]:
    """Mutant M-02 / M-03 odd-p encoder with configurable bug injection and variable map."""
    basis, u_nontriv = build_quotient_basis(validated, distance_mode)
    dim_n = len(basis)
    p = validated.field.p
    m = validated.field.m
    n = validated.n
    cols = 2 * m * n
    bldr = _CnfBuilder()
    u_fp = [bldr.alloc_fp(p, emit_amo=True) for _ in range(dim_n)]
    bldr.emit([u_fp[t][a] for t in u_nontriv for a in range(1, p)])

    def _scale(x: tuple[int, ...], c: int) -> tuple[int, ...]:
        if use_forward_scale:
            # BUG (M-02): forward multiplier c instead of c_inv = pow(c, -1, p)
            return tuple(x[(c * a) % p] for a in range(p))
        return scale_onehot(x, c, p)

    coords_fp: list[tuple[int, ...] | None] = []
    intermediate_z: list[tuple[int, tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = []
    for c in range(cols):
        terms = [(t, basis[t][c]) for t in range(dim_n) if basis[t][c] != 0]
        if not terms:
            coords_fp.append(None)
        else:
            t0, beta0 = terms[0]
            acc_fp = _scale(u_fp[t0], beta0)
            for t_r, beta_r in terms[1:]:
                rhs_fp = _scale(u_fp[t_r], beta_r)
                z_fp = bldr.alloc_fp(p, emit_amo=not omit_intermediate_amo)
                for a in range(p):
                    for b in range(p):
                        bldr.emit((-acc_fp[a], -rhs_fp[b], z_fp[(a + b) % p]))
                intermediate_z.append((c, acc_fp, rhs_fp, z_fp))
                acc_fp = z_fp
            coords_fp.append(acc_fp)

    w_vars = [bldr.alloc_var() for _ in range(n)]
    for i in range(n):
        a_i_fp = [coords_fp[c] for c in range(2 * m * i, 2 * m * (i + 1)) if coords_fp[c] is not None]
        if not a_i_fp:
            bldr.emit((-w_vars[i],))
        else:
            for x_oh in a_i_fp:
                bldr.emit((x_oh[0], w_vars[i]))
            bldr.emit((-w_vars[i], *(x_oh[a] for x_oh in a_i_fp for a in range(1, p))))

    sinz_start = bldr.next_var
    bldr.emit_sinz_counter(w_vars, d_target - 1)
    raw, num_vars, _ = bldr.serialize()
    meta = {
        "basis": basis,
        "u_fp": u_fp,
        "coords_fp": coords_fp,
        "intermediate_z": intermediate_z,
        "w_vars": w_vars,
        "sinz_vars": list(range(sinz_start, num_vars + 1)),
        "num_vars": num_vars,
    }
    return raw, meta


# ---------------------------------------------------------------------------
# M-01: p = 2 XNOR polarity
# ---------------------------------------------------------------------------


def test_m01_p2_xnor_polarity_rejected() -> None:
    v, diags = validate_stabilizer_tableau(
        default_field_spec(2),
        {"q": 2, "n": 5, "k": 1, "distance_mode": "degenerate"},
        make_5qubit_stabilizer(),
    )
    assert not diags and v is not None
    good_cnf = generate_distance_cnf(v, "degenerate", 3)
    bad_xnor_bytes = _emit_mutated_p2_xnor_cnf(v, "degenerate", 3)

    # 1. Pinned CNF bytes differ immediately
    assert bad_xnor_bytes != good_cnf.cnf_bytes

    # 2. cake_lpr rejects the committed [[5,1,3]]_2 LRAT proof against the XNOR mutant CNF
    cert_path = next(M2_CERTS_ROOT.rglob("c40fbb90*.cert.json"))
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    lrat_hex = cert["distance_unsat"]["lrat_sha256"].split(":", 1)[1]
    lrat_path = M2_CERTS_ROOT / "sha256" / lrat_hex[:2] / f"{lrat_hex}.lrat"

    assert verify_unsat_with_cake_lpr(good_cnf.cnf_bytes, lrat_path=lrat_path).verified is True
    assert verify_unsat_with_cake_lpr(bad_xnor_bytes, lrat_path=lrat_path).verified is False


# ---------------------------------------------------------------------------
# M-02: p = 5 scale(x, 2) forward multiplier on AME(4, 5) [[4, 0, 3]]_5
# ---------------------------------------------------------------------------


def test_m02_p5_scale_forward_multiplier_on_ame45_rejected() -> None:
    # Exact pin check: scale(x, 2) at p=5 MUST use c_inv=3, not forward c=2
    x = (1, 2, 3, 4, 5)
    assert scale_onehot(x, 2, 5) == (1, 4, 2, 5, 3)
    broken_forward = tuple(x[(2 * a) % 5] for a in range(5))
    assert broken_forward == (1, 3, 5, 2, 4) != scale_onehot(x, 2, 5)

    # Load AME(4, 5) [[4, 0, 3]]_5 certificate fixture
    cert_path = next(M2_CERTS_ROOT.rglob("0a901621*.cert.json"))
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    v, diags = validate_stabilizer_tableau(cert["field_spec"], cert["parameters"], cert["stabilizer"])
    assert not diags and v is not None

    good_cnf = generate_distance_cnf(v, "pure", 3)
    bad_cnf_bytes, meta = _emit_mutated_odd_p_cnf(v, "pure", 3, use_forward_scale=True)
    assert bad_cnf_bytes != good_cnf.cnf_bytes

    # cake_lpr verifies the real CNF UNSAT and REJECTS the forward-multiplier mutant CNF
    lrat_hex = cert["distance_unsat"]["lrat_sha256"].split(":", 1)[1]
    lrat_path = M2_CERTS_ROOT / "sha256" / lrat_hex[:2] / f"{lrat_hex}.lrat"
    assert verify_unsat_with_cake_lpr(good_cnf.cnf_bytes, lrat_path=lrat_path).verified is True
    assert verify_unsat_with_cake_lpr(bad_cnf_bytes, lrat_path=lrat_path).verified is False

    # Construct an explicit weight <= 2 assignment satisfying EVERY clause of the mutated CNF
    # (proving forward-multiplier turns UNSAT into SAT on AME(4, 5) without needing a solver!)
    inv5 = {0: 0, 1: 1, 2: 3, 3: 2, 4: 4}
    basis = meta["basis"]
    b_broken = [[inv5[val] for val in row] for row in basis]
    witness_u: tuple[int, ...] | None = None
    for u0 in range(5):
        for u1 in range(5):
            for u2 in range(5):
                for u3 in range(5):
                    u_vec = (u0, u1, u2, u3)
                    if not any(u_vec):
                        continue
                    coord_vals = [sum(u_vec[t] * b_broken[t][c] for t in range(4)) % 5 for c in range(8)]
                    wt = sum(1 for i in range(4) if coord_vals[2 * i] or coord_vals[2 * i + 1])
                    if wt <= 2:
                        witness_u = u_vec
                        break
                if witness_u:
                    break
            if witness_u:
                break
        if witness_u:
            break
    assert witness_u is not None

    assign: dict[int, bool] = {var: False for var in range(1, meta["num_vars"] + 1)}
    u_fp = meta["u_fp"]
    for t, val in enumerate(witness_u):
        assign[u_fp[t][val]] = True
    # Propagate intermediate sums under the broken forward multiplier
    for _, acc_fp, rhs_fp, z_fp in meta["intermediate_z"]:
        a_val = next(a for a in range(5) if assign[acc_fp[a]])
        b_val = next(b for b in range(5) if assign[rhs_fp[b]])
        assign[z_fp[(a_val + b_val) % 5]] = True
    # Set w_i according to broken coordinates and Sinz counter variables to exact prefix sums
    w_bits: list[int] = []
    for i in range(4):
        c0 = meta["coords_fp"][2 * i]
        c1 = meta["coords_fp"][2 * i + 1]
        active = (c0 is not None and not assign[c0[0]]) or (c1 is not None and not assign[c1[0]])
        assign[meta["w_vars"][i]] = active
        w_bits.append(1 if active else 0)
    assert sum(w_bits) <= 2
    # Fill Sinz s_{i, j} = (sum_{t < i} w_bits[t] >= j) for 1<=i<=3, 1<=j<=min(i, 2)
    sinz_iter = iter(meta["sinz_vars"])
    for i in range(1, 4):
        prefix_sum = sum(w_bits[:i])
        for j in range(1, min(i, 2) + 1):
            assign[next(sinz_iter)] = prefix_sum >= j

    assert _eval_dimacs_assignment(bad_cnf_bytes, assign) is True


# ---------------------------------------------------------------------------
# M-03: missing-AMO on fresh intermediate sum z (odd-p encoding)
# ---------------------------------------------------------------------------


def test_m03_missing_amo_on_intermediate_sum_z_rejected() -> None:
    cert_path = next(M2_CERTS_ROOT.rglob("ca427096*.cert.json"))
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    v, diags = validate_stabilizer_tableau(cert["field_spec"], cert["parameters"], cert["stabilizer"])
    assert not diags and v is not None

    good_cnf = generate_distance_cnf(v, "pure", 3)
    bad_cnf_bytes, meta = _emit_mutated_odd_p_cnf(v, "pure", 3, omit_intermediate_amo=True)

    # 1. Clause count and SHA-256 mismatch the pinned encoder
    assert bad_cnf_bytes != good_cnf.cnf_bytes
    assert meta["intermediate_z"], "Fixture must have intermediate sum variables z"

    # 2. cake_lpr rejects the valid [[4,0,3]]_3 LRAT proof against the missing-AMO CNF
    lrat_hex = cert["distance_unsat"]["lrat_sha256"].split(":", 1)[1]
    lrat_path = M2_CERTS_ROOT / "sha256" / lrat_hex[:2] / f"{lrat_hex}.lrat"
    assert verify_unsat_with_cake_lpr(good_cnf.cnf_bytes, lrat_path=lrat_path).verified is True
    assert verify_unsat_with_cake_lpr(bad_cnf_bytes, lrat_path=lrat_path).verified is False

    # 3. Construct an explicit SAT assignment to the missing-AMO CNF at d_target=3 (W=2)
    # by co-asserting z[0]=True alongside z[a]=True on intermediate sums to suppress w_i=False!
    assign: dict[int, bool] = {var: False for var in range(1, meta["num_vars"] + 1)}
    # Pick u = (1, 0, 0, 0) -> true weight is 3 (qudits 0, 2, 3), which is > W=2
    u_vals = (1, 0, 0, 0)
    for t, val in enumerate(u_vals):
        assign[meta["u_fp"][t][val]] = True
    # Because AMO is missing on every fresh z, set ALL z[0..p-1] = True (co-asserting z[0] with z[a!=0])
    # so EVERY column represented by an intermediate z has z[0] == True, suppressing its w_i!
    for _, _, _, z_fp in meta["intermediate_z"]:
        for lit in z_fp:
            assign[lit] = True
    # Now set w_i = True ONLY when a qudit has a non-intermediate coordinate with x[0] == False
    w_bits: list[int] = []
    for i in range(4):
        c0 = meta["coords_fp"][2 * i]
        c1 = meta["coords_fp"][2 * i + 1]
        active = (c0 is not None and not assign[c0[0]]) or (c1 is not None and not assign[c1[0]])
        assign[meta["w_vars"][i]] = active
        w_bits.append(1 if active else 0)
    # Qudits 2 and 3 have intermediate sums z (both suppressed to w=0), leaving weight <= 2!
    assert sum(w_bits) <= 2
    sinz_iter = iter(meta["sinz_vars"])
    for i in range(1, 4):
        prefix_sum = sum(w_bits[:i])
        for j in range(1, min(i, 2) + 1):
            assign[next(sinz_iter)] = prefix_sum >= j

    assert _eval_dimacs_assignment(bad_cnf_bytes, assign) is True


# ---------------------------------------------------------------------------
# M-04: k = 0 degenerate vacuity
# ---------------------------------------------------------------------------


def test_m04_k0_degenerate_vacuity_rejected(schema_bundle: SchemaBundle) -> None:
    # 1. Cell schema rejects k == 0 with distance_mode == "degenerate"
    bad_cell = _make_cell(
        q=3, n=4, k=0, certified={"d_lower": _direct_lower(3, code_family="css", distance_mode="degenerate")}
    )
    assert validate_record_schema(bad_cell, "cell", "m04-cell.yaml", schema_bundle)

    # 2. Certificate schema + stabilizer checker + CNF generator all reject k == 0 degenerate
    cert_path = next(M2_CERTS_ROOT.rglob("ca427096*.cert.json"))
    bad_cert = json.loads(cert_path.read_text(encoding="utf-8"))
    bad_cert["parameters"]["distance_mode"] = "degenerate"
    assert validate_record_schema(bad_cert, "certificate", "m04.cert.json", schema_bundle)

    v_bad, diags = validate_stabilizer_tableau(
        bad_cert["field_spec"], bad_cert["parameters"], bad_cert["stabilizer"]
    )
    assert v_bad is None and any(d.code == "k_zero_requires_pure" for d in diags)

    # Even given a valid k==0 stabilizer object, generate_distance_cnf refuses degenerate mode
    good_cert = json.loads(cert_path.read_text(encoding="utf-8"))
    v_ok, ok_diags = validate_stabilizer_tableau(
        good_cert["field_spec"], good_cert["parameters"], good_cert["stabilizer"]
    )
    assert not ok_diags and v_ok is not None
    with pytest.raises(ValueError, match="k == 0 requires distance_mode == 'pure'"):
        generate_distance_cnf(v_ok, "degenerate", 3)


# ---------------------------------------------------------------------------
# M-05: Shor [[9, 1, 3]]_2 subcode / distance-mode mismatch
# ---------------------------------------------------------------------------


def test_m05_shor_subcode_distance_mode_mismatch_rejected() -> None:
    # Verify mathematically that Shor [[9, 1, 3]]_2 is degenerate (has weight-2 Z_0 Z_1 stabilizer)
    shor_stab = {
        "linearity": "css_fq_linear",
        "generators": [
            {"x": [0, 0, 0, 0, 0, 0, 0, 0, 0], "z": [1, 1, 0, 0, 0, 0, 0, 0, 0]},
            {"x": [0, 0, 0, 0, 0, 0, 0, 0, 0], "z": [0, 1, 1, 0, 0, 0, 0, 0, 0]},
            {"x": [0, 0, 0, 0, 0, 0, 0, 0, 0], "z": [0, 0, 0, 1, 1, 0, 0, 0, 0]},
            {"x": [0, 0, 0, 0, 0, 0, 0, 0, 0], "z": [0, 0, 0, 0, 1, 1, 0, 0, 0]},
            {"x": [0, 0, 0, 0, 0, 0, 0, 0, 0], "z": [0, 0, 0, 0, 0, 0, 1, 1, 0]},
            {"x": [0, 0, 0, 0, 0, 0, 0, 0, 0], "z": [0, 0, 0, 0, 0, 0, 0, 1, 1]},
            {"x": [1, 1, 1, 1, 1, 1, 0, 0, 0], "z": [0, 0, 0, 0, 0, 0, 0, 0, 0]},
            {"x": [0, 0, 0, 1, 1, 1, 1, 1, 1], "z": [0, 0, 0, 0, 0, 0, 0, 0, 0]},
        ],
    }
    v_shor, diags_shor = validate_stabilizer_tableau(
        default_field_spec(2), {"q": 2, "n": 9, "k": 1, "distance_mode": "degenerate"}, shor_stab
    )
    assert not diags_shor and v_shor is not None and v_shor.r == 8

    # Propagation mutant: degenerate [[9, 1, 3]]_2 -> [[9, 0, 3]]_2 via subcode MUST FAIL
    premise = _make_cell(
        q=2, n=9, k=1, certified={"d_lower": _direct_lower(3, code_family="css", distance_mode="degenerate")}
    )
    derived_bad = _make_cell(
        q=2,
        n=9,
        k=0,
        certified={
            "d_lower": _prop_bound(
                3,
                rule="subcode",
                direction="lower",
                parent_cell_id="q2-n9-k1",
                code_family="additive_stabilizer",
                distance_mode="pure",
            )
        },
    )
    prop_diags = validate_propagation_graph(
        {"q2-n9-k1": ("q2-n9-k1.yaml", premise), "q2-n9-k0": ("q2-n9-k0.yaml", derived_bad)}
    )
    assert prop_diags and any(d.code == "invalid_propagation_step" for d in prop_diags)

    # Positive control: a PURE [[5, 1, 3]]_2 -> [[5, 0, 3]]_2 subcode IS permitted by §4.1.2
    pure_premise = _make_cell(
        q=2, n=5, k=1, certified={"d_lower": _direct_lower(3, code_family="additive_stabilizer", distance_mode="pure")}
    )
    pure_derived = _make_cell(
        q=2,
        n=5,
        k=0,
        certified={
            "d_lower": _prop_bound(
                3,
                rule="subcode",
                direction="lower",
                parent_cell_id="q2-n5-k1",
                code_family="additive_stabilizer",
                distance_mode="pure",
            )
        },
    )
    assert (
        validate_propagation_graph(
            {"q2-n5-k1": ("q2-n5-k1.yaml", pure_premise), "q2-n5-k0": ("q2-n5-k0.yaml", pure_derived)}
        )
        == []
    )


# ---------------------------------------------------------------------------
# M-06: k = 0 lengthening (forbidden)
# ---------------------------------------------------------------------------


def test_m06_k0_lengthening_rejected() -> None:
    # Lower direction: [[4, 0, 3]]_3 -> [[5, 0, 3]]_3 MUST FAIL
    p_lo = _make_cell(q=3, n=4, k=0, certified={"d_lower": _direct_lower(3, code_family="css", distance_mode="pure")})
    d_lo = _make_cell(
        q=3,
        n=5,
        k=0,
        certified={
            "d_lower": _prop_bound(
                3,
                rule="lengthening",
                direction="lower",
                parent_cell_id="q3-n4-k0",
                code_family="additive_stabilizer",
                distance_mode="pure",
            )
        },
    )
    diags_lo = validate_propagation_graph({"q3-n4-k0": ("p.yaml", p_lo), "q3-n5-k0": ("d.yaml", d_lo)})
    assert diags_lo and any(d.code == "invalid_propagation_step" for d in diags_lo)

    # Upper direction: [[5, 0, <=2]]_3 -> [[4, 0, <=2]]_3 MUST FAIL
    p_hi = _make_cell(q=3, n=5, k=0, certified={"d_upper": _direct_upper(2, distance_mode="pure")})
    d_hi = _make_cell(
        q=3,
        n=4,
        k=0,
        certified={
            "d_upper": _prop_bound(
                2,
                rule="lengthening",
                direction="upper",
                parent_cell_id="q3-n5-k0",
                distance_mode="pure",
            )
        },
    )
    diags_hi = validate_propagation_graph({"q3-n5-k0": ("p.yaml", p_hi), "q3-n4-k0": ("d.yaml", d_hi)})
    assert diags_hi and any(d.code == "invalid_propagation_step" for d in diags_hi)


# ---------------------------------------------------------------------------
# M-07: pure CSS [[8, 1, 3]]_2 lengthening contrapositive must not cap Steane [[7, 1, 3]]_2
# ---------------------------------------------------------------------------


def test_m07_pure_css_lengthening_contrapositive_rejected(schema_bundle: SchemaBundle) -> None:
    # Valid premise cell: no pure CSS [[8, 1, 3]]_2 exists -> subfamily_bounds upper d <= 2 (pure)
    premise_q2_n8_k1 = _make_cell(
        q=2,
        n=8,
        k=1,
        subfamily_bounds=[
            {
                "direction": "upper",
                "bound": _direct_upper(2, code_family="css", distance_mode="pure"),
            }
        ],
    )
    # Premise itself is schema-valid under v1.2 cell.schema.json!
    assert validate_record_schema(premise_q2_n8_k1, "cell", "q2-n8-k1.yaml", schema_bundle) == []

    # Mutant A: attempting to cap Steane [[7, 1, 3]]_2 via CSS subfamily_bounds lengthening upper
    derived_css = _make_cell(
        q=2,
        n=7,
        k=1,
        subfamily_bounds=[
            {
                "direction": "upper",
                "bound": _prop_bound(
                    2,
                    rule="lengthening",
                    direction="upper",
                    parent_cell_id="q2-n8-k1",
                    code_family="css",
                    distance_mode="degenerate",
                ),
            }
        ],
    )
    diags_a = validate_propagation_graph(
        {"q2-n8-k1": ("q2-n8-k1.yaml", premise_q2_n8_k1), "q2-n7-k1": ("q2-n7-k1.yaml", derived_css)}
    )
    assert diags_a and any(d.code == "invalid_propagation_step" for d in diags_a)

    # Mutant B: attempting to cap top-level certified.d_upper on q2-n7-k1 from pure CSS premise
    derived_top = _make_cell(
        q=2,
        n=7,
        k=1,
        certified={
            "d_upper": _prop_bound(
                2,
                rule="lengthening",
                direction="upper",
                parent_cell_id="q2-n8-k1",
                code_family="additive_stabilizer",
                distance_mode="degenerate",
            )
        },
    )
    diags_b = validate_propagation_graph(
        {"q2-n8-k1": ("q2-n8-k1.yaml", premise_q2_n8_k1), "q2-n7-k1": ("q2-n7-k1.yaml", derived_top)}
    )
    assert diags_b and any(d.code == "invalid_propagation_step" for d in diags_b)

    # Positive control: a DEGENERATE additive_stabilizer premise DOES legally lengthen-upper
    deg_premise = _make_cell(
        q=2, n=8, k=1, certified={"d_upper": _direct_upper(3, code_family="additive_stabilizer", distance_mode="degenerate")}
    )
    deg_derived = _make_cell(
        q=2,
        n=7,
        k=1,
        certified={
            "d_upper": _prop_bound(
                3,
                rule="lengthening",
                direction="upper",
                parent_cell_id="q2-n8-k1",
                code_family="additive_stabilizer",
                distance_mode="degenerate",
            )
        },
    )
    assert (
        validate_propagation_graph(
            {"q2-n8-k1": ("p.yaml", deg_premise), "q2-n7-k1": ("d.yaml", deg_derived)}
        )
        == []
    )


# ---------------------------------------------------------------------------
# M-08: two-cell propagation cycle rejected (DAG acyclicity) + trust monotonicity
# ---------------------------------------------------------------------------


def test_m08_two_cell_propagation_cycle_rejected() -> None:
    cell_a = _make_cell(
        q=2,
        n=5,
        k=1,
        certified={
            "d_lower": _prop_bound(
                2,
                rule="puncturing",
                direction="lower",
                parent_cell_id="q2-n6-k1",
                distance_mode="degenerate",
            )
        },
    )
    cell_b = _make_cell(
        q=2,
        n=6,
        k=1,
        certified={
            "d_lower": _prop_bound(
                2,
                rule="lengthening",
                direction="lower",
                parent_cell_id="q2-n5-k1",
                distance_mode="degenerate",
            )
        },
    )
    diags = validate_propagation_graph({"q2-n5-k1": ("a.yaml", cell_a), "q2-n6-k1": ("b.yaml", cell_b)})
    assert any(d.code == "propagation_cycle" for d in diags)

    # Also test trust monotonicity: L3 derived from L2 premise must fail
    l2_premise = _make_cell(q=2, n=5, k=1, certified={"d_lower": _direct_lower(3, trust_level="L2")})
    l3_derived = _make_cell(
        q=2,
        n=6,
        k=1,
        certified={
            "d_lower": _prop_bound(
                3,
                rule="lengthening",
                direction="lower",
                parent_cell_id="q2-n5-k1",
                trust_level="L3",
            )
        },
    )
    trust_diags = validate_propagation_graph(
        {"q2-n5-k1": ("p.yaml", l2_premise), "q2-n6-k1": ("d.yaml", l3_derived)}
    )
    assert trust_diags and any("Trust monotonicity" in d.message for d in trust_diags)


# ---------------------------------------------------------------------------
# M-09: stabilizer_and_logical_cap certifying d_lower / confirmed must fail (R3 / F-03)
# ---------------------------------------------------------------------------


def test_m09_logical_cap_certifying_d_lower_or_confirmed_rejected(schema_bundle: SchemaBundle) -> None:
    # 1. Cell certified.d_lower with stabilizer_and_logical_cap rejected
    bad_cell = _make_cell(
        q=2,
        n=5,
        k=1,
        certified={
            "d_lower": {
                "value": 3,
                "trust_level": "L2",
                "verification_id": "sha256:" + "5" * 64,
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Invalid attempt to certify d_lower using a logical upper-cap witness.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_logical_cap",
                    "artifact_id": "sha256:" + "5" * 64,
                },
                "credits": {"verification": [{"name": "Test Checker", "role": "system"}]},
                "verified_at": "2026-12-01T14:00:00Z",
            }
        },
    )
    assert validate_record_schema(bad_cell, "cell", "m09-cell.yaml", schema_bundle)

    # 2. Claim using stabilizer_and_logical_cap with outcome == "confirmed" rejected
    bad_claim: dict[str, Any] = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.99999#m09-cap-confirmed",
        "source": {
            "arxiv": "2610.99999",
            "version": "v1",
            "locator": "Theorem 1",
            "authors": ["Tester"],
            "year": 2026,
        },
        "statement": {
            "kind": "code_construction",
            "linked_cells": ["q2-n5-k1"],
            "parameters": {"q": 2, "n": 5, "k": 1, "d_lower": 3},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "assumptions": [],
                "proves": "Mutant M-09 claim attempting confirmed lower bound from logical cap.",
            },
            "summary": "Mutant M-09 logical cap lower bound claim.",
        },
        "status": "certified",
        "highest_trust_level": "L2",
        "verifications": [
            {
                "verification_id": "sha256:" + "5" * 64,
                "outcome": "confirmed",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Invalid confirmed verification using stabilizer_and_logical_cap.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_logical_cap",
                    "artifact_id": "sha256:" + "5" * 64,
                },
                "credits": {"verification": [{"name": "Test Checker", "role": "system"}]},
                "verified_at": "2026-12-01T14:00:00Z",
            }
        ],
        "disputes": [],
    }
    assert validate_record_schema(bad_claim, "claim", "m09-claim.yaml", schema_bundle)
    # Even if outcome is changed to upper_bound_verified, code_construction certified MUST STILL fail!
    bad_claim_ub = copy.deepcopy(bad_claim)
    bad_claim_ub["verifications"][0]["outcome"] = "upper_bound_verified"
    assert validate_record_schema(bad_claim_ub, "claim", "m09-claim-ub.yaml", schema_bundle)
    assert validate_record_semantics("claim", bad_claim_ub, "m09-claim-ub.yaml", schema_bundle)


# ---------------------------------------------------------------------------
# M-10: W >= n (no extra counter clauses), k == n (empty G̃), and non-commuting tableaus
# ---------------------------------------------------------------------------


def test_m10_cluster_w_ge_n_k_eq_n_and_non_commuting() -> None:
    # 1. W >= n: [[1, 0, 2]]_2 (n=1, k=0, d_target=2 -> W=1 >= n=1): zero Sinz counter clauses!
    single_qubit_z = {"linearity": "fp_additive", "generators": [{"x": [0], "z": [1]}]}
    v1, d1 = validate_stabilizer_tableau(
        default_field_spec(2), {"q": 2, "n": 1, "k": 0, "distance_mode": "pure"}, single_qubit_z
    )
    assert not d1 and v1 is not None
    cnf_w1 = generate_distance_cnf(v1, "pure", 2)  # W = 1 == n = 1
    # Vars: u_0 (1), w_0 (2) -> ONLY 2 vars (no Sinz counter var!)
    assert cnf_w1.num_vars == 2
    # Clauses: (1), (-1 2), (-2 1) -> ONLY 3 clauses (no Sinz counter clauses!)
    assert cnf_w1.num_clauses == 3
    # And d_target > n - k + 1 (= 2) MUST be rejected
    with pytest.raises(ValueError, match="d_target"):
        generate_distance_cnf(v1, "pure", 3)

    # 2. k == n: empty generators allowed and yields r=0, d_target=1 returns trivial UNSAT;
    #    non-empty generators at k == n MUST fail closed!
    v_kn, d_kn = validate_stabilizer_tableau(
        default_field_spec(2),
        {"q": 2, "n": 3, "k": 3, "distance_mode": "degenerate"},
        {"linearity": "fp_additive", "generators": []},
    )
    assert not d_kn and v_kn is not None and v_kn.r == 0 and v_kn.g_tilde == []
    assert generate_distance_cnf(v_kn, "degenerate", 1).cnf_bytes == b"p cnf 1 2\n1 0\n-1 0\n"

    # Non-empty generators when k == n MUST fail
    v_kn_bad, d_kn_bad = validate_stabilizer_tableau(
        default_field_spec(2),
        {"q": 2, "n": 3, "k": 3, "distance_mode": "degenerate"},
        {"linearity": "fp_additive", "generators": [{"x": [1, 0, 0], "z": [0, 0, 0]}]},
    )
    assert v_kn_bad is None and any(d.code == "nonempty_generators_for_k_eq_n" for d in d_kn_bad)

    # k == n on fq2_hermitian with [] passes; with non-empty fails
    v_hkn, d_hkn = validate_stabilizer_tableau(
        default_field_spec(4),
        {"q": 4, "n": 2, "k": 2, "distance_mode": "degenerate"},
        {"linearity": "fq2_hermitian", "hermitian_fq2_generators": []},
    )
    assert not d_hkn and v_hkn is not None and v_hkn.r == 0

    # 3. Non-commuting tableaus (q=2, q=3, q=4) MUST fail closed
    non_comm_q2 = make_5qubit_stabilizer()
    non_comm_q2["generators"][0]["x"][2] = 1  # anticommutes with g1 (g1.z[2] == 1)
    v_nc2, d_nc2 = validate_stabilizer_tableau(
        default_field_spec(2), {"q": 2, "n": 5, "k": 1, "distance_mode": "degenerate"}, non_comm_q2
    )
    assert v_nc2 is None and any(d.code == "symplectic_non_commuting" for d in d_nc2)

    non_comm_q3 = {
        "linearity": "fq_linear",
        "generators": [
            {"x": [1, 0, 1, 1], "z": [0, 0, 0, 0]},
            {"x": [0, 1, 1, 2], "z": [0, 0, 0, 0]},
            {"x": [0, 0, 0, 0], "z": [2, 0, 1, 1]},  # breaks orthogonality with row 0
            {"x": [0, 0, 0, 0], "z": [0, 1, 1, 2]},
        ],
    }
    v_nc3, d_nc3 = validate_stabilizer_tableau(
        default_field_spec(3), {"q": 3, "n": 4, "k": 0, "distance_mode": "pure"}, non_comm_q3
    )
    assert v_nc3 is None and any(d.code == "fq_symplectic_non_isotropic" for d in d_nc3)

    # q = 4 trace-symplectic non-commuting fp_additive tableau MUST fail closed
    non_comm_q4 = {
        "linearity": "fp_additive",
        "generators": [
            {"x": [1, 0], "z": [0, 0]},
            {"x": [0, 0], "z": [2, 0]},  # Tr_{F_4/F_2}(1 * alpha) = 1 != 0 -> anticommutes!
        ],
    }
    v_nc4, d_nc4 = validate_stabilizer_tableau(
        default_field_spec(4), {"q": 4, "n": 2, "k": 1, "distance_mode": "degenerate"}, non_comm_q4
    )
    assert v_nc4 is None and any(d.code == "symplectic_non_commuting" for d in d_nc4)

    # Certificate math check also rejects mutated non-commuting certificate
    cert_path = next(M2_CERTS_ROOT.rglob("c40fbb90*.cert.json"))
    mut_cert = json.loads(cert_path.read_text(encoding="utf-8"))
    mut_cert["stabilizer"]["generators"][0]["x"][2] = 1
    cert_diags = verify_certificate_math(mut_cert, cert_roots=[M2_CERTS_ROOT])
    assert cert_diags and any(d.code == "symplectic_non_commuting" for d in cert_diags)


# M-11: Release asset declared but missing (fail closed, no network)
# M-12: Release asset hash mismatch (fail closed, no network)

def _tiny_release_asset_cert(lrat_sha: str, url: str, asset_sha: str) -> dict[str, Any]:
    cert_path = next((REPO_ROOT / "certificates").rglob(
        "804c490f5db17aa76670bc1c4b1815794c6642af6c6618d8c217952cd21da629.cert.json"
    ))
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    cert["distance_unsat"]["lrat_sha256"] = lrat_sha
    cert["distance_unsat"]["lrat_asset"] = {
        "url": url,
        "sha256": asset_sha,
        "compression": "zstd",
    }
    return cert


def test_m11_missing_release_asset_rejected(tmp_path: Path) -> None:
    """Mutant M-11: a declared Release asset that cannot be fetched is rejected."""
    from certbounds.assets import AssetError, resolve_lrat_proof

    url = "https://github.com/Brsanch/certbounds/releases/download/proofs-v1/missing.lrat.zst"
    lrat_sha = "sha256:" + "d" * 64
    asset_sha = "sha256:" + "e" * 64
    cert = _tiny_release_asset_cert(lrat_sha, url, asset_sha)
    empty = tmp_path / "no-certs"
    empty.mkdir()

    def fetcher(u: str) -> bytes:
        raise AssetError("asset_missing", "mutant missing asset")

    _b, _p, diags = resolve_lrat_proof(
        lrat_sha,
        cert["distance_unsat"]["lrat_asset"],
        cert_roots=[empty],
        repo_root=REPO_ROOT,
        display_path="mutant-m11.cert.json",
        fetcher=fetcher,
    )
    assert any(d.code == "asset_missing" for d in diags), [d.format() for d in diags]
    monkeypatch = pytest.MonkeyPatch()
    monkeypatch.setenv("CERTBOUNDS_ALLOW_NETWORK_ASSETS", "0")
    monkeypatch.setenv("CERTBOUNDS_ASSET_CACHE", str(tmp_path / "empty-cache"))
    try:
        math_diags = verify_certificate_math(cert, cert_roots=[empty], repo_root=REPO_ROOT, display_path="mutant-m11.cert.json")
    finally:
        monkeypatch.undo()
    # math path must fail closed (no network, no cache), not pass
    assert math_diags and any(
        d.code in {"asset_missing", "missing_lrat"} or "asset" in d.code for d in math_diags
    ), [d.format() for d in math_diags]


def test_m12_release_asset_hash_mismatch_rejected(tmp_path: Path) -> None:
    """Mutant M-12: a Release asset whose sha256 pin does not match the bytes is rejected."""
    import hashlib
    import subprocess

    from certbounds.assets import resolve_lrat_proof

    lrat = next((REPO_ROOT / "certificates").rglob(
        "383e8578e9c7709f37079e36ef64b97ec6e36a5f1450abd166f85fd866740593.lrat"
    ))
    raw = lrat.read_bytes()
    zst = subprocess.run(["zstd", "-q", "-c", "-3"], input=raw, capture_output=True, check=True).stdout
    url = "https://github.com/Brsanch/certbounds/releases/download/proofs-v1/fixture.lrat.zst"
    wrong_pin = "sha256:" + "f" * 64
    cert = _tiny_release_asset_cert("sha256:" + hashlib.sha256(raw).hexdigest(), url, wrong_pin)
    empty = tmp_path / "no-certs"
    empty.mkdir()

    def fetcher(u: str) -> bytes:
        return zst

    _b, _p, diags = resolve_lrat_proof(
        cert["distance_unsat"]["lrat_sha256"],
        cert["distance_unsat"]["lrat_asset"],
        cert_roots=[empty],
        repo_root=REPO_ROOT,
        display_path="mutant-m12.cert.json",
        fetcher=fetcher,
    )
    assert any(d.code == "asset_sha256_mismatch" for d in diags), [d.format() for d in diags]


def test_m13_class_nonexistence_cnf_hash_mismatch_rejected() -> None:
    """Mutant M-13: a class_nonexistence certificate with a wrong CNF pin is rejected."""
    import json

    from certbounds.lrat import verify_certificate_math

    cert_path = next((REPO_ROOT / "certificates").rglob(
        "2a6d5b9eb9fb725b6b952afbe583e8a8e27fe0f7080b390704a028be2c7d3881.cert.json"
    ))
    cert = json.loads(cert_path.read_text())
    cert["nonexistence_unsat"]["cases"][0]["expected_cnf_sha256"] = "sha256:" + "a" * 64
    diags = verify_certificate_math(
        cert, cert_roots=[REPO_ROOT / "certificates"], repo_root=REPO_ROOT, display_path="mutant-m13.cert.json"
    )
    assert any(d.code == "cnf_sha256_mismatch" for d in diags), [d.format() for d in diags]


def test_m14_class_nonexistence_unimplemented_profile_fail_closed() -> None:
    """Mutant M-14: a schema-listed but unimplemented encoding profile fails closed."""
    from certbounds.lrat import verify_certificate_math
    from conftest import make_class_nonexistence_cert

    cert = make_class_nonexistence_cert("sha256:" + "1" * 64)
    assert cert["nonexistence_unsat"]["encoding_profile"] == "systematic_rref_pivots_v1"
    diags = verify_certificate_math(cert, display_path="mutant-m14.cert.json")
    assert any(d.code == "class_nonexistence_unimplemented" for d in diags), [d.format() for d in diags]


def test_m15_multicase_class_nonexistence_without_pinned_cover_fail_closed() -> None:
    """Mutant M-15: two-case class_nonexistence without a pinned cover CNF fails closed."""
    import copy
    import json

    from certbounds.lrat import verify_certificate_math

    cert_path = next((REPO_ROOT / "certificates").rglob(
        "2a6d5b9eb9fb725b6b952afbe583e8a8e27fe0f7080b390704a028be2c7d3881.cert.json"
    ))
    cert = json.loads(cert_path.read_text())
    case0 = cert["nonexistence_unsat"]["cases"][0]
    case1 = copy.deepcopy(case0)
    case1["case_id"] = "case_1"
    cert["nonexistence_unsat"]["cases"] = [case0, case1]
    cert["nonexistence_unsat"]["cover_tautology_lrat_sha256"] = "sha256:" + "c" * 64
    diags = verify_certificate_math(
        cert, cert_roots=[REPO_ROOT / "certificates"], repo_root=REPO_ROOT, display_path="mutant-m15.cert.json"
    )
    assert any(d.code == "class_nonexistence_cover_unimplemented" for d in diags), [d.format() for d in diags]


# ---------------------------------------------------------------------------
# M-16 (S1-01): nested cells/certificates/ & claims/certificates/ bypass rejected
# ---------------------------------------------------------------------------


def test_m16_nested_cells_and_claims_certificates_bypass_rejected(
    tmp_path: Path, schema_bundle: SchemaBundle
) -> None:
    from certbounds.certify_cli import main as certify_main
    from certbounds.cli import check_file, main as cli_main
    from certbounds.policy import load_venue_hashes
    from conftest import make_stabilizer_and_lrat_cert, write_cert_artifact, write_lrat_artifact
    import shutil
    import yaml

    # Build a minimal temp repo root so neither check_schema_and_policy.py nor ./certify verify-diff
    # touches the real repository or recurses into tests/test_mutants.py.
    tmp_repo = tmp_path / "repo"
    shutil.copytree(REPO_ROOT / "schemas", tmp_repo / "schemas")
    (tmp_repo / "checkers").mkdir(parents=True)
    shutil.copy2(REPO_ROOT / "checkers" / "venue_hashes.txt", tmp_repo / "checkers" / "venue_hashes.txt")
    (tmp_repo / "certificates").mkdir()

    # Create a non-commuting stabilizer_and_lrat certificate hidden inside cells/certificates/sha256/...
    nested_certs = tmp_repo / "cells" / "certificates"
    lrat_id, _ = write_lrat_artifact(nested_certs, b"1 0\n")
    non_comm = make_5qubit_stabilizer()
    non_comm["generators"][0]["x"][2] = 1  # anticommutes!
    bad_cert = make_stabilizer_and_lrat_cert(lrat_id, stabilizer=non_comm)
    bad_cert_id, bad_cert_path = write_cert_artifact(nested_certs, bad_cert)

    cell_yaml = tmp_repo / "cells" / "q=02" / "n=0005" / "k=0001.yaml"
    cell_yaml.parent.mkdir(parents=True, exist_ok=True)
    cell_obj = _make_cell(
        q=2,
        n=5,
        k=1,
        certified={
            "d_lower": {
                "value": 3,
                "trust_level": "L2",
                "verification_id": bad_cert_id,
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Mutant M-16 cell referencing non-commuting cert nested inside cells/certificates.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_lrat",
                    "artifact_id": bad_cert_id,
                    "lrat_sha256": lrat_id,
                },
                "credits": {"verification": [{"name": "Mutant Runner", "role": "system"}]},
                "verified_at": "2026-12-01T14:00:00Z",
            }
        },
    )
    cell_yaml.write_text(yaml.safe_dump(cell_obj), encoding="utf-8")

    venue_hashes = load_venue_hashes(tmp_repo / "checkers" / "venue_hashes.txt")

    # 1. check_file on the nested cert emits unexpected_certificate_location
    cert_diags = check_file(bad_cert_path, repo_root=tmp_repo, bundle=schema_bundle, venue_hashes=venue_hashes)
    assert any(d.code == "unexpected_certificate_location" for d in cert_diags)

    # 2. check_file on cell_yaml with require_certificates=True does NOT resolve cells/certificates/ -> missing_certificate
    cell_diags = check_file(
        cell_yaml,
        repo_root=tmp_repo,
        bundle=schema_bundle,
        venue_hashes=venue_hashes,
        require_certificates=True,
    )
    assert any(d.code == "missing_certificate" for d in cell_diags)

    # 3. Both check_schema_and_policy.py --all and ./certify verify-diff reject the workspace
    assert cli_main(["--all", "--root", str(tmp_repo)]) != 0
    assert certify_main(["--root", str(tmp_repo), "verify-diff"]) != 0
    assert certify_main(["--root", str(tmp_repo), "verify", str(cell_yaml)]) != 0


# ---------------------------------------------------------------------------
# M-17 (S1-03): closed-form formulas, verification_id binding, and L3 gate
# ---------------------------------------------------------------------------


def test_m17_closed_form_bounds_verification_id_and_l3_gate_rejected(
    schema_bundle: SchemaBundle,
) -> None:
    # 1. Bogus quantum_singleton bound value (claiming d_upper=3 when Singleton ceiling for n=11,k=3 is 5)
    bad_singleton_cell = _make_cell(
        q=4,
        n=11,
        k=3,
        certified={"d_upper": _direct_upper(3, code_family="general_quantum", trust_level="L3")},
    )
    diags_s = validate_record_semantics("cell", bad_singleton_cell, "s.yaml", schema_bundle)
    assert any(d.code == "closed_form_bound_mismatch" for d in diags_s)

    # 2. Valid Singleton value passes without --require-certificates, but FAILS CLOSED under require_certificates=True
    ok_singleton_cell = _make_cell(
        q=4,
        n=11,
        k=3,
        certified={"d_upper": _direct_upper(5, code_family="general_quantum", trust_level="L3")},
    )
    assert validate_record_semantics("cell", ok_singleton_cell, "ok.yaml", schema_bundle) == []
    diags_req = validate_record_semantics(
        "cell", ok_singleton_cell, "ok.yaml", schema_bundle, require_certificates=True
    )
    assert any(d.code == "l3_lean_verifier_unimplemented" for d in diags_req)

    # 3. Bogus quantum_hamming bound value (for q=2,n=5,k=1 sphere-packing ceiling is 4, so d_upper=3 fails)
    hamming_bound = _direct_upper(3, code_family="general_quantum", distance_mode="pure", trust_level="L3")
    hamming_bound["certificate"] = {
        "certificate_kind": "closed_form_bound",
        "bound_formula": "quantum_hamming",
        "lean_decl": "QuantumBounds.hamming_bound",
    }
    hamming_bound["verification_id"] = "lean:QuantumBounds.hamming_bound"
    bad_hamming_cell = _make_cell(q=2, n=5, k=1, certified={"d_upper": hamming_bound})
    diags_h = validate_record_semantics("cell", bad_hamming_cell, "h.yaml", schema_bundle)
    assert any(d.code == "closed_form_bound_mismatch" for d in diags_h)

    # 4. Mismatched verification_id != artifact_id or lean_decl
    bad_vid_cell = _make_cell(q=2, n=5, k=1, certified={"d_lower": _direct_lower(3, trust_level="L2")})
    bad_vid_cell["certified"]["d_lower"]["verification_id"] = "sha256:" + "f" * 64
    diags_vid = validate_record_semantics("cell", bad_vid_cell, "vid.yaml", schema_bundle)
    assert any(d.code == "verification_id_mismatch" for d in diags_vid)

    # 5. Lower-only code_construction attempting highest_trust_level == "L3" via upper closed_form_bound
    elevated_claim: dict[str, Any] = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.99999#m17-elevate",
        "source": {"arxiv": "2610.99999", "locator": "Theorem 1", "authors": ["Tester"], "year": 2026},
        "statement": {
            "kind": "code_construction",
            "linked_cells": ["q2-n5-k1"],
            "parameters": {"q": 2, "n": 5, "k": 1, "d_lower": 3},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "assumptions": [],
                "proves": "Lower-bound construction attempting L3 elevation via upper Singleton bound.",
            },
            "summary": "Lower-bound construction attempting L3 elevation.",
        },
        "status": "certified",
        "highest_trust_level": "L3",
        "verifications": [
            {
                "verification_id": "sha256:" + "1" * 64,
                "outcome": "confirmed",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "L2 lower bound proof.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_lrat",
                    "artifact_id": "sha256:" + "1" * 64,
                    "lrat_sha256": "sha256:" + "2" * 64,
                },
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-12-01T14:00:00Z",
            },
            {
                "verification_id": "lean:QuantumBounds.singleton_bound",
                "outcome": "confirmed",
                "trust_level": "L3",
                "scope": {
                    "code_family": "general_quantum",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Vacuous upper Singleton formula attached to lower-only claim.",
                },
                "certificate": {
                    "certificate_kind": "closed_form_bound",
                    "bound_formula": "quantum_singleton",
                    "lean_decl": "QuantumBounds.singleton_bound",
                },
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-12-01T14:00:00Z",
            },
        ],
        "disputes": [],
    }
    assert validate_record_schema(elevated_claim, "claim", "elevate.yaml", schema_bundle)
    sem_elev = validate_record_semantics("claim", elevated_claim, "elevate.yaml", schema_bundle)
    assert any(
        d.code in {"invalid_highest_trust_level", "closed_form_direction_mismatch"} for d in sem_elev
    )


# ---------------------------------------------------------------------------
# M-18 (S1-04 & S3-01): claim propagation, multi-cell classification, two-sided bound, cross-scope inversion
# ---------------------------------------------------------------------------


def test_m18_claim_soundness_and_cross_scope_inversion_rejected(
    schema_bundle: SchemaBundle,
) -> None:
    # 1. Claim propagation_step against uncertified / wrong-rule parent cell fails closed
    parent_cell = _make_cell(q=2, n=5, k=1, certified={"d_lower": _direct_lower(3, trust_level="L2")})
    bad_prop_claim: dict[str, Any] = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.99999#m18-prop",
        "source": {"arxiv": "2610.99999", "locator": "Corollary 1", "authors": ["Tester"], "year": 2026},
        "statement": {
            "kind": "code_construction",
            "linked_cells": ["q2-n6-k1", "q2-n99-k1"],  # also illegally includes extra unrelated cell!
            "parameters": {"q": 2, "n": 6, "k": 1, "d_lower": 4},  # overclaims d_lower=4 from d_lower=3!
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "assumptions": [],
                "proves": "Unsound lengthening propagation overclaiming d_lower=4 from [[5,1,3]]_2.",
            },
            "summary": "Unsound propagated construction claim.",
        },
        "status": "certified",
        "highest_trust_level": "L2",
        "verifications": [
            {
                "verification_id": "prop:lengthen-q2-n5-k1",
                "outcome": "confirmed",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Invalid lengthening step claiming d>=4 from d>=3.",
                },
                "certificate": {
                    "certificate_kind": "propagation_step",
                    "propagation": {"rule": "lengthening", "direction": "lower", "parent_cell_id": "q2-n5-k1"},
                },
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-12-01T14:00:00Z",
            }
        ],
        "disputes": [],
    }
    assert validate_record_schema(bad_prop_claim, "claim", "prop.yaml", schema_bundle)
    diags_p = validate_record_semantics(
        "claim",
        bad_prop_claim,
        "prop.yaml",
        schema_bundle,
        cells={"q2-n5-k1": ("q2-n5-k1.yaml", parent_cell)},
    )
    assert any(d.code == "linked_cells_extra" for d in diags_p)
    assert any(d.code == "invalid_propagation_step" for d in diags_p)

    # 2. Multi-cell family_classification attempting status=="certified" via single-cell L2 class_nonexistence_lrat
    bad_class_claim: dict[str, Any] = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.99999#m18-class",
        "source": {"arxiv": "2610.99999", "locator": "Theorem 2", "authors": ["Tester"], "year": 2026},
        "statement": {
            "kind": "family_classification",
            "linked_cells": ["q3-n2-k0", "q3-n8-k0"],
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "pure",
                "assumptions": [],
                "proves": "Multi-cell classification overclaiming certification from one cell's L2 proof.",
            },
            "summary": "Multi-cell classification overclaim.",
        },
        "status": "certified",
        "highest_trust_level": "L2",
        "verifications": [
            {
                "verification_id": "sha256:" + "3" * 64,
                "outcome": "confirmed",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "pure",
                    "assumptions": [],
                    "proves": "Single-cell UNSAT proof.",
                },
                "certificate": {
                    "certificate_kind": "class_nonexistence_lrat",
                    "artifact_id": "sha256:" + "3" * 64,
                },
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-12-01T14:00:00Z",
            }
        ],
        "disputes": [],
    }
    assert validate_record_schema(bad_class_claim, "claim", "class.yaml", schema_bundle)
    diags_c = validate_record_semantics("claim", bad_class_claim, "class.yaml", schema_bundle)
    assert any(d.code == "multi_cell_classification_requires_l3_or_atomic_claims" for d in diags_c)

    # 3. Two-sided code_distance_bound mixing propagation_step(lower) + stabilizer_and_logical_cap(upper)
    bad_2side_claim: dict[str, Any] = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.99999#m18-2side",
        "source": {"arxiv": "2610.99999", "locator": "Theorem 3", "authors": ["Tester"], "year": 2026},
        "statement": {
            "kind": "code_distance_bound",
            "linked_cells": ["q2-n6-k1"],
            "parameters": {"q": 2, "n": 6, "k": 1, "d_lower": 3, "d_upper": 4},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "assumptions": [],
                "proves": "Two-sided distance bound combining unrelated propagation lower and logical cap upper.",
            },
            "summary": "Unsound two-sided distance bound.",
        },
        "status": "certified",
        "highest_trust_level": "L2",
        "verifications": [
            {
                "verification_id": "prop:lengthen-q2-n5-k1",
                "outcome": "confirmed",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Propagated lower bound.",
                },
                "certificate": {
                    "certificate_kind": "propagation_step",
                    "propagation": {"rule": "lengthening", "direction": "lower", "parent_cell_id": "q2-n5-k1"},
                },
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-12-01T14:00:00Z",
            },
            {
                "verification_id": "sha256:" + "4" * 64,
                "outcome": "upper_bound_verified",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Logical cap on an unrelated code.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_logical_cap",
                    "artifact_id": "sha256:" + "4" * 64,
                },
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-12-01T14:00:00Z",
            },
        ],
        "disputes": [],
    }
    assert validate_record_schema(bad_2side_claim, "claim", "2side.yaml", schema_bundle)
    diags_2s = validate_record_semantics("claim", bad_2side_claim, "2side.yaml", schema_bundle)
    assert any(d.code == "r3_01_paired_artifacts_required" for d in diags_2s)

    # 4. Cross-scope bound inversion between certified.d_upper (additive_stabilizer) and subfamily_bounds lower (css)
    inv_cell = _make_cell(
        q=2,
        n=7,
        k=1,
        certified={"d_upper": _direct_upper(2, code_family="additive_stabilizer", distance_mode="degenerate")},
        subfamily_bounds=[
            {"direction": "lower", "bound": _direct_lower(3, code_family="css", distance_mode="degenerate")}
        ],
    )
    diags_inv = validate_record_semantics("cell", inv_cell, "inv.yaml", schema_bundle)
    assert any(d.code == "subfamily_bound_inversion" for d in diags_inv)


def test_m19_opposite_direction_smuggling_and_claim_codetables_url_rejected(
    schema_bundle: SchemaBundle,
) -> None:
    # 1. code_construction smuggling d_upper must fail schema AND semantics
    smuggled_constr: dict[str, Any] = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.99999#m19-constr-dupper",
        "source": {
            "arxiv": "2610.99999",
            "codetables_url": "https://www.codetables.de/qecc.php?q=2&n=5&k=1",
            "locator": "Theorem 1",
            "authors": ["Tester"],
            "year": 2026,
        },
        "statement": {
            "kind": "code_construction",
            "linked_cells": ["q2-n5-k1"],
            "parameters": {"q": 2, "n": 5, "k": 1, "d_lower": 3, "d_upper": 3},
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "pure",
                "assumptions": [],
                "proves": "Smuggling uncertified d_upper onto code_construction.",
            },
            "summary": "Smuggled d_upper on code_construction.",
        },
        "status": "certified",
        "highest_trust_level": "L2",
        "verifications": [
            {
                "verification_id": "sha256:" + "5" * 64,
                "outcome": "confirmed",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "pure",
                    "assumptions": [],
                    "proves": "Lower bound only.",
                },
                "certificate": {
                    "certificate_kind": "stabilizer_and_lrat",
                    "artifact_id": "sha256:" + "5" * 64,
                    "lrat_sha256": "sha256:" + "6" * 64,
                },
                "credits": {"verification": [{"name": "Checker", "role": "system"}]},
                "verified_at": "2026-12-01T14:00:00Z",
            }
        ],
        "disputes": [],
    }
    assert validate_record_schema(smuggled_constr, "claim", "c.yaml", schema_bundle)
    diags_c = validate_record_semantics("claim", smuggled_constr, "c.yaml", schema_bundle)
    assert any(d.code == "unexpected_d_upper_for_construction" for d in diags_c)
    assert any(d.code == "codetables_url_param_mismatch" for d in diags_c)

    # 2. nonexistence_bound smuggling d_lower must fail schema AND semantics
    smuggled_nonex = copy.deepcopy(smuggled_constr)
    smuggled_nonex["statement"]["kind"] = "nonexistence_bound"
    smuggled_nonex["verifications"][0]["certificate"] = {
        "certificate_kind": "class_nonexistence_lrat",
        "artifact_id": "sha256:" + "5" * 64,
    }
    assert validate_record_schema(smuggled_nonex, "claim", "n.yaml", schema_bundle)
    diags_n = validate_record_semantics("claim", smuggled_nonex, "n.yaml", schema_bundle)
    assert any(d.code == "unexpected_d_lower_for_nonexistence" for d in diags_n)

    # 3. Opposite-direction certificates on one-sided code_distance_bound must fail closed
    opp_upper_bound = copy.deepcopy(smuggled_constr)
    opp_upper_bound["statement"]["kind"] = "code_distance_bound"
    opp_upper_bound["statement"]["parameters"] = {"q": 2, "n": 5, "k": 1, "d_upper": 3}
    opp_upper_bound["source"].pop("codetables_url", None)
    diags_opp_u = validate_record_semantics("claim", opp_upper_bound, "opp_u.yaml", schema_bundle)
    assert any(d.code == "missing_d_lower_for_stabilizer_lrat" for d in diags_opp_u)

    opp_lower_bound = copy.deepcopy(smuggled_nonex)
    opp_lower_bound["statement"]["kind"] = "code_distance_bound"
    opp_lower_bound["statement"]["parameters"] = {"q": 2, "n": 5, "k": 1, "d_lower": 3}
    opp_lower_bound["source"].pop("codetables_url", None)
    diags_opp_l = validate_record_semantics("claim", opp_lower_bound, "opp_l.yaml", schema_bundle)
    assert any(d.code == "missing_d_upper_for_class_nonexistence" for d in diags_opp_l)

    # 4. Parameterized family_classification declaring d_lower + d_upper cannot certify via class_nonexistence_lrat alone
    smuggled_fc = copy.deepcopy(smuggled_nonex)
    smuggled_fc["statement"]["kind"] = "family_classification"
    smuggled_fc["source"].pop("codetables_url", None)
    assert validate_record_schema(smuggled_fc, "claim", "fc.yaml", schema_bundle)
    diags_fc = validate_record_semantics("claim", smuggled_fc, "fc.yaml", schema_bundle)
    assert any(d.code == "missing_lower_verification" for d in diags_fc)



# ---------------------------------------------------------------------------
# M-18: L3 Lean comparator gate (report binding) fails closed
# ---------------------------------------------------------------------------


def _singleton_l3_upper(q: int, n: int, k: int, *, value: int | None = None, **scope_overrides: Any) -> dict[str, Any]:
    from certbounds import lean_l3

    v = (n - k) // 2 + 1 if value is None else value
    decl = lean_l3.cell_decl_name(q, n, k)
    scope = {
        "code_family": "additive_stabilizer",
        "distance_mode": "degenerate",
        "assumptions": [],
        "proves": "Lean Singleton fixture.",
    }
    scope.update(scope_overrides)
    return {
        "value": v,
        "trust_level": "L3",
        "verification_id": f"lean:{decl}",
        "scope": scope,
        "certificate": {
            "certificate_kind": "closed_form_bound",
            "bound_formula": "quantum_singleton",
            "lean_decl": decl,
        },
        "credits": {"verification": [{"name": "fixture", "role": "system"}]},
        "verified_at": "2026-12-02T00:00:00Z",
    }


def _write_l3_report(tmp_path: Path, entries: list[tuple[str, str]], **overrides: Any) -> Path:
    from certbounds import lean_l3

    report: dict[str, Any] = {
        "schema": lean_l3.REPORT_SCHEMA,
        "spec_sha256": lean_l3.SPEC_SHA256,
        "comparator_sha256": lean_l3.COMPARATOR_SHA256,
        "ok": True,
        "errors": [],
        "entries": [{"lean_decl": d, "statement": s, "status": "ok"} for d, s in entries],
    }
    report.update(overrides)
    path = tmp_path / f"l3-report-{len(list(tmp_path.glob('l3-report-*')))}.json"
    path.write_text(json.dumps(report), encoding="utf-8")
    return path


def _l3_codes(cell: dict[str, Any], bundle: SchemaBundle) -> set[str]:
    return {
        d.code
        for d in validate_record_semantics("cell", cell, "l3.yaml", bundle, require_certificates=True)
    }


def test_m18_l3_comparator_report_binding_fails_closed(
    schema_bundle: SchemaBundle, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from certbounds import lean_l3

    good_cell = _make_cell(q=4, n=11, k=3, certified={"d_upper": _singleton_l3_upper(4, 11, 3)})
    decl = lean_l3.cell_decl_name(4, 11, 3)
    stmt = lean_l3.canonical_statement(4, 11, 3, "upper", 5)
    assert stmt == "CertBounds.Spec.UpperBound 2 2 11 3 5"

    # 0. Passing report -> no L3 diagnostics (the only path through the gate)
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_write_l3_report(tmp_path, [(decl, stmt)])))
    assert _l3_codes(good_cell, schema_bundle) == set()

    # 1. No report -> fail closed
    monkeypatch.delenv(lean_l3.REPORT_ENV, raising=False)
    assert "l3_comparator_report_missing" in _l3_codes(good_cell, schema_bundle)

    # 2. Report entry for wrong n / wrong k / wrong d / flipped direction -> not passed
    for bad_stmt in (
        lean_l3.canonical_statement(4, 12, 3, "upper", 5),
        lean_l3.canonical_statement(4, 11, 2, "upper", 5),
        lean_l3.canonical_statement(4, 11, 3, "upper", 4),
        lean_l3.canonical_statement(4, 11, 3, "lower", 5),
    ):
        monkeypatch.setenv(lean_l3.REPORT_ENV, str(_write_l3_report(tmp_path, [(decl, bad_stmt)])))
        assert "l3_comparator_not_passed" in _l3_codes(good_cell, schema_bundle)

    # 3. Renamed theorem in report -> not passed
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_write_l3_report(tmp_path, [(decl + "_renamed", stmt)])))
    assert "l3_comparator_not_passed" in _l3_codes(good_cell, schema_bundle)

    # 4. Report produced against a different spec / comparator, or not ok -> rejected
    for override in (
        {"spec_sha256": "sha256:" + "0" * 64},
        {"comparator_sha256": "sha256:" + "0" * 64},
        {"ok": False},
        {"schema": "other"},
    ):
        monkeypatch.setenv(lean_l3.REPORT_ENV, str(_write_l3_report(tmp_path, [(decl, stmt)], **override)))
        assert "l3_comparator_report_missing" in _l3_codes(good_cell, schema_bundle)

    # 5. Pointers the comparator does not cover fail closed even with a passing report
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_write_l3_report(tmp_path, [(decl, stmt)])))
    unsupported = [
        _singleton_l3_upper(4, 11, 3, code_family="general_quantum"),
        _singleton_l3_upper(4, 11, 3, distance_mode="pure"),
    ]
    for bound in unsupported:
        cell = _make_cell(q=4, n=11, k=3, certified={"d_upper": bound})
        assert "l3_lean_verifier_unimplemented" in _l3_codes(cell, schema_bundle)
    # k = 0 pure-distance Singleton is wired to CertBounds.Pure; it still needs its own
    # passing report entry whose canonical statement is the pure upper bound.
    k0 = _make_cell(q=4, n=10, k=0, certified={"d_upper": _singleton_l3_upper(4, 10, 0, distance_mode="pure")})
    k0_decl = lean_l3.cell_decl_name(4, 10, 0)
    k0_stmt = lean_l3.canonical_statement(4, 10, 0, "upper", 6)
    assert k0_stmt == "CertBounds.Pure.PureUpperBound 2 2 10 6"
    assert "l3_comparator_not_passed" in _l3_codes(k0, schema_bundle)
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_write_l3_report(tmp_path, [(k0_decl, k0_stmt)])))
    assert _l3_codes(k0, schema_bundle) == set()
    # A report entry carrying the degenerate Spec statement does not satisfy a k = 0 cell.
    monkeypatch.setenv(
        lean_l3.REPORT_ENV,
        str(_write_l3_report(tmp_path, [(k0_decl, "CertBounds.Spec.UpperBound 2 2 10 0 6")])),
    )
    assert "l3_comparator_not_passed" in _l3_codes(k0, schema_bundle)
    # k = 0 with degenerate mode stays unsupported.
    k0_deg = _make_cell(q=4, n=10, k=0, certified={"d_upper": _singleton_l3_upper(4, 10, 0)})
    assert "l3_lean_verifier_unimplemented" in _l3_codes(k0_deg, schema_bundle)
    monkeypatch.setenv(lean_l3.REPORT_ENV, str(_write_l3_report(tmp_path, [(decl, stmt)])))
    lean_thm = _singleton_l3_upper(4, 11, 3)
    lean_thm["certificate"] = {
        "certificate_kind": "lean_theorem",
        "lean_decl": decl,
        "lean_commit": "0" * 40,
    }
    cell_thm = _make_cell(q=4, n=11, k=3, certified={"d_upper": lean_thm})
    assert "l3_lean_verifier_unimplemented" in _l3_codes(cell_thm, schema_bundle)


# ---------------------------------------------------------------------------
# M-20 .. M-22: exact LP dual, row identity, and certificate role guards
# ---------------------------------------------------------------------------


def test_m20_tampered_lp_dual_rejected(lp_farkas_certificates, tmp_path: Path) -> None:
    from certbounds.semantics import validate_certificate_semantics
    from conftest import write_cert_artifact

    cert = copy.deepcopy(lp_farkas_certificates[8][1])
    assert verify_certificate_math(cert) == []
    cert["lp_farkas"]["y_eq"][0] = "-1000000000000000000000000000000"
    artifact_id, path = write_cert_artifact(tmp_path / "certificates", cert)
    diags = validate_certificate_semantics(
        cert, str(path), cert_path=path, expected_artifact_id=artifact_id,
    )
    assert any(d.code == "lp_farkas_invalid" for d in diags)
    assert any(d.code == "lp_farkas_invalid" for d in verify_certificate_math(cert))


def test_m21_lp_rows_hash_from_another_length_rejected(lp_farkas_certificates, tmp_path: Path) -> None:
    from certbounds.semantics import validate_certificate_semantics
    from conftest import write_cert_artifact

    cert = copy.deepcopy(lp_farkas_certificates[8][1])
    cert["lp_farkas"]["rows_sha256"] = lp_farkas_certificates[13][1]["lp_farkas"]["rows_sha256"]
    artifact_id, path = write_cert_artifact(tmp_path / "certificates", cert)
    diags = validate_certificate_semantics(
        cert, str(path), cert_path=path, expected_artifact_id=artifact_id,
    )
    assert any(d.code == "lp_rows_hash_mismatch" for d in diags)
    assert any(d.code == "lp_rows_hash_mismatch" for d in verify_certificate_math(cert))


@pytest.mark.parametrize("role", ["cell_lower", "claim_lower", "family_classification"])
def test_m22_lp_lower_bound_and_classification_rejected(
    role: str, lp_farkas_certificates, schema_bundle: SchemaBundle, tmp_path: Path,
) -> None:
    from conftest import write_cert_artifact

    cert_root = tmp_path / "certificates"
    artifact_id, _ = write_cert_artifact(cert_root, lp_farkas_certificates[8][1])
    entry = {
        "value": 4,
        "trust_level": "L2",
        "verification_id": artifact_id,
        "scope": {
            "code_family": "additive_stabilizer", "distance_mode": "pure", "assumptions": [],
            "proves": "An LP upper certificate used in an unsupported role.",
        },
        "certificate": {"certificate_kind": "lp_farkas_exact", "artifact_id": artifact_id},
        "credits": {"verification": [{"name": "Checker", "role": "system"}]},
        "verified_at": "2026-12-02T00:00:00Z",
    }
    if role == "cell_lower":
        record = _make_cell(q=3, n=8, k=0, certified={"d_lower": entry})
        schema_name = "cell"
        expected_code = "lp_bound_direction_mismatch"
    else:
        entry.pop("value")
        entry["outcome"] = "confirmed"
        record = {
            "schema_version": "1.2",
            "record_type": "paper_claim",
            "claim_id": "arxiv:2610.99999#m22-lp-role",
            "source": {"arxiv": "2610.99999", "locator": "Proposition 1", "authors": ["Tester"], "year": 2026},
            "statement": {
                "kind": "code_distance_bound" if role == "claim_lower" else "family_classification",
                "linked_cells": ["q3-n8-k0"],
                "parameters": {"q": 3, "n": 8, "k": 0, "d_lower" if role == "claim_lower" else "d_upper": 4},
                "declared_scope": copy.deepcopy(entry["scope"]),
                "summary": "An LP upper certificate cannot establish this claim.",
            },
            "status": "certified",
            "highest_trust_level": "L2",
            "verifications": [entry],
            "disputes": [],
        }
        schema_name = "claim"
        expected_code = (
            "missing_d_upper_for_class_nonexistence" if role == "claim_lower" else "invalid_highest_trust_level"
        )
    assert validate_record_schema(record, schema_name, "m22.yaml", schema_bundle)
    diags = validate_record_semantics(
        schema_name, record, "m22.yaml", schema_bundle, cert_roots=[cert_root],
        repo_root=tmp_path, require_certificates=True,
    )
    assert any(d.code == expected_code for d in diags), [d.format() for d in diags]


@pytest.mark.parametrize("narrow", ["fq_linear_stabilizer", "fq2_hermitian", "css"])
def test_certified_upper_narrow_scope_rejected_on_additive_cell(
    schema_bundle: SchemaBundle, narrow: str
) -> None:
    """A narrow-family (F_q-linear / Hermitian / CSS) nonexistence bound may not sit in
    top-level certified.d_upper of an additive_stabilizer cell; it belongs in subfamily_bounds."""
    bound = _singleton_l3_upper(4, 11, 3, code_family=narrow)
    cell = _make_cell(q=4, n=11, k=3, certified={"d_upper": bound})
    codes = {
        d.code
        for d in validate_record_semantics("cell", cell, "scope.yaml", schema_bundle, require_certificates=False)
    }
    assert "certified_upper_scope_mismatch" in codes
    ok = _make_cell(q=4, n=11, k=3, certified={"d_upper": _singleton_l3_upper(4, 11, 3)})
    ok_codes = {
        d.code
        for d in validate_record_semantics("cell", ok, "scope.yaml", schema_bundle, require_certificates=False)
    }
    assert "certified_upper_scope_mismatch" not in ok_codes


# ---------------------------------------------------------------------------
# M-23: general LP distance_mode, impure witness, field_spec, and profile-hash guards
# ---------------------------------------------------------------------------


def test_m23_general_lp_distance_mode_field_spec_and_profile_hash_mutants_rejected(
    lp_farkas_certificates, schema_bundle: SchemaBundle, tmp_path: Path,
) -> None:
    from certbounds.lp_bounds import GENERAL_PROFILE, build_general_rows, rows_sha256, verify_farkas
    from certbounds.semantics import validate_certificate_semantics
    from conftest import write_cert_artifact

    # 1.Valid [[6, 2, 3]]_2 general LP dual transplanted onto [[6, 1, 3]]_2 (where impure
    # [[5, 1, 3]]_2 (+) |0> exists with A_1 = 1 > 0) MUST fail both hash and Farkas checks.
    rows_623 = build_general_rows(2, 6, 2, 3)
    ye_623 = [-192, 7, 6, 1]
    yu_623 = [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0]
    assert verify_farkas(rows_623, ye_623, yu_623)[0]

    rows_613 = build_general_rows(2, 6, 1, 3)
    impure_613 = [1, 1, 0, 0, 15, 15, 0]
    assert all(sum(a * x for a, x in zip(r, impure_613)) == b for r, b in zip(rows_613.eq_rows, rows_613.eq_rhs))
    assert all(sum(a * x for a, x in zip(r, impure_613)) <= b for r, b in zip(rows_613.ub_rows, rows_613.ub_rhs))
    assert not verify_farkas(rows_613, ye_623, yu_623)[0]

    transplanted = {
        "cert_schema_version": "1.2",
        "certificate_kind": "lp_farkas_exact",
        "field_spec": default_field_spec(2),
        "parameters": {"q": 2, "n": 6, "k": 1, "distance_mode": "degenerate", "d_target": 3},
        "lp_farkas": {
            "encoding_profile": GENERAL_PROFILE,
            "rows_sha256": rows_sha256(rows_623),
            "y_eq": [str(v) for v in ye_623],
            "y_ub": [str(v) for v in yu_623],
        },
    }
    art_id, path = write_cert_artifact(tmp_path / "c1", transplanted)
    codes_1 = {d.code for d in validate_certificate_semantics(transplanted, str(path), cert_path=path, expected_artifact_id=art_id)}
    assert {"lp_rows_hash_mismatch", "lp_farkas_invalid"} <= codes_1
    assert {"lp_rows_hash_mismatch", "lp_farkas_invalid"} <= {d.code for d in verify_certificate_math(transplanted)}

    # 2. k >= 1 with distance_mode == "pure" rejected by both schema and semantics.
    bad_pure = copy.deepcopy(transplanted)
    bad_pure["parameters"]["k"] = 2
    bad_pure["parameters"]["distance_mode"] = "pure"
    art_id_2, path_2 = write_cert_artifact(tmp_path / "c2", bad_pure)
    assert validate_record_schema(bad_pure, "certificate", str(path_2), schema_bundle)
    assert any(d.code == "lp_parameters_invalid" for d in validate_certificate_semantics(bad_pure, str(path_2), cert_path=path_2, expected_artifact_id=art_id_2))

    # 3. Reducible GF(4) modulus polynomial x^2 + 1 = [1, 0, 1] passes syntactic bounds
    # but MUST be rejected by FiniteField validation in general LP semantics.
    q4_cert = {
        "cert_schema_version": "1.2",
        "certificate_kind": "lp_farkas_exact",
        "field_spec": {"p": 2, "m": 2, "modulus_poly": [1, 0, 1], "element_encoding": "base_p_le"},
        "parameters": {"q": 4, "n": 11, "k": 1, "distance_mode": "degenerate", "d_target": 6},
        "lp_farkas": {
            "encoding_profile": GENERAL_PROFILE,
            "rows_sha256": rows_sha256(build_general_rows(4, 11, 1, 6)),
            "y_eq": [str(v) for v in [-113246208, 27, 33, 10, 6, 3, 1]],
            "y_ub": [str(v) for v in [0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
        },
    }
    art_id_3, path_3 = write_cert_artifact(tmp_path / "c3", q4_cert)
    assert validate_record_schema(q4_cert, "certificate", str(path_3), schema_bundle) == []
    assert any(d.code == "lp_field_spec_invalid" for d in validate_certificate_semantics(q4_cert, str(path_3), cert_path=path_3, expected_artifact_id=art_id_3))
    assert any(d.code == "lp_field_spec_invalid" for d in verify_certificate_math(q4_cert))

    # 4. Cross-profile rows_sha256 transplant (selfdual_v1 -> general_v1 at q=3, n=8, k=0, d_target=5) rejected.
    cross_profile = copy.deepcopy(lp_farkas_certificates[8][1])
    cross_profile["lp_farkas"]["encoding_profile"] = GENERAL_PROFILE
    art_id_4, path_4 = write_cert_artifact(tmp_path / "c4", cross_profile)
    assert any(d.code == "lp_rows_hash_mismatch" for d in validate_certificate_semantics(cross_profile, str(path_4), cert_path=path_4, expected_artifact_id=art_id_4))


def test_mutant_bound_table_cell_registry_discharge_fail_closed(schema_bundle: SchemaBundle) -> None:
    """Mutants for bound_table and cell_registry_discharge: partial discharge, L3 overclaim, and wrong kind fail closed."""
    from certbounds.semantics import cell_discharge_verification_id

    discharged = [
        {
            "cell_id": "q2-n4-k0",
            "direction": "lower",
            "claimed_value": 2,
            "certified_value": 2,
            "trust_level": "L3",
            "cell_verification_id": "lean:CertBounds.Witnesses.q2_n4_k0_d_lower",
        },
        {
            "cell_id": "q2-n5-k1",
            "direction": "lower",
            "claimed_value": 3,
            "certified_value": 3,
            "trust_level": "L2",
            "cell_verification_id": "sha256:" + "a" * 64,
        },
    ]
    vid = cell_discharge_verification_id(discharged)
    cells_map = {
        "q2-n4-k0": (
            "q2-n4-k0",
            {
                "cell_id": "q2-n4-k0",
                "parameters": {"q": 2, "n": 4, "k": 0},
                "certified": {
                    "d_lower": {
                        "value": 2,
                        "trust_level": "L3",
                        "verification_id": "lean:CertBounds.Witnesses.q2_n4_k0_d_lower",
                        "scope": {"code_family": "additive_stabilizer", "distance_mode": "pure", "assumptions": []},
                    }
                },
            },
        ),
        "q2-n5-k1": (
            "q2-n5-k1",
            {
                "cell_id": "q2-n5-k1",
                "parameters": {"q": 2, "n": 5, "k": 1},
                "certified": {
                    "d_lower": {
                        "value": 3,
                        "trust_level": "L2",
                        "verification_id": "sha256:" + "a" * 64,
                        "scope": {
                            "code_family": "additive_stabilizer",
                            "distance_mode": "degenerate",
                            "assumptions": [],
                        },
                    }
                },
            },
        ),
    }

    valid_claim: dict[str, Any] = {
        "schema_version": "1.2",
        "record_type": "paper_claim",
        "claim_id": "arxiv:2610.99999#table-1-lower",
        "source": {"arxiv": "2610.99999", "locator": "Table 1", "authors": ["Tester"], "year": 2026},
        "statement": {
            "kind": "bound_table",
            "linked_cells": ["q2-n4-k0", "q2-n5-k1"],
            "cell_bounds": [
                {
                    "cell_id": "q2-n4-k0",
                    "q": 2,
                    "n": 4,
                    "k": 0,
                    "direction": "lower",
                    "value": 2,
                    "code_family": "additive_stabilizer",
                    "distance_mode": "pure",
                },
                {
                    "cell_id": "q2-n5-k1",
                    "q": 2,
                    "n": 5,
                    "k": 1,
                    "direction": "lower",
                    "value": 3,
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                },
            ],
            "declared_scope": {
                "code_family": "additive_stabilizer",
                "distance_mode": "degenerate",
                "assumptions": [],
                "proves": "Finite grid-slice lower bounds for two cells discharged against cells/.",
            },
            "summary": "Table 1 lower bounds on two cells.",
        },
        "status": "certified",
        "highest_trust_level": "L2",
        "verifications": [
            {
                "verification_id": vid,
                "outcome": "confirmed",
                "trust_level": "L2",
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "degenerate",
                    "assumptions": [],
                    "proves": "Both grid-slice bounds discharged by active certified bounds in cells/.",
                },
                "certificate": {
                    "certificate_kind": "cell_registry_discharge",
                    "discharged_cells": discharged,
                },
                "credits": {"verification": [{"name": "Test Verifier", "role": "system"}]},
                "verified_at": "2026-12-07T00:00:00Z",
            }
        ],
        "disputes": [],
    }
    assert validate_record_schema(valid_claim, "claim", "bt.yaml", schema_bundle) == []
    assert validate_record_semantics("claim", valid_claim, "bt.yaml", schema_bundle, cells=cells_map) == []

    # 1. Partial discharge (omitting second cell from discharged_cells) must fail closed.
    partial = copy.deepcopy(valid_claim)
    partial_dc = [discharged[0]]
    partial["verifications"][0]["certificate"]["discharged_cells"] = partial_dc
    partial["verifications"][0]["verification_id"] = cell_discharge_verification_id(partial_dc)
    diags_p = validate_record_semantics("claim", partial, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "cell_discharge_manifest_mismatch" for d in diags_p)

    # 2. Overclaiming L3 when one discharged cell is L2 must fail both schema and semantics.
    overclaim_l3 = copy.deepcopy(valid_claim)
    overclaim_l3["highest_trust_level"] = "L3"
    overclaim_l3["verifications"][0]["trust_level"] = "L3"
    assert validate_record_schema(overclaim_l3, "claim", "bt.yaml", schema_bundle)
    diags_l3 = validate_record_semantics("claim", overclaim_l3, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "cell_discharge_trust_mismatch" for d in diags_l3)

    # 3. Smuggling cell_registry_discharge onto general_bound_theorem must fail both schema and semantics.
    wrong_kind = copy.deepcopy(valid_claim)
    wrong_kind["statement"]["kind"] = "general_bound_theorem"
    del wrong_kind["statement"]["cell_bounds"]
    assert validate_record_schema(wrong_kind, "claim", "bt.yaml", schema_bundle)
    diags_wk = validate_record_semantics("claim", wrong_kind, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "invalid_cell_registry_discharge_kind" for d in diags_wk)

    # 4. Uncertified or weaker cell bound in cells/ must fail closed.
    weaker_cells = copy.deepcopy(cells_map)
    weaker_cells["q2-n5-k1"][1]["certified"]["d_lower"]["value"] = 2
    diags_w = validate_record_semantics("claim", valid_claim, "bt.yaml", schema_bundle, cells=weaker_cells)
    assert any(d.code == "undischarged_cell_bound" for d in diags_w)

    # 5. Tampered verification_id and tampered discharged_cells binding mismatch.
    bad_vid = copy.deepcopy(valid_claim)
    bad_vid["verifications"][0]["verification_id"] = "cells:" + "f" * 64
    diags_vid = validate_record_semantics("claim", bad_vid, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "verification_id_mismatch" for d in diags_vid)

    tampered_dc = copy.deepcopy(discharged)
    tampered_dc[1]["cell_verification_id"] = "sha256:" + "b" * 64
    bad_bind = copy.deepcopy(valid_claim)
    bad_bind["verifications"][0]["certificate"]["discharged_cells"] = tampered_dc
    bad_bind["verifications"][0]["verification_id"] = cell_discharge_verification_id(tampered_dc)
    diags_bind = validate_record_semantics("claim", bad_bind, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "cell_discharge_binding_mismatch" for d in diags_bind)

    # 6. Assumption-bearing cell bound or wrong code_family / distance_mode variance must fail closed.
    assumed_cells = copy.deepcopy(cells_map)
    assumed_cells["q2-n5-k1"][1]["certified"]["d_lower"]["scope"]["assumptions"] = ["unproved conjecture"]
    diags_assump = validate_record_semantics("claim", valid_claim, "bt.yaml", schema_bundle, cells=assumed_cells)
    assert any(d.code == "undischarged_cell_bound" for d in diags_assump)

    narrow_lower = copy.deepcopy(valid_claim)
    narrow_lower["statement"]["cell_bounds"][1]["code_family"] = "css"
    diags_fam = validate_record_semantics("claim", narrow_lower, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "undischarged_cell_bound" for d in diags_fam)

    pure_lower = copy.deepcopy(valid_claim)
    pure_lower["statement"]["cell_bounds"][1]["distance_mode"] = "pure"
    diags_pm = validate_record_semantics("claim", pure_lower, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "undischarged_cell_bound" for d in diags_pm)

    # 7. Subfamily smuggling on bound_table declared_scope and outcome != confirmed on cell_registry_discharge.
    sub_smuggle = copy.deepcopy(valid_claim)
    sub_smuggle["statement"]["declared_scope"]["subfamily"] = "cyclic_only"
    assert validate_record_schema(sub_smuggle, "claim", "bt.yaml", schema_bundle)
    diags_sub = validate_record_semantics("claim", sub_smuggle, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "bound_table_subfamily_forbidden" for d in diags_sub)

    bad_outcome = copy.deepcopy(valid_claim)
    bad_outcome["status"] = "could-not-reproduce"
    bad_outcome["verifications"][0]["outcome"] = "reproduction_mismatch"
    bad_outcome["disputes"] = [
        {
            "opened_at": "2026-12-07T00:00:00Z",
            "opened_by": {"name": "Tester"},
            "category": "parameter_mismatch",
            "diagnostic_note": "Synthetic dispute attempting reproduction_mismatch on cell_registry_discharge.",
            "status": "open",
        }
    ]
    assert validate_record_schema(bad_outcome, "claim", "bt.yaml", schema_bundle)
    diags_out = validate_record_semantics("claim", bad_outcome, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "invalid_cell_registry_discharge_outcome" for d in diags_out)

    # 8. Contravariant upper distance_mode (k >= 1 pure row under degenerate declared_scope) and duplicate/out-of-order rows.
    bad_upper_mode = copy.deepcopy(valid_claim)
    bad_upper_mode["statement"]["cell_bounds"][1]["direction"] = "upper"
    bad_upper_mode["statement"]["cell_bounds"][1]["distance_mode"] = "pure"
    diags_um = validate_record_semantics("claim", bad_upper_mode, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "scope_distance_mode_incompatible" for d in diags_um)

    dup_bounds = copy.deepcopy(valid_claim)
    dup_bounds["statement"]["cell_bounds"].append(copy.deepcopy(valid_claim["statement"]["cell_bounds"][0]))
    diags_dup = validate_record_semantics("claim", dup_bounds, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "duplicate_cell_bound" for d in diags_dup)

    out_of_order = copy.deepcopy(valid_claim)
    out_of_order["statement"]["linked_cells"] = ["q2-n5-k1", "q2-n4-k0"]
    diags_ord = validate_record_semantics("claim", out_of_order, "bt.yaml", schema_bundle, cells=cells_map)
    assert any(d.code == "linked_cells_mismatch" for d in diags_ord)

    # 9. Cell record attempting to use cell_registry_discharge or cells: verification_id is rejected by cell.schema.json.
    bad_cell = {
        "schema_version": "1.2",
        "record_type": "cell",
        "cell_id": "q2-n4-k0",
        "parameters": {"q": 2, "n": 4, "k": 0},
        "default_family": "additive_stabilizer",
        "certified": {
            "d_lower": {
                "value": 2,
                "trust_level": "L2",
                "verification_id": vid,
                "scope": {
                    "code_family": "additive_stabilizer",
                    "distance_mode": "pure",
                    "assumptions": [],
                    "proves": "Illegal self-referential cell_registry_discharge on a cell record.",
                },
                "certificate": {
                    "certificate_kind": "cell_registry_discharge",
                    "discharged_cells": discharged,
                },
                "credits": {"verification": [{"name": "Tester", "role": "system"}]},
                "verified_at": "2026-12-07T00:00:00Z",
            }
        },
    }
    assert validate_record_schema(bad_cell, "cell", "bad_cell.yaml", schema_bundle)
