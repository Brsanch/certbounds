#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay the explicit lower witnesses for the December literature inventory."""

from hashlib import sha256
import json
import re
from pathlib import Path
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "src"), str(ROOT)]

from certbounds.stabilizer import FiniteField, default_field_spec, rref_fp
from certbounds.cut_rank import KIND, verify_cut_rank
from certbounds.propagation_backfill import (
    apply_derived_lower_bounds, cell_path, compute_derived_lower_bounds, supersede_lower_entry,
)
from certbounds.schemas import default_schemas_dir, load_schema_bundle, validate_record_schema
from certbounds.semantics import jcs_sha256
from scripts.certify_cut_ranks import certificate
from scripts.sync_literature_claims import sync_literature_claims

STAMP = "2026-12-14T03:00:00Z"
EVIDENCE = ROOT / "evidence/literature-matrices"
INPUTS = (
    ("rows.txt", "5c4a3f3032082bb40bfbc6fc11cc04521a2e8380b4187ffa9de03bea2c4e6eb5"),
    ("additional.txt", "eee79632c6e50c688cc182acf8532b61a01f6d60c45b63825645944dcfaf5d8c"),
    ("subcodes.txt", "231465e47e9aed61893dbd3463858d932b7c60ab8594be689befd954c8c629c1"),
)
HERMITIAN = "f904747735cf7e085bd24865ee4eb1c9dc3efe30db5a7df0c8f35c90c5165d5d"
PARENT = "0a395865041acb54971ec5284eae1d8672025d70a1c11152ab79230ede6f0956"


def artifact(key):
    return ROOT / "certificates" / "sha256" / key[:2] / f"{key}.cert.json"


def bell_extension():
    """Couple two logical qubits of the length-17 stabilizer to one ququart."""
    parent = json.loads(artifact(PARENT).read_bytes())
    if jcs_sha256(parent) != "sha256:" + PARENT:
        raise ValueError("Parent digest mismatch")
    rows = parent["stabilizer"]["generators"]
    # Trace-dual bases (1, w) and (1+w, 1) give two standard binary pairs.
    mask = sum(3 << (4*i) for i in range(17))

    def dual(v):
        return ((v & mask) << 2) | ((v >> 2) & mask)

    pivots = {}
    for row in rows:
        v = dual(sum((x + 4*(z >> 1) + 8*((z ^ (z >> 1)) & 1)) << (4*i)
                     for i, (x, z) in enumerate(zip(row["x"], row["z"], strict=True))))
        for i in sorted(pivots):
            if v >> i & 1:
                v ^= pivots[i]
        if not v:
            raise ValueError("Dependent stabilizers")
        pivots[(v & -v).bit_length() - 1] = v

    kernel = []
    for j in range(68):
        if j not in pivots:
            v = 1 << j
            for i in sorted(pivots, reverse=True):
                v |= ((pivots[i] & v).bit_count() & 1) << i
            kernel.append(v)

    def pair(u, v):
        return (dual(u) & v).bit_count() & 1

    extended = [dict(x=r["x"] + [0], z=r["z"] + [0]) for r in rows]
    for j in range(2):
        u, v = next((u, v) for u in kernel for v in kernel if pair(u, v))
        kernel = [w ^ (u * pair(w, v)) ^ (v * pair(w, u)) for w in kernel]
        for w, bit in ((u, j), (v, j+2)):
            w |= 1 << (68+bit)
            x = [(w >> (4*i)) & 3 for i in range(18)]
            z = [(w >> (4*i+2)) & 3 for i in range(18)]
            extended.append(dict(x=x, z=[(3*(b & 1)) ^ (b >> 1) for b in z]))
    return certificate(4, 18, 4, 7, dict(linearity="fp_additive", generators=extended))


def hermitian_shortening():
    """Shorten a systematic self-dual length-10 parent on its first pivot."""
    key = "7ce5e88707ce61c8f2d0de13025f60355aee5fa4e3b377e775d7e61a3247388e"
    parent = json.loads(artifact(key).read_bytes())
    if jcs_sha256(parent) != "sha256:" + key:
        raise ValueError("Hermitian parent digest mismatch")
    g = parent["stabilizer"]["hermitian_fq2_generators"]
    if [row[0] for row in g] != [1, 0, 0, 0, 0]:
        raise ValueError("First coordinate must be a pivot")
    return certificate(4, 9, 1, 5, dict(
        linearity="fq2_hermitian", hermitian_fq2_generators=[r[1:] for r in g[1:]],
    ))


def artin_schreier_15():
    """Independent GF(9) evaluation on y³ − y = x², using the registry basis."""
    field = FiniteField.from_field_spec(default_field_spec(9))
    points = [(x, y) for x in range(9) for y in range(9)
              if field.sub(field.pow(y, 3), y) == field.mul(x, x)]
    abscissae = sorted({x for x, _ in points})
    columns = []
    for x, y in points:
        derivative = 1
        for a in abscissae:
            if x != a:
                derivative = field.mul(derivative, field.sub(x, a))
        # The selected multiplier has norm equal to the reciprocal derivative.
        v = next(b for b in range(1, 9) if field.mul(field.pow(b, 4), derivative) == 1)
        columns.append((v, field.mul(v, x), field.mul(v, y)))
    return certificate(3, 15, 9, 3, dict(
        linearity="fq2_hermitian", hermitian_fq2_generators=[list(r) for r in zip(*columns)],
    ))


def retain_hermitian_rows():
    """Retain earlier GF(9) proofs alongside the broader Lean statements."""
    for n, k, d in [(6, 2, 3), (5, 3, 2), (10, 4, 4), (9, 5, 3), (8, 6, 2), (10, 8, 2)]:
        path = cell_path(ROOT, 3, n, k)
        cell = yaml.safe_load(path.read_bytes())
        def matches(item):
            bound = item["bound"]
            scope = bound["scope"]
            return (item["direction"] == "lower" and bound["value"] == d
                    and bound["trust_level"] in ("L2", "L3") and not scope["assumptions"]
                    and scope["code_family"] == "fq2_hermitian" and scope["distance_mode"] == "pure")
        primary = cell["certified"]["d_lower"]
        if matches({"direction": "lower", "bound": primary}) or any(
                matches(item) for item in cell.get("subfamily_bounds", [])):
            continue
        prior = [item["bound"] for item in cell.get("history", []) if matches(item)]
        if len(prior) != 1 or "subfamily_bounds" in cell or primary["value"] < d:
            raise ValueError(f"Inspect Hermitian scope at {path}")
        extra = {"subfamily_bounds": [{"direction": "lower", "bound": prior[0]}]}
        path.write_text(path.read_text().rstrip() + "\n" +
                        yaml.safe_dump(extra, sort_keys=False, width=100, allow_unicode=True))


def mds_hermitian():
    """Theorem 4 and §6, k = 5, of arxiv:1907.04391v5."""
    # Extended evaluation of 1 and X over GF(4), including the leading coefficient.
    yield certificate(2, 5, 1, 3, dict(
        linearity="fq2_hermitian",
        hermitian_fq2_generators=[[1, 1, 1, 1, 0], [0, 1, 2, 3, 1]],
    )), "arxiv:1907.04391v5"
    for q, exponent, start in ((3, 3, 0), (4, 12, 2)):
        # The first two ququart rows already have active Hermitian proofs.
        field = FiniteField.from_field_spec(default_field_spec(q*q))
        epsilon = next(x for x in range(q*q) if field.pow(x, 2 if q == 3 else 4) == field.add(x, 1))
        seed = [field.pow(epsilon, e) for e in (2, exponent, exponent, 2, 0)]
        norm = 0
        for a in seed:
            norm = field.add(norm, field.pow(a, q+1))
        lam = next(x for x in range(1, q*q) if field.add(norm, field.pow(x, q+1)) == 0)
        rows = [[lam if i == j else 0 for j in range(5)] + seed[-i:] + seed[:-i]
                for i in range(5)]
        # On systematic sites the zero constraints simply remove the same rows.
        for r in range(start, 5):
            yield certificate(q, 10-r, r, 6-r, dict(
                linearity="fq2_hermitian",
                hermitian_fq2_generators=[row[r:] for row in rows[r:]],
            )), f"the circulant in arxiv:1907.04391v5, Section 6, shortened on {r} sites"


def supplemental_hermitian():
    retain_hermitian_rows()
    count = install([(artin_schreier_15(), "independent GF(9) evaluation on y³ − y = x²")],
                    verified_at="2026-12-14T05:41:00Z")
    return count + install(mds_hermitian(), verified_at="2026-12-14T05:54:41Z")


def double_circulant(first):
    """GF(9) rows and their multiples by i, encoded as a+3b for a+bi."""
    m = len(first)
    rows = []
    for j in range(m):
        unit = [int(i == j) for i in range(m)]
        v = [int(first[(i-j) % m]) for i in range(m)]
        a, b = [t % 3 for t in v], [t // 3 for t in v]
        rows.append(unit + a + [0]*m + b)
        rows.append([0]*m + [(-t) % 3 for t in b] + unit + a)
    return rows


def graph(n, entry):
    return [[int(i == j) for j in range(n)] + [entry(i, j) for j in range(n)] for i in range(n)]


def paley(i, j):
    if i == j:
        return 0
    return 1 if 29 in (i, j) or pow(j-i, 14, 29) == 1 else 2


def project_state(rows):
    """Keep X_1 = 0 and erase the first site."""
    n = len(rows)
    reduced, pivots = rref_fp(rows, 3)
    if len(pivots) != n or pivots[0] != 0:
        raise ValueError("Missing projection pivot")
    return [r[1:n] + r[n+1:] for r in reduced[1:]]


def states():
    yield 28, 11, double_circulant("27163545061123"), "Double circulant over GF(9)"
    for first in ("0022021210020020012120220", "00221220200100010020221220"):
        n = len(first)
        yield n, 10, graph(n, lambda i, j: int(first[(j-i) % n])), "Symmetric ternary circulant"
    yield 30, 12, graph(30, paley), "Bordered quadratic character matrix modulo 29"


def state_certificates():
    """Independent codes meeting the six outstanding length-25 to 30 state bounds."""
    for n, d, rows, label in states():
        cases = [(n, d, rows, label)]
        if n in (28, 30):
            cases.append((n-1, d-1, project_state(rows), f"One-site projection of q3-n{n}-k0"))
        for length, distance, words, source in cases:
            generators = [dict(x=r[:length], z=r[length:]) for r in words]
            yield certificate(3, length, 0, distance,
                              dict(linearity="fq_linear", generators=generators)), source


def matrices(batch):
    filename, expected = INPUTS[batch]
    raw = (EVIDENCE / filename).read_bytes()
    if sha256(raw).hexdigest() != expected:
        raise ValueError("Literature row digest mismatch")
    lines = iter(raw.decode("ascii").splitlines())
    for header in lines:
        q, n, k, d, mode, source = header.split()
        # The pinned input has three unversioned labels. Supply the editions
        # used for transcription without changing the audited matrix file.
        source = {
            "arxiv:2405.15057": "arxiv:2405.15057v2",
            "arxiv:1906.04964": "arxiv:1906.04964v1",
        }.get(source, source)
        q, n, k, d = map(int, (q, n, k, d))
        rows = [list(map(int, next(lines))) for _ in range(n-k)]
        tableau = dict(linearity="fq_linear", generators=[dict(x=r[:n], z=r[n:]) for r in rows])
        cert = certificate(q, n, k, d, tableau)
        cert["parameters"]["distance_mode"] = mode
        yield cert, source
    if batch == 0:
        yield bell_extension(), "Bell extension of q4-n17-k5"
        yield hermitian_shortening(), "Hermitian shortening of q4-n10-k0"
    elif batch == 1:
        yield from state_certificates()
    else:
        source_data = (EVIDENCE / "hermitian.json").read_bytes()
        if sha256(source_data).hexdigest() != HERMITIAN:
            raise ValueError("Hermitian row digest mismatch")
        for row in json.loads(source_data):
            stab = dict(linearity="fq2_hermitian", hermitian_fq2_generators=row["generators"])
            yield certificate(4, row["n"], row["k"], row["d"], stab), "doi:10.5281/zenodo.24624905"


def shorten(rows, n, t):
    """Take the kernel at the first t coordinates before puncturing."""
    front = list(range(t)) + list(range(n, n+t))
    keep = [j for j in range(2*n) if j not in front]
    reduced, pivots = rref_fp([[r[j] for j in front + keep] for r in rows], 3)
    if list(pivots[:2*t]) != list(range(2*t)):
        raise ValueError("Shortening requires full projection")
    return [r[2*t:] for r in reduced[2*t:]]


def subcode(rows, n):
    """Adjoin the first independent vector of a symplectic kernel basis."""
    check = [r[n:] + [(-x) % 3 for x in r[:n]] for r in rows]
    reduced, pivots = rref_fp(check, 3)
    for j in range(2*n):
        if j in pivots:
            continue
        w = [int(i == j) for i in range(2*n)]
        for i, r in zip(pivots, reduced, strict=True):
            w[i] = (-r[j]) % 3
        if len(rref_fp(rows + [w], 3)[1]) == len(rows) + 1:
            return rows + [w]
    raise ValueError("No logical generator")


def derived_witnesses():
    """Check matrices directly where earlier propagation paths constrain the graph."""
    parents = {}
    for batch in (0, 1):
        for cert, _ in matrices(batch):
            p = cert["parameters"]
            if p["q"] == 3:
                parents[p["n"], p["k"]] = cert
    for n, k, t in [(20, 2, 0), (22, 6, 1), (26, 6, 1), (28, 0, 2), (29, 0, 2),
                    *((m, 0, 1) for m in range(25, 31))]:
        parent = parents[n, k]
        d = parent["parameters"]["d_target"]
        rows = [r["x"] + r["z"] for r in parent["stabilizer"]["generators"]]
        words = shorten(rows, n, t) if t else subcode(rows, n)
        out = n-t
        generators = [dict(x=r[:out], z=r[out:]) for r in words]
        label = f"{t}-site shortening" if t else "Subcode"
        yield certificate(3, out, k+t if t else k-1, d-t,
                          dict(linearity="fq_linear", generators=generators)), f"{label} of q3-n{n}-k{k}"


def entry_for(cert, source, *, verified_at=STAMP):
    p = cert["parameters"]
    q, n, k, d = (p[key] for key in ("q", "n", "k", "d_target"))
    digest = jcs_sha256(cert)
    family = {"fq_linear": "fq_linear_stabilizer", "fp_additive": "additive_stabilizer",
              "fq2_hermitian": "fq2_hermitian"}[cert["stabilizer"]["linearity"]]
    credits = {"verification": [{"name": "Codex", "role": "agent"}]}
    if source.startswith("codetables_url:"):
        label = "Explicit tableau in evidence/literature-matrices/rows.txt"
    elif source in {"doi:10.5281/zenodo.23303035", "doi:10.5281/zenodo.23481970"}:
        label = f"Binary tableau from {source}"
        credits["construction"] = [{"name": "Michel de Messieres", "doi": source[4:],
                                    "source_ref": f"codes/code_{n}_{k}_{d}.txt"}]
    elif source == "doi:10.5281/zenodo.24624905":
        direct = family == "fq2_hermitian"
        filename = f"certificates/QECC_q4_n{n}_k{k if direct else k+1}_d{d}.json"
        label = ("Hermitian matrix" if direct else "Pure subcode of the Hermitian matrix") + f" from {source}"
        credits["construction"] = [{"name": "Katsutoshi Hashimoto", "doi": source[4:],
                                    "source_ref": filename if direct else "Parent from " + filename}]
    elif source.startswith("arxiv:"):
        match = re.fullmatch(r"(arxiv:.+?)(v[1-9][0-9]*)", source)
        if not match:
            raise ValueError(f"Expected a versioned input matrix reference: {source}")
        identifier, version = match.groups()
        label = f"Stabilizer witness from {identifier} (version {version})"
    else:
        label = f"Stabilizer witness from {source}"
    statement = ("Full syndrome rank" if p["distance_mode"] == "pure" else
                 "Equality of the shortened normalizer and stabilizer")
    return {
        "value": d, "trust_level": "L2", "verification_id": digest,
        "scope": {
            "code_family": family,
            "distance_mode": p["distance_mode"], "assumptions": [],
            "proves": f"{label}. {statement} on each set of {d-1} sites proves d ≥ {d} for [[{n}, {k}]]_{q}.",
        },
        "certificate": {"certificate_kind": KIND, "artifact_id": digest},
        "credits": credits, "verified_at": verified_at,
    }


def install(witnesses, *, linear_subcodes=False, verified_at=STAMP):
    schemas = load_schema_bundle(default_schemas_dir())
    updates = []
    for cert, source in witnesses:
        p = cert["parameters"]
        q, n, k = (p[key] for key in ("q", "n", "k"))
        path = cell_path(ROOT, q, n, k)
        errors = validate_record_schema(cert, "certificate", str(path), schemas)
        if not errors:
            errors = verify_cut_rank(cert, str(path))
        if errors:
            raise ValueError([e.format() for e in errors])
        entry = entry_for(cert, source, verified_at=verified_at)
        cell = yaml.safe_load(path.read_bytes())
        old = cell["certified"]["d_lower"]
        if entry["value"] > cell["certified"]["d_upper"]["value"]:
            raise ValueError(f"Upper conflict at {path}")
        if any(b.get("verification_id") == entry["verification_id"] for b in
               [old, *(x["bound"] for x in cell.get("subfamily_bounds", [])),
                *(x["bound"] for x in cell.get("history", []) if x["direction"] == "lower")]):
            if json.loads(artifact(entry["verification_id"].split(":")[1]).read_bytes()) != cert:
                raise ValueError(f"Existing certificate mismatch at {path}")
            continue
        # A pure linear subcode strengthens both the family and the
        # purity of a tied ordinary additive propagation step.
        primary = entry["value"] > old["value"] or (
            linear_subcodes and entry["value"] == old["value"]
            and old["trust_level"] == "L2" and old["certificate"]["certificate_kind"] == "propagation_step"
            and old["scope"]["code_family"] == "additive_stabilizer"
            and old["scope"]["distance_mode"] == "degenerate"
            and entry["scope"]["code_family"] == "fq_linear_stabilizer"
            and entry["scope"]["distance_mode"] == "pure"
        )
        if primary:
            cell["certified"]["d_lower"] = entry
        else:
            prior = cell.get("subfamily_bounds", [])
            if (entry["scope"]["distance_mode"] != "pure" or any(
                    x["direction"] == "lower" and
                    x["bound"]["scope"]["code_family"] == entry["scope"]["code_family"]
                    for x in prior)):
                raise ValueError(f"Inspect existing scope at {path}")
            cell["subfamily_bounds"] = prior + [dict(direction="lower", bound=entry)]
        errors = validate_record_schema(cell, "cell", str(path), schemas)
        if errors:
            raise ValueError([e.format() for e in errors])
        print(f"Checked {cell['cell_id']} d ≥ {entry['value']} primary={primary}", flush=True)
        updates.append((path, entry, cert, primary))
    for path, entry, cert, primary in updates:
        dest = artifact(entry["verification_id"].split(":")[1])
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists():
            dest.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        elif json.loads(dest.read_bytes()) != cert:
            raise ValueError(f"Artifact mismatch at {dest}")
        if primary:
            supersede_lower_entry(path, entry, verified_at)
        else:
            text = path.read_text()
            old = yaml.safe_load(text)
            extra = [dict(direction="lower", bound=entry)]
            addition = extra if "subfamily_bounds" in old else {"subfamily_bounds": extra}
            updated = text.rstrip() + "\n" + yaml.safe_dump(
                addition, sort_keys=False, width=100, allow_unicode=True)
            if yaml.safe_load(updated) != {**old, "subfamily_bounds": old.get("subfamily_bounds", []) + extra}:
                raise ValueError(f"Inspect subfamily layout at {path}")
            path.write_text(updated)
    return len(updates)


def close_registry():
    """Propagate across alphabets, keeping pure proofs where linearity wins a tie."""
    steps = compute_derived_lower_bounds(ROOT)
    retain = {}
    for step in steps:
        path = cell_path(ROOT, step.q, step.n, step.k)
        cell = yaml.safe_load(path.read_bytes())
        prior = cell["certified"]["d_lower"]
        if step.mode == "degenerate" and prior["scope"]["distance_mode"] == "pure":
            if "subfamily_bounds" in cell or prior["certificate"]["certificate_kind"] != KIND:
                raise ValueError(f"Inspect the existing purity proof at {path}")
            retain[path] = {"subfamily_bounds": [{"direction": "lower", "bound": prior}]}
    apply_derived_lower_bounds(ROOT, steps, verified_at=STAMP)
    for path, extra in retain.items():
        path.write_text(path.read_text().rstrip() + "\n" +
                        yaml.safe_dump(extra, sort_keys=False, width=100, allow_unicode=True))
    return len(steps)


if __name__ == "__main__":
    # Replay the imports in order to preserve intermediate proofs and dates.
    for batch in range(len(INPUTS)):
        count = install(matrices(batch), linear_subcodes=INPUTS[batch][0] == "subcodes.txt")
        print(f"Installed {count} direct certificates")
        if count and batch < 2:
            steps = compute_derived_lower_bounds(ROOT)
            apply_derived_lower_bounds(ROOT, steps, verified_at=STAMP)
            print(f"Installed {len(steps)} derived certificates")
    # These direct ternary witnesses remove the need for reversed history edges.
    install(derived_witnesses())
    supplemental_hermitian()
    steps = compute_derived_lower_bounds(ROOT, rules=["lengthening"], q_values=[3])
    apply_derived_lower_bounds(ROOT, steps, verified_at=STAMP)
    print(f"Closed {close_registry()} additional implications")
    sync = sync_literature_claims(ROOT)
    print(f"Synchronized {len(sync['changed_files'])} legacy claims")
