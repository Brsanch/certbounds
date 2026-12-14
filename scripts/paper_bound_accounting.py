#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Export one CSV row per indexed paper, claim and bound direction.

Run after the certificate gate. This is a report of registry evidence, not
a standalone verifier. A fixed-code logical cap applies to that witness only.
Use --root for a historical tree. Bare classification links are unscored.
"""
from collections import Counter, defaultdict
import argparse
import csv
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from certbounds.semantics import cell_discharge_verification_id, find_discharging_cell_bound, is_subfamily_of
from certbounds.site.data import load_site_dataset, _source_matches_id


def obligations(claim):
    stmt = claim["statement"]
    if "cell_bounds" in stmt:
        yield from stmt["cell_bounds"]
    elif "parameters" in stmt:
        params = stmt["parameters"]
        for direction in ("lower", "upper"):
            if (value := params.get("d_" + direction)) is not None:
                yield dict(stmt["declared_scope"], cell_id=stmt["linked_cells"][0],
                           direction=direction, value=value)
    else:
        for cid in stmt["linked_cells"]:
            yield dict(stmt["declared_scope"], cell_id=cid, direction="", value="")


def record(paper, claim, row, bound, evidence, manifest=""):
    proof = bound or {}
    return dict(
        paper=paper.paper_key, claim=claim.get("claim_id", ""),
        status=claim.get("status", "citation-only"), kind=claim.get("statement", {}).get("kind", ""),
        locator=row.get("locator") or claim.get("source", {}).get("locator", ""),
        cell=row["cell_id"], direction=row["direction"], target=row["value"],
        family=row["code_family"], mode=row["distance_mode"], subfamily=row.get("subfamily", ""),
        evidence=evidence if proof else ("unresolved" if row["direction"] else "unscored link"),
        checked_value=proof.get("value", row["value"] if proof else ""),
        checked_family=proof.get("scope", {}).get("code_family", ""),
        trust=proof.get("trust_level", ""), certificate=proof.get("certificate", {}).get("certificate_kind", ""),
        verification_id=proof.get("verification_id", ""), cell_registry_discharge=manifest,
    )


def claim_rows(paper, claim, cells):
    manifest = ""
    references = []
    rows = []
    for row in obligations(claim):
        direction = row["direction"]
        if claim["status"] == "certified" and "parameters" in claim["statement"]:
            matches = []
            for v in claim["verifications"]:
                kind = v["certificate"]["certificate_kind"]
                if v["outcome"] not in ("confirmed", "upper_bound_verified") or v["scope"]["assumptions"]:
                    continue
                if kind == "propagation_step":
                    side = v["certificate"]["propagation"]["direction"]
                elif kind in ("stabilizer_and_lrat", "stabilizer_cut_rank"):
                    side = "lower"
                elif kind in ("lp_farkas_exact", "class_nonexistence_lrat", "stabilizer_and_logical_cap",
                              "closed_form_bound"):
                    side = "upper"
                else:
                    raise ValueError(f"unhandled atomic proof kind {kind}")
                if side == direction:
                    matches.append(v)
            if not matches:
                raise ValueError(f"missing {direction} proof for {claim['claim_id']}")
            bound = max(matches, key=lambda v: v["trust_level"])
            evidence = ("witness cap" if bound["certificate"]["certificate_kind"] ==
                        "stabilizer_and_logical_cap" else "direct claim")
        else:
            bound = find_discharging_cell_bound(
                cells[row["cell_id"]].record, direction=direction, claimed_value=row["value"],
                code_family=row["code_family"], distance_mode=row["distance_mode"],
                subfamily=row.get("subfamily"),
            )
            evidence = "cell"
            if bound:
                references.append(dict(cell_id=row["cell_id"], direction=direction,
                                       claimed_value=row["value"], certified_value=bound["value"],
                                       trust_level=bound["trust_level"],
                                       cell_verification_id=bound["verification_id"]))
        rows.append((row, bound, evidence))
    if claim["statement"]["kind"] == "bound_table" and claim["status"] == "certified":
        manifest = cell_discharge_verification_id(references)
        if len(references) != len(rows) or not any(
            v["certificate"]["certificate_kind"] == "cell_registry_discharge"
            and v["certificate"]["discharged_cells"] == references and v["verification_id"] == manifest
            and v["trust_level"] == min(ref["trust_level"] for ref in references)
            for v in claim["verifications"]
        ):
            raise ValueError(f"unbound manifest for {claim['claim_id']}")
    for row, bound, evidence in rows:
        yield record(paper, claim, row, bound, evidence, manifest)


def accounting(dataset):
    for paper in dataset.papers:
        for claim in paper.claims:
            yield from claim_rows(paper, claim, dataset.cells_by_id)
        if paper.entry_kind == "cited":
            # These entries credit a construction without a separate claim record.
            for cid in paper.supported_cells:
                cell = dataset.cells_by_id[cid].record
                for side, bound in cell.get("certified", {}).items():
                    credits = bound.get("credits", {})
                    if any(_source_matches_id(person, paper.kind, paper.identifier)
                           for people in credits.values() for person in people):
                        row = dict(bound["scope"], cell_id=cid, direction=side.removeprefix("d_"),
                                   value=bound["value"])
                        yield record(paper, {}, row, bound, "credited cell")


def compare(rows, baseline):
    """Evaluate the same directional obligations against the earlier evidence."""
    old = {(r["paper"], r["claim"], r["cell"], r["direction"]): r for r in accounting(baseline)}
    for row in rows:
        prior = old.get((row["paper"], row["claim"], row["cell"], row["direction"]))
        if row["kind"] == "family_classification":
            # Early versions only linked a subset of cells without directions.
            previous = baseline.claims_by_id.get(row["claim"])
            if not previous:
                raise ValueError(f"missing prior classification for {row['claim']}")
            declared = previous[1]["statement"]["declared_scope"]["code_family"]
            if not (is_subfamily_of(row["family"], declared) if row["direction"] == "lower"
                    else is_subfamily_of(declared, row["family"])):
                raise ValueError(f"classification scope changed for {row['claim']}")
            cell = baseline.cells_by_id.get(row["cell"])
            prior = find_discharging_cell_bound(
                cell.record if cell else None, direction=row["direction"], claimed_value=row["target"],
                code_family=row["family"], distance_mode=row["mode"], subfamily=row["subfamily"] or None,
            )
            row["previous_status"] = previous[1]["status"]
        else:
            if not prior or any(prior[key] != row[key] for key in ("target", "family", "mode", "subfamily")):
                raise ValueError(f"missing or changed prior obligation for {row['paper']} {row['cell']}")
            row["previous_status"] = prior["status"]
        row["previous_verification_id"] = (prior or {}).get("verification_id", "")


def summarize(rows, by, comparing):
    grouped = defaultdict(list)
    for row in rows:
        grouped[(row["paper"], row["claim"] if by == "claim" else "")].append(row)
    result = []
    for (paper, claim), group in grouped.items():
        claims = {r["claim"]: r["status"] for r in group if r["claim"]}
        data = dict(paper=paper)
        if by == "claim":
            data.update(claim=claim, status=group[0]["status"], kind=group[0]["kind"])
        if comparing:
            data["previous_certified_claims"] = len({
                r["claim"] for r in group if r["claim"] and r["previous_status"] == "certified"
            })
        data.update(certified_claims=sum(s == "certified" for s in claims.values()), claims=len(claims),
                    witness_caps=sum(r["evidence"] == "witness cap" for r in group),
                    discharge_claims=len({r["claim"] for r in group if r["cell_registry_discharge"]}),
                    discharge_rows=sum(bool(r["cell_registry_discharge"]) for r in group))
        for side in ("lower", "upper"):
            items = [r for r in group if r["direction"] == side]
            if comparing:
                data[f"previous_{side}"] = sum(bool(r["previous_verification_id"]) for r in items)
            data[f"covered_{side}"] = sum(bool(r["verification_id"]) for r in items)
            data[side] = len(items)
        data["unscored_links"] = sum(not r["direction"] for r in group)
        result.append(data)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--by", choices=("bound", "claim", "paper"), default="bound")
    parser.add_argument("--compare", type=Path, help="earlier tree with the same indexed claims")
    args = parser.parse_args()
    dataset = load_site_dataset(args.root.resolve())
    rows = list(accounting(dataset))
    totals = Counter(row["paper"] for row in rows)
    for paper in dataset.papers:
        if totals[paper.paper_key] != paper.bound_counts["total"]:
            raise ValueError(f"unaccounted directions for {paper.paper_key}")
    if args.compare:
        compare(rows, load_site_dataset(args.compare.resolve()))
    if args.by != "bound":
        rows = summarize(rows, args.by, bool(args.compare))
    if rows:
        writer = csv.DictWriter(sys.stdout, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
