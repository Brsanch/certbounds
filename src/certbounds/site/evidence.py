"""Index verified evidence for both endpoints, without changing any bounds.

A parent is a proof ID, never a lookup of the current value at that cell.
This matters for purity, earlier (weaker) bounds and auxiliary lengths.
"""
from __future__ import annotations

from collections import defaultdict
import csv
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Iterator

from certbounds.site.data import SiteDataset, has_finite_census, public_text
from certbounds.site.highlights import certificate_profile

# Published data digests in stabilizer-distance-atlas 7e26af4, verify/check.py.
ATLAS = {
    "lower.json": "22cbaca5171d1598830e2bee9136bb6ef572c26fa4f0daca3a3e0bd197b914bb",
    "purity.csv": "58b4b4dd31d12f50430b0d111974dd2a329e3973b8baa0f2dff775fdabafb9b0",
    "witnesses.json": "d25af980e698da735f6c838e190183ea64784c6db9e1cfcea59ba5a10ef07a7b",
}
EXTENDED = "afd40559492c1b3d4ee8b62829463564d8435420517b19c6226b00a9b0dd95e9"
Key = tuple[int, int, int]
Node = dict[str, Any]


def _checked(path: Path, digest: str) -> bytes:
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"Evidence digest mismatch for {path.name}")
    return raw


def _lean_sources(root: Path) -> dict[str, str]:
    """Point directly at the declaration, including replay and witness modules."""
    folder = root / "lean" / "CertBounds"
    sources = {}
    for path in sorted(folder.rglob("*.lean")):
        namespaces = []
        for i, line in enumerate(path.read_text().splitlines(), 1):
            if line.startswith("namespace "):
                namespaces.append(line.split()[1])
            elif line.startswith("end ") and namespaces and line.split()[1] == namespaces[-1]:
                namespaces.pop()
            match = re.match(r"theorem ((?:CertBounds\.\w+\.)?q\d+_n\d+_k\d+_\w+)\b", line)
            if match:
                decl = match[1]
                if not decl.startswith("CertBounds."):
                    decl = ".".join([*namespaces, decl])
                sources[decl] = f"{path.relative_to(root).as_posix()}#L{i}"
    return sources


def _lrat_links(root: Path, artifact: str) -> list[str]:
    proof = json.loads((root / artifact).read_bytes())
    cases = proof.get("nonexistence_unsat", {}).get("cases", [])
    if "distance_unsat" in proof:
        cases = [proof["distance_unsat"]]
    links = []
    for case in cases:
        sha = case["lrat_sha256"].removeprefix("sha256:")
        path = f"certificates/sha256/{sha[:2]}/{sha}.lrat"
        if (root / path).is_file():
            links.append(path)
        else:
            url = case["lrat_asset"]["url"]
            if not url.startswith("https://github.com/Brsanch/certbounds/releases/download/"):
                raise ValueError("Unexpected LRAT source")
            links.append(url)
    return links


def _certificates(root: Path, dataset: SiteDataset, nodes: dict[str, Node]) -> dict[str, dict]:
    lean = _lean_sources(root)
    extra = {}
    for cid, cell in dataset.cells_by_id.items():
        def describe(direction: str, record: dict) -> Node:
            cert = record["certificate"]
            prop = cert.get("propagation", {})
            scope = record["scope"]
            node = dict(
                q=cell.q, n=cell.n, k=cell.k, d=record["value"], side=direction,
                rule=prop.get("rule", cert["certificate_kind"]), tier=record["trust_level"],
                verification=record["verification_id"], certificate=cert,
                family=scope["code_family"], subfamily=scope.get("subfamily"),
                statement=public_text(scope["proves"]),
            )
            if scope["distance_mode"] == "pure" and direction == "lower":
                node["pure"] = record["value"]
            # A certificate's lean_commit can predate its replay export. Use
            # the declaration in the same archive as the verified cell data.
            if "lean_decl" in cert:
                node["lean"] = lean[cert["lean_decl"]]
            if "artifact_id" in cert:
                sha = cert["artifact_id"].removeprefix("sha256:")
                artifact = f"certificates/sha256/{sha[:2]}/{sha}.cert.json"
                if not (root / artifact).is_file():
                    raise ValueError(f"Missing certificate for {cid}")
                node["artifact"] = artifact
                profile = certificate_profile(root, cert)
                if profile and profile.doc_relpath:
                    if not (root / profile.doc_relpath).is_file():
                        raise ValueError(f"Missing proof for {cid}")
                    node.update(proof_doc=profile.doc_relpath, proof_title=profile.title,
                                finite_census=has_finite_census(profile.doc_relpath))
                if cert["certificate_kind"] in {"stabilizer_and_lrat", "class_nonexistence_lrat"}:
                    node["lrat"] = _lrat_links(root, artifact)
            return node

        for side, record in cell.record["certified"].items():
            if side not in ("d_lower", "d_upper") or not record:
                continue
            direction = side[2:]
            node = describe(direction, record)
            prop = node["certificate"].get("propagation", {})
            node["parents"] = [
                f"{prop[p]}/{direction}" for p in ("parent_cell_id", "second_parent_cell_id") if p in prop
            ]
            nodes[f"{cid}/{direction}"] = node

        # Keep these outside the endpoint lookup, even when their values tie.
        extra[cid] = {
            "history": [
                dict(describe(item["direction"], item["bound"]),
                     superseded=item["superseded_at"])
                for item in cell.record.get("history", [])
            ],
            "scoped": [
                describe(item["direction"], item["bound"])
                for item in cell.record.get("subfamily_bounds", [])
            ],
        }
    return extra


def _archive(root: Path, nodes: dict[str, Node], raw: dict[str, str]) -> None:
    folder = root / "tables" / "extended"
    files = json.loads(_checked(folder / "manifest.json", EXTENDED))["files"]
    for name in ("lower_witnesses", "upper_certificates", "propagation_dag"):
        rel = f"data/{name}.jsonl"
        for line in _checked(folder / rel, files[rel]).decode().splitlines():
            item = json.loads(line)
            ref = item["id"]
            node = {key: item[key] for key in ("q", "n", "k")}
            if name == "propagation_dag":
                node.update(side=item["dir"], d=item["value"], rule=item["rule"], parents=item["parents"])
                if item["dir"] == "lower":
                    node["pure"] = item["pure_to"]
            elif name == "upper_certificates":
                # The Farkas dual excludes distance d, hence the ceiling is d - 1.
                node.update(side="upper", d=item["d"] - 1, rule="dual")
            else:
                node.update(side="lower", d=item["d"], rule="matrix", pure=item["d"] if item["pure"] else 1)
            nodes[ref] = node
            # Retain exact rational coefficients beyond JS safe integer range.
            raw[ref] = line


def _upper(key: Key, d: int, earlier: dict[Key, list[str]],
           current: dict[Key, list[str]], nodes: dict[str, Node]) -> str:
    """Mirror the 13 exclusions and 963 consequences in verify/check.py::upper."""
    q, n, k = key
    parents = []
    if key in {(2, 27, 8), (2, 28, 9)} or (q == 3 and n in (21, 23, 24, 25) and k == n - 15):
        rule = "binary" if q == 2 else "ternary"
        parents = earlier[q, n - 1, k + 1][:1]
        expected = 7
    elif key == (2, 39, 32):
        rule, expected = "holes", 2
    elif q in (5, 7) and n == q*q + 2 and k == n - 6:
        rule, expected = "pairing", 3
    elif q == 5 and n == 27 and k in (19, 17, 15, 13):
        rule, expected = "arc", (n - k) // 2
    else:
        if n - k < 4 or (n - k) % 2:
            raise ValueError(f"Invalid shortening at {key}")
        rule, expected = "singleton_shortening", (n - k) // 2
        parents = current[q, n - 1, k + 1][:1]
    if d != expected or any(nodes[p]["d"] >= d for p in parents):
        raise ValueError(f"Invalid upper evidence at {key}")
    ref = f"atlas-{q}-{n}-{k}"
    nodes[ref] = dict(q=q, n=n, k=k, d=d, side="upper", rule=rule, parents=parents)
    return ref


def _lower(root: Path, nodes: dict[str, Node], raw: dict[str, str],
           earlier: dict[Key, list[str]]) -> None:
    folder = root / "tables" / "atlas"
    data = {name: _checked(folder / name, sha) for name, sha in ATLAS.items()}
    witnesses = json.loads(data["witnesses.json"])
    purity = {}
    for row in csv.DictReader(data["purity.csv"].decode().splitlines()):
        q, n, k, d = (int(row[f]) for f in ("q", "n", "k", "distance"))
        ref = row["source"]
        if ref.startswith("cells/"):
            ref = f"q{q}-n{n}-k{k}/lower"
        parent = nodes[ref]
        if (parent["q"], parent["n"], parent["k"], parent["side"]) != (q, n, k, "lower") or min(
            parent.get("pure", 0), parent["d"]
        ) < d:
            raise ValueError(f"Insufficient purity at {ref}")
        purity[q, n, k, d] = ref
    for i, (q, n, k, d, pure, rule, *args) in enumerate(json.loads(data["lower.json"])):
        ref = f"a{i}"
        node = dict(q=q, n=n, k=k, d=d, side="lower", rule=rule, index=i)
        if pure:
            node["pure"] = d
        if rule == "base":
            node["parents"] = earlier[q, n, k][:1]
            if nodes[node["parents"][0]]["d"] != d:
                raise ValueError(f"Incorrect base for {ref}")
        elif rule == "basepure":
            node["parents"] = [purity.pop((q, n, k, d))]
        elif rule == "seed":
            witness = witnesses.pop(args[0])
            # Some constructions derive k and d from the algebraic inputs.
            if any(witness[f] != node[f] for f in ("q", "n", "k", "d") if f in witness):
                raise ValueError(f"Incorrect witness for {ref}")
            node.update(kind=witness["kind"], witness=args[0])
            raw[ref] = json.dumps(witness, separators=(",", ":"))
        else:
            node["parents"] = [f"a{j}" for j in args]
            if any(p not in nodes for p in node["parents"]):
                raise ValueError(f"Missing premise for {ref}")
        nodes[ref] = node
    if purity or witnesses:
        raise ValueError("Unused atlas evidence")


def evidence_feeds(root: Path, dataset: SiteDataset, table: bytes) -> Iterator[tuple[str, bytes]]:
    """Emit self-contained proof graphs per alphabet and lazy raw evidence files."""
    nodes: dict[str, Node] = {}
    raw: dict[str, str] = {}
    extra = _certificates(root, dataset, nodes)
    _archive(root, nodes, raw)
    lookup: dict[tuple[Key, str, int], list[str]] = defaultdict(list)

    def index(ref: str, node: Node) -> None:
        key = node["q"], node["n"], node["k"]
        lookup[key, node["side"], node["d"]].append(ref)

    for ref, node in nodes.items():
        index(ref, node)

    intervals = {}
    lower, upper = {}, {}
    for line in table.splitlines()[1:]:
        q, n, k, _, b, c, d, e = map(int, line.split(b","))
        key = q, n, k
        intervals[key] = d, e
        for side, value, base, rule, sources in (
            ("lower", c, 1, "trivial", lower),
            ("upper", b, (n-k)//2 + 1, "singleton", upper),
        ):
            refs = lookup[key, side, value]
            if not refs and value == base:
                ref = f"{rule}-{q}-{n}-{k}"
                nodes[ref] = dict(q=q, n=n, k=k, d=value, side=side, rule=rule)
                refs.append(ref)
            if not refs:
                raise ValueError(f"No earlier proof for {key} {side} {value}")
            sources[key] = refs.copy()
    _lower(root, nodes, raw, lower)
    for ref, node in nodes.items():
        if "index" in node and node["rule"] not in ("base", "basepure"):
            index(ref, node)

    current = {}
    cells = defaultdict(dict)
    for key, (d, e) in sorted(intervals.items()):
        q, n, k = key
        lo = lookup[key, "lower", d]
        hi = upper[key]
        if e != nodes[hi[0]]["d"]:
            hi = [_upper(key, e, upper, current, nodes)]
        current[key] = hi
        if not lo or any(nodes[p]["d"] != d for p in lo):
            raise ValueError(f"No matching lower evidence at {key}")
        previous = [p for p in lower[key] + upper[key] if p not in lo + hi]
        cid = f"q{q}-n{n}-k{k}"
        # An older L2/L3 bound may be weaker even than the previous table.
        if cid in dataset.cells_by_id:
            for ref in (cid + "/lower", cid + "/upper"):
                if ref in nodes and ref not in lo + hi + previous:
                    previous.append(ref)
        cells[q][f"{n}-{k}"] = {"lower": lo, "upper": hi, "previous": previous,
                               "record": cid in dataset.cells_by_id, **extra.get(cid, {})}

    for q, rows in cells.items():
        graph = {}
        pending = [
            ref for row in rows.values()
            for side in ("lower", "upper", "previous") for ref in row[side]
        ]
        while pending:
            ref = pending.pop()
            if ref not in graph:
                graph[ref] = nodes[ref]
                pending.extend(nodes[ref].get("parents", []))
        for prefix, payload in (
            ("q", {"cells": rows, "nodes": graph}),
            ("inputs-q", {ref: raw[ref] for ref in graph if ref in raw}),
        ):
            yield f"api/evidence/{prefix}{q}.json", json.dumps(
                payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False
            ).encode()
