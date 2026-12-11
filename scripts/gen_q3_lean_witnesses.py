#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate Lean L3 dual syndrome-minor witnesses for all d >= 2 q = 3 seed cells.

Reads committed `stabilizer_and_lrat` cells under `cells/q=03/**` and their
stabilizer JSON artifacts under `certificates/sha256/**` (read-only), computes
canonical F_3 RREF stabilizer bases and packed 2-bit-per-trit natural-number
left-inverse syndrome certificates for every (d - 1)-subset of qudits in Mathlib
`List.sublistsLen` order, self-checks every certificate against an exact Python
mirror of `QutritSyndromeWitness.lean`, and writes:
* `lean/CertBounds/Witnesses/Q3N15K0Checks0.lean` .. `Q3N15K0Checks6.lean`
* `lean/CertBounds/Witnesses/Q3Seeds.lean`
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import time
from typing import Sequence

import yaml

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = str(REPO_ROOT / "src")
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)

from certbounds.stabilizer import rref_fp, validate_stabilizer_tableau  # noqa: E402


def lean_sublists_len(t: int, xs: list[int]) -> list[list[int]]:
    """Exact mirror of Mathlib `List.sublistsLen t xs`."""
    if t == 0:
        return [[]]
    if not xs:
        return []
    a, rest = xs[0], xs[1:]
    return lean_sublists_len(t, rest) + [[a] + s for s in lean_sublists_len(t - 1, rest)]


def resolve_cert_json(artifact_id: str) -> Path:
    _, hex_digest = artifact_id.split(":", 1)
    path = REPO_ROOT / "certificates" / "sha256" / hex_digest[:2] / f"{hex_digest}.cert.json"
    if not path.is_file():
        raise FileNotFoundError(f"Missing certificate artifact: {path}")
    return path


def invert_square_f3(mat: Sequence[Sequence[int]]) -> list[list[int]]:
    """Invert an s x s matrix over F_3 via Gauss-Jordan elimination."""
    s = len(mat)
    aug = [[mat[i][j] % 3 for j in range(s)] + [1 if i == j else 0 for j in range(s)] for i in range(s)]
    for col in range(s):
        piv = None
        for row in range(col, s):
            if aug[row][col] != 0:
                piv = row
                break
        if piv is None:
            raise ValueError("Singular square submatrix over F_3")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_val = 1 if aug[col][col] == 1 else 2
        if inv_val != 1:
            aug[col] = [(v * inv_val) % 3 for v in aug[col]]
        for row in range(s):
            if row != col and aug[row][col] != 0:
                fac = aug[row][col]
                aug[row] = [(aug[row][j] - fac * aug[col][j]) % 3 for j in range(2 * s)]
    return [row[s:] for row in aug]


def compute_left_inverse_f3(g_q: Sequence[Sequence[int]]) -> list[list[int]]:
    """Given r x s matrix G_Q over F_3 of full column rank s, return s x r matrix L with L * G_Q = I_s."""
    r = len(g_q)
    s = len(g_q[0])
    g_qt = [[g_q[row][col] for row in range(r)] for col in range(s)]
    _, piv_rows = rref_fp(g_qt, 3, num_cols=r)
    if len(piv_rows) != s:
        raise ValueError(f"Expected rank {s}, got {len(piv_rows)}")
    sub = [[g_q[row][col] for col in range(s)] for row in piv_rows]
    sub_inv = invert_square_f3(sub)
    left_inv = [[0] * r for _ in range(s)]
    for i in range(s):
        for idx, row in enumerate(piv_rows):
            left_inv[i][row] = sub_inv[i][idx]
    return left_inv


def encode_row_strings(g_rref: Sequence[Sequence[int]], n: int) -> list[str]:
    """Encode r x (2n) F_3 matrix into r strings of length n with char chr(48 + x_i + 3*z_i)."""
    out: list[str] = []
    for row in g_rref:
        chars = [chr(48 + (row[2 * i] % 3) + 3 * (row[2 * i + 1] % 3)) for i in range(n)]
        out.append("".join(chars))
    return out


def pack_subset_cert_int(g_rref: Sequence[Sequence[int]], q_list: Sequence[int]) -> int:
    """Pack the 2 * len(q_list) row-combination vectors for subset Q into one Nat (2 bits/trit)."""
    r = len(g_rref)
    cols: list[int] = []
    for q_idx in q_list:
        cols.append(2 * q_idx)
        cols.append(2 * q_idx + 1)
    g_q = [[g_rref[row][c] for c in cols] for row in range(r)]
    left_inv = compute_left_inverse_f3(g_q)
    cert_val = 0
    bit_pos = 0
    for row_vec in left_inv:
        vec_val = 0
        for a, c_val in enumerate(row_vec):
            vec_val |= (c_val % 3) << (2 * a)
        cert_val |= vec_val << bit_pos
        bit_pos += 2 * r

    # Exact Python mirror self-check of Lean `checkTargetsPacked`
    m_rows: list[int] = []
    for row in g_rref:
        acc_m = 0
        for q_idx in reversed(q_list):
            word = (row[2 * q_idx] % 3) + 256 * (row[2 * q_idx + 1] % 3)
            acc_m = word + 65536 * acc_m
        m_rows.append(acc_m)
    shift = 1 << (2 * r)
    w_cur = cert_val
    for target_q in q_list:
        for is_z in (False, True):
            acc = 0
            w_tmp = w_cur
            for m_val in m_rows:
                acc += ((w_tmp % 4) % 3) * m_val
                w_tmp //= 4
            rem = acc
            for q_idx in q_list:
                x_mod = (rem % 256) % 3
                z_mod = ((rem // 256) % 256) % 3
                want_x = 1 if (q_idx == target_q and not is_z) else 0
                want_z = 1 if (q_idx == target_q and is_z) else 0
                if x_mod != want_x or z_mod != want_z:
                    raise AssertionError(f"Lean mirror check failed on Q={q_list}, target={target_q}, is_z={is_z}")
                rem //= 65536
            w_cur //= shift
    return cert_val


def build_subset_cert_list(g_rref: Sequence[Sequence[int]], subsets: Sequence[Sequence[int]]) -> list[int]:
    return [pack_subset_cert_int(g_rref, q_list) for q_list in subsets]


def format_lean_str_list(items: Sequence[str], wrap: int = 20) -> str:
    return "[" + ", ".join(f'"{s}"' for s in items) + "]"


def format_lean_nat_list(items: Sequence[int], wrap: int = 8) -> str:
    if len(items) <= wrap:
        return "[" + ", ".join(str(x) for x in items) + "]"
    lines: list[str] = ["["]
    for i in range(0, len(items), wrap):
        chunk = items[i : i + wrap]
        suffix = "," if i + wrap < len(items) else ""
        lines.append("  " + ", ".join(str(x) for x in chunk) + suffix)
    lines.append("]")
    return "\n".join(lines)


def main() -> int:
    t0 = time.time()
    cells_dir = REPO_ROOT / "cells" / "q=03"
    cell_paths = sorted(cells_dir.rglob("*.yaml"))

    d1_seeds: list[tuple[int, int, int, str]] = []
    d2plus_seeds: list[tuple[int, int, int, str, str]] = []

    for path in cell_paths:
        cell = yaml.load(path.read_text(encoding="utf-8"), Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
        params = cell["parameters"]
        dl = cell["certified"]["d_lower"]
        cert = dl["certificate"]
        if cert.get("certificate_kind") != "stabilizer_and_lrat":
            continue
        n = int(params["n"])
        k = int(params["k"])
        d = int(dl["value"])
        mode = str(dl["scope"]["distance_mode"])
        if d == 1:
            d1_seeds.append((n, k, d, mode))
        else:
            d2plus_seeds.append((n, k, d, mode, str(cert["artifact_id"])))

    print(f"Found {len(d1_seeds)} d=1 seeds and {len(d2plus_seeds)} d>=2 seeds (total {len(d1_seeds) + len(d2plus_seeds)}).")

    witness_dir = REPO_ROOT / "lean" / "CertBounds" / "Witnesses"
    witness_dir.mkdir(parents=True, exist_ok=True)

    q3_seeds_body: list[str] = []
    q3_exports: list[str] = []
    n15_split_modules: list[str] = []

    for n, k, d, mode, artifact_id in d2plus_seeds:
        cert_data = json.loads(resolve_cert_json(artifact_id).read_text(encoding="utf-8"))
        vs, diags = validate_stabilizer_tableau(
            cert_data["field_spec"], cert_data["parameters"], cert_data["stabilizer"]
        )
        if vs is None or diags:
            raise RuntimeError(f"Stabilizer validation failed for q=3 n={n} k={k}: {diags}")
        g_rref = vs.g_rref
        pivs = list(vs.pivot_cols)
        r = vs.r
        if r != n - k or r > 63:
            raise RuntimeError(f"Unexpected rank r={r} for n={n}, k={k}")

        for a in range(r):
            for b in range(r):
                if g_rref[a][pivs[b]] != (1 if a == b else 0):
                    raise AssertionError(f"Pivot check failed for (n={n}, k={k})")

        gs = encode_row_strings(g_rref, n)
        subsets = lean_sublists_len(d - 1, list(range(n)))
        gs_lit = format_lean_str_list(gs, wrap=20)
        pivs_lit = format_lean_nat_list(pivs)
        tag = f"q3_n{n}_k{k}"

        shift = 1 << (2 * r)
        if (n, k, d) == (15, 0, 7):
            # Split 5005 = 7 * 715 subsets into 7 independent parallel check files (< 10s per file)
            chunk_size = 715
            num_chunks = 7
            assert len(subsets) == chunk_size * num_chunks
            for idx in range(num_chunks):
                off = idx * chunk_size
                sub_slice = subsets[off:] if idx == num_chunks - 1 else subsets[off : off + chunk_size]
                cert_ints = build_subset_cert_list(g_rref, sub_slice)
                certs_lit = format_lean_nat_list(cert_ints, wrap=4)
                mod_name = f"Q3N15K0Checks{idx}"
                n15_split_modules.append(f"CertBounds.Witnesses.{mod_name}")
                chk_lines = [
                    "/-",
                    "SPDX-License-Identifier: MIT",
                    "",
                    f"Generated by `scripts/gen_q3_lean_witnesses.py`: chunk {idx}/6 for `[[15, 0, 7]]_3`.",
                    "-/",
                    "import CertBounds.QutritSyndromeWitness",
                    "",
                    "namespace CertBounds.Witnesses.Q3N15K0",
                    "",
                    "open CertBounds.QutritSyndromeWitness",
                    "",
                ]
                if idx == 0:
                    chk_lines.extend(
                        [
                            f"def gs : List String := {gs_lit}",
                            f"def pivs : List ℕ := {pivs_lit}",
                            "",
                            "theorem code_ok : checkCode 15 0 7 gs pivs = true := by decide +kernel",
                            "",
                        ]
                    )
                    gs_ref = "gs"
                else:
                    gs_ref = gs_lit
                if idx < num_chunks - 1:
                    chk_lines.extend(
                        [
                            f"def cert{idx} : List ℕ := {certs_lit}",
                            "",
                            f"theorem chunk{idx}_ok : checkChunk 15 7 {shift} {gs_ref} {off} {chunk_size} cert{idx} = true := by",
                            "  decide +kernel",
                            "",
                            "end CertBounds.Witnesses.Q3N15K0",
                            "",
                        ]
                    )
                else:
                    chk_lines.extend(
                        [
                            f"def cert{idx} : List ℕ := {certs_lit}",
                            "",
                            f"theorem chunk{idx}_ok : checkTailChunk 15 7 {shift} {gs_ref} {off} cert{idx} = true := by",
                            "  decide +kernel",
                            "",
                            "end CertBounds.Witnesses.Q3N15K0",
                            "",
                        ]
                    )
                (witness_dir / f"{mod_name}.lean").write_text("\n".join(chk_lines), encoding="utf-8")

            q3_seeds_body.extend(
                [
                    "/-- `[[15, 0, 7]]_3` pure witness stitched from 7 parallel syndrome-minor chunks. -/",
                    "theorem q3_n15_k0_subsets :",
                    "    AllSubsetsChecked 15 (Q3N15K0.gs.map unpackRow) ((List.finRange 15).sublistsLen 6) := by",
                    "  have h6 := checkTailChunk_sound Q3N15K0.chunk6_ok",
                    "  have h5 := allSubsetsChecked_step (checkChunk_sound Q3N15K0.chunk5_ok) h6",
                    "  have h4 := allSubsetsChecked_step (checkChunk_sound Q3N15K0.chunk4_ok) h5",
                    "  have h3 := allSubsetsChecked_step (checkChunk_sound Q3N15K0.chunk3_ok) h4",
                    "  have h2 := allSubsetsChecked_step (checkChunk_sound Q3N15K0.chunk2_ok) h3",
                    "  have h1 := allSubsetsChecked_step (checkChunk_sound Q3N15K0.chunk1_ok) h2",
                    "  have h0 := allSubsetsChecked_step (checkChunk_sound Q3N15K0.chunk0_ok) h1",
                    "  simpa using h0",
                    "",
                ]
            )
            q3_exports.append(
                "theorem CertBounds.Witnesses.q3_n15_k0_d_lower : CertBounds.Pure.PureLowerBound 3 1 15 0 7 :=\n"
                "  CertBounds.QutritSyndromeWitness.sound_of_subsets\n"
                "    CertBounds.Witnesses.Q3N15K0.code_ok CertBounds.Witnesses.q3_n15_k0_subsets\n"
            )
            continue

        cert_ints = build_subset_cert_list(g_rref, subsets)
        if len(cert_ints) > 500:
            # Chunk lists <= 450 elements so per-definition elaboration stays small and fast
            chunk_sz = 450
            chunks = [cert_ints[i : i + chunk_sz] for i in range(0, len(cert_ints), chunk_sz)]
            q3_seeds_body.extend(
                [
                    f"def {tag}_gs : List String := {gs_lit}",
                    f"def {tag}_pivs : List ℕ := {pivs_lit}",
                    f"theorem {tag}_code_ok : checkCode {n} {k} {d} {tag}_gs {tag}_pivs = true := by decide +kernel",
                ]
            )
            for c_idx, c_vals in enumerate(chunks):
                off = c_idx * chunk_sz
                c_lit = format_lean_nat_list(c_vals, wrap=5)
                q3_seeds_body.append(f"def {tag}_cert{c_idx} : List ℕ := {c_lit}")
                if c_idx < len(chunks) - 1:
                    q3_seeds_body.append(
                        f"theorem {tag}_chunk{c_idx}_ok : checkChunk {n} {d} {shift} {tag}_gs {off} {chunk_sz} {tag}_cert{c_idx} = true := by decide +kernel"
                    )
                else:
                    q3_seeds_body.append(
                        f"theorem {tag}_chunk{c_idx}_ok : checkTailChunk {n} {d} {shift} {tag}_gs {off} {tag}_cert{c_idx} = true := by decide +kernel"
                    )
            last_i = len(chunks) - 1
            q3_seeds_body.append(
                f"theorem {tag}_subsets : AllSubsetsChecked {n} ({tag}_gs.map unpackRow) ((List.finRange {n}).sublistsLen {d - 1}) := by"
            )
            q3_seeds_body.append(f"  have h{last_i} := checkTailChunk_sound {tag}_chunk{last_i}_ok")
            for c_idx in range(last_i - 1, -1, -1):
                q3_seeds_body.append(
                    f"  have h{c_idx} := allSubsetsChecked_step (checkChunk_sound {tag}_chunk{c_idx}_ok) h{c_idx + 1}"
                )
            q3_seeds_body.extend(["  simpa using h0", ""])
            if mode == "pure":
                q3_exports.append(
                    f"theorem CertBounds.Witnesses.{tag}_d_lower : CertBounds.Pure.PureLowerBound 3 1 {n} {k} {d} :=\n"
                    f"  CertBounds.QutritSyndromeWitness.sound_of_subsets\n"
                    f"    CertBounds.Witnesses.{tag}_code_ok CertBounds.Witnesses.{tag}_subsets\n"
                )
            else:
                q3_exports.append(
                    f"theorem CertBounds.Witnesses.{tag}_d_lower : CertBounds.Spec.LowerBound 3 1 {n} {k} {d} :=\n"
                    f"  CertBounds.Pure.lowerBound_of_pureLowerBound\n"
                    f"    (CertBounds.QutritSyndromeWitness.sound_of_subsets\n"
                    f"      CertBounds.Witnesses.{tag}_code_ok CertBounds.Witnesses.{tag}_subsets)\n"
                )
            continue

        certs_lit = format_lean_nat_list(cert_ints, wrap=6)
        q3_seeds_body.extend(
            [
                f"def {tag}_gs : List String := {gs_lit}",
                f"def {tag}_pivs : List ℕ := {pivs_lit}",
                f"def {tag}_cert : List ℕ := {certs_lit}",
                f"theorem {tag}_check : check {n} {k} {d} {shift} {tag}_gs {tag}_pivs {tag}_cert = true := by",
                "  decide +kernel",
                "",
            ]
        )
        if mode == "pure":
            q3_exports.append(
                f"theorem CertBounds.Witnesses.{tag}_d_lower : CertBounds.Pure.PureLowerBound 3 1 {n} {k} {d} :=\n"
                f"  CertBounds.QutritSyndromeWitness.sound_pure CertBounds.Witnesses.{tag}_check\n"
            )
        else:
            q3_exports.append(
                f"theorem CertBounds.Witnesses.{tag}_d_lower : CertBounds.Spec.LowerBound 3 1 {n} {k} {d} :=\n"
                f"  CertBounds.QutritSyndromeWitness.sound_degen CertBounds.Witnesses.{tag}_check\n"
            )

    header = [
        "/-",
        "SPDX-License-Identifier: MIT",
        "",
        "Generated by `scripts/gen_q3_lean_witnesses.py`.",
        "Kernel-checked qutrit (`q = 3`) lower-bound seed witnesses for all 63 `d >= 2`",
        "committed `stabilizer_and_lrat` seeds (and re-exports `Q3Algebraic` for the",
        "60 `d = 1` seeds, giving all 123 active `q = 3` seed theorems).",
        "-/",
        "import CertBounds.QutritSyndromeWitness",
        "import CertBounds.Witnesses.Q3Algebraic",
    ]
    for mod in n15_split_modules:
        header.append(f"import {mod}")
    header.extend(
        [
            "",
            "namespace CertBounds.Witnesses",
            "",
            "open CertBounds.QutritSyndromeWitness",
            "",
        ]
    )

    full_q3_seeds = "\n".join(header + q3_seeds_body + ["end CertBounds.Witnesses", ""] + q3_exports)
    (witness_dir / "Q3Seeds.lean").write_text(full_q3_seeds, encoding="utf-8")
    print(f"Wrote Q3Seeds.lean and {len(n15_split_modules)} split modules in {time.time() - t0:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
