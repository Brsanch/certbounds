# Milestone 3 Seed Inventory (`schema_version: "1.2"`)

Date: 2026-12-01  
Seeded from read-only snapshots of:
- `https://github.com/Brsanch/ququad-qmds-classification` (commit `7fe94519df903b802b6a7f4a86b720f3c9390155` at tag `v1.0.4`, concept DOI `10.5281/zenodo.24613225`, `v1.0.3` version DOI `10.5281/zenodo.24615741`)
- `https://github.com/Brsanch/qutrit-stabilizer-ame` (commit `a780e7c8c15fddf3abe7a888b2174dc6af1314f5`, preprint DOI `10.5281/zenodo.24603361`, code+LRAT archive DOI `10.5281/zenodo.24600109`)

All L2 `stabilizer_and_lrat` and `class_nonexistence_lrat` (`graph_state_selfdual_v1`) artifacts below use pinned deterministic CNF encoders regenerated in CI and verified by `cake_lpr` (commit `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2`) via `./certify verify-diff`. Proofs under 5 MB sit directly in `certificates/sha256/`, while oversized proofs (`q3-n15-k0`, `q4-n17-k9`, and `q3-n7-k0` `d_upper`) are fetched from SHA-256-pinned GitHub Release assets (`proofs-v1` and `proofs-v2`).

---

## 1. Seeded Cell Inventory (`cells/`, 29 cells)

| Cell ID | `(q, n, k)` | Claimed `[d_lower, d_upper]` | Certified `[d_lower, d_upper]` | Layer / Trust | Certified Scope (`family / mode`) | What CI Actually Checks | Residual |
|---|---|---|---|---|---|---|---|
| `q4-n11-k3` | `(4, 11, 3)` | `[5, 5]` (L0) | `[5, -]` | `certified` (`d_lower` L2) | `fq2_hermitian / pure` (`non_grs_ququart_qmds`) | `check_stabilizer` on `G_11` (`Conway(2,4)`) + pinned CNF (295v, 1015c) + `cake_lpr` on 3.01 MB `lrat_binary`; paired weight-5 logical cap checked for claim | `d_upper = 5` (Quantum Singleton) uncertified (no Lean L3 comparator wired) |
| `q4-n11-k2` | `(4, 11, 2)` | `[5, 5]` (L0) | `[5, -]` | `certified` (`d_lower` L2) | `fq_linear_stabilizer / pure` | `check_stabilizer` on `S_9` (9x22 over `F_4`) + pinned CNF (297v, 1031c) + `cake_lpr` on 1.34 MB `lrat_binary`; paired cap checked for claim | `d_upper = 5` (Quantum Singleton) uncertified |
| `q4-n12-k3` | `(4, 12, 3)` | `[5, 5]` (L0) | `[5, -]` | `certified` (`d_lower` L2, propagated) | `additive_stabilizer / degenerate` | `./certify propagate cells`: `lengthening` (lower) from certified `q4-n11-k3` | `d_upper = 5` (Quantum Singleton) uncertified |
| `q4-n9-k1` | `(4, 9, 1)` | `[5, 5]` (L0) | `[5, -]` | `certified` (`d_lower` L2) | `fq_linear_stabilizer / pure` | `check_stabilizer` on non-`F_16` `F_4`-linear witness + pinned CNF (215v, 739c) + `cake_lpr` on 663 KB `lrat_binary`; paired cap checked for claim | `d_upper = 5` (Quantum Singleton) uncertified |
| `q4-n10-k0` | `(4, 10, 0)` | `[6, 6]` (L0) | `[6, -]` | `certified` (`d_lower` L2) | `fq2_hermitian / pure` | `check_stabilizer` on `[10, 5]_16` Hermitian witness + pinned CNF (217v, 729c) + `cake_lpr` on 1.25 MB `lrat_binary`; paired cap checked for claim | `d_upper = 6` (Quantum Singleton) uncertified |
| `q4-n9-k0` | `(4, 9, 0)` | `[5, 5]` (L0) | `[5, -]` | `certified` (`d_lower` L2, propagated) | `fq_linear_stabilizer / pure` | `./certify propagate cells`: pure `k=1 -> k=0` `subcode` (lower) from certified `q4-n9-k1` | `d_upper = 5` (Quantum Singleton) uncertified |
| `q4-n10-k1` | `(4, 10, 1)` | `[-, -]` | `[5, -]` | `certified` (`d_lower` L2, propagated) | `fq_linear_stabilizer / degenerate` | `./certify propagate cells`: `lengthening` (lower) from certified `q4-n9-k1` | `d_upper` uncertified |
| `q4-n11-k1` | `(4, 11, 1)` | `[-, -]` | `[5, -]` | `certified` (`d_lower` L2, propagated) | `fq_linear_stabilizer / degenerate` | `./certify propagate cells`: `subcode` (lower) from certified `q4-n11-k2` | `d_upper` uncertified |
| `q4-n10-k2` | `(4, 10, 2)` | `[4, 5]` (L0, Singleton / CodeTables `?q=16`) | `[4, -]` | `certified` (`d_lower` L2, propagated) + `claimed` (`d_upper` L0) | `fq_linear_stabilizer / degenerate` | `./certify propagate cells`: `puncturing` (lower) from certified `q4-n11-k2` | `F_4`-linear `d <= 4` (`thm-2-nonexistence-10-2-5`) uses multi-GB cube traces not CI-rechecked; `F_2`-additive `d = 5` remains open |
| `q4-n12-k2` | `(4, 12, 2)` | `[5, 6]` (L0, Singleton / CodeTables `?q=16`) | `[5, -]` | `certified` (`d_lower` L2, propagated) + `claimed` (`d_upper` L0) | `fq_linear_stabilizer / degenerate` | `./certify propagate cells`: `lengthening` (lower) from certified `q4-n11-k2` | `F_4`-linear `d <= 5` (`thm-3-qmds-classification-q4`) not CI-rechecked; `F_2`-additive `d = 6` open |
| `q4-n12-k4` | `(4, 12, 4)` | `[4, 5]` (L0, CodeTables `?q=16`) | `[-, -]` | `claimed` (L0) | `additive_stabilizer / degenerate` (claimed) | Schema, semantics, and venue-free policy lint | `F_4`-linear `d <= 4` (`thm-3-nonexistence-12-4-5`) uses multi-GB cube traces not CI-rechecked; `F_2`-additive `d = 5` open |
| `q4-n13-k1` | `(4, 13, 1)` | `[6, 7]` (L0, CodeTables `?q=16`) | `[-, -]` | `claimed` (L0) | `additive_stabilizer / degenerate` (claimed) | Schema, semantics, and venue-free policy lint | `F_4`-linear `d <= 6` (`thm-3-qmds-classification-q4`) not CI-rechecked; `F_2`-additive `d = 7` open |
| `q4-n14-k0` | `(4, 14, 0)` | `[7, 8]` (L0, CodeTables `?q=16` / Singleton) | `[-, -]` | `claimed` (L0) | `additive_stabilizer / pure` (claimed) | Schema, semantics, and venue-free policy lint | `F_4`-linear `AME(14, 4)` nonexistence (`d <= 7`, `thm-3-nonexistence-ame-14-4`) not CI-rechecked; `F_2`-additive `d = 8` open |
| `q4-n17-k9` | `(4, 17, 9)` | `[5, 5]` (L0) | `[5, -]` | `certified` (`d_lower` L2, `proofs-v1` asset) | `fq2_hermitian / pure` | `check_stabilizer` on unique GRS `[17, 4, 14]_16` Hermitian witness + pinned CNF + `cake_lpr` on SHA-256-pinned `proofs-v1` LRAT asset | `d_upper = 5` (Quantum Singleton) uncertified |
| `q3-n2-k0` | `(3, 2, 0)` | `[2, 2]` (L0) | `[2, 2]` | `certified` (Exact L2) | `graph_state / pure` (`d_lower`), `additive_stabilizer / pure` (`d_upper`) | `stabilizer_and_lrat` (`d >= 2`) + `class_nonexistence_lrat` `graph_state_selfdual_v1` (`[[2, 0, 3]]_3` UNSAT -> `d <= 2`) | Exact L2 |
| `q3-n3-k0` | `(3, 3, 0)` | `[2, 2]` (L0) | `[2, 2]` | `certified` (Exact L2) | `graph_state / pure` (`d_lower`), `additive_stabilizer / pure` (`d_upper`) | `stabilizer_and_lrat` (`d >= 2`) + `class_nonexistence_lrat` `graph_state_selfdual_v1` (`[[3, 0, 3]]_3` UNSAT -> `d <= 2`) | Exact L2 |
| `q3-n4-k0` | `(3, 4, 0)` | `[3, 3]` (L0) | `[3, 3]` | `certified` (Exact L2) | `graph_state / pure` (`d_lower`), `additive_stabilizer / pure` (`d_upper`) | `stabilizer_and_lrat` (`d >= 3`) + `class_nonexistence_lrat` `graph_state_selfdual_v1` (`[[4, 0, 4]]_3` UNSAT -> `d <= 3`) | Exact L2 |
| `q3-n5-k0` | `(3, 5, 0)` | `[3, 3]` (L0) | `[3, 3]` | `certified` (Exact L2) | `graph_state / pure` (`d_lower`), `additive_stabilizer / pure` (`d_upper`) | `stabilizer_and_lrat` (`d >= 3`) + `class_nonexistence_lrat` `graph_state_selfdual_v1` (`[[5, 0, 4]]_3` UNSAT -> `d <= 3`) | Exact L2 |
| `q3-n6-k0` | `(3, 6, 0)` | `[4, 4]` (L0) | `[4, 4]` | `certified` (Exact L2) | `graph_state / pure` (`d_lower`), `additive_stabilizer / pure` (`d_upper`) | `stabilizer_and_lrat` (`d >= 4`) + `class_nonexistence_lrat` `graph_state_selfdual_v1` (`[[6, 0, 5]]_3` UNSAT -> `d <= 4`) | Exact L2 |
| `q3-n7-k0` | `(3, 7, 0)` | `[4, 4]` (L0) | `[4, 4]` | `certified` (Exact L2, `proofs-v2` asset) | `graph_state / pure` (`d_lower`), `additive_stabilizer / pure` (`d_upper`) | `stabilizer_and_lrat` (`d >= 4`) + `class_nonexistence_lrat` `graph_state_selfdual_v1` (`[[7, 0, 5]]_3` UNSAT via `proofs-v2` asset -> `d <= 4`) | Exact L2 |
| `q3-n8-k0` | `(3, 8, 0)` | `[-, 4]` (L0) | `[-, -]` | `claimed` (L0) | `additive_stabilizer / pure` (claimed) | Schema, semantics, and venue-free policy lint | `AME(8, 3)` nonexistence uses symmetry-broken cube cover not yet pinned in `class_cnf.py` |
| `q3-n9-k0` | `(3, 9, 0)` | `[5, 5]` (L0) | `[5, -]` | `certified` (`d_lower` L2) | `graph_state / pure` | `check_stabilizer` (loopless 3x3 block-circulant `F_3` graph state) + pinned CNF + `cake_lpr` on 85.3 KB `lrat_binary` | `d_upper = 5` (Quantum Singleton) uncertified |
| `q3-n10-k0` | `(3, 10, 0)` | `[6, 6]` (L0) | `[6, -]` | `certified` (`d_lower` L2) | `graph_state / pure` | `check_stabilizer` (loopless 2x5 block-circulant `F_3` graph state) + pinned CNF + `cake_lpr` on 641.7 KB `lrat_binary` | `d_upper = 6` (Quantum Singleton) uncertified |
| `q3-n11-k0` | `(3, 11, 0)` | `[-, 5]` (L0) | `[-, -]` | `claimed` (L0) | `additive_stabilizer / pure` (claimed) | Schema, semantics, and venue-free policy lint | `AME(11, 3)` nonexistence not yet in `graph_state_selfdual_v1` |
| `q3-n12-k0` | `(3, 12, 0)` | `[-, 6]` (L0) | `[-, -]` | `claimed` (L0) | `additive_stabilizer / pure` (claimed) | Schema, semantics, and venue-free policy lint | `AME(12, 3)` nonexistence not yet in `graph_state_selfdual_v1` |
| `q3-n13-k0` | `(3, 13, 0)` | `[-, 6]` (L0) | `[-, -]` | `claimed` (L0) | `additive_stabilizer / pure` (claimed) | Schema, semantics, and venue-free policy lint | `AME(13, 3)` nonexistence not yet in `graph_state_selfdual_v1` |
| `q3-n14-k0` | `(3, 14, 0)` | `[-, 7]` (L0) | `[-, -]` | `claimed` (L0) | `additive_stabilizer / pure` (claimed) | Schema, semantics, and venue-free policy lint | `AME(14, 3)` nonexistence not yet in `graph_state_selfdual_v1` |
| `q3-n15-k0` | `(3, 15, 0)` | `[7, 7]` (L0) | `[7, -]` | `certified` (`d_lower` L2, `proofs-v1` asset) | `graph_state / pure` | `check_stabilizer` on loopless `witness_2` + pinned CNF + `cake_lpr` on SHA-256-pinned `proofs-v1` LRAT asset | `d_upper = 7` (`AME(15, 3)` nonexistence) uses multi-case `B_X` cube cover not yet pinned in `class_cnf.py` |
| `q3-n11-k2` | `(3, 11, 2)` | `[4, 4]` (L0) | `[-, -]` | `claimed` (L0) | `additive_stabilizer / degenerate` (claimed) | Schema, semantics, and venue-free policy lint | `d_upper = 4` combines 29 Lean `QeccFarkas` subcase duals (built & axiom-audited in CI) with multi-case SAT/LP exhaustions outside `graph_state_selfdual_v1` |

Summary of seeded cell inventory: **29 cells** total — **20 L2-certified (`d_lower`)** (14 direct `stabilizer_and_lrat` + 6 propagation-derived covering `lengthening`, `puncturing`, and `subcode`), of which **6 (`q3-n2-k0`..`q3-n7-k0`) are Exact L2** (also carrying `class_nonexistence_lrat` `d_upper`), plus **9 `claimed`-only (L0)** cells. Zero cells claim L3.

---

## 2. Seeded Per-Paper Claims (`claims/doi/`, 2 papers, 16 atomic claims)

### `claims/doi/10.5281/zenodo.24613225/` (10 claims: 6 `certified` L2, 4 `literature-cited` L0)
- `thm-1-non-grs-11-3-5.yaml` (`code_distance_exact`, `[[11, 3, 5]]_4`): `certified` (L2, R3-01 paired `stabilizer_and_lrat` + `stabilizer_and_logical_cap`)
- `cor-1-derived-11-2-5.yaml` (`code_distance_exact`, `[[11, 2, 5]]_4`): `certified` (L2, R3-01 paired `stabilizer_and_lrat` + `stabilizer_and_logical_cap`)
- `cor-1-derived-12-3-5.yaml` (`code_construction`, `[[12, 3, 5]]_4`): `certified` (L2, `propagation_step` `lengthening` from `q4-n11-k3`)
- `thm-2-non-f16-witness-9-1-5.yaml` (`code_distance_exact`, `[[9, 1, 5]]_4`): `certified` (L2, R3-01 paired `stabilizer_and_lrat` + `stabilizer_and_logical_cap`)
- `thm-3-ame-10-4.yaml` (`code_distance_exact`, `[[10, 0, 6]]_4`): `certified` (L2, R3-01 paired `stabilizer_and_lrat` + `stabilizer_and_logical_cap`)
- `thm-3-grs-17-9-5.yaml` (`code_construction`, `[[17, 9, 5]]_4`): `certified` (L2, `stabilizer_and_lrat` via `proofs-v1` asset)
- `thm-2-nonexistence-10-2-5.yaml` (`nonexistence_bound`, `[[10, 2]]_4`, `d_upper = 4` on `fq_linear_stabilizer`): `literature-cited` (L0)
- `thm-3-nonexistence-12-4-5.yaml` (`nonexistence_bound`, `[[12, 4]]_4`, `d_upper = 4` on `fq_linear_stabilizer`): `literature-cited` (L0)
- `thm-3-nonexistence-ame-14-4.yaml` (`nonexistence_bound`, `[[14, 0]]_4`, `d_upper = 7` on `fq_linear_stabilizer`): `literature-cited` (L0)
- `thm-3-qmds-classification-q4.yaml` (`family_classification`, 9 linked cells): `literature-cited` (L0)

### `claims/doi/10.5281/zenodo.24603361/` (6 claims: 3 `certified` L2, 3 `literature-cited` L0)
- `thm-2-ame-9-3-existence.yaml` (`code_construction`, `[[9, 0, 5]]_3`): `certified` (L2, `stabilizer_and_lrat`)
- `thm-2-ame-10-3-existence.yaml` (`code_construction`, `[[10, 0, 6]]_3`): `certified` (L2, `stabilizer_and_lrat`)
- `thm-3-graph-states-15-0-7.yaml` (`code_construction`, `[[15, 0, 7]]_3`): `certified` (L2, `stabilizer_and_lrat` on loopless `witness_2` via `proofs-v1` asset)
- `thm-1-nonexistence-11-2-5.yaml` (`nonexistence_bound`, `[[11, 2]]_3`, `d_upper = 4`): `literature-cited` (L0)
- `thm-2-nonexistence-ame-15-3.yaml` (`nonexistence_bound`, `[[15, 0]]_3`, `d_upper = 7`): `literature-cited` (L0)
- `thm-2-ame-classification-q3.yaml` (`family_classification`, 14 linked cells `n=2..15`): `literature-cited` (L0)

---

## 3. Named Residuals

1. **Lean 4 L3 theorem comparator not yet wired to cells/claims:** `.github/workflows/verify-pr.yml` builds `lean/` (`QeccFarkas`, Lean `v4.29.0`, 64 declarations audited via `scripts/check_lean_axioms.py`), proving the 29 Farkas subcase duals and Krawtchouk/`HRx` soundness for `[[11, 2, 5]]_3` subcases. However, no Lean declaration/statement comparator (`lean_theorem` / `closed_form_bound`) is wired to promote cells or claims to `L3`, so `check_schema_and_policy.py --require-certificates` fails closed on `L3` records and Quantum Singleton upper bounds remain `claimed` (`L0`).
2. **Multi-case / non-`k=0` `class_nonexistence_lrat` profiles:** Single-case `graph_state_selfdual_v1` (prime `q`, `k = 0`, `pure`) is implemented and certifies `d_upper` on `q3-n2-k0`..`q3-n7-k0`. Larger symmetry-broken cube covers (`systematic_rref_pivots_v1`, `canonical_seed_cubes_v1`, and `len(cases) >= 2` cover tautologies) fail closed until their DIMACS contracts are pinned.
3. **Propagation helper:** `./certify propagate` validates existing propagation edges and cycles across `cells/` (defaulting to `cells/` when called without arguments) rather than auto-writing unseeded child YAML files.
