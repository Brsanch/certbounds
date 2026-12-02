# Qutrit stabilizer AME v1.1 artifacts: what CertBounds can certify

Status: prepared 2026-12-02 on a local branch. The v1.1 artifacts come from an
unpublished release-preparation branch of `Brsanch/qutrit-stabilizer-ame`
(preprint DOI `10.5281/zenodo.24603361`, code archive DOI `10.5281/zenodo.24600109`).
The hashes recorded here are an interim snapshot (`evidence/qutrit-stabilizer-ame/v1.1-manifest.json`).
Nothing below changes a certification status until the corresponding certificate
passes the CI gate.

## How CertBounds represents these cells

- Cells live at `cells/q=03/n=NNNN/k=KKKK.yaml`. `claimed` holds L0 imports; `certified`
  holds L2/L3 bounds, each with a `certificate` pointer and a `verification_id`.
- Levels: L0 literature or import, L1 pinned reproducible rerun (`reproducible_run`, needs a
  container digest), L2 deterministic CI check (`stabilizer_and_lrat`,
  `stabilizer_and_logical_cap`, `class_nonexistence_lrat`, `lp_farkas_exact`,
  `propagation_step`), L3 Lean (`lean_theorem`, `closed_form_bound`).
- L2 LRAT certificates need a CNF that CI regenerates from pinned parameters, plus a proof
  checked by `cake_lpr`. The only class-existence profile implemented is
  `graph_state_selfdual_v1`; `systematic_rref_pivots_v1` and `canonical_seed_cubes_v1`
  fail closed, and so does any multi-case certificate (the cover CNF is not pinned).
- The Lean L3 specification does not model pure distance, so `k = 0` cells cannot reach L3.
- Claims (`claims/doi/...`) cannot express a lemma: a claim's statement is a cell bound or a
  classification, and `status: certified` requires `assumptions: []`.

## Verified starting state (main at 62f8fb6)

- `q3-n15-k0`: `d_lower = 7` is L2 (`stabilizer_and_lrat`, `proofs-v1` asset). `d_upper = 7`
  is a claimed L0 bound.
- `q3-n11-k2`: `d_lower = 4` and `d_upper = 4` are both claimed L0 bounds.
- `q3-n8-k0`, `q3-n11-k0` .. `q3-n14-k0`: `d_upper` claimed L0. `q3-n9-k0`, `q3-n10-k0`:
  `d_upper` claimed L0 (Singleton), `d_lower` L2.

## Artifact to cell map

| Artifact (v1.1 branch) | Supports | Settles a cell by itself? |
|---|---|---|
| `ame_15_3_stage1.json` (exact LP dual, unique enumerator `A_8 = 12870`) | `q3-n15-k0` `d_upper = 7`, Stage 1 of Theorem 2 | No. It shows a `[[15, 0, 8]]_3` stabilizer code would have a unique enumerator and a weight-8 stabilizer; the nonexistence argument continues with the 8-clique search and 155 `B_X` CNFs. |
| `pure_u6_lrat/` (1,600 CNF+LRAT pairs, 39 of 49 non-analytic classes) | `q3-n11-k2` `d_upper = 4`, pure `u = 6` case | No. 10 classes have no certificate and the other cases are separate. |
| `pure_u5_lrat/` (192 pairs, 151 of 155 classes) | `q3-n11-k2` `d_upper = 4`, pure `u = 5` case | No. 4 classes are missing. |

A partial case split does not certify an upper bound, and the schema has no field for
partial progress. The u = 5 and u = 6 bundles are therefore recorded as hashed evidence
only (`evidence/` manifest), with no change to any cell level.

## What can be upgraded now

The Stage-1 certificate uses an LP (MacWilliams identities for a self-dual additive code
plus a shadow inequality) that fits no existing certificate kind. The same exact-Farkas
method settles five other `q = 3`, `k = 0` cells outright, because the LP with
`A_1 = ... = A_{d-1} = 0` is infeasible at the claimed ceiling plus one:

| Cell | Claimed `d_upper` (L0) | New L2 `d_upper` | Certificate kind | Shadow row used |
|---|---|---|---|---|
| `q3-n8-k0` | 4 | 4 | `lp_farkas_exact` | yes (one row) |
| `q3-n9-k0` | 5 | 5 | `lp_farkas_exact` | no |
| `q3-n10-k0` | 6 | 6 | `lp_farkas_exact` | yes (one row) |
| `q3-n12-k0` | 6 | 6 | `lp_farkas_exact` | yes (one row) |
| `q3-n13-k0` | 6 | 6 | `lp_farkas_exact` | yes (one row) |

`q3-n9-k0` and `q3-n10-k0` become Exact (L2 lower and upper). The profile and trusted
mathematics are pinned in `docs/design/lp_farkas_selfdual_v1.md`. Cells `q3-n11-k0` and
`q3-n14-k0` are not settled by the LP and stay claimed. `q3-n15-k0` is not settled either
(its LP with `A_1 .. A_7 = 0` is feasible, which is why the case split exists).

The `lp_farkas_exact` kind is a schema extension (`cert_schema_version` stays `1.2`). It is a
separate commit so it can be dropped without affecting the evidence commit.

## After the remaining gaps close

`q3-n15-k0` `d_upper = 7` (target: Exact L2, since `d_lower = 7` is already L2). Needs:

1. A certificate profile that binds the whole Theorem 2 argument: the Stage-1 dual
   (available), the classification of the 22 self-dual `[[7, 0, >= 3]]_3` classes by an exact
   mass-formula checker that does not depend on `pynauty`, a checked transcript of the
   8-clique search (379 candidates, with pruning witnesses), the z-coset filter 379 -> 155,
   and the 155 `B_X` CNFs.
2. A pinned, CI-regenerated encoder for the `B_X` CNFs (new encoding profile with a DIMACS
   contract note, like `graph_state_selfdual_v1.md`), byte-bound by expected CNF hashes.
3. The 155 LRAT proofs as a SHA-256-pinned release asset (about 20 MB; the v1.0.1 archive
   already has them; `cake_lpr` replay is about 20 s).
4. The multi-case cover rules: either pin `cover_tautology_lrat_sha256`, or define the
   transcript checker as the cover argument. This is the same design gap that keeps
   `canonical_seed_cubes_v1` closed.

`q3-n11-k2` `d_upper = 4` (target: L2, likely a new composite kind). It combines parts that
use different tools: 29 Farkas duals (Lean `QeccFarkas` already builds in CI, but the Lean
statements are not bound to the cell), the PG(3,9) arc enumeration (script plus an external
classification), Subcase 4B (9 CNF+LRAT and 1,872 blocked supercodes), LC class completeness
(`pynauty` today), pure `u = 5` (155 classes) and pure `u = 6` (63 classes). It flips only when
every part has a checker; until then the honest ceiling is a claim at L0, or at L1
(`reproduced`) if a container-pinned rerun receipt is published. CI facts:

- The regenerated `u = 5`/`u = 6` bundles are about 65 GB raw (1.1 GB CNF, 63 GB LRAT).
  `cake_lpr` time summed over all pairs is about 2,500 s (about 42 min single core). The raw
  proofs cannot live in git. They need a host CI can fetch.
- **Hosting decision (2026-12-02):** host those proofs as sharded GitHub Release assets on
  `Brsanch/certbounds`, each compressed shard under the existing 2 GB per-file Release cap,
  and pin every shard with the current `lrat_asset.url` scheme (no schema change to admit
  Zenodo file URLs). CI is not built in this change; a later `heavy-verify` workflow will
  fetch the shards, check both compressed and decompressed digests, and run `cake_lpr`
  against CNFs regenerated from the final v1.1 encoder.
- A full replay needs its own workflow (`heavy-verify`), not the 10-minute PR job.
- CNFs must be regenerated in CI. The regenerated `u = 6` CNFs differ from the v1.0.1 encoder
  output, so the pinned encoder must be the final v1.1 one; do not pin to the v1.0.1 `u = 6`
  summaries.
- `canonical_seed_cubes_v1` needs its DIMACS contract and `orbit_completeness_sha256` checker.

Other cells touched when the above land: none beyond `q3-n11-k2` and `q3-n15-k0`
(`q3-n11-k0`, `q3-n14-k0` have no v1.1 artifact). Paper claim records
(`thm-1-nonexistence-11-2-5`, `thm-2-nonexistence-ame-15-3`) move from `literature-cited` to
`certified` only after their cells do.
