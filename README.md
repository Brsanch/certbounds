# CertBounds

Machine-checked minimum distance bounds for `[[n, k, d]]_q` quantum codes — covering qubit and qudit stabilizer codes and general quantum error-correcting codes — paired with an identifier-keyed per-paper claims view. CertBounds separates literature claims from CI-verified official records backed by SAT/LRAT (`cake_lpr`) proofs, finite-field rank checks, rational duals, propagation and Lean 4 kernel theorems.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24740076.svg)](https://doi.org/10.5281/zenodo.24740076)

**Live site:** <https://brsanch.github.io/certbounds/> (static, free GitHub Pages; verified highlights at `/highlights/`, JSON/CSV feeds under `/api/`, agent summary at `/llms.txt`).

[Selected preprints by Bryan Sanchez](https://brsanch.github.io/publications/) include the manuscripts, verification instructions and code for related results. The [claims index](https://brsanch.github.io/certbounds/papers/) records what CertBounds has checked for each indexed paper.

**DOI:** concept [10.5281/zenodo.24740076](https://doi.org/10.5281/zenodo.24740076) (all versions); archived release (`v1.1.0`) [10.5281/zenodo.25200278](https://doi.org/10.5281/zenodo.25200278).

**Status:** v1 (`schema_version: "1.2"`). Includes Draft 2020-12 JSON Schemas, cross-file semantic validator, venue-free and neutral-tone policy linter, small-`n` GF(`q`) stabilizer checker, pinned `qecc-dist-cnf-v1.2` and `graph_state_selfdual_v1` CNF emitters, `cake_lpr` UNSAT verification (with SHA-256-pinned GitHub Release asset support), exact rational LP Farkas dual checker, propagation checker, Lean 4 `QeccFarkas` axiom gate, Lean 4 quantum Singleton and constructive/replayed witness theorems with an L3 declaration comparator, full `q ∈ {2, 3, 4, 5, 7, 8, 9}` (`n ≤ 30`) cell coverage and per-paper claims, and deterministic static site generator.

## Exploring the distance table

The [grid](https://brsanch.github.io/certbounds/) spans all 34,020 triples across 18 alphabets through length 60. Choose an alphabet, then use **Fit all** for the entire triangle or **Distances** for individual bounds. Select a cell or press Enter on the grid to inspect its lower and upper bounds. Expand each derivation to trace its parents, inspect the construction or exclusion and open the verification code. Earlier certificates appear separately when a stronger bound is available. The grid URL preserves your selection. Try [the length-28 construction](https://brsanch.github.io/certbounds/?q=5&n=28&k=19) and move up one row to see the change in distance.

The [current table](https://brsanch.github.io/certbounds/atlas/current.csv) gives the exact distance for 20,656 parameter combinations. [Version history](https://brsanch.github.io/certbounds/atlas/) includes the previous table (14,767 exact) and the original table (14,754 exact). The atlas verifier reuses earlier machine-checked bounds and 205 purity records checked by the registry and archive verifiers. It checks the new computations and applies the mathematical reductions in the paper. Individual certificates carry L2 (independent checker) or L3 (Lean kernel) labels. See [three-site repairs](https://doi.org/10.5281/zenodo.25509602) and [the distance atlas](https://doi.org/10.5281/zenodo.25509625) for the arguments and verification archives.

The [evidence panel for the length-28 example](https://brsanch.github.io/certbounds/?q=5&n=28&k=19#evidence) pairs the distance-five construction with its Lean upper bound. The evidence files at `/api/evidence/q<q>.json` map `n-k` keys to proof identifiers for each side and include their parent nodes. Files at `/api/evidence/inputs-q<q>.json` store the raw inputs as JSON strings to preserve exact integers.

## Expanded bounds through length 256

The [standalone archive](tables/expanded/) gives matching lower and upper bounds in **47,692** of 169,672 cells. The site's `/expanded/` view takes the largest lower bound and smallest upper bound across this archive, `tables/atlas.csv` and the core `cells/` records. This gives **48,264 exact cells**, 121,408 open intervals and zero conflicts. The earlier atlas, core records and `tables/extended/` remain separate.

| Alphabet q | Maximum length n | Cells per alphabet |
| --- | ---: | ---: |
| 2 | 256 | 33,152 |
| 3, 4, 5 | 160 | 13,040 |
| 7, 8, 9, 11 | 130 | 8,645 |
| 13 | 180 | 16,470 |
| 16, 17, 19, 23, 25, 27, 29, 31, 32 | 100 | 5,150 |

For example, the quotient hyperplane proof excludes distance 4 or higher at `q3-n90-k82`. The supplied matrix attains 3. Open `/expanded/?q=3&n=90&k=82#evidence` in the generated site or read `/api/expanded/paper/q3-n90-k82.json`. The latter includes the certificate and matrix. In these files the certificate's `d` is the first excluded distance and the matrix's `d` is the attained distance.

The 82 upper bounds and 32 attaining matrices come from Bryan Sanchez, *Shadow packing and quotient hyperplanes for additive quantum stabilizer codes*, [DOI 10.5281/zenodo.25784456](https://doi.org/10.5281/zenodo.25784456), [shadow-quotient-quantum-bounds v1.1.0](https://github.com/Brsanch/shadow-quotient-quantum-bounds/tree/baad3fa96df8f5355d745755c40f69fcd256d2df). The six files for these bounds and matrices are unchanged from v1.0.0. The 714 feasible relaxations added in v1.1.0 do not establish code existence or change an endpoint. The [archived v1.0.0 verifier](tables/expanded/horizon/shadow/verify.py) checks the proofs independently of the historical comparison values.

The site emits `/api/expanded/summary.json`, `/api/expanded/bounds.json` and one feed per alphabet, such as `/api/expanded/q13.json`. Each cell retains the form `[lower, upper, source]`. For q = 2 and 3 the separate `paper_bounds` index maps published cases to their batch, upper bound, match flag and line in the comparison CSV. The source tag describes the interval's origin. An exact interval has equal endpoints.

To check the complete standalone archive offline, run `tables/expanded/verify.sh --with-tests` from the repository root. Read the [archive instructions](tables/expanded/README.md) for the inputs and replay stages.

## Verified Highlights (`q ∈ {2, 3, 4, 5, 7, 8, 9}`, `n ≤ 30`)

See the live parameter index at <https://brsanch.github.io/certbounds/highlights/> (machine-readable feed at `/api/highlights.json`). All counts below are checked offline in CI; no claim of priority is made.

- **Grid and literature coverage.** All 3,465 cells have certified lower and upper bounds. Individual L2/L3 certificates establish 2174 exact distances, with 375 for qubits, 276 for qutrits, 304 for ququarts, 273 for ququints, 314 for `q = 7`, 304 for `q = 8`, and 328 for `q = 9`. All 231 cells through length 11 for `q ∈ {2, 3, 4}`, all 54 cells through length 9 for `q = 5`, and all 270 cells through length 12 for `q ∈ {7, 8, 9}` are exact. The remaining 1,291 grid cells have certified intervals. Across 59 indexed papers the registry certifies 2,180 of 2,180 numerical bound occurrences and 123 of 125 whole claims. Two aggregate classifications remain literature-cited.
- **[Higher-alphabet stabilizer grids (`q ∈ {7, 8, 9}`, `n ≤ 30`)](scripts/certify_higher_q_codes.py).** Exact CSS and weighted Hermitian generalized Reed-Solomon checks, constacyclic and block-unitary Hermitian codes over GF(49), GF(64), and GF(81), circulant GF(`q`) graph states, propagation, and 1,485 Lean 4 L3 Singleton bounds certify all 1,485 higher-alphabet cells (`946` exact across `q = 7, 8, 9`, all `n ≤ 12` exact) — including `[[17, 1, 9]]_7`, `[[24, 12, 7]]_7`, `[[25, 13, 7]]_7`, `[[13, 1, 7]]_8`, `[[24, 12, 7]]_8`, `[[16, 2, 8]]_9`, `[[20, 8, 7]]_9`, `[[28, 16, 7]]_9`, `[[30, 18, 7]]_9`, and stabilizer AME states `[[12, 0, 7]]_7`, `[[14, 0, 8]]_7`, `[[15, 0, 8]]_7`, `[[12, 0, 7]]_8`, `[[15, 0, 8]]_8`, `[[17, 0, 9]]_8`, `[[12, 0, 7]]_9`, `[[14, 0, 8]]_9`, and `[[15, 0, 8]]_9`.
- **[Ququint stabilizer grid (`q = 5`, `n ≤ 30`)](scripts/certify_ququint_codes.py).** Exact CSS and Hermitian generalized Reed-Solomon checks, constacyclic Hermitian codes over GF(25), circulant and two-block GF(5) graph states, PG(3, 25) ovoid caps, Hermitian curve evaluation codes, propagation, 483 Lean 4 L3 Singleton bounds and 12 exact rational Rains shadow LP duals (`n = 27..30`) certify all 495 ququint cells, with 273 exact cells — including `[[17, 1, 9]]_5`, `[[13, 1, 7]]_5`, `[[26, 16, 6]]_5`, `[[29, 21, 4]]_5`, `[[30, 22, 4]]_5`, and stabilizer AME states `[[7, 0, 4]]_5`, `[[8, 0, 5]]_5`, `[[9, 0, 5]]_5`, `[[10, 0, 6]]_5`, `[[11, 0, 6]]_5`, `[[13, 0, 7]]_5`, and `[[17, 0, 9]]_5`.
- **[Seven ternary checks](docs/design/ternary_rank7.md).** One length bound gives seven exact distances. For every length 23 through 29 with `k = n − 7`, the maximum distance is three.
- **[Eleven ternary checks](docs/design/ternary_rank11.md).** The maximum distance is five for both `[[22, 11]]_3` and `[[23, 12]]_3`.
- **[Binary cubic signs](docs/design/binary_cubic.md).** Signed weight sums give five exact distances. The maximum is four at (25, 13) and (26, 14), five at (25, 11) and (26, 12), and six at (28, 11). The two intervals at (26, 9) and (27, 10) narrow from 5–7 to 5–6.
- **[Thirteen ternary checks](docs/design/ternary_rank13.md).** The maximum distance is six for `[[14, 1]]_3` and `[[16, 3]]_3`. The same upper bound narrows seven more intervals to 5–6 for lengths 18 through 24 with `k = n − 13`. The proof covers degenerate additive stabilizers.
- **[A single short stabilizer](docs/design/binary_singleton_phase.md).** The maximum distance for `[[21, 7]]_2` is five. The exclusion of distance six uses a signed second moment and exact character inequalities. The site shows the first impossible distance and links to evidence for each certified upper bound.
- **[Binary projection parity](docs/design/binary_projection_split.md).** The maximum distance for `[[23, 9]]_2` is five. At distance six, parity forces a stabilizer word of weight 1, 4 or 5. Exact integer duals exclude all three cases, including degenerate codes.
- **[Additional stabilizer matrices](scripts/certify_additional_rows.py).** Twenty-nine [source matrices](evidence/literature-matrices/additional-rows.json) and three qutrit propagation steps raise 32 lower bounds. The binary `[[22, 9, 5]]_2` and ququart `[[16, 2, 7]]_4` constructions attain certified ceilings.
- **[Stabilizer matrices](scripts/certify_stabilizer_rows.py).** Six tabulated matrices, a ternary double-circulant state and three propagation steps improve ten lower bounds. Four match certified upper bounds at `[[16, 4, 5]]_2`, `[[14, 4, 5]]_3`, `[[26, 15, 5]]_3` and `[[28, 23, 3]]_3`. The [source rows](evidence/literature-matrices/stabilizer-rows.json) and the script reproduce the witnesses offline.
- **[Additive ququart Singleton exclusions](docs/design/ququart_spectrum.md).** Binary subspace enumeration, alternating forms and exact LP duals improve 27 upper bounds. Seventeen now meet certified lower bounds, including `[[10, 2, 4]]_4` and `[[14, 0, 7]]_4`. Ten intervals remain open in this group. The proof allows degeneracy for positive dimension and assumes only binary additivity.
- **Additive ququart ceilings (`q=4`, [ququart_arc.md](docs/design/ququart_arc.md), [ququart_short.md](docs/design/ququart_short.md)):** excluding 18 four-dimensional binary subspaces in dimension 16 with every four summing directly certifies `d ≤ t` (including degeneracy) for 13 additive ququart parameters, including seven exact distances — `[[18, 10, 4]]_4`, `[[19, 9, 5]]_4`, `[[19, 11, 4]]_4`, `[[20, 8, 6]]_4`, `[[20, 10, 5]]_4`, `[[21, 7, 7]]_4`, `[[21, 9, 6]]_4` — and six narrowed intervals — `[[22, 6, 7-8]]_4`, `[[22, 8, 6-7]]_4`, `[[23, 7, 7-8]]_4`, `[[24, 6, 8-9]]_4`, `[[25, 5, 9-10]]_4`, `[[26, 4, 9-11]]_4`. Binary matrix projections certify `[[7, 1, 3]]_4` and `[[8, 0, 4]]_4`. Scoped F4-linear Singleton exclusions (`19` ceilings, [ququart_linear.md](docs/design/ququart_linear.md)) are recorded separately in `subfamily_bounds`.
- **Qutrit stabilizer ceilings (`q=3`):** three-site shortening certifies `[[11, 2, 4]]_3` ([ternary_shortening.md](docs/design/ternary_shortening.md)); coupled planes certify pure states `[[11, 0, 5]]_3` and `[[15, 0, 7]]_3` ([ternary_planes.md](docs/design/ternary_planes.md)); projection and partial-spread duals certify `[[11, 3, 4]]_3`, `[[11, 5, 3]]_3`, `[[29, 24, 2]]_3`, and `[[30, 23, 3]]_3` ([ternary_projection.md](docs/design/ternary_projection.md), [ternary_spread.md](docs/design/ternary_spread.md)).
- **Qubit stabilizer ceilings (`q=2`):** case-split, refined-shadow, section, residue, and shadow-pair exact integer duals certify `[[13, 0, 5]]_2`, `[[13, 5, 3]]_2`, `[[14, 3, 4]]_2`, `[[15, 4, 4]]_2`, `[[15, 7, 3]]_2`, `[[16, 8, 3]]_2`, `[[17, 6, 4]]_2`, `[[18, 12, 2]]_2`, `[[19, 0, 7]]_2`, `[[19, 8, 4]]_2`, `[[19, 13, 2]]_2`, `[[22, 14, 3]]_2`, `[[25, 0, 8-9]]_2`, `[[27, 15, 4]]_2`, and `[[28, 14, 5]]_2` ([binary_stabilizer_cases.md](docs/design/binary_stabilizer_cases.md), [refined_shadow.md](docs/design/refined_shadow.md), [binary_sections.md](docs/design/binary_sections.md), [residue.md](docs/design/residue.md)).
- **Direct additive & algebraic constructions:** verified witnesses include `[[30, 16, 5]]_2`, `[[14, 7, 4]]_3`, `[[11, 3, 5]]_4`, `[[17, 5, 7]]_4`, `[[24, 8, 8]]_4`, `[[28, 16, 6]]_4`, `[[30, 18, 6]]_4`, and `[[30, 5, 11-13]]_4` ([frobenius.md](docs/design/frobenius.md), [elliptic.md](docs/design/elliptic.md), [arcs.md](docs/design/arcs.md), [trace32.md](docs/design/trace32.md), [binary_quotients.md](docs/design/binary_quotients.md), [signed_orbits.md](docs/design/signed_orbits.md)).

## What it is

CertBounds separates literature claims (cited to their original papers) from CI-verified official records. It provides:

- **Grid cells** (`cells/q=QQ/n=NNNN/k=KKKK.yaml`). Each cell keeps two separate layers. `claimed` holds literature or imported bounds. `certified` holds bounds accepted by deterministic CI checkers: `L2` is certificate-checked (stabilizer tableau + LRAT/LPR UNSAT proof, [exact support ranks](docs/design/cut_rank.md), `class_nonexistence_lrat`, exact rational `lp_farkas_exact` duals (including [binary cases](docs/design/binary_stabilizer_cases.md), [refined shadows](docs/design/refined_shadow.md), [binary sections](docs/design/binary_sections.md), [ternary projections](docs/design/ternary_projection.md), [coupled planes](docs/design/ternary_planes.md) and [three-site shortening](docs/design/ternary_shortening.md)), or verified propagation), and `L3` is a Lean 4 kernel-checked theorem whose statement CI regenerates from the cell's parameters and compares against the named declaration (quantum Singleton bounds, constructive stabilizer witnesses, and propagation replay theorems). The cut-rank proof must be pure except for binary `fq_linear` tableaux with `k > 0` and at most 1,000,000 sets of `d − 1` sites. In that case the checker also accepts equality of the shortened normalizer and stabilizer on every such set.
- **Per-paper claims** (`claims/<arxiv|doi>/<id>/...yaml`). Atomic claims from preprints and papers, keyed strictly by persistent identifier (`arXiv`, `DOI`, or repository commit). Each carries a status of `literature-cited`, `reproduced`, `certified`, or `could-not-reproduce`, along with verification records and neutral, evidence-anchored disputes.
- **Content-addressed certificates** (`certificates/sha256/..` plus SHA-256-pinned GitHub Release `.lrat.zst` assets for oversized proofs), checked in CI by deterministic, fail-closed verifiers.
- **Extended bounds sidecar (`tables/extended/`).** A standalone, independently verifiable archive covering `18` prime-power alphabets (`q ∈ {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32}`) and `1 ≤ n ≤ 60` (`34,020` cells, `1,446` canonical-RREF raw $\mathbb{F}_p$-symplectic check-matrix witnesses, `1,318` exact-$\mathbb{Q}$ Shor–Laflamme + Rains shadow Farkas dual certificates, `33,750` topological propagation edges, `0` conflicts). Native `cells/`, `certificates/`, `claims/`, and `lean/` stay untouched; the static site preserves the previous monotone interval union (`max(d_lower)`, `min(d_upper)`) at `/extended/` and `/api/extended/{summary,bounds}.json` (`14,767` exact across all `34,020` cells; `2,339` exact at `n ≤ 30`, tightening `534` `d_lower` bounds over `v1.2` with `0` conflicts and `0` regressions). Verify offline with `tables/extended/verify.sh --jobs 4 --with-tests` (also run in `.github/workflows/verify-extended.yml` with an 8-way sharded matrix).

Run `.venv/bin/python scripts/certify_finite_exclusions.py` to reproduce the 16 upper bounds from seven or eleven ternary checks and binary cubic signs. Each L2 proof combines a finite exclusion at the first forbidden distance with an exact integer LP dual for larger distances. The ternary checks require C++17. The seven-check replay uses unsigned 128-bit integers and can take tens of minutes. Set `CERTBOUNDS_RANK7_WORKERS=2` to run the two disjoint seed classes concurrently. These bounds cover unassisted additive stabilizers including degenerate codes. Earlier bounds retain their original scope in cell history.

The [signed orbit witness](docs/design/signed_orbits.md) and [coupled plane exclusions](docs/design/ternary_planes.md) can be regenerated with `.venv/bin/python scripts/certify_rank_seven.py`. The [ternary (11,2) ceiling](docs/design/ternary_shortening.md) uses a separate executable proof regenerated by `.venv/bin/python scripts/certify_ternary_shortening.py`. Full replay requires a C++17 compiler (`c++`, GCC or Clang) for the finite plane checks.

The [additive ququart spectrum checker](docs/design/ququart_spectrum.md) replays the finite exclusions offline using Python and C++17. Run `.venv/bin/python scripts/certify_ququart_spectrum.py` to regenerate the 27 duals. Each cell retains its earlier Singleton proof in history.

The [binary subspace arc exclusion](docs/design/ququart_arc.md) gives thirteen ququart stabilizer ceilings. Run `.venv/bin/python scripts/certify_ququart_arc.py` to regenerate them. Replay needs a C++17 compiler named `c++`.

The [linear-family exclusions](docs/design/ququart_linear.md) apply to F4-linear codes. The grid keeps those ceilings in the corresponding subfamily records.

## Layout

```
schemas/      JSON Schemas (Draft 2020-12, v1.2): common, cell, claim, certificate, paper
cells/        one YAML file per (q, n, k) cell
claims/       per-paper claim records + paper.yaml headers
certificates/ content-addressed *.cert.json and *.lrat
checkers/     check_schema_and_policy.py, check_stabilizer.py, gen_distance_cnf.py, check_propagation.py
lean/         Lean 4.29: CertBounds L3 library (Singleton bound, comparator) and vendored QeccFarkas duals
tests/        mutant suite, schema/semantic tests, release-asset tests, and policy-linter regression suite
docs/design/  v1.2 design/math specification, agent protocol & policy linter spec, and milestone notes
docs/mockups/ UI wireframes (grid, cell drawer, paper-claims scorecard)
tables/extended/ standalone raw-matrix + exact-Q Farkas extended archive (18 alphabets, n <= 60)
tables/expanded/ standalone expanded bounds archive (18 prime powers, 169,672 cells through n = 256)
```

## Milestones Implemented

1. v1.2 schemas with Round 3 residual fixes and the fail-closed schema + semantic + policy linter.
2. Small-`n` certificate and class-nonexistence checkers, `./certify` CLI, and GitHub Actions CI (`verify` + `lean` jobs).
3. Seeded `q=3` and `q=4` cells and per-paper claims from `Brsanch/qutrit-stabilizer-ame` and `Brsanch/ququad-qmds-classification` (with `proofs-v1` and `proofs-v2` Release assets).
4. Deterministic static grid site, per-paper claims scorecards, and machine-readable `/api/*.json` feeds + `llms.txt`.
5. Full `q ∈ {2, 3, 4, 5, 7, 8, 9}` (`1 ≤ n ≤ 30`) grid coverage (`3,465` cells) and identifier-indexed `arXiv` and `DOI` per-paper claim scorecards.

## Running the gate and tests

Run the unit test suite, schema + policy gate, and full offline verification gate from the repository root:

```bash
.venv/bin/pytest -q
.venv/bin/python checkers/check_schema_and_policy.py --all --require-certificates
./certify verify-diff
```

## Static site generation

Build the deterministic static views, JSON and CSV feeds (`/api/*.json`, `/api/*.csv`), `sitemap.xml`, `robots.txt`, copied schemas, and `llms.txt` into the gitignored `site/_build/` directory:

```bash
./certify site
# or:
make site
```

In `cells.csv` and `left-to-certify.csv`, split `literature_citations` on semicolons, then percent-decode each entry once. Literal percent signs and semicolons inside identifiers become `%25` and `%3B`. JSON keeps the original identifiers.

Preview locally on `http://127.0.0.1:8000/` (builds first, serves `site/_build/` on localhost; stop with `Ctrl-C`):

```bash
./certify site --serve
# or:
make site-preview
# custom port:
make site-preview PORT=8080
```

Policy-lint the generated site output:

```bash
.venv/bin/python checkers/check_schema_and_policy.py site/_build
```

To certify a stabilizer generator file with `cadical` (LRAT) and `cake_lpr`:

```bash
./certify code --q 2 --generators tests/fixtures/m2/q2_n5_k1.generators.yaml --d-target 3 --solve-lrat
```

To build or verify the pinned `cake_lpr` proof checker (`https://github.com/tanyongkiam/cake_lpr.git`, commit `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2`, checksums in `scripts/cake_lpr.sha256`):

```bash
scripts/install_cake_lpr.sh
```

To hash additional 2-to-6-token phrases for `checkers/venue_hashes.txt` without writing plaintext names to disk:

```bash
.venv/bin/python checkers/check_schema_and_policy.py --hash-venues
```

## License

CertBounds is dual-licensed. SPDX identifiers: `MIT` for software and
`CC-BY-4.0` for data.

**Software — [MIT](LICENSE).** This covers the checkers, `./certify` CLI,
scripts, site generator, templates, Lean sources, and the other software in
this repository.

**Data — [CC BY 4.0](LICENSE-DATA).** This covers:

- `cells/` grid-cell records
- `claims/` per-paper claim and paper records
- `certificates/` content-addressed certificate records and in-repo LRAT proofs
- generated site pages and machine-readable feeds (`site/_build/`, including
  `/api/*.json` and `/api/*.csv`)
- GitHub Release proof assets (`proofs-v1`, `proofs-v2`, and later proof
  releases)

### Attribution

When you use the data, cite CertBounds (see [CITATION.cff](CITATION.cff)) and
the original papers identified on each cell or claim.
The [AI disclosure log](AI_DISCLOSURE.md) records the tools used and their roles.

## Citation policy

Sources are cited strictly by persistent identifiers (`arXiv`, `DOI`, or repository commit). Periodical, conference, and publisher names never appear in records, docs, or commit messages, and CI enforces this.
