# CertBounds

Machine-checked minimum distance bounds for `[[n, k, d]]_q` quantum codes — covering qubit and qudit stabilizer codes and general quantum error-correcting codes — paired with an identifier-keyed per-paper claims view. CertBounds separates literature claims from CI-verified official records backed by SAT/LRAT (`cake_lpr`) proofs, finite-field rank checks, rational duals, propagation and Lean 4 kernel theorems.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24740076.svg)](https://doi.org/10.5281/zenodo.24740076)

**Live site:** <https://brsanch.github.io/certbounds/> (static, free GitHub Pages; JSON/CSV feeds under `/api/`, agent summary at `/llms.txt`).

**DOI:** concept [10.5281/zenodo.24740076](https://doi.org/10.5281/zenodo.24740076) (all versions); this version (`v1.0.0`) [10.5281/zenodo.24740085](https://doi.org/10.5281/zenodo.24740085).

**Status:** v1 (`schema_version: "1.2"`). Includes Draft 2020-12 JSON Schemas, cross-file semantic validator, venue-free and neutral-tone policy linter, small-`n` GF(`q`) stabilizer checker, pinned `qecc-dist-cnf-v1.2` and `graph_state_selfdual_v1` CNF emitters, `cake_lpr` UNSAT verification (with SHA-256-pinned GitHub Release asset support), exact rational LP Farkas dual checker, propagation checker, Lean 4 `QeccFarkas` axiom gate, Lean 4 quantum Singleton and constructive/replayed witness theorems with an L3 declaration comparator, full `q=2`, `q=3`, and `q=4` (`n ≤ 30`) cell coverage and per-paper claims, and deterministic static site generator.

## What it is

CertBounds separates literature claims (cited to their original papers) from CI-verified official records. It provides:

- **Grid cells** (`cells/q=QQ/n=NNNN/k=KKKK.yaml`). Each cell keeps two separate layers. `claimed` holds literature or imported bounds. `certified` holds bounds accepted by deterministic CI checkers: `L2` is certificate-checked (stabilizer tableau + LRAT/LPR UNSAT proof, [exact pure cut ranks](docs/design/cut_rank.md), `class_nonexistence_lrat`, exact rational `lp_farkas_exact` duals (including [binary cases](docs/design/binary_stabilizer_cases.md), [refined shadows](docs/design/refined_shadow.md), [binary sections](docs/design/binary_sections.md), [ternary projections](docs/design/ternary_projection.md) and [coupled planes](docs/design/ternary_planes.md)), or verified propagation), and `L3` is a Lean 4 kernel-checked theorem whose statement CI regenerates from the cell's parameters and compares against the named declaration (quantum Singleton bounds, constructive stabilizer witnesses, and propagation replay theorems).
- **Per-paper claims** (`claims/<arxiv|doi>/<id>/...yaml`). Atomic claims from preprints and papers, keyed strictly by persistent identifier (`arXiv`, `DOI`, or repository commit). Each carries a status of `literature-cited`, `reproduced`, `certified`, or `could-not-reproduce`, along with verification records and neutral, evidence-anchored disputes.
- **Content-addressed certificates** (`certificates/sha256/..` plus SHA-256-pinned GitHub Release `.lrat.zst` assets for oversized proofs), checked in CI by deterministic, fail-closed verifiers.

The [binary subspace arc exclusion](docs/design/ququart_arc.md) gives thirteen ququart stabilizer ceilings. Run `.venv/bin/python scripts/certify_ququart_arc.py` to regenerate them. Replay needs a C++17 compiler named `c++`.

The [signed orbit witness](docs/design/signed_orbits.md) and [coupled plane exclusions](docs/design/ternary_planes.md) can be regenerated with `.venv/bin/python scripts/certify_rank_seven.py`. Full replay requires a C++17 compiler (`c++`, GCC or Clang) for the finite plane checks.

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
```

## Milestones Implemented

1. v1.2 schemas with Round 3 residual fixes and the fail-closed schema + semantic + policy linter.
2. Small-`n` certificate and class-nonexistence checkers, `./certify` CLI, and GitHub Actions CI (`verify` + `lean` jobs).
3. Seeded `q=3` and `q=4` cells and per-paper claims from `Brsanch/qutrit-stabilizer-ame` and `Brsanch/ququad-qmds-classification` (with `proofs-v1` and `proofs-v2` Release assets).
4. Deterministic static grid site, per-paper claims scorecards, and machine-readable `/api/*.json` feeds + `llms.txt`.
5. Full `q ∈ {2, 3, 4}` (`1 ≤ n ≤ 30`) grid coverage (`1,485` cells) and identifier-indexed `arXiv` and `DOI` per-paper claim scorecards.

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

## Citation policy

Sources are cited strictly by persistent identifiers (`arXiv`, `DOI`, or repository commit). Periodical, conference, and publisher names never appear in records, docs, or commit messages, and CI enforces this.
