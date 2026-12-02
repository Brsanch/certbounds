# Milestone 4 Static Site Notes

Date: 2026-12-01  
Scope: deterministic static site generator + machine-readable feeds for v1 (`q in {2, 3, 4}`, `n = 1..30`, `0 <= k <= n`). Generates static files under `site/_build/`; no auto-deploy workflow is configured in CI.

## Build & Local Preview Commands

- Build into gitignored `site/_build/`:
  - `./certify site` (supports `--out <dir>`)
  - `make site` (thin wrapper around `./certify site`; supports `OUT=<dir>`)
- Single local preview command (builds and serves `site/_build/` on `http://127.0.0.1:8000/`):
  - `./certify site --serve` (override bind/port with `--host` and `--port`, or skip rebuild with `--no-build`)
  - `make site-preview` (default `HOST=127.0.0.1`, `PORT=8000`; stop with `Ctrl-C`)
- Policy-lint the generated site output:
  - `.venv/bin/python checkers/check_schema_and_policy.py site/_build`

## What Is Generated Under `site/_build/`

Running `./certify site` validates all loaded cells, claims, and paper headers against the v1.2 schemas and semantic rules, then deterministically emits **52 files** (byte-identical across repeated builds, no wall-clock timestamps, no network calls, no local host paths):

1. **Views (aligned with `docs/mockups/grid-view.svg`, `cell-drawer.svg`, `paper-claims-scorecard.svg`):**
   - `index.html` (defaults to `q=4` grid) and `q2/index.html`, `q3/index.html`, `q4/index.html`.
   - Grid coverage is strictly `q in {2, 3, 4}`, `n = 1..30`, `0 <= k <= n` (**495 valid `(n, k)` slots per `q`**, **1,485 total**). Pills for `q=5, 7, 8` appear disabled in navigation and no grids are emitted for them.
   - `q=2` has 0 seeded cells and all 495 slots render empty with zero invented bounds.
   - `cells/<cell_id>/index.html` (29 standalone static Cell Drawer pages) plus an interactive client-side drawer on every grid page driven by `/api/grid-q<q>.json`.
   - `papers/index.html` and per-paper scorecards `papers/doi/10.5281/zenodo.24603361/index.html` and `papers/doi/10.5281/zenodo.24613225/index.html`, using only the four v1.2 statuses (`certified`, `reproduced`, `literature-cited`, `could-not-reproduce`).
   - `assets/style.css` and `assets/app.js` copied from committed `site/assets/`.
2. **Machine-readable feeds, schemas, and `llms.txt` (Agent Protocol §1.1 / §1.3):**
   - `llms.txt` — verbatim copy of repo-root `llms.txt` (< 1,500 tokens, uses `literature-cited-claims.json`).
   - `schemas/{common,cell,claim,certificate,paper}.schema.json` — verbatim copies of the five v1.2 Draft 2020-12 JSON Schemas.
   - `api/index.json` — global counts, per-`q` certified ratios, paper summaries, endpoint map, and local `git log` commit list (`latest_merged_prs` / `recent_commits`, zero GitHub API calls).
   - `api/gaps.json` — 21 open certification targets where `claimed` is strictly tighter than `certified`, sorted by ascending `(q^n, n, k)` and embedding schema-valid cell records.
   - `api/literature-cited-claims.json` — 7 claims with `status: "literature-cited"`, sorted by ascending `(q, n, d)` then descending `year`, embedding schema-valid claim records.
   - `api/grid-q2.json` (~4.4 KB gzipped), `api/grid-q3.json` (~10.2 KB gzipped), `api/grid-q4.json` (~10.2 KB gzipped) — all well below the 40 KB gzipped target.
   - `api/papers/doi/10.5281/zenodo.24603361.json` and `api/papers/doi/10.5281/zenodo.24613225.json` — full per-paper scorecards embedding schema-valid `paper` and `claim` records.

## Honesty, CodeTables Credit & Policy Linting

- **Honesty:** Only YAML bounds with `trust_level in {"L2", "L3"}` are rendered as certified, and `Exact L2/L3` (`EXACT d = ...`) requires both `certified.d_lower` and `certified.d_upper` to be certified, equal, and free of any `claimed` gap. On the current seed, **6 cells** (`q3-n2-k0`..`q3-n7-k0`) are Exact L2, **14 additional cells** have L2 `certified.d_lower` with uncertified `d_upper`, and **0 cells** claim L3. Whenever `certified.d_lower` or `certified.d_upper` is absent on a cell, the drawer renders any present `claimed` scope for that uncertified side so narrower claimed scopes remain visible.
- **CodeTables.de L0 baseline credit:** Every grid JSON cell entry (all 1,485 slots) and every Cell Drawer includes Markus Grassl / CodeTables.de credit and a per-cell deep link `https://www.codetables.de/QECC.php?q={q^2}&n={n}&k={k}` (matching CodeTables' additive `GF(q^2)` table convention: `q=4` for qubits, `q=9` for qutrits, `q=16` for ququarts) plus `https://www.codetables.de/citation.php`, while labeling `codetables_import` provenance only when present in the cell YAML.
- **Policy linter (`checkers/check_schema_and_policy.py`):** Scans `.html`/`.htm`, `.svg`, `.lean`, `CITATION.cff`, YAML comments and dict keys, non-certificate `.json`, `.css`, and `.js` without weakening any venue or neutral-tone rule. `_build` and `_site` are ignored during `--all` while explicit directory scans (`check_schema_and_policy.py site/_build`) lint every generated file.
- **CI (`.github/workflows/verify-pr.yml`):** Runs `./certify site` and `python checkers/check_schema_and_policy.py site/_build` inside the `verify` job alongside the `lean` axiom gate job. No auto-deploy workflow exists.
