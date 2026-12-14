# Agent notes for CertBounds

CertBounds is a public, CI-verified registry of machine-checked `[[n, k, d]]_q` quantum error-correcting code bounds and identifier-indexed per-paper claims. Official records are L2 (certificate-checked) and L3 (Lean 4 kernel-checked). Literature imports stay in the `claimed` layer or as `literature-cited` claims.

## Canonical instructions

Do not invent rules from this file. Follow:

- [`llms.txt`](llms.txt) — soundness rules, contribution flow, and commit-header format
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — local gate, citation, and tone policy

Schemas (Draft 2020-12, `schema_version: "1.2"`) live in [`schemas/`](schemas/): `common`, `cell`, `claim`, `certificate`, and `paper`.

## Setup and tests

Python 3.11 or newer, as declared in `pyproject.toml`. Full replay needs a C++17 compiler named `c++` (GCC or Clang) for the coupled plane checks. From the repository root:

```bash
python3 -m venv .venv
.venv/bin/pip install -e ".[dev]"
```

Then (the first command is also `make test`):

```bash
.venv/bin/pytest -q
.venv/bin/python checkers/check_schema_and_policy.py --all --require-certificates
./certify verify-diff
```

`./certify verify-diff` is the must-pass gate; it must exit 0 before a change is merged. `make check` also builds the site and policy-lints `site/_build`.

## Contribution flow (`./certify`)

1. Package a bound: `./certify code --q <q> --generators <path> --d-target <d> --solve-lrat --propagate`
2. Or verify a claim file: `./certify verify claims/<arxiv|doi>/<id>/<slug>.yaml`
3. Include implied lengthened, punctured, subcoded, shortened, or direct-sum children in the same change: `./certify propagate --write-derived`
4. Replay the full offline gate: `./certify verify-diff` (must exit 0)
5. Commit with a venue-free conventional header, as in `llms.txt` and `CONTRIBUTING.md`

## Soundness (summary)

- A per-code logical cap (`stabilizer_and_logical_cap`) is not a cell `certified.d_upper`.
- Raising `certified.d_lower` needs `stabilizer_and_lrat`, an exact L2 `stabilizer_cut_rank`, a lower `propagation_step`, or `lean_theorem`. The cut-rank proof must be pure except for binary `fq_linear` tableaux with `k > 0` and at most 1,000,000 sets of `d − 1` sites. In that case the checker also accepts equality of the shortened normalizer and stabilizer on every such set.
- Lowering `certified.d_upper` needs a universal certificate: `class_nonexistence_lrat`, `lp_farkas_exact`, `closed_form_bound`, `lean_theorem`, or an upper `propagation_step`.
- Keep `scope.code_family` and `scope.distance_mode` honest (`pure` when `k == 0`; do not place a narrower family bound on top-level `certified.d_upper`).

## Policy (CI-enforced)

- Never include journal, conference, or publisher names in YAML, Markdown, Lean, tests, or commit messages. Cite by `arxiv`, `doi`, or `repo_url` plus `commit`.
- Set `credits.verification[].role` to `agent` or `human_and_agent` when an agent generated or verified the certificate.
- Never commit secrets, tokens, or credentials.
- Run `./certify propagate` in the same PR as any bound change.

## SAT / CnC / proof-certificate pre-flight

Before planning or launching any SAT, cube-and-conquer, LRAT/DRAT, or PB proof run, run the portfolio cost estimator under the machine-wide resource lease and log its GO/NO-GO JSON. Do not use ad hoc size or time estimates. Follow `research-ops/scripts/CNC_ESTIMATE.md` from the portfolio root. The estimator `research-ops/scripts/cnc_estimate.py` exits 70 without the required lease.
Reuse the already-built verified-checker toolchain; do not rebuild it:
- `cake_pb_cnf` in `~/src/cakepb/cnf`
- VeriPB 3 in `~/src/VeriPB3`
- BreakID with VeriPB logging, plus a VeriPB Kissat, in `~/src/certsym-artifact`

Inside the portfolio, follow `team/standards/PLAYBOOK.md` from the portfolio root. Repository rules extend those standards.
