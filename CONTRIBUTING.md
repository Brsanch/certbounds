# Contributing to CertBounds

CertBounds is a CI-verified registry of machine-checked `[[n, k, d]]_q` quantum error-correcting code bounds and identifier-indexed per-paper claims.

## Local Gate (Required Before Any PR)

Run the full gate offline from the repository root; every command must exit `0`:

```bash
.venv/bin/pytest -q
.venv/bin/python checkers/check_schema_and_policy.py --all --require-certificates
./certify verify-diff
```

## Commit-Header Format

Use a venue-free conventional header matching `llms.txt`:

- Cell certifications:
  `certify(q=4,n=11,k=3): L2 d>=5 via stabilizer+LRAT`
- Paper claim records:
  `claim(arxiv:2610.36700#table-8-q2-n93-k5): L1 reproduced`
- Tooling / schema / docs maintenance:
  `schemas: ...` / `checkers: ...` / `docs: ...`

## Citation & Tone Rules (CI-Enforced)

- Cite sources strictly via persistent identifiers: unversioned `arxiv` (+ separate `version`), `doi`, `codetables_url`, or `repo_url` + `commit`. Never include periodical, conference, or publisher names in YAML, JSON, Markdown, SVG, Lean, tests, or commit messages.
- Keep all notes and `DisputeEntry.diagnostic_note` entries strictly factual, neutral, and anchored to a concrete verifiable token (`sha256:<hex>`, `rank <N>`, `weight <N>`, `exit code <N>`, `UNSAT`, `SAT`, or `checksum <hex>`).
- Never commit secrets, tokens, or credentials.
