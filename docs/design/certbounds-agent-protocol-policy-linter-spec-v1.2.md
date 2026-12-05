# **CertBounds: Agent Protocol (`llms.txt`) & Policy Linter Specification (v1.2 — Round 2 Audit Folded)**

* **Status:** Design-only specification (no executable code, no repository initialization, no external outreach)  
* **Date:** 2026-11-30  
* **Review Stamp:** `spec-audit: independent — Round 2 findings R2-06 & R2-12 folded in v1.2; Round 3 final delta audit pending`  
* **Companion Document:** [CertBounds Unified Design & Math Specification (v1.2)](./certbounds-unified-design-math-spec-v1.2.md)

# **Part 1: Machine-Readable Agent Protocol & Verbatim `llms.txt` Design**

Following [Left to Solve (`lefttosolve2/open-math-agents`)](https://github.com/lefttosolve2/open-math-agents) while keeping v1 on zero-cost static GitHub Pages infrastructure, build-site.yml emits static JSON work queues and a root /llms.txt specification (\< 1,500 tokens) so AI research agents never scrape HTML or guess schema rules.

## **1.1 Static JSON Endpoints Emitted on Every Merge**

| Endpoint | Purpose for Agents & Scripts | Sort / Sharding Order |
| :---- | :---- | :---- |
| `/llms.txt` | Root agent instructions, CLI commands, scope honesty rules, and commit format | Single plain-text Markdown file |
| `/api/index.json` | Global cell counts, certified ratios by `q`, and latest merged PRs | Single summary object |
| `/api/gaps.json` | Open certification targets where `claimed.d_lower > certified.d_lower` or `claimed.d_upper < certified.d_upper` | Sorted by ascending `(q^n, n, k)` so tractable small-`n` gaps surface first |
| `/api/literature-cited-claims.json` | Transcribed `arXiv` / `DOI` claims still in `status: "literature-cited"` | Sorted by ascending `(q, n, d)`, then newest `year` |
| `/api/grid-q<q>.json` | Complete `(n, k)` array of `claimed` and `certified` bounds for dimension `q` | One shard per `q` (`< 40 KB` gzipped) |
| `/api/records-q<q>.json` | Full public cell record (scope, certificates, citations, credits; no history) of every populated slot of dimension `q`, keyed by `cell_id` | One file per `q`; loaded by the grid drawer next to the grid shard |
| `/api/papers/<kind>/<id>.json` | Full per-paper claim scorecard including `verifications` and `disputes` | Keyed by normalized `arxiv` or `doi` path |

## **1.2 Zero-Infra De-Duplication Protocol**

* Before starting heavy search, agents run `gh pr list --state open --search "<cell_id_or_claim_id>"`.  
* For runs expected to exceed 30 minutes, an operator or agent may open a Draft PR titled `[WIP] certify(q=...,n=...,k=...): searching d>=...` and convert it to Ready for Review once `./certify verify-diff` exits `0`. Stale drafts inactive for 72 hours are auto-closed by a scheduled workflow.

## **1.3 Verbatim `llms.txt` Template (`R2-12` Updated)**

```
# CertBounds — Machine-Checked Quantum Error-Correcting Code Bounds & Paper Claims

> Public, CI-verified registry of [[n, k, d]]_q quantum error-correcting code bounds and identifier-indexed per-paper claim verifications. Only L2 (certificate-checked) and L3 (Lean 4 kernel-checked) entries count as official records.

## Machine-Readable Feeds (Do Not Scrape HTML)
- Open grid certification gaps (smallest q^n first): /api/gaps.json
- Literature-cited paper claims queue: /api/literature-cited-claims.json
- Per-dimension grids: /api/grid-q2.json, /api/grid-q3.json, /api/grid-q4.json
- JSON Schemas (Draft 2020-12, v1.2): /schemas/common.schema.json, /schemas/cell.schema.json, /schemas/claim.schema.json, /schemas/certificate.schema.json, /schemas/paper.schema.json

## Core Soundness Rules for Agents
1. Check open PRs before running heavy search: `gh pr list --state open --search "q<q>-n<n>-k<k>"`
2. Code witness vs. cell bound:
   - A commuting logical operator L outside S of weight w (`stabilizer_and_logical_cap`) proves d(C) <= w for THAT specific code only (outcome `upper_bound_verified` or `upper_capped`, never `confirmed`). Never submit it as `certified.d_upper` on a grid cell.
   - Raising `certified.d_lower` requires explicit commuting generators + `stabilizer_and_lrat` (checked by cake_lpr against CI-generated DIMACS CNF) or `lean_theorem` / `propagation_step` (`direction: "lower"`).
   - Lowering `certified.d_upper` requires universal nonexistence across `scope.code_family` (`class_nonexistence_lrat`, `lean_theorem`, `closed_form_bound`, or `propagation_step` with `direction: "upper"` and `distance_mode: "degenerate"`).
3. Scope honesty (`scope.code_family` & `scope.distance_mode`):
   - When k == 0 (stabilizer / graph / AME states), `distance_mode` MUST be `"pure"` (since N(S) = S); `graph_state` is valid only when k == 0.
   - For prime-power qudits (e.g., q = 4), never conflate `fp_additive`, `fq_linear_stabilizer`, and `fq2_hermitian`. Narrower upper bounds belong in `subfamily_bounds`, never top-level `certified.d_upper`.
4. Batched propagation: Always run `./certify propagate` so all implied lengthened, punctured, or subcoded child cells are included in the SAME commit and PR.
5. Venue-free & neutral-tone policy (CI-enforced):
   - Cite works strictly by unversioned `arxiv` (+ separate `version`), `doi`, `codetables_url`, or `repo_url` + `commit`. Never include periodical, journal, conference, or publisher names in YAML files, Markdown, or commit messages.
   - For `could-not-reproduce` paper claims, state strictly factual checker outputs anchored to a `sha256:` digest or quantified observable (`rank <N>`, `weight <N>`, `exit code <N>`).
6. Attribution honesty: Set `credits.verification[].role` to `"agent"` or `"human_and_agent"` when an AI system generated or verified the certificate. ORCID, GitHub handle, Ed25519 pubkey, or `"anonymous"` are all accepted.

## Standard 4-Command Contribution Flow
1. Package & prove a code bound:
   `./certify code --q <q> --generators <path> --d-target <d> --solve-lrat --propagate`
2. Or author & verify a paper claim record (`claims/<arxiv|doi>/<id>/<slug>.yaml`):
   `./certify verify claims/<arxiv|doi>/<id>/<slug>.yaml`
3. Replay the full GitHub Actions gate offline (must exit 0):
   `./certify verify-diff`
4. Commit with a venue-free conventional header and open PR:
   `certify(q=4,n=11,k=3): L2 d>=5 via stabilizer+LRAT`
   `claim(arxiv:2610.36700#table-8-q2-n93-k5): L1 reproduced`
```

# **Part 2: False-Positive-Safe Venue & Neutral-Tone Linter Specification (`check_schema_and_policy.py`, `R2-06` Fixed)**

## **2.1 Scanned Surfaces**

Every CI run extracts text strings from touched cells/\*\*/\*.yaml, claims/\*\*/\*.yaml, certificates/\*\*/\*.cert.json, touched Markdown (\*\*/\*.md, llms.txt), git commit messages (base\_sha..head\_sha), and PR title/body.

## **2.2 Venue-Free Enforcement Without Storing Plain-Text Venue Names**

1. **Schema-level structural exclusion (`common.schema.json`):** `BibliographicFields` closed via `unevaluatedProperties: false` permits only identifier-based keys (`arxiv`, `version`, `doi`, `codetables_url`, `repo_url`, `commit`, `title`, `authors`, `year`, `accessed`, `credit_note`), rejecting `venue`, `booktitle`, `series`, `publisher`, `volume`, `issue`, `pages`, and `issn`.  
2. **Structural citation-metadata regexes (with repository/archive allowlist, `R2-06` fixed):**  
   * BibTeX entry types: `@(article|inproceedings|incollection|proceedings)\s*\{`.  
   * Volume/issue/page and ISSN markers: `\bISSN\s*\d{4}-\d{3}[\dX]\b`, `\bvol(ume)?\.?\s*\d+\s*,\s*(no\.?|issue|pp\.?)`, `\bpp\.?\s*\d+\s*[–-]\s*\d+\b`.  
   * Venue-attribution lead-ins with explicit non-journal allowlist (`CodeTables`, `GitHub`, `Zenodo`, `CertBounds`, `Palomar`, `arXiv`) plus document-structure exemptions (`Table`, `Section`, `Appendix`, `Figure`) and scoped case-insensitivity (**R3-03**; see `docs/design/R3-residuals.md`):  
     `\b(?i:(published|appeared|accepted|forthcoming)\s+(in|at)|submitted\s+to)\s+(?!(?i:CodeTables|GitHub|Zenodo|CertBounds|Palomar|arXiv|Table|Section|Appendix|Figure)\b)[A-Z]`  
     plus `\b(?i:proc(eedings)?\.?\s+of\s+(the\s+)?)[A-Z]`, `\b(?i:trans(actions)?\.?\s+on\s+)[A-Z]`, `\b(?i:journal\s+of\s+)[A-Z]`.  
3. **Salted SHA-256 n-gram filter (`checkers/venue_hashes.txt`):** Offline-hashed 2-to-6-token periodical names (`sha256("certbounds-venue-v1:" + ngram)`), excluding single-word mathematical nouns (`quantum`, `entropy`, `codes`, `designs`, `symmetry`, `information`, `physics`, `mathematics`) from 1-gram matching so mathematical phrases never false-fire.

## **2.3 Domain-Safe Neutral-Tone Linter (`R2-06` Fixed)**

### **Protected Technical Allowlist (Never Flagged Alone)**

`error`, `errors`, `error-correcting`, `degenerate`, `degeneracy`, `defect`, `fault`, `fault-tolerant`, `erasure`, `corrupt`, `syndrome`, `violation`, `invalid`, `false`, `unsatisfiable`, `UNSAT`, `contradiction`, `conflict`, `fail`, `failed`, `failure`, and `LRAT/LPR/SAT/UNSAT/clausal refutation`.

### **Hard-Blocked Accusatory Vocabulary (Word-Boundary Case-Insensitive, Expanded Stems)**

* **Integrity / intent accusations:** `fraud\w*`, `fabricat\w*`, `plagiari\w*`, `dishonest\w*`, `decepti\w*`, `hoax\w*`, `fake\w*`, `forged`, `bogus`, `sham`, `misconduct`.  
* **Competence / pejorative adjectives:** `sloppy`, `careless\w*`, `incompetent\w*`, `reckless\w*`, `amateur(ish)?`, `junk`, `garbage`, `trash`, `nonsense`, `absurd\w*`, `ridiculous\w*`, `useless`, `worthless`, `embarrassing`.  
* **Overclaiming verdict verbs:** `debunk\w*`, `refut(e|es|ed|ing|ation)` (exempt when immediately preceded by `LRAT`, `LPR`, `SAT`, `UNSAT`, or `clausal`), `falsif(y|ied|ies|ying|ication)` (exempting `falsifiable`), `retract\w*`.

### **Context-Paired Subject+Judgment Regex (`R2-06` Fixed — Handles `arXiv:` / `doi:` Colons and Internal Dots Without False-Firing on `false` / `invalid`)**

```
(?i)\b(paper|preprint|manuscript|author|authors|work|study|claim|theorem|lemma|table|result)\b(?:[^.;\n]|\.(?=\S)){0,80}\b(is|are|was|were|seems|appears)\s+(completely\s+|plainly\s+|clearly\s+|simply\s+|obviously\s+)?(wrong|incorrect|broken|flawed|mistaken|erroneous|untrue)\b
```

| Blocked Phrasing (Verified Caught) | Allowed Neutral Rewrite (Verified Pass) |
| :---- | :---- |
| `"Table 2 in arXiv:XXXX.XXXXX is wrong; the distance is actually 4."` | `"For the generator polynomial transcribed from Table 2 of arXiv:XXXX.XXXXXv1, check_stabilizer.py found weight 4 operator outside S (sha256:9c41a2b3)."` |
| `"The authors made a careless algebra mistake in Theorem 3.1."` | `"Evaluating the construction parameters in Theorem 3.1 at (q=4, n=11, k=3) yields rank 15 rather than 16 (sha256:8a10f2c4; literal v1 transcription)."` |
| `"We refuted the claimed [[93,5,21]] code."` | `"Status set to could-not-reproduce (outcome: upper_capped): explicit logical witness weight 20 verified in CI (sha256:2c4b91e0)."` |
| `"Published in [Periodical Name], Vol. 44, pp. 1369-1387 (1998)."` | `"Source: arXiv:quant-ph/9608006 / doi:10.1109/18.681315 (1998); parameters appeared in CodeTables.de."` |

## **2.4 Quantified Evidence Anchor on `DisputeEntry.diagnostic_note` (`R2-06` Fixed)**

`diagnostic_note` MUST match at least one concrete verifiable token (bare English `"weight"` or `"literal"` no longer passes):

```
(sha256:[0-9a-f]{8,64}|\b(rank|weight|exit code)\s*(=|==|:)?\s*\d+\b|\b(UNSAT|SAT)\b|\bchecksum\s+[0-9a-f]{8,64}\b)
```

## **2.5 Required Linter Regression Suite (`tests/test_policy_linter.py`)**

CI gates `check_schema_and_policy.py` on **25 must-pass QEC/SAT/repo sentences** (including `"CNF formula result is false"`, `"scope in this claim is invalid syntax"`, `"appeared in CodeTables.de"`, `"submitted to CertBounds"`, `"LRAT refutation"`, `"quantum error-correcting code"`, `"violation of the BDH bound"`) and **25 must-fail policy violations** (including `"Table 2 in arXiv:XXXX.XXXXX is wrong"`, `"fabricating"`, `"plagiarizes"`, `"falsifying"`, `"retracts"`, BibTeX `@article`, `vol./pp.`, hashed venue n-grams, and unanchored "The literal weight looks suspicious.").