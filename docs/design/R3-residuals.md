# Round 3 Audit Residuals & Milestone 1 Decisions (`schema_version: "1.2"`)

All fixes below are audit adjustments folded directly into Milestone 1 while retaining `schema_version: "1.2"` and `cert_schema_version: "1.2"`.

## R3-01 — Fixed-Code `code_distance_exact` Paired Binding

- **Spec citation:** Unified Design & Math Spec v1.2, §4.2 ("Parameter, `distance_mode` & witness bindings").
- **Schema change (`schemas/certificate.schema.json`):** Removed the optional `logical_witness` field from the `stabilizer_and_lrat` branch (`additionalProperties: false` now rejects it). `logical_witness` remains required on `stabilizer_and_logical_cap`.
- **Gate change (`src/certbounds/semantics.py`):** Standardized fixed-code `code_distance_exact` certification on the paired form — one `stabilizer_and_lrat` verification (`outcome: "confirmed"`, `d_target == d_lower`) plus one `stabilizer_and_logical_cap` verification (`outcome: "upper_bound_verified"`, `d_upper_witness == d_upper`) whose `stabilizer` objects are byte-identical under RFC 8785 JCS canonicalization (matching Example B). Universal upper-bound certificates (`class_nonexistence_lrat`, `closed_form_bound`, `lean_theorem`, or `propagation_step` with `direction: "upper"`) continue to satisfy the upper half without requiring a `stabilizer_and_logical_cap` pair.
- **Spec sync:** Updated §4.2 in `docs/design/certbounds-unified-design-math-spec-v1.2.md` so the written spec and executable gate agree.
- **Tests:** `tests/test_r3_residuals.py::TestR301*`.

## R3-02 — `upper_bound_verified` Gating on `status: "certified"`

- **Spec citation:** Unified Design & Math Spec v1.2, §4.1.1 & §4.2; `schemas/common.schema.json` (`VerificationEntry`), `schemas/claim.schema.json`.
- **Resolution of R3-01 / R3-02 interaction:**
  - `schemas/common.schema.json` (`VerificationEntry`) restricts `stabilizer_and_logical_cap` strictly to `outcome ∈ {"upper_bound_verified", "upper_capped"}` (never `"confirmed"`).
  - In `schemas/claim.schema.json`, the top-level `status: "certified"` `contains`-clause previously required `outcome: "confirmed"` unconditionally, which blocked upper-only `code_distance_bound` claims certified by `stabilizer_and_logical_cap`; meanwhile, the upper `contains`-clauses for `code_distance_exact` and `code_distance_bound` (`d_upper`) allowed `outcome: "upper_bound_verified"` even for universal upper certificates (`class_nonexistence_lrat`, `closed_form_bound`, `lean_theorem`, `propagation_step`).
  - **Schema change (`schemas/claim.schema.json`):**
    1. Top-level `status: "certified"` `contains`-clause now permits `outcome: "upper_bound_verified"` (with `trust_level: "L2"` and `certificate_kind: "stabilizer_and_logical_cap"`) **only** when `statement.kind == "code_distance_bound"` AND `statement.parameters` contains `d_upper` AND does NOT contain `d_lower`. For every other claim shape (`code_distance_exact`, `code_construction`, `nonexistence_bound`, `family_classification`, `general_bound_theorem`, and `code_distance_bound` with `d_lower`), `status: "certified"` strictly requires at least one L2/L3 `outcome: "confirmed"` verification.
    2. Both upper `contains`-clauses (`code_distance_exact` and `code_distance_bound` with `d_upper`) now split via `anyOf` so universal upper certificates (`class_nonexistence_lrat`, `closed_form_bound`, `lean_theorem`, `propagation_step`) require `outcome: "confirmed"`, while `stabilizer_and_logical_cap` requires `outcome: "upper_bound_verified"` (preserving R3-01 paired `code_distance_exact` certification alongside the mandatory `confirmed` `stabilizer_and_lrat` lower entry).
  - **Gate change (`src/certbounds/semantics.py`):** Mirrors the exact same `status: "certified"` and non-cap `upper_bound_verified` rules in `validate_claim_semantics()`.
- **Tests:** `tests/test_r3_residuals.py::TestR302*`.

## R3-03 — Scoped Case-Insensitivity & Document-Structure Exemptions on Venue Lead-In Regexes

- **Spec citation:** Agent Protocol & Policy Linter Spec v1.2, §2.2 ("Structural citation-metadata regexes").
- **Linter change (`src/certbounds/policy.py`):**
  - Replaced global case-insensitive matching on venue lead-in rules with scoped inline flags `(?i:...)` on the verb prefix (`(?:published|appeared|accepted|forthcoming)\s+(?:in|at)|submitted\s+to`) and on the combined allowlist (`CodeTables`, `GitHub`, `Zenodo`, `CertBounds`, `Palomar`, `arXiv`, `Table`, `Section`, `Appendix`, `Figure`), while keeping the trailing `[A-Z]` strictly case-sensitive.
  - Applied the same scoped `(?i:...)` prefix treatment with case-sensitive trailing `[A-Z]` to the `proc`/`proceedings of`, `trans`/`transactions on`, and `journal of` lead-ins.
- **Spec sync:** Updated §2.2 in `docs/design/certbounds-agent-protocol-policy-linter-spec-v1.2.md`.
- **Tests:** `tests/test_r3_residuals.py::TestR303*`.

## R3-04 — Upper-Direction Propagation `distance_mode: "degenerate"` & Open Residual

- **R3-04 part (a) — Implemented:**
  - **Spec citation:** Unified Design & Math Spec v1.2, §4.1.2 ("Propagation rules, contrapositives & global DAG acyclicity") & Agent Protocol Spec §1.3 (`llms.txt` rule 2).
  - **Schema change (`schemas/cell.schema.json`, `schemas/common.schema.json`):** Mirrored `certificate_kind == "propagation_step"` -> `scope.distance_mode == "degenerate"` into `cell.schema.json` `$defs/CertifiedUpperBound` (matching `$defs/SubfamilyBoundEntry`) and added the general upper-direction propagation guard (`certificate_kind == "propagation_step"` and `propagation.direction == "upper"` -> `scope.distance_mode == "degenerate"`) in `common.schema.json` `$defs/TrustAndFormulaGuards` so cell and claim upper propagations enforce it uniformly.
  - **Gate change (`src/certbounds/semantics.py`):** Enforces `_check_propagation_upper_degenerate` across all cell bounds and claim verifications.
  - **Tests:** `tests/test_r3_residuals.py::TestR304*`.
- **R3-04 part (b) — Open Named Residual (Deferred):**
  - Minor cleanup items from the Round 3 audit document remain an open named residual. As of 2026-12-01, the Round 3 audit document is not yet present in the shared design folder; no speculative cleanup items were invented.

## 2026-12-01 Addendum — Claim Status Rename (`literature-cited`)

- Renamed the initial L0 claim status from the legacy label to `literature-cited` across `schemas/claim.schema.json`, `docs/design/certbounds-agent-protocol-policy-linter-spec-v1.2.md`, `README.md`, `llms.txt`, and `tests/`. The four valid claim statuses are now `literature-cited`, `reproduced`, `certified`, and `could-not-reproduce`.
- Renamed the corresponding static JSON queue endpoint in the agent protocol spec and `llms.txt` to `/api/literature-cited-claims.json`.
- **Tests:** `tests/test_r3_residuals.py::TestStatusRename*` and `tests/test_schemas.py`.

## Additional Schema Hardening Caught During Independent Audit (Retaining `schema_version: "1.2"`)

- **`schemas/common.schema.json` (`$defs/CellId`):** Fixed the `CellId` regex from `^q[2-9][0-9]*-n[1-9][0-9]*-k[0-9]+$` to `^q([2-9]|[1-9][0-9]+)-n[1-9][0-9]*-k(0|[1-9][0-9]*)$` so valid prime powers `q ∈ {11, 13, 16, 17, 19}` are accepted and leading-zero `k` (such as `k00`) is rejected.
- **`schemas/certificate.schema.json`:** Added `nonexistence_unsat.code_family == "graph_state"` -> `parameters.k == 0` and `distance_mode == "pure"` to match the existing `stabilizer.linearity == "graph_state_fq"` guard.
- **`schemas/claim.schema.json`:** Tightened the `code_distance_exact` `certified` rule via `anyOf` so `stabilizer_and_logical_cap` requires a paired assumption-free L2 `stabilizer_and_lrat` entry at schema level as well as in the semantic gate.

## Self-Referential Policy Spec Handling in `--all`

- One meta-document (`docs/design/certbounds-agent-protocol-policy-linter-spec-v1.2.md`) quotes the linter's own blocked-word lists and synthetic negative examples. Under `--all` (unless `--strict-meta` is passed or the file is explicitly named), `check_schema_and_policy.py` skips only self-referential structural/tone regexes on that exact path while still enforcing the salted SHA-256 venue-hash filter on every file in the repository.
