# **CertBounds: Unified Design & Mathematical Specification (v1.2 — Round 2 Audit Folded)**

* **Status:** Design-only specification (no executable code, no repository initialization, no domain purchase, no external outreach)  
* **Date:** 2026-11-30  
* **Review Stamp:** `spec-audit: independent — Round 1 (F-01..F-20) & Round 2 (R2-01..R2-12) completed and folded in v1.2; Round 3 final delta audit pending`  
* **Venue Policy:** All bibliographic records, documentation, UI views, and commit messages cite sources strictly via persistent identifiers (`arXiv`, `DOI`, repository commit, or [CodeTables.de](https://www.codetables.de/) URL) and omit journal names.

# **Companion Files in This Repository (v1.2)**

* **Agent & Policy Spec (v1.2):** [CertBounds Agent Protocol (`llms.txt`) & Policy Linter Specification](./certbounds-agent-protocol-policy-linter-spec-v1.2.md)  
* **JSON Schemas (Draft 2020-12, `schema_version: "1.2"`):**  
  * [common.schema.json](../../schemas/common.schema.json) — Root-closed (`"not": {}`) shared definitions with ISO-8601 regex-backed `IsoDate` / `IsoDateTime`, strictly unversioned `BibliographicFields.arxiv`, bare-image OCI `container_digest`, directional `PropagationSpec`, `TrustAndFormulaGuards`, and `oneOf` `CertificatePointer`.  
  * [cell.schema.json](../../schemas/cell.schema.json) — Per-cell `(q, n, k)` schema enforcing `k == 0 → pure` and `graph_state → k == 0` across all subtrees (`claimed`, `certified`, `subfamily_bounds`, `history`), contravariant `certified.d_upper`, covariant `certified.d_lower`, and `degenerate`\-only propagation contrapositives.  
  * [claim.schema.json](../../schemas/claim.schema.json) — Per-paper claim schema tying `highest_trust_level`, directional `propagation_step`, `assumptions: []`, and `statement.kind` (`general_bound_theorem → L3 lean_theorem`, `family_classification → class_nonexistence_lrat | lean_theorem`) to `status == "certified"`.  
  * [certificate.schema.json](../../schemas/certificate.schema.json) — Content-addressed `*.cert.json` schema (`qecc-dist-cnf-v1.2`, `fq2_hermitian`, `fixed_entries.val ≤ 4095`, `cover_tautology_lrat_sha256`).  
  * [paper.schema.json](../../schemas/paper.schema.json) — Per-paper metadata header (`paper.yaml`).  
* **UI Wireframe Mockups (SVG):** [grid-view.svg](../mockups/grid-view.svg), [cell-drawer.svg](../mockups/cell-drawer.svg), [paper-claims-scorecard.svg](../mockups/paper-claims-scorecard.svg).

# **1\. Design Goals & Lineage**

This project designs a public GitHub repository for machine-checked bounds on `[[n, k, d]]_q` quantum error-correcting codes—serving as a certified successor to Markus Grassl's [CodeTables.de](https://www.codetables.de/) (quantum tables updated 23–24 May 2024; `q = 2` with `n ≤ 256`, `q ∈ {3, 4, 5, 7, 8}` with `n ≤ 100`, \~59,000 non-empty `(q, n, k)` cells)—unified with an identifier-keyed per-paper claims view that records, checks, and credits reproductions or certifications of atomic claims in preprints and papers.

It synthesizes four existing patterns:

* [**Left to Solve (`lefttosolve2/open-math-agents`)**](https://github.com/lefttosolve2/open-math-agents)**:** A deterministic checker in CI decides what counts as certified.  
* **Open Math Frontier (`jaredwilder/open-math-frontier`):** Structured records pairing each bound with an explicit `scope` block stating what the check proves.  
* [**Erdős Problems (`teorth/erdosproblems`)**](https://github.com/teorth/erdosproblems)**:** One plain-text data file per entry, static site rebuilt on merge, and [formal verification status decoupled from informal literature status](https://mathstodon.xyz/@tao/116987866420438091).  
* [**CodeTables.de**](https://www.codetables.de/)**:** The familiar `n × k` grid, credited prominently as the foundational `L0` baseline.

Keeping `common.schema.json` and `claim.schema.json` domain-portable allows sibling extremal tables (such as Hadamard maximal determinants or 2D HP lattice folding on [brsanch.github.io](https://brsanch.github.io/)) to share the same verification infrastructure later.

# **2\. Repository Layout**

Paths zero-pad q to 2 digits and n, k to 4 digits (cells/q={q:02d}/n={n:04d}/k={k:04d}.yaml) while cell\_id uses unpadded `q<q>-n<n>-k<k>`. Binary/text LRAT/LPR proofs sit at `certificates/sha256/<first2>/<lrat_sha256>.lrat` (LFS/Release-backed above `5 MB`):

```
repo-root/
├── .github/workflows/       # verify-pr.yml, heavy-verify.yml, build-site.yml
├── schemas/                 # common, cell, claim, certificate, paper (.schema.json, v1.2)
├── cells/q=04/n=0011/k=0003.yaml
├── claims/arxiv/2610.36700/{paper.yaml, table-8-q2-n93-k5.yaml}
├── certificates/sha256/7d/{7d91...91a2.cert.json, 1b20...0211.lrat}
├── checkers/                # check_schema_and_policy.py, check_stabilizer.py, gen_distance_cnf.py, check_propagation.py, lean/
├── tests/                   # test_mutants.py (M-01..M-10), test_policy_linter.py (25 pass / 25 fail)
├── certify                  # Single-command contributor CLI wrapper
├── site/, llms.txt, CITATION.cff, CONTRIBUTING.md
```

# **3\. Unified Data Model & Schema-Validated Examples (`v1.2`)**

Both `cells/` and `claims/` share common.schema.json. Because [Galois-qudit stabilizer definitions](https://errorcorrectionzoo.org/c/galois_css) split across `F_p`\-additive, `F_q`\-linear, and F\_{q^2}-Hermitian families when q \= p^m (m \> 1), cell.schema.json enforces covariance on certified.d\_lower and contravariance on `certified.d_upper`, placing narrower family bounds in `subfamily_bounds`.

## **Example A: Cell Record (`cells/q=04/n=0011/k=0003.yaml`)**

```
schema_version: "1.2"
record_type: "cell"
cell_id: "q4-n11-k3"
parameters: { q: 4, n: 11, k: 3 }
default_family: "additive_stabilizer"
claimed:
  d_lower:
    value: 5
    trust_level: "L0"
    source_type: "codetables_import"
    sources:
      - codetables_url: "https://www.codetables.de/QECC.php?q=16&n=11&k=3"
        accessed: "2026-11-30"
        credit_note: "Imported numerical bound from Markus Grassl, CodeTables.de"
  d_upper:
    value: 5
    trust_level: "L0"
    source_type: "codetables_import"
    sources:
      - codetables_url: "https://www.codetables.de/QECC.php?q=16&n=11&k=3"
        accessed: "2026-11-30"
certified:
  d_lower:
    value: 5
    trust_level: "L2"
    source_claim_id: "repo:Brsanch/ququad-qmds-classification#thm-non-grs-11-3-5"
    verification_id: "sha256:7d91c4e8b201f3a9c5021e4d88a10f92b3c4d5e6f708192a3b4c5d6e7f8091a2"
    scope:
      code_family: "additive_stabilizer"
      subfamily: "non_grs_ququart_qmds"
      distance_mode: "degenerate"
      assumptions: []
      proves: "Explicit commuting ququart stabilizer generators of F_2-rank 16 on n=11 qudits (k=3), weight-5 logical witness, and cake_lpr UNSAT proof that no operator in N(S) \\ <S, phases> has weight <= 4."
    certificate:
      certificate_kind: "stabilizer_and_lrat"
      artifact_id: "sha256:7d91c4e8b201f3a9c5021e4d88a10f92b3c4d5e6f708192a3b4c5d6e7f8091a2"
      lrat_sha256: "sha256:1b20e4a9d8c7f6e504132231405968778695a4b3c2d1e0f9a8b7c6d5e4f30211"
    credits:
      construction: [{ name: "Bryan Sanchez", github: "Brsanch", orcid: "0009-0000-6080-5407" }]
      verification: [{ name: "Bryan Sanchez", github: "Brsanch", orcid: "0009-0000-6080-5407" }]
    verified_at: "2026-11-30T20:00:00Z"
  d_upper:
    value: 5
    trust_level: "L3"
    verification_id: "lean:QuantumBounds.singleton_bound"
    scope:
      code_family: "general_quantum"
      distance_mode: "degenerate"
      assumptions: []
      proves: "Quantum Singleton bound k <= n - 2d + 2 implies d <= 5 for (n=11, k=3)."
    certificate:
      certificate_kind: "closed_form_bound"
      bound_formula: "quantum_singleton"
      lean_decl: "QuantumBounds.singleton_bound"
    credits:
      verification: [{ name: "Automated Singleton Checker", role: "system" }]
    verified_at: "2026-11-30T20:00:00Z"
subfamily_bounds:
  - direction: "upper"
    bound:
      value: 4
      trust_level: "L2"
      source_claim_id: "repo:Brsanch/ququad-qmds-classification#no-grs-11-3-5"
      verification_id: "sha256:88a10f92b3c4d5e6f708192a3b4c5d6e7f8091a27d91c4e8b201f3a9c5021e4d"
      scope:
        code_family: "fq2_hermitian"
        subfamily: "grs_ququart"
        distance_mode: "degenerate"
        assumptions: []
        proves: "Exhaustive classification proving no GRS-type [[11, 3, 5]]_4 code exists."
      certificate:
        certificate_kind: "class_nonexistence_lrat"
        artifact_id: "sha256:88a10f92b3c4d5e6f708192a3b4c5d6e7f8091a27d91c4e8b201f3a9c5021e4d"
      credits:
        verification: [{ name: "Bryan Sanchez", github: "Brsanch" }]
      verified_at: "2026-11-30T20:00:00Z"
history: []
disputes: []
```

## **Example B: Per-Paper Claim Record (`claims/arxiv/2610.36700/table-8-q2-n93-k5.yaml`)**

Modeled on [Andrew Edwards's third-party `[[93, 5, 20]]` distance certification (`10.5281/zenodo.24485591`)](https://zenodo.org/records/24485591):

```
schema_version: "1.2"
record_type: "paper_claim"
claim_id: "arxiv:2610.36700#table-8-q2-n93-k5"
source:
  arxiv: "2610.36700"
  version: "v1"
  locator: "Table VIII and Table XV, row [[93, 5]]"
  authors: ["Lu", "Xu", "Yang", "Fu"]
  year: 2026
statement:
  kind: "code_distance_exact"
  linked_cells: ["q2-n93-k5"]
  parameters: { q: 2, n: 93, k: 5, d_lower: 20, d_upper: 20 }
  declared_scope:
    code_family: "additive_stabilizer"
    subfamily: "quasi_cyclic_1_2"
    distance_mode: "degenerate"
    proves: "Candidate (1,2)-quasi-cyclic qubit stabilizer code [[93, 5, d]]_2 with minimum distance 20."
  summary: "Candidate (1,2)-quasi-cyclic qubit stabilizer code [[93, 5, 20]]_2."
status: "reproduced"
highest_trust_level: "L1"
verifications:
  - verification_id: "sha256:2c4b91e08a7d6f5c4b3a291807f6e5d4c3b2a1908f7e6d5c4b3a291807f6e5d4"
    outcome: "upper_bound_verified"
    trust_level: "L2"
    doi: "10.5281/zenodo.24485591"
    scope:
      code_family: "additive_stabilizer"
      distance_mode: "degenerate"
      assumptions: []
      proves: "CI-verified rank-88 commuting stabilizer matrix and explicit weight-20 logical operator outside S, confirming d(C) <= 20."
    certificate:
      certificate_kind: "stabilizer_and_logical_cap"
      artifact_id: "sha256:2c4b91e08a7d6f5c4b3a291807f6e5d4c3b2a1908f7e6d5c4b3a291807f6e5d4"
    credits:
      construction: [{ name: "Lu, Xu, Yang, Fu", source_ref: "arxiv:2610.36700" }]
      verification: [{ name: "Andrew Edwards", doi: "10.5281/zenodo.24485591" }]
    verified_at: "2026-11-30T20:05:00Z"
  - verification_id: "sha256:4a8b12f09c3e71d56a209f84c11e3b77d89012ab34cd56ef7890ab12cd34ef56"
    outcome: "confirmed"
    trust_level: "L1"
    doi: "10.5281/zenodo.24485591"
    scope:
      code_family: "additive_stabilizer"
      distance_mode: "degenerate"
      assumptions: []
      proves: "Pinned reproducible Julia/CUDA Brouwer-Zimmermann enumeration receipt covering levels t=1..13, reporting no logical operator of weight <= 19."
    certificate:
      certificate_kind: "reproducible_run"
    rerun_spec:
      container_digest: "ghcr.io/ky-quantum/julia-cuda-runner:v1.2@sha256:9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08"
      command: "julia --project=. verify_q93_5_20.jl"
      output_sha256: "sha256:e958a84871ccf39604daf89334364b68e958a84871ccf39604daf89334364b68"
      compute_seconds: 220874
    credits:
      construction: [{ name: "Lu, Xu, Yang, Fu", source_ref: "arxiv:2610.36700" }]
      verification: [{ name: "Andrew Edwards", doi: "10.5281/zenodo.24485591" }]
    verified_at: "2026-11-30T20:05:00Z"
disputes: []
```

# **4\. CI Workflow, Soundness Guards & Cross-File Gate**

## **4.1 Fail-Closed Soundness Rules**

1. **Directional verification & `stabilizer_and_logical_cap` (`F-03`, `R2-03`):** `stabilizer_and_logical_cap` is restricted to `outcome ∈ {"upper_bound_verified", "upper_capped"}`. `PropagationSpec.direction` (`"lower" | "upper"`) prevents a single `propagation_step` from simultaneously satisfying both lower and upper `contains` clauses on `code_distance_exact`. Every `contains` block in `claim.schema.json` enforces `assumptions: []`, `general_bound_theorem` requires `L3 lean_theorem`, `family_classification` requires `class_nonexistence_lrat | lean_theorem`, and `highest_trust_level == "L3"` requires a directional/kind-matched `confirmed` `L3` entry. `"quantum_hamming"` is restricted strictly to `scope.distance_mode == "pure"`, and every `L3 closed_form_bound` requires a Lean `lean_decl` in `checkers/lean/`.  
2. **Propagation rules, contrapositives & global DAG acyclicity (`F-06`, `R2-04`):** `PropagationSpec.parent_cell_id` always names the **already-certified premise cell** and the current record is the **derived cell**. `check_propagation.py` rejects any directed cycle in the global dependency graph, enforces `derived.trust_level ≤ premise.trust_level`, and permits only three proved single-parent rules in `v1`:  
   * **`lengthening`:**  
     * `direction: "lower"`: Premise `[[n, k, d]]_q` (`k ≥ 1`, `StabilizerFamily`) → Derived `[[n+1, k, d]]_q` (`d_lower ≥ d`, `additive_stabilizer`, `distance_mode: "degenerate"`; strictly forbidden at `k = 0`).  
     * `direction: "upper"` (contrapositive): Premise `[[n+1, k, ≤ u]]_q` (`k ≥ 1`, **`distance_mode: "degenerate"`**, `code_family ∈ {"general_quantum", "additive_stabilizer"}` or matching `subfamily_bounds` family closed under ancilla `Z`\-lengthening) → Derived `[[n, k, ≤ u]]_q` (`distance_mode: "degenerate"`). **Forbidden from any `pure` premise** (prevents pure CSS `[[8, 1, 3]]_2` nonexistence from falsely capping Steane's `[[7, 1, 3]]_2`).  
   * **`puncturing`:**  
     * `direction: "lower"`: Premise `[[n, k, d]]_q` (`n ≥ 2, k ≥ 1, d ≥ 2`, prime `q == p` or `fq_linear_stabilizer`) → Derived `[[n-1, k, d-1]]_q` (`d_lower ≥ d - 1`, `distance_mode: "degenerate"`).  
     * `direction: "upper"` (contrapositive): Premise `[[n-1, k, ≤ u]]_q` (`n - 1 ≥ 1, k ≥ 1`, **`distance_mode: "degenerate"`**, prime `q == p` or `fq_linear_stabilizer`) → Derived `[[n, k, ≤ u + 1]]_q` (`distance_mode: "degenerate"`).  
   * **`subcode`:**  
     * `direction: "lower"`: Premise `[[n, k, d]]_q` (prime `q == p` or `fq_linear_stabilizer`) → Derived `[[n, k-1, d]]_q` (`d_lower ≥ d`) **only when** either (a) `k ≥ 2` (`distance_mode: "degenerate"`), or (b) `k == 1` AND `premise.scope.distance_mode == "pure"` (blocking Shor `[[9, 1, 3]]_2 → [[9, 0, 3]]_2`).  
     * `direction: "upper"` (contrapositive): Premise `[[n, k-1, ≤ u]]_q` (**`k ≥ 2`** so `k - 1 ≥ 1`, **`distance_mode: "degenerate"`**, prime `q == p` or `fq_linear_stabilizer`) → Derived `[[n, k, ≤ u]]_q` (`distance_mode: "degenerate"`). **Strictly forbidden at `k = 1`** (since `[[n, 0, ≤ u]]` only caps *pure* `[[n, 1]]` codes).  
3. **Nonexistence review hold & auto-merge (`F-07`, `F-08`):** `class_nonexistence_lrat` requires `d_target ≥ 2`, `cover_tautology_lrat_sha256` when `len(cases) ≥ 2`, and holds behind `needs-scope-review` in `v1`. Auto-merge applies strictly to `L2` (`stabilizer_and_lrat`, `propagation_step`) and `L3` (`lean_theorem`, `closed_form_bound`, `propagation_step`) monotonic upgrades with zero edits to `claimed` or `disputes` and `ChallengeCheck.lean` `type_of%` / [Palomar](https://palomar-registry.org/) comparator verification (`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

## **4.2 Cross-File Semantic Gate (`check_schema_and_policy.py`) & Mutant Suite (`F-11`, `R2-02`, `R2-07`, `R2-08`)**

In addition to `Draft202012Validator(schema, registry=registry, format_checker=FormatChecker())` (reinforced by ISO-8601 regexes in common.schema.json), check\_schema\_and\_policy.py enforces:

* **JCS & SHA-256 identity:** Exact RFC 8785 JCS byte equality for every `.cert.json` (`sha256 == artifact_id`) and raw SHA-256 match for every `.lrat`.  
* **Parameter, `distance_mode` & witness bindings (`R2-02`, `R2-07`, `R2-08`):**  
  * `cert.parameters.{q, n, k} == record.parameters.{q, n, k}` and **`cert.parameters.distance_mode == entry.scope.distance_mode`** on every certificate artifact (`stabilizer_and_lrat`, `stabilizer_and_logical_cap`, `class_nonexistence_lrat`).  
  * `q == p^m`, `0 ≤ k ≤ n`, `1 ≤ d_target ≤ n - k + 1`, and `d_lower ≤ d_upper` on both `cell.certified` and `claim.statement.parameters`; for `subfamily_bounds`, enforce `d_lower ≤ d_upper` grouped per identical `(code_family, subfamily, distance_mode)` tuple.  
  * `d_lower == cert.parameters.d_target` (`stabilizer_and_lrat`), `d_upper == cert.parameters.d_target - 1` (`class_nonexistence_lrat`), and `d_upper_witness` bound as `== d_upper` (`code_distance_exact`), `≤ d_upper` (`upper_bound_verified`), or `< d_lower` (`upper_capped`).  
  * For fixed-code `code_distance_exact` (**R3-01**; see `docs/design/R3-residuals.md`), standardize on the paired form: a `stabilizer_and_lrat` artifact (`d_lower`) plus a `stabilizer_and_logical_cap` artifact (`d_upper` witness) with byte-identical `stabilizer` (RFC 8785 JCS equality), matching Example B. The single-artifact `logical_witness` field on `stabilizer_and_lrat` is dropped.  
  * `scope.code_family` matches `stabilizer.linearity` (`graph_state ↔ graph_state_fq` with `k == 0`, `css ↔ css_fq_linear`, `fq2_hermitian ↔ fq2_hermitian`, `fq_linear_stabilizer ↔ {fq_linear, css_fq_linear, graph_state_fq}`, `additive_stabilizer ↔ any`), and every verification entry's `scope` is compatible with `claim.statement.declared_scope`.  
  * For `NonexistenceUnsatProof.cases[].fixed_entries[].val`, require `val < q^2` when `code_family == "fq2_hermitian"` (`part == "h"`) and `val < q` (`part ∈ {"x", "z"}`) otherwise.

CI runs `tests/test_mutants.py` (`M-01`..`M-10`) on every PR (covering p \= 2 XNOR polarity, p \= 5 scale(x, 2\) forward multiplier, missing-AMO sum z, k \= 0 degenerate vacuity, Shor `[[9, 1, 3]]_2` subcode/distance-mode mismatch, `k = 0` lengthening, pure CSS `[[8, 1, 3]]_2` lengthening contrapositive, two-cell propagation cycle, stabilizer\_and\_logical\_cap certifying d\_lower, and W ≥ n / k \= n / non-commuting tableaus). Every mutant must fail.

# **5\. Exact GF(q) Trace-Symplectic & Deterministic CNF Math (qecc-dist-cnf-v1.2)**

All qudit indices `i ∈ {0, ..., n - 1}`, basis powers `j ∈ {0, ..., m - 1}`, and row indices `ℓ` use **0-based indexing** throughout.

## **5.1 Prime-Power Field, Hermitian Bijection & Symplectic Flattening (q \= p^m, F-10, F-16, R2-10)**

* **Modulus & base-p decoding:** Verify `p` is prime and `p^m == q`. When `m = 1`, `modulus_poly` MUST be `[0, 1]` (`f(x) = x`, basis `{1}`, `T = [[1]]`). When `m ≥ 2`, `modulus_poly = [c_0, ..., c_{m-1}, 1]` MUST match the pinned monic Conway polynomial `Conway(p, m)` (e.g., `(2, 2) → [1, 1, 1]`, `(2, 3) → [1, 1, 0, 1]`, `(2, 4) → [1, 1, 0, 0, 1]`, `(3, 2) → [2, 2, 1]`). Decode `u ∈ {0, ..., q - 1}` to `vec(u) = (a_0, ..., a_{m-1}) ∈ F_p^m` via `a_j = floor(u / p^j) mod p`.  
* **Trace Gram matrix T ∈ F\_p^{m × m}:** Compute `τ_s = Tr_{F_q / F_p}(α^s) ∈ F_p` (`0 ≤ s ≤ 2m - 2`) and set `T_{j, j'} = τ_{j + j'} mod p` (`det(T) ≠ 0 mod p`).  
* **Tableau validation & expansion to G̃ ∈ F\_p^{r × 2mn} (r \= m(n \- k)):**  
  * If `k == n` (`r = 0`), require `generators == []` (or `hermitian_fq2_generators == []`) and set `G̃` to the `0 × 2mn` empty matrix.  
  * `fp_additive` (`k < n`): require `len(generators) == m(n - k)` rows in `F_q^{2n}`.  
  * `fq_linear` (`k < n`): require `len(generators) == n - k` rows in `F_q^{2n}`, verify `F_q`\-symplectic isotropy `∑_{i=0}^{n-1} (x_i^{(a)} z_i^{(b)} - z_i^{(a)} x_i^{(b)}) == 0` in `F_q`, and expand each row `ℓ` into `m` rows `(α^j x^{(ℓ)} | α^j z^{(ℓ)})` (`j = 0..m-1`).  
  * `css_fq_linear` (`k < n`): run all `fq_linear` checks plus verify every generator row satisfies `x == 0^n` or `z == 0^n`.  
  * `graph_state_fq` (`k == 0` only): require `n` rows in `F_q^{2n}` with `x == I_n` and `z == Γ` symmetric (`Γ == Γ^T`, `Γ_{i, i} == 0`), then expand as `fq_linear`.  
  * `fq2_hermitian` (`R2-10` explicit projection): require `(n - k) mod 2 == 0` and `K_H = (n - k) / 2` rows `h^{(0)}, ..., h^{(K_H - 1)} ∈ F_{q^2}^n` encoded in `base_p_le` under `Conway(p, 2m)` with root `γ` (whose Conway-compatible subfield generator `α = γ^{q + 1}` satisfies `Conway(p, m)(α) = 0`). Verify `F_{q^2}`\-rank equals `K_H` and exact Hermitian self-orthogonality `∑_{i=0}^{n-1} h_i^{(a)} (h_i^{(b)})^q == 0` in `F_{q^2}`. Map each `h^{(ℓ)}` to two `F_q^{2n}` rows `ψ(h^{(ℓ)})` and `ψ(γ h^{(ℓ)})` via `ψ(u) = (u + u^q | γ u + γ^q u^q)`: because both `x = u + u^q` and `z = γ u + γ^q u^q` are Frobenius-fixed (`y^q = y`), they lie in `F_q = span_{F_p}{1, α, ..., α^{m-1}} ⊂ F_{q^2}`; convert each coordinate `y ∈ F_q ⊂ F_{q^2}` uniquely to its `base_p_le` integer `∑_{j=0}^{m-1} a_j p^j ∈ {0, ..., q - 1}` by solving the precomputed `2m × m` full-column-rank `F_p` linear system `∑_{j=0}^{m-1} a_j vec_{2m}(α^j) = vec_{2m}(y)` (equivalently multiplying `vec_{2m}(y)` by the fixed `m × 2m` left-inverse matrix `P_{F_q}` over `F_p`), then expand those `n - k` `F_q^{2n}` rows by `{α^0, ..., α^{m-1}}` into `r = m(n - k)` rows.  
  * Flatten every row `(x | z) ∈ F_q^{2n}` into `F_p^{2mn}` via `idx_X(i, j) = 2m·i + j` and `idx_Z(i, j) = 2m·i + m + j` (`0 ≤ i < n`, `0 ≤ j < m`). Place `n` diagonal `2m × 2m` blocks `[[0, T], [-T, 0]] mod p` in `Ω_Tr`, verify `G̃ · Ω_Tr · G̃^T ≡ 0 (mod p)`, and verify `rank_{F_p}(G̃_rref) == r`.

## **5.2 Direct Quotient Basis Parameterization (F-16, R2-05)**

* Verify `1 ≤ d_target ≤ n - k + 1` upfront. If `d_target == 1`, return the exact 14-byte ASCII UNSAT formula `"p cnf 1 2\n1 0\n-1 0\n"` immediately (`W = d_target - 1 ≥ 1` in all steps below).  
* **Unique canonical Ñ\_rref (R2-05 fixed):** Compute `H_symp = (G̃_rref · Ω_Tr) mod p` (`r × 2mn`), extract any spanning basis of `ker_{F_p}(H_symp)` (dimension `D = m(n + k)`), and **row-reduce that basis to its unique canonical F\_p reduced row-echelon form Ñ\_rref** (rows ordered strictly by ascending pivot column of `Ñ_rref`). Because the RREF of a subspace is mathematically unique independent of the starting basis, `Ñ_rref` is 100% deterministic in both `pure` and `degenerate` modes.  
* **Pure mode (distance\_mode \== "pure", mandatory when k \== 0):** Set `B = Ñ_rref` and 0-based nontrivial index slice `U_nontriv = {0, ..., D - 1}`.  
* **Degenerate mode (distance\_mode \== "degenerate", k ≥ 1):** Let `P_S = (p_0 < ... < p_{r-1})` be the pivot columns of `G̃_rref`. Subtract `F_p`\-multiples of `G̃_rref` rows from each row of `Ñ_rref` via the exact row operation:  
  `Ñ_rem = ( Ñ_rref - Ñ_rref[:, P_S] · G̃_rref ) mod p`  
  (preserving membership in `N(S)` while zeroing columns `P_S`), then take the `F_p` RREF of `Ñ_rem` to obtain `L̃_rref` (`2mk × 2mn`, `P_S ∩ P_L = ∅`). Stack `B = [G̃_rref ; L̃_rref]` (`D × 2mn`) and set `U_nontriv = {r, ..., r + 2mk - 1}`.

## **5.3 Byte-Deterministic DIMACS Clause Emission (qecc-dist-cnf-v1.2, F-01, F-09, F-15, R2-01)**

Allocate 1-based DIMACS variable IDs via `next_var = 1, 2, ...`, emit zero comment lines, format header `"p cnf {num_vars} {num_clauses}\n"`, and format every clause as space-separated signed integers terminated by `" 0\n"` (LF `0x0a` only). Verify `0` never appears as a literal.

### **Variant 1: Characteristic p \= 2 (F-01 Fixed)**

* **Basis & coordinate XORs:** Allocate Boolean variables `u_0, ..., u_{D-1}` (`var = 1..D`). Emit the single non-triviality clause `[u_t for t in U_nontriv]`. For each column `c = 0 .. 2mn - 1`, let `J_c = [t ∈ {0..D-1} : B_{t, c} == 1]` in ascending `t`:  
  * `|J_c| == 0`: `coord(c) = CONST_ZERO`.  
  * `|J_c| == 1`: `coord(c) = u_{J_c[0]}`.  
  * `|J_c| ≥ 2`: fold left-to-right `acc ← u_{J_c[0]}`; for each `idx = 1 .. |J_c| - 1`, let `b = u_{J_c[idx]}`, allocate `z = next_var++`, and emit the **exact 4-clause XOR encoding z ↔ (acc ⊕ b)** in fixed order:  
    `(-acc -b -z)`, `(acc b -z)`, `(acc -b z)`, `(-acc b z)`  
    then set `acc ← z`. Set `coord(c) = acc`.  
* **Qudit support Booleans w\_0, ..., w\_{n-1}:** Allocate `w_0..w_{n-1}`. For each qudit `i = 0 .. n - 1`, let `A_i = [coord(c) : 2m·i ≤ c < 2m·(i + 1) and coord(c) != CONST_ZERO]`. If `A_i` is empty, emit `(-w_i)`; else emit `(-v w_i)` for each `v ∈ A_i`, followed by `(-w_i A_i[0] ... A_i[end])`.  
* **Sinz sequential counter (∑\_{i=0}^{n-1} w\_i ≤ W, W \= d\_target \- 1 ≥ 1):**  
  * If `W ≥ n`: emit **zero** counter clauses (every assignment to `n` Booleans satisfies `∑ w_i ≤ W`).  
  * If `n > W`: allocate `s_{i, j}` for `1 ≤ i ≤ n - 1` and `1 ≤ j ≤ min(i, W)` in row-major `(i, j)` order (where `i`\-th qudit is `w_{i-1}`):  
    * `i = 1`: emit `(-w_0 s_{1,1})`.  
    * `2 ≤ i ≤ n - 1`: emit `(-w_{i-1} s_{i,1})`, `(-s_{i-1,1} s_{i,1})`; for `2 ≤ j ≤ min(i, W)`, if `j ≤ i - 1` emit `(-s_{i-1,j} s_{i,j})`, and emit `(-w_{i-1} -s_{i-1,j-1} s_{i,j})`; if `i - 1 ≥ W`, emit `(-w_{i-1} -s_{i-1,W})`.  
    * `i = n`: emit `(-w_{n-1} -s_{n-1,W})`.

### **Variant 2: Odd Prime p ≥ 3 (F-09 Pin & Load-Bearing AMO)**

* **Exact one-hot alloc\_fp() & non-triviality:** `alloc_fp()` allocates `p` consecutive Booleans `(ξ_0, ..., ξ_{p-1})` and **always** emits both the width-`p` at-least-one (`ALO`) clause `(ξ_0 ... ξ_{p-1})` **and** all `p(p - 1)/2` binary at-most-one (`AMO`) clauses `(-ξ_a -ξ_b)` for `0 ≤ a < b < p` in lexicographic `(a, b)` order. Emitting `AMO` on **every** fresh intermediate sum `z` is load-bearing so a solver cannot co-assert `z[0]` alongside `z[a ≠ 0]` to suppress `w_i`. Allocate `u_0..u_{D-1}` via `alloc_fp()` and emit `[u_t[a] for t in U_nontriv for a in 1..p-1]`.  
* **Scalar permutation scale(x, c) (c ∈ {1..p-1}):** Let `c_inv = pow(c, -1, p)` be the modular inverse (`c · c_inv ≡ 1 mod p`), and define `scale(x, c)[a] = x[(c_inv · a) mod p]` (**Reference pin at p \= 5, c \= 2:** `c_inv = 3`, so `scale(x, 2) = (x[0], x[3], x[1], x[4], x[2])`; tested explicitly on AME(4, 5\) `[[4, 0, 3]]_5` because `c_inv == c` at `p = 3`).  
* **Column sums, support w\_0..w\_{n-1} & Sinz counter:** For each column `c = 0 .. 2mn - 1`, let `Terms_c = [(t, B_{t, c}) : B_{t, c} ≠ 0]`: if empty, `coord(c) = CONST_ZERO`; else set `acc ← scale(u_{t_0}, B_{t_0, c})`, and for each remaining `(t_r, β_r)` set `rhs ← scale(u_{t_r}, β_r)`, `z ← alloc_fp()`, and emit `(-acc[a] -rhs[b] z[(a + b) mod p])` for `0 ≤ a, b < p` in `(a, b)` order, then `acc ← z`. For each qudit `i = 0 .. n - 1`, if `A_i` is empty emit `(-w_i)`; else emit `(x[0] w_i)` for each `x ∈ A_i` (encoding `¬x[0] → w_i`) and `(-w_i ∨_{x ∈ A_i, a ∈ 1..p-1} x[a])`. Finally append the identical Stage 3 Sinz counter on `w_0..w_{n-1}` (omitted when `W ≥ n`).

# **6\. Governance, codetables.de Import, v1 Scope & Naming**

* **Three-part attribution:** Credits `construction`, `verification`, and `curation` independently via [ORCID](https://info.orcid.org/what-is-orcid/), GitHub handle, Ed25519 public key, or `anonymous`.  
* **Neutral failure policy & author\_response:** Specified in [CertBounds Agent Protocol (`llms.txt`) & Policy Linter Specification (v1.2)](./certbounds-agent-protocol-policy-linter-spec-v1.2.md).  
* **Respectful [CodeTables.de](https://www.codetables.de/) L0 import:** Credits Markus Grassl per the [CodeTables citation guide](https://www.codetables.de/citation.php), deep-links every cell to `https://www.codetables.de/QECC.php?q=<q^2>&n=<n>&k=<k>`, avoids scraping Magma scripts or prose, and requests Grassl's explicit permission before bulk-importing all \~59k numerical tuples to respect EU sui generis database rights (96/9/EC).  
* **v1 Scope vs. Deferred:** `v1` launches small-`n` (`q ∈ {2, 3, 4}`, `n ≤ 30`) automated `L2` checks seeded from `Brsanch/qutrit-stabilizer-ame` and `Brsanch/ququad-qmds-classification` ([brsanch.github.io](https://brsanch.github.io/)), deferring [LeanCert](https://github.com/alerad/leanbound) LP/SDP dual verifiers and [LRAT-Catcher (arXiv:2607.00815)](https://arxiv.org/html/2607.00815v1) large-`n` cube-cover imports to `v2+`.  
* **Project naming:** **CertBounds** (`certbounds`), short for "Certified Bounds" (distinct from the `LeanCert/CertifiedBounds` module in [alerad/leanbound](https://github.com/alerad/leanbound) and the algorithm name in [arXiv:2603.11946](https://arxiv.org/html/2603.11946v1)).
