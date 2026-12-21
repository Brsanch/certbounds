# Minimal Verified Quantum Stabilizer Code Bounds Bundle

This self-contained archive provides independently verifiable lower and upper bounds on the maximum minimum distance $d$ of quantum error-correcting stabilizer codes `[[n, k, d]]_q` across `18` prime-power alphabet sizes `q in {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32}` and block lengths `1 <= n <= 60`, `0 <= k <= n` (`34,020` total parameter cells).

Every bound in `data/bounds_table.json` is established directly from:
1. **Raw additive stabilizer check matrices** over $\mathbb{F}_p$ (`q = p^m`), verified directly for full row rank, symplectic isotropy, minimum distance, and exact purity without construction assumptions;
2. **Exact rational linear-programming Farkas dual certificates** over $\mathbb{Q}$ (`fractions.Fraction`) for the 1997--1999 Shor--Laflamme MacWilliams and Rains shadow inequalities (strictly general-quantum: `pure=false` for all $k \ge 1$, `pure=true` for all $k = 0$);
3. **Textbook quantum stabilizer propagation** (five additive lower rules and three universal upper contrapositives) replayed from base bounds and verified seeds.

No external Python packages, solvers, algebraic-geometry theorems, or proprietary constructions are required for verification.

## Quick Start

From inside this directory:

```bash
./verify.sh --jobs 4 --with-tests
```

`verify.sh` compiles `distance_checker.cpp` with `-O3 -std=c++17 -Wall -Wextra -Werror` into a temporary build directory (removed automatically on exit), runs the tamper-resistance test suite (`tests/test_tamper.py`), and then runs `python3 -B verify.py` to check:
1. SHA-256 digests in `manifest.json` for every file in the bundle (rejecting modified files, missing files, extra unhashed files, and symlinks);
2. Every lower-bound witness in `data/lower_witnesses.jsonl` (strict JSON schema, independent Python checks of $\mathbb{F}_p$ symplectic isotropy and row rank, and exact C++17 minimum-distance and purity verification);
3. Every upper-bound certificate in `data/upper_certificates.jsonl` (strict schema rejecting floats and booleans, exact rational domain soundness, dual nonnegativity, exact column feasibility $c_r \ge 0$, and strict right-hand side $< 0$);
4. `data/propagation_dag.jsonl` (acyclic, well-founded topological ordering and strict precondition verification for every edge) together with an independent fixpoint replay confirming zero conflicts and exact cell-by-cell agreement with `data/bounds_table.json`.

Options passed to `./verify.sh` are forwarded to `verify.py`:
- Default (`./verify.sh --jobs N`): runs all 4 stages across 100% of witnesses, certificates, DAG edges, and cells.
- `--with-tests`: runs `tests/test_tamper.py` before bundle verification.
- `--skip-lower`: checks `manifest.json`, lower witness schema/IDs/count, all `upper_certificates.jsonl` in exact $\mathbb{Q}$, `propagation_dag.jsonl`, and fixpoint replay vs `bounds_table.json` (omitting only Python algebra and C++ distance/purity checks).
- `--only-lower [--shard i/N]`: checks `manifest.json` plus full Python isotropy/rank and C++ distance/purity checks for all lower witnesses or for deterministic snake-draft shard `i` of `N` (`1 <= i <= N`).
- `--timeout-sec S`: per-witness C++ checker timeout in seconds.

## Summary of Verified Bounds

| Metric | Value |
|---|---:|
| Prime-power alphabets `q` | `18` (`2..32`) |
| Block-length range `n` | `1..60` (`0 <= k <= n`) |
| Total `(q, n, k)` cells | `34,020` |
| Exact cells (`d_lo == d_hi`) | `13,643` |
| Open cells (`d_lo < d_hi`) | `20,377` |
| Conflicts (`d_lo > d_hi`) | `0` |
| Lower-bound raw matrix witnesses (`data/lower_witnesses.jsonl`) | `1,446` |
| — pure (`k >= 1`) / degenerate (`k >= 1`) / self-dual (`k == 0`) | `1,247` / `14` / `185` |
| Upper-bound exact-$\mathbb{Q}$ Farkas certificates (`data/upper_certificates.jsonl`) | `1,318` |
| Topological propagation edges (`data/propagation_dag.jsonl`) | `33,750` |

## File Layout

| Path | Description |
|---|---|
| `distance_checker.cpp` | Single-file C++17 (standard library only) raw $\mathbb{F}_p$-symplectic distance and purity verifier |
| `verify.py` | Single-file Python 3 (standard library only) manifest, schema, isotropy/rank, exact-$\mathbb{Q}$ Farkas, DAG, and fixpoint verifier (with `--skip-lower`, `--only-lower`, and `--shard i/N`) |
| `verify.sh` | One-command build-and-verify entrypoint (builds into a temporary directory) |
| `tests/test_tamper.py` | Standalone tamper-resistance, gauge-invariance, and sharding unit test suite (`17` test methods) |
| `data/lower_witnesses.jsonl` | Canonical-RREF block-form check matrices `[H_X | H_Z]` with stable anonymous IDs (`1,446` active in `w-0001..w-1451`; `5` retired IDs omitted) |
| `data/upper_certificates.jsonl` | Sanitized exact-$\mathbb{Q}$ Shor--Laflamme + Rains shadow duals with anonymous IDs `u-0001..u-1318` |
| `data/propagation_dag.jsonl` | Topologically ordered derivation edges `e-00001..e-33750` |
| `data/bounds_table.json` | Summary metadata and `[d_lo, d_hi]` interval for all `34,020` cells |
| `manifest.json` | SHA-256 checksum index of every other file in the bundle |

## Mathematical Model

### 1. Lower-Bound Witnesses (`data/lower_witnesses.jsonl`)

Each line encodes a general additive stabilizer code over $\mathbb{F}_p$ with `q = p^m`, length `n`, logical dimension `k`, target minimum distance `d`, and exact purity flag `pure` in explicit block form $H = [H_X \mid H_Z] \in \mathbb{F}_p^{r \times 2nm}$, where $r = m(n - k)$ and qudit $i \in \{0, \dots, n - 1\}$ occupies columns $[im, (i+1)m)$ of both $H_X$ and $H_Z$:

- **Symplectic isotropy:** $H_X H_Z^T - H_Z H_X^T \equiv 0 \pmod p$.
- **Full rank:** $\operatorname{rank}_{\mathbb{F}_p}(H) = r = m(n - k)$.
- **Distance & purity:** Let $S = \operatorname{rowspace}_{\mathbb{F}_p}(H)$ and $N(S) = \{v \in \mathbb{F}_p^{2nm} : v \text{ commutes with } S\}$. For $k \ge 1$, the code satisfies $d \ge d_{\text{target}}$ iff every vector in $N(S) \setminus S$ has qudit Hamming weight $\ge d_{\text{target}}$; for $k = 0$ (self-dual, $S = N(S)$), every nonzero vector in $S$ must have qudit Hamming weight $\ge d_{\text{target}}$. The flag `pure=true` holds iff no nonzero vector in $S$ has qudit Hamming weight $< d_{\text{target}}$.

Matrices are presented in canonical reduced row-echelon form (RREF) over $\mathbb{F}_p$ after coordinate permutation and per-qudit local symplectic basis transformations, which preserve isotropy, rank, minimum distance, and purity.

`distance_checker.cpp` verifies distance and purity directly from raw $H$ using three exact algorithms selected strictly for speed:
- **Mode A (`gray`):** projective enumeration of $N(S)$ (bit-packed for $p = 2$);
- **Mode B (`bz`):** disjoint-information-set site-block Brouwer--Zimmermann search on $N(S)$ (bit-packed for $p = 2$);
- **Mode C (`subsets`):** incremental $\binom{n}{d-1}$ site-block rank-duality DFS using exact Schur-complement projection on $G$ (for $p = 2$, evaluating normalizer dual rank $\operatorname{rank}(K_T)$ lazily only when $\operatorname{rank}(G_T) < 2m|T|$; for $p > 2$, tracking $\operatorname{rank}(K_T)$ along internal nodes and skipping leaf $K$ checks whenever $\operatorname{rank}(G_T) = 2m|T|$).

### 2. Upper-Bound Certificates (`data/upper_certificates.jsonl`)

Each line encodes an exact rational Farkas dual vector proving non-existence of a general quantum `[[n, k, >= d]]_q` code (so $d_{\text{hi}} \le d - 1$) under the 1997--1999 Shor--Laflamme MacWilliams and Rains shadow linear-programming system:
- Variables represent the quantum weight enumerator $A_0, \dots, A_n \ge 0$ with $A_0 = 1$ and $\sum_r A_r = q^{n-k}$ (scaled by $q^{n-k}$ convention);
- Equality constraints on $K_j(A) - q^{n-k} A_j = 0$ are permitted only for $j \le d - 1$ when $k \ge 1$ (`pure=false`), and `y_pure_zero` and `y_shadow_eq` are strictly forbidden at $k \ge 1$ (`pure=true` is permitted only at $k = 0$, with `y_shadow_eq[j]` restricted to odd $n - j$);
- Inequality dual multipliers `y_macwilliams_ub` and `y_shadow_ub` must be nonnegative;
- Every entry in `dual` must be an exact JSON integer or reduced `"num/den"` rational string (`den >= 2`, `gcd(|num|, den) = 1`); floating-point numbers and booleans are rejected;
- All primal column sums satisfy $c_r \ge 0$ for $0 \le r \le n$, and the exact dual right-hand side satisfies $y_{\text{a0}} + y_{\text{sum}} q^{n-k} < 0$.

### 3. Propagation Rules (`data/propagation_dag.jsonl`)

Starting from textbook base bounds ($d_{\text{lo}}(q, n, k) = 1$ with `pure_to = inf` at $k = n$ else `1`; $d_{\text{hi}}(q, n, k) = \lfloor (n - k) / 2 \rfloor + 1$, the quantum Singleton bound) and the verified seeds above, only the following sound additive-stabilizer rules are allowed:

- **Lower rules (5):**
  1. `lengthening`: $(n, k, d) \to (n + 1, k, d)$ for $k \ge 1$, $n + 1 \le 60$, yielding `pure_to = 1`.
  2. `subcode`: $(n, k, d) \to (n, k - 1, d)$ with `pure_to = min(pt, d)` for $k \ge 2$; for $k = 1 \to 0$, requires `pt >= d`, yielding `pure_to = d`.
  3. `puncturing`: $(n, k, d) \to (n - 1, k, d - 1)$ for $n \ge 2, d \ge 2, k \le n - 1$, yielding `pure_to = max(1, pt - 1)`; requires `pt >= d` when $k = 0$, and requires either $q$ prime or `pt >= 2` when $k \ge 1$.
  4. `shortening`: $(n, k, d) \to (n - 1, k + 1, d - 1)$ for $n \ge 2, d \ge 2, k + 1 \le n - 1$, requiring `pt >= d`, yielding `pure_to = d - 1`.
  5. `direct_sum`: $(n_1, k_1, d_1, pt_1) + (n_2, k_2, d_2, pt_2) \to (n_1 + n_2, k_1 + k_2, \min(d_1, d_2))$ for $n_1 + n_2 \le 60$, yielding `pure_to = min(pt_1, pt_2)`.
- **Upper contrapositives (3):**
  1. `lengthening_upper`: $(n, k, \le u) \to (n - 1, k, \le u)$ for $k \ge 1, n - 1 \ge \max(1, k)$.
  2. `subcode_upper`: $(n, k, \le u) \to (n, k + 1, \le u)$ for $k \ge 1, k + 1 \le n$.
  3. `puncturing_upper`: $(n, k, \le u) \to (n + 1, k, \le u + 1)$ for $k \ge 1, n + 1 \le 60$, strictly for **prime** $q$ only.

No concatenation rule, no pure-QMDS shortening contrapositive, and no classical shortening rule are used.

## Trust Model & Trusted Computing Base (TCB)

To verify every claim in this archive, a reader trusts only:
1. A standard C++17 compiler, standard Python 3 interpreter, and OS kernel/filesystem;
2. The soundness of the short, self-contained checkers `distance_checker.cpp` (exact raw $\mathbb{F}_p$ linear algebra, isotropy, rank, and exhaustive distance/purity search) and `verify.py` (SHA-256 manifest verification, independent isotropy/rank checks, exact-$\mathbb{Q}$ Shor--Laflamme/Rains Farkas verification, DAG checking, and fixpoint propagation replay);
3. The textbook quantum stabilizer theorems underlying the MacWilliams/Rains shadow LP inequalities and the eight additive propagation rules listed above.

The bundle makes **no** trust assumptions about how the matrices or dual vectors were originally discovered, contains no machine-checked Lean/Coq proof of the C++ or Python checker source itself, and relies on exact arbitrary-precision integers/rationals in Python and overflow-bounded integer arithmetic in C++.
