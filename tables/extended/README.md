# Minimal Verified Quantum Stabilizer Code Bounds Bundle

This self-contained archive provides independently verifiable lower and upper bounds on the maximum minimum distance $d$ of quantum error-correcting stabilizer codes `[[n, k, d]]_q` across `18` prime-power alphabet sizes `q in {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32}` with per-alphabet block lengths `n <= 256` for `q = 2`, `n <= 100` for `q in {3, 4, 5, 7, 8, 9}`, and `n <= 60` for `q in {11..32}` (`0 <= k <= n`, `84,842` total parameter cells).

Every bound in `data/bounds_table.json` is established directly from:
1. **Raw additive stabilizer check matrices** over $\mathbb{F}_p$ (`q = p^m`), verified directly for full row rank, symplectic isotropy, minimum distance, and exact purity without construction assumptions;
2. **Self-contained algebraic stabilizer witnesses** (`data/algebraic_witnesses.jsonl`), independently verified in pure Python stdlib by `algebraic_verifier.py` across eighteen textbook families (CSS cyclic and constacyclic BCH/HT/Roos/VLW, Hermitian constacyclic BCH/HT/Roos/VLW, Steane enlargement, generalized quantum Reed--Muller CSS, one-point Hermitian with Feng--Rao order bound, genus-1 elliptic and smooth Artin--Schreier/Kummer Hermitian and CSS one-point AG codes, quantum MDS GRS including Frobenius--Pfaffian rank-1 Galois codes, Rains punctured Hermitian/CSS BCH, symplectic catalytic Construction X and orthogonal-split Construction X3, twisted Hermitian and CSS Plotkin, general-$q$ extended quadratic-residue self-dual codes, and two-level generalized quantum concatenation);
3. **Exact rational linear-programming Farkas dual certificates** over $\mathbb{Q}$ (`fractions.Fraction`, stored deterministically in `data/upper_certificates.jsonl.gz`) for the 1997--1999 Shor--Laflamme MacWilliams and Rains shadow inequalities (strictly general-quantum: `pure=false` for all $k \ge 1$, `pure=true` for all $k = 0$);
4. **Textbook quantum stabilizer propagation** (eight additive lower rules including `symbol_split`, quantum `concatenation`, and two-level generalized concatenation `gen_concat`, plus three universal upper contrapositives) replayed from base bounds and verified seeds.

No external Python packages, solvers, or proprietary constructions are required for verification.

## Quick Start

From inside this directory:

```bash
./verify.sh --jobs 4 --with-tests
```

`verify.sh` compiles `distance_checker.cpp` with `-O3 -std=c++17 -Wall -Wextra -Werror` into a temporary build directory (removed automatically on exit), runs all tamper-resistance test suites (`tests/test_tamper.py`, `tests/test_algebraic_verifier.py`, and `tests/test_algebraic_verifier_v2.py`), and then runs `python3 -B verify.py` to check:
1. SHA-256 digests in `manifest.json` for every file in the bundle (rejecting modified files, missing files, extra unhashed files, and symlinks);
2. Every raw lower-bound witness in `data/lower_witnesses.jsonl` (strict JSON schema, independent Python checks of $\mathbb{F}_p$ symplectic isotropy and row rank, and exact C++17 minimum-distance and purity verification) plus every algebraic witness in `data/algebraic_witnesses.jsonl` (exact pure-stdlib verification via `algebraic_verifier.py`);
3. Every upper-bound certificate in `data/upper_certificates.jsonl.gz` (strict schema rejecting floats and booleans, exact rational domain soundness, dual nonnegativity, exact column feasibility $c_r \ge 0$, and strict right-hand side $< 0$);
4. `data/propagation_dag.jsonl` (acyclic, well-founded topological ordering and strict precondition verification for every edge) together with an independent fixpoint replay confirming zero conflicts and exact cell-by-cell agreement with `data/bounds_table.json`.

Options passed to `./verify.sh` are forwarded to `verify.py`:
- Default (`./verify.sh --jobs N`): runs all 4 stages across 100% of witnesses, certificates, DAG edges, and cells.
- `--with-tests`: runs `tests/test_tamper.py`, `tests/test_algebraic_verifier.py`, and `tests/test_algebraic_verifier_v2.py` before bundle verification.
- `--skip-lower`: checks `manifest.json`, lower witness schema/IDs/count, all algebraic witnesses in `data/algebraic_witnesses.jsonl`, all `upper_certificates.jsonl.gz` in exact $\mathbb{Q}$, `propagation_dag.jsonl`, and fixpoint replay vs `bounds_table.json` (omitting only raw-matrix Python algebra and C++ distance/purity checks).
- `--only-lower [--shard i/N]`: checks `manifest.json` plus full Python isotropy/rank and C++ distance/purity checks for all lower witnesses or for deterministic snake-draft shard `i` of `N` (`1 <= i <= N`).
- `--timeout-sec S`: per-witness C++ checker timeout in seconds.

## Summary of Verified Bounds

| Metric | Value |
|---|---:|
| Prime-power alphabets `q` | `18` (`2..32`) |
| Block-length range `n` | `q=2: 1..256`; `q in {3..9}: 1..100`; `q in {11..32}: 1..60` (`0 <= k <= n`) |
| Total `(q, n, k)` cells | `84,842` |
| Exact cells (`d_lo == d_hi`) | `21,913` |
| Open cells (`d_lo < d_hi`) | `62,929` |
| Conflicts (`d_lo > d_hi`) | `0` |
| Lower-bound raw matrix witnesses (`data/lower_witnesses.jsonl`) | `2,058` |
| — pure (`k >= 1`) / degenerate (`k >= 1`) / self-dual (`k == 0`) | `1,751` / `17` / `290` |
| Lower-bound algebraic witnesses (`data/algebraic_witnesses.jsonl`) | `5,414` |
| Upper-bound exact-$\mathbb{Q}$ Farkas certificates (`data/upper_certificates.jsonl.gz`) | `17,733` |
| Topological propagation edges (`data/propagation_dag.jsonl`) | `106,306` |

## File Layout

| Path | Description |
|---|---|
| `distance_checker.cpp` | Single-file C++17 (standard library only) raw $\mathbb{F}_p$-symplectic distance and purity verifier (automatic CSS decoupling, multi-IS general-$p$ Brouwer--Zimmermann, and verified monomial-automorphism orbit reduction) |
| `algebraic_verifier.py` | Single-file Python 3 (standard library only) fail-closed verifier for the eighteen algebraic stabilizer families |
| `verify.py` | Single-file Python 3 (standard library only) manifest, schema, isotropy/rank, algebraic, exact-$\mathbb{Q}$ Farkas, DAG, and fixpoint verifier (with `--skip-lower`, `--only-lower`, and `--shard i/N`) |
| `verify.sh` | One-command build-and-verify entrypoint (builds into a temporary directory) |
| `tests/test_tamper.py` | Standalone tamper-resistance, gauge-invariance, CSS decoupling, general-$p$ BZ, verified automorphism, algebraic, gzip, `gen_concat`, and sharding unit test suite (`21` test methods) |
| `tests/test_algebraic_verifier.py` | Standalone positive, adversarial tamper, and C++ ground-truth test suite for core and phase-2/3 algebraic families (`29` test methods) |
| `tests/test_algebraic_verifier_v2.py` | Positive, adversarial tamper, C++ small-matrix cross-check, and full-seed suite for v2 algebraic families (`11` test methods) |
| `data/lower_witnesses.jsonl` | Explicit block-form check matrices `[H_X | H_Z]` with stable anonymous IDs (`2,058` active in `w-0001..w-2063`; `5` retired IDs omitted) |
| `data/algebraic_witnesses.jsonl` | Self-contained algebraic stabilizer witnesses (`a-0001..a-5414`) verified by `algebraic_verifier.py` |
| `data/upper_certificates.jsonl.gz` | Deterministic gzip-compressed exact-$\mathbb{Q}$ Shor--Laflamme + Rains shadow duals (`17,733` active certificates, lossless Pareto-pruned) |
| `data/propagation_dag.jsonl` | Topologically ordered derivation edges `e-00001..e-106306` |
| `data/bounds_table.json` | Summary metadata (`max_n_by_q`) and `[d_lo, d_hi]` interval for all `84,842` cells |
| `manifest.json` | SHA-256 checksum index of every other file in the bundle |

## Mathematical Model

### 1. Lower-Bound Witnesses (`data/lower_witnesses.jsonl`)

Each line encodes a general additive stabilizer code over $\mathbb{F}_p$ with `q = p^m`, length `n`, logical dimension `k`, target minimum distance `d`, and exact purity flag `pure` in explicit block form $H = [H_X \mid H_Z] \in \mathbb{F}_p^{r \times 2nm}$, where $r = m(n - k)$ and qudit $i \in \{0, \dots, n - 1\}$ occupies columns $[im, (i+1)m)$ of both $H_X$ and $H_Z$:

- **Symplectic isotropy:** $H_X H_Z^T - H_Z H_X^T \equiv 0 \pmod p$.
- **Full rank:** $\operatorname{rank}_{\mathbb{F}_p}(H) = r = m(n - k)$.
- **Distance & purity:** Let $S = \operatorname{rowspace}_{\mathbb{F}_p}(H)$ and $N(S) = \{v \in \mathbb{F}_p^{2nm} : v \text{ commutes with } S\}$. For $k \ge 1$, the code satisfies $d \ge d_{\text{target}}$ iff every vector in $N(S) \setminus S$ has qudit Hamming weight $\ge d_{\text{target}}$; for $k = 0$ (self-dual, $S = N(S)$), every nonzero vector in $S$ must have qudit Hamming weight $\ge d_{\text{target}}$. The flag `pure=true` holds iff no nonzero vector in $S$ has qudit Hamming weight $< d_{\text{target}}$.

Wave 1--2 matrices (`w-0001..w-1451`) are stored in canonical reduced row-echelon form (RREF) over $\mathbb{F}_p$ after coordinate permutation and per-qudit local symplectic basis transformations; `w-1452..w-2063` store explicit block-form check matrices `[H_X | H_Z]` (including `n > 60` anchors, extended quadratic-residue and circulant self-dual codes, general CSS witnesses, and binary symplectic subset-deletion/cap/graph-state codes). All `2,058` active matrices are verified directly from raw entries for isotropy, full rank, minimum distance, and exact purity.

`distance_checker.cpp` verifies distance and purity directly from raw $H$ using automatic exact CSS decoupling (checking $C_Z \bmod S_X$ and $C_X \bmod S_Z$ whenever every row is pure-$X$ or pure-$Z$), fail-closed $\mathbb{F}_p$-verified monomial-automorphism orbit reduction (supporting both automatic verified site-permutation discovery and explicit `BLOCK_SYMP_AUTO` `PERM`/`MONO` generators), and three exact engines selected strictly for speed:
- **Mode A (`gray`):** projective enumeration of $N(S)$ (bit-packed for $p = 2$);
- **Mode B (`bz`):** multi-information-set site-block Brouwer--Zimmermann search across natural, reversed, and coprime-strided site orderings (bit-packed with `popcountll` fast path for $p = 2$, single-pass site-by-site early-exit `uint8_t` kernel for $p > 2$);
- **Mode C (`subsets`):** incremental $\binom{n}{d-1}$ site-block rank-duality DFS using exact Schur-complement projection on $G$ with exact lex-min automorphism prefix pruning (for $p = 2$, evaluating normalizer dual rank $\operatorname{rank}(K_T)$ lazily only when $\operatorname{rank}(G_T) < 2m|T|$; for $p > 2$, tracking $\operatorname{rank}(K_T)$ along internal nodes and skipping leaf $K$ checks whenever $\operatorname{rank}(G_T) = 2m|T|$).

### 1b. Algebraic Lower-Bound Witnesses (`data/algebraic_witnesses.jsonl`)

Each line encodes a compact self-contained parameter witness (`a-0001..a-5414`) verified fail-closed in pure Python 3 standard library by `algebraic_verifier.py` across eighteen textbook additive-stabilizer families:
1. `css_cyclic_bch`: symmetric or asymmetric CSS cyclic codes over $\mathbb{F}_q$ ($\gcd(n_{\text{cyc}}, p) = 1$) with Hartmann--Tzeng/Roos/van Lint--Wilson shifting decision-tree/BCH distance certificates and optional binary overall-parity extension;
2. `css_constacyclic_bch`: symmetric or asymmetric CSS $\lambda$-constacyclic codes over $\mathbb{F}_q$ with twist order $r \mid (q - 1)$ ($Z_1 \subseteq \{z \equiv 1 \pmod r\}$, $Z_2 \subseteq \{z \equiv -1 \pmod r\}$, $Z_1 \cap (-Z_2) = \emptyset$) and Hartmann--Tzeng/Roos/van Lint--Wilson/BCH bounds;
3. `hermitian_constacyclic_bch`: Hermitian dual-containing $\lambda$-constacyclic codes over $\mathbb{F}_{q^2}$ with twist order $r \mid (q + 1)$ and Hartmann--Tzeng/Roos/van Lint--Wilson/BCH bounds;
4. `steane_enlargement_cyclic`: exact $q$-ary Steane enlargement from nested cyclic codes $C_2^\perp \subseteq C_2 \subsetneq C_1$ with $\lceil ((q + 1) / q) d_1 \rceil$ distance bound;
5. `reed_muller_css`: symmetric or asymmetric $q$-ary generalized quantum Reed--Muller CSS codes with exact dimension and Kasami--Lin--Peterson minimum distance;
6. `hermitian_curve_ag`: one-point Hermitian curve AG codes over $\mathbb{F}_{q^2}$ (`full_unweighted` with sharp $m_{\deg} \le q^2 - 2$, or `weighted_points` with Rabin irreducibility and explicit weighted Hermitian orthogonality) with exact Feng--Rao order bound;
7. `quantum_mds_grs`: Euclidean/Hermitian quantum MDS generalized Reed--Solomon codes, Frobenius--Pfaffian rank-1 $p$-Galois QMDS codes over composite $q = p^m$ (`frobenius_pfaffian`), and parity $d=2$ codes;
8. `elliptic_curve_ag`: genus-1 elliptic curve AG codes over $\mathbb{F}_{q^2}$ with exact Tate discriminant $\Delta \ne 0$, weighted Hermitian orthogonality, and Goppa bound $d \ge t$;
9. `punctured_hermitian_bch`: Rains (1999) Theorem 20 quantum puncture codes on Hermitian constacyclic BCH/HT/Roos/VLW parents with exact $\mathbb{F}_q$ root-vanishing over splitting field $\mathbb{F}_{q^s}$;
10. `punctured_css_bch`: CSS puncture codes and characteristic-2 punctured Steane enlargement with exact support-rank verification;
11. `catalytic_cx`: symplectic catalytic Construction X on Hermitian constacyclic and CSS cyclic codes with self-contained embedded auxiliary witnesses;
12. `plotkin_nested_cyclic`: twisted Hermitian $(u \mid \alpha u + v)$ Plotkin construction ($\alpha^{q+1} = -1$) for all prime powers $q$;
13. `qr_extended_selfdual`: extended quadratic-residue self-dual codes (`binary_ext_qr` for $n_0 \equiv 7 \pmod 8$, `f4_hermitian_ext_qr` for $n_0 \equiv 5 \pmod 8$) via Gleason--Prange $PSL_2(n_0)$ transitivity and the square-root bound;
14. `one_point_ag`: smooth Artin--Schreier ($L(y) = f(x)$) and Kummer ($y^a = f(x)$, squarefree $f$) one-point AG codes with weighted Hermitian orthogonality over $\mathbb{F}_{q^2}$ or weighted Euclidean CSS orthogonality over $\mathbb{F}_q$ (`kummer_css`, `artin_schreier_css`) and exact Feng--Rao order bound;
15. `extended_qr_self_dual`: general-$q$ extended quadratic-residue self-dual codes (`hermitian` with Legendre symbol $(-q/\ell) = -1$, `css_binary_doubly_even` for $\ell \equiv 7 \pmod 8$, `css_ternary_self_dual` for $\ell \equiv 11 \pmod{12}$) with optional cyclic HT/Roos/VLW lift, Gleason--Prange $+1$, and exact weight divisibility;
16. `construction_x_cyclic`: Quantum Construction X and orthogonal-split two-auxiliary Construction X3 on Hermitian constacyclic and CSS cyclic codes with inline verified auxiliary codes and exact degenerate purity tracking;
17. `plotkin_cyclic`: Quantum Plotkin doubling ($(u \mid u+v)$ in characteristic $2$, $(u+v \mid u-v)$ in odd characteristic) on Hermitian constacyclic and CSS cyclic codes;
18. `gen_concat_cyclic`: two-level generalized quantum concatenation on nested Hermitian constacyclic or CSS cyclic inner chains $Q_0 \supset Q_1$ with inline verified outer codes and exact degenerate purity tracking.

### 2. Upper-Bound Certificates (`data/upper_certificates.jsonl.gz`)

Each line encodes an exact rational Farkas dual vector proving non-existence of a general quantum `[[n, k, >= d]]_q` code (so $d_{\text{hi}} \le d - 1$) under the 1997--1999 Shor--Laflamme MacWilliams and Rains shadow linear-programming system:
- Variables represent the quantum weight enumerator $A_0, \dots, A_n \ge 0$ with $A_0 = 1$ and $\sum_r A_r = q^{n-k}$ (scaled by $q^{n-k}$ convention);
- Equality constraints on $K_j(A) - q^{n-k} A_j = 0$ are permitted only for $j \le d - 1$ when $k \ge 1$ (`pure=false`), and `y_pure_zero` and `y_shadow_eq` are strictly forbidden at $k \ge 1$ (`pure=true` is permitted only at $k = 0$, with `y_shadow_eq[j]` restricted to odd $n - j$);
- Inequality dual multipliers `y_macwilliams_ub` and `y_shadow_ub` must be nonnegative;
- Every entry in `dual` must be an exact JSON integer or reduced `"num/den"` rational string (`den >= 2`, `gcd(|num|, den) = 1`); floating-point numbers and booleans are rejected;
- All primal column sums satisfy $c_r \ge 0$ for $0 \le r \le n$, and the exact dual right-hand side satisfies $y_{\text{a0}} + y_{\text{sum}} q^{n-k} < 0$.

### 3. Propagation Rules (`data/propagation_dag.jsonl`)

Starting from textbook base bounds ($d_{\text{lo}}(q, n, k) = 1$ with `pure_to = inf` at $k = n$ else `1`; $d_{\text{hi}}(q, n, k) = \lfloor (n - k) / 2 \rfloor + 1$, the quantum Singleton bound) and the verified seeds above, only the following sound additive-stabilizer rules are allowed:

- **Lower rules (8):**
  1. `lengthening`: $(n, k, d) \to (n + 1, k, d)$ for $k \ge 1$, $n + 1 \le \max_n(q)$, yielding `pure_to = 1`.
  2. `subcode`: $(n, k, d) \to (n, k - 1, d)$ with `pure_to = min(pt, d)` for $k \ge 2$; for $k = 1 \to 0$, requires `pt >= d`, yielding `pure_to = d`.
  3. `puncturing`: $(n, k, d) \to (n - 1, k, d - 1)$ for $n \ge 2, d \ge 2, k \le n - 1$, yielding `pure_to = max(1, pt - 1)`; requires `pt >= d` when $k = 0$, and requires either $q$ prime or `pt >= 2` when $k \ge 1$.
  4. `shortening`: $(n, k, d) \to (n - 1, k + 1, d - 1)$ for $n \ge 2, d \ge 2, k + 1 \le n - 1$, requiring `pt >= d`, yielding `pure_to = d - 1`.
  5. `direct_sum`: $(n_1, k_1, d_1, pt_1) + (n_2, k_2, d_2, pt_2) \to (n_1 + n_2, k_1 + k_2, \min(d_1, d_2))$ for $n_1 + n_2 \le \max_n(q)$, yielding `pure_to = min(pt_1, pt_2)`.
  6. `symbol_split`: $(N, K, D, pt)_{q^r} \to (rN, rK, D, pt)_q$ for $r \ge 2$, $rN \le \max_n(q)$, $D \ge 2$ (re-grouping each $q^r$-qudit into $r$ $q$-qudits preserves $\mathbb{F}_p$-symplectic isotropy, rank, and $\operatorname{wt}_q \ge \operatorname{wt}_{q^r}$, including $K = 0$).
  7. `concatenation`: inner $(n_{\text{in}}, k_{\text{in}}, d_{\text{in}}, pt_{\text{in}})_q$ + outer $(N, K, D, pt_{\text{out}})_{q^{k_{\text{in}}}} \to (n_{\text{in}} N, k_{\text{in}} K, d_{\text{in}} D)_q$ for $n_{\text{in}}, N \ge 2$, $k_{\text{in}}, K \ge 1$, $d_{\text{in}}, D \ge 2$, $n_{\text{in}} N \le \max_n(q)$, yielding `pure_to = min(pt_in, d_in * pt_out)`.
  8. `gen_concat`: inner $(n_1, k_1, d_1, pt_1)_q$ ($n_1 \ge 2, 1 \le k_1 < n_1, d_1 \ge 2$, nested inside trivial $Q_0 = [[n_1, n_1, 1]]_q$) + outer $O_1 = (N, K_1, D_1, pt_{o1})_{q^{n_1 - k_1}}$ ($N \ge 2, D_1 \ge 2, pt_{o1} \ge 2$) + optional outer $O_2 = (N, K_2, D_2, pt_{o2})_{q^{k_1}}$ (omitted in 2-parent mode when Register B uses trivial $[[N, N, 1]]_{q^{k_1}}$, i.e., $K_2 = N, D_2 = 1, pt_{o2} = \infty$) $\to (n_1 N, (n_1 - k_1) K_1 + k_1 K_2, d_{\text{new}})_q$ with `pure_to = min(pt_o1, d_1 * pt_o2)` and exact distance bound $d_{\text{new}} = \min(T)$ where $T$ contains $pt_{o1}$, plus $D_1$ if $K_1 \ge 1$, plus $d_1 D_2$ if 2-parent mode or $K_2 \ge 1$, plus $d_1 pt_{o2}$ if $K_1 = K_2 = 0$.
- **Upper contrapositives (3):**
  1. `lengthening_upper`: $(n, k, \le u) \to (n - 1, k, \le u)$ for $k \ge 1, n - 1 \ge \max(1, k)$.
  2. `subcode_upper`: $(n, k, \le u) \to (n, k + 1, \le u)$ for $k \ge 1, k + 1 \le n$.
  3. `puncturing_upper`: $(n, k, \le u) \to (n + 1, k, \le u + 1)$ for $k \ge 1, n + 1 \le \max_n(q)$, strictly for **prime** $q$ only.

No pure-QMDS shortening contrapositive and no classical shortening rule are used.

## Trust Model & Trusted Computing Base (TCB)

To verify every claim in this archive, a reader trusts only:
1. A standard C++17 compiler, standard Python 3 interpreter, and OS kernel/filesystem;
2. The soundness of the short, self-contained checkers `distance_checker.cpp` (exact raw $\mathbb{F}_p$ linear algebra, isotropy, rank, verified automorphism checks, and exhaustive distance/purity search), `algebraic_verifier.py` (exact pure-stdlib verification of the eighteen algebraic stabilizer families), and `verify.py` (SHA-256 manifest verification, independent isotropy/rank checks, algebraic dispatch, exact-$\mathbb{Q}$ Shor--Laflamme/Rains Farkas verification, DAG checking, and fixpoint propagation replay);
3. The textbook quantum stabilizer theorems underlying the eighteen algebraic stabilizer constructions, the MacWilliams/Rains shadow LP inequalities, and the eleven additive propagation rules (eight lower, three upper) listed above.

The bundle makes **no** trust assumptions about how the matrices or dual vectors were originally discovered, contains no machine-checked Lean/Coq proof of the C++ or Python checker source itself, and relies on exact arbitrary-precision integers/rationals in Python and overflow-bounded integer arithmetic in C++.
