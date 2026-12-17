# Distance from exact rank checks

A `stabilizer_cut_rank` artifact certifies an **L2 cell lower bound**.
The pure case is developed below. The [support-rank supplement](ternary_supports.md)
also covers positive-dimensional binary codes allowing degeneracy, large
ternary tableaux and the precise conditions for binary cyclic reduction.
It stores the full generator matrix and field specification. The verifier
recomputes all ranks from that matrix. It accepts no asserted ranks, lists of
orbits, solver answers or external proof files. A positive result proves
existence at the target distance. It gives no upper bound or novelty claim.

## What the checker proves

Write `t = d_target - 1`. Every error of weight at most `t` is supported
inside some set of size exactly `t`. The common tableau checker validates the
field, dimensions, rank, commutation and stated linearity first.

For a graph state over GF(q), the checker requires `k = 0` and the canonical
matrix `[I | G]` with symmetric, loopless G. The row space is
self-dual under the trace symplectic pairing. Indeed it is isotropic by
symmetry and has size `q^n`. A word `(x, xG)` is supported in T exactly when
x vanishes outside T and `x[T] G[T, complement(T)] = 0`. Full row rank of
this cut excludes every nonzero such word. For a circulant G, simultaneously rotating the two
index sets just permutes the cut. The checker generates one fixed-weight
binary necklace per orbit and checks that the sum of their least periods is
`binom(n,t)`. In the necklace recursion a prefix of period p can copy the
symbol p positions back or increase it and begin a new period. Only periods
dividing n give a complete necklace. Tests expand the orbits and compare
with the full support sets for small n. For any noncirculant graph, the
checker visits every support without symmetry reduction and enforces a
limit of 100,000 supports. In particular the two-block length-16 qutrit
witness requires all 8,008 six-site cuts.

For a stabilizer over GF(q), including positive k, let q = p^m.
With `fq_linear`, expand the generators into their prime-field basis,
including every basis multiple. With `fp_additive`, check the m(n−k)
given rows directly for prime-field rank and trace commutation. This
second case supports the [Frobenius witnesses](frobenius.md). At each site there are 2m columns. The trace-symplectic
syndrome map differs from this tableau by an invertible local change
of coordinates. Indeed the field trace pairing is nondegenerate and
the symplectic swap with one sign change is invertible. Thus on every
set of t sites rank 2mt over GF(p) excludes all nonzero normalizer words
there, including stabilizers. The characteristic-two check uses packed
binary elimination even over GF(4). The qutrit check uses GF(3) elimination.

## Short linear codes

The matrices in `scripts/certify_short_codes.py` were found by searching
tableaux of the form [X | XG] with G symmetric. Symmetry gives isotropy
because XGXᵀ is symmetric. Simultaneously rotate the full blocks of
length L, leaving any trailing site fixed. We took the row space of X
invariant under this permutation and chose entries of G constant on
its orbits on unordered pairs. The table lists the resulting pure
witnesses. The final column counts normalizer words at the target
distance by independent enumeration and the MacWilliams transform.

| q | n | k | d | L | Fixed sites | Words at d |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 16 | 7 | 4 | 8 | 0 | 452 |
| 3 | 12 | 2 | 5 | 3 | 0 | 486 |
| 3 | 12 | 5 | 4 | 6 | 0 | 1224 |
| 3 | 14 | 6 | 4 | 7 | 0 | 686 |
| 3 | 15 | 4 | 5 | 5 | 0 | 540 |
| 3 | 15 | 7 | 4 | 7 | 1 | 938 |
| 3 | 16 | 5 | 5 | 5 | 1 | 790 |
| 3 | 16 | 9 | 4 | 8 | 0 | 4120 |
| 4 | 15 | 5 | 5 | 5 | 0 | 2613 |
| 4 | 16 | 3 | 6 | 4 | 0 | 1344 |
| 4 | 16 | 6 | 5 | 5 | 1 | 3423 |

Only the explicit matrices are needed. The checker examines every
support for these witnesses, independently of the shift symmetry.
Run `.venv/bin/python scripts/certify_short_codes.py` to rebuild them
together with the [refined binary](refined_shadow.md),
[binary section](binary_sections.md) and [ternary projection](ternary_projection.md)
upper certificates. All bounds concern registry coverage. They make
no claim to priority.

### Prior construction at length 16 and its length-12 consequence

On 11 October 2026, Mohamed Farhan S. deposited a pure `[[16,9,4]]_3`
matrix in [v1.0](https://doi.org/10.5281/zenodo.23295497). The file
`qec_d4_records_2026-10/qutrit/q3_16_9_4.txt` has
`sha256:adf6badec0d007b22edb6020322b2e3ea419dcd49f7012e7b13e426e3f325472`.
The [replay test](../../tests/test_qutrit_provenance.py) transcribes
its seven rows with separators removed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

For each output site i, multiply the row pair (x, z) at site pᵢ of
the CertBounds length-16 matrix on the right by Mᵢ over GF(3). The
permutation uses one-based indices. Each four-digit block gives a
two-by-two matrix in row-major order.

```
p = 1 6 3 8 5 2 7 4 12 9 14 11 16 13 10 15
M = 0120 0211 0212 0120 0210 0122 0121 0210 1201 2202 1001 1201 2102 1101 2002 2102
```

Every determinant is one. The transformed rows span exactly Farhan's
row space, proving local Clifford equivalence up to permutation.

The length-12 consequence is our deduction from the length-16 data.
Apply [Ketkar, Klappenecker, Kumar and Sarvepalli, Theorem 54](https://arxiv.org/abs/quant-ph/0508070)
(version 2).
In Farhan's original order, multiply the Z columns by `2120` repeated
four times and delete sites 4, 8, 12 and 16 from both halves. This
multiplier annihilates the vector of local symplectic products for
each pair of rows, so the restricted rows commute. They have rank 7,
and all 220 triples have syndrome rank 6. This gives a pure
`[[12,5,4]]_3` by the integer Singleton bound.

The certified length-12 witness has 78 stabilizer words of weight 8.
Each of the eight weight-12 multipliers in this puncture code gives
50. Local Clifford operations and permutations preserve this count,
so the certified witness is inequivalent to each of those punctures.

## Cyclic ideals and symplectic neighbors

Run `.venv/bin/python scripts/certify_cyclic_neighbors.py` after the
short-code script above. It reconstructs six cyclic tableaux and two
symplectic neighbors, checks their full sets of cuts and applies the
same propagation rules.

For a cyclic seed let X consist of the first n−k shifts of the
coefficient vector of a monic divisor g of degree k of tⁿ−1. These
rows are independent by their distinct polynomial degrees. For a
symmetric circulant matrix G with zero diagonal, take Z = XG as
before. The search enumerates g and the first floor(n/2) off-diagonal
entries of G. Since G commutes with shifts, storing the first row of
each of X and Z suffices for replay. This includes repeated-root
cases, for example g = 1 + t² for the binary length-14 code.

For neighbor search choose a vector u nonzero at two sites, one
inside a failing cut and one outside. For a nonzero field element c,
replace every row v by

```
v + c (x_v · z_u − z_v · x_u) u .
```

This is invertible with inverse obtained by negating c. The cross
terms in the alternating form cancel and the self-pairing of u is
zero. Thus each step preserves dimension and commutation. We keep
moves that do not increase the number of deficient cuts. We make
no symmetry assumption about the final tableau.

## Replay and trust

The trusted computation includes the Python tableau validator, support enumeration
and exact elimination or interpolation in `src/certbounds/cut_rank.py`. For
large explicit tableaux it also includes the C++17 elimination backends and compiler.
Binary elimination
uses XOR. Other fields use the declared field operations. The verifier accepts
prime-power alphabets `q ∈ {2, 3, 4, 5, 7, 8, 9}`, `n ≤ 30`, and `d ≤ 16`
(with `2(d − 1) ≤ n − k`), including `css_fq_linear` and `fq2_hermitian` tableaus.
The usual limit before symmetry reduction is one million supports (2.5 million for
finite-field C++ support replay). Large binary additive circulants can use cyclic orbits.
Ququart distance-eight tableaux can cover up to binom(30,7) = 2,035,800
supports by sharing binary echelon bases across common prefixes.
Noncirculant graphs have a separate limit of 100,000 supports.
For binary-additive ququart matrices the checker can also reconstruct
a [GF(32) interpolation proof](trace32.md) from the first 5(d−1) rows
of a validated tableau. For validated `fq2_hermitian` and `css_fq_linear` tableaux,
the checker likewise recognizes extended generalized Reed-Solomon (Vandermonde)
matrices directly from the matrix entries: every column must be either an affine
scaled power vector `v_j (1, x_j, …, x_j^{r-1})^T` with nonzero `v_j` and pairwise
distinct `x_j`, or at most one projective-infinity column `(0, …, 0, v_∞)^T` with
nonzero `v_∞`, which guarantees full rank on every `t ≤ r` columns without
combinatorial enumeration. For non-Vandermonde finite-field tableaux (including
constacyclic Hermitian, algebraic-geometry, and ovoid-cap constructions over
GF(25)), `field_supports.cpp` builds exact arithmetic tables directly from the
declared `(p, m, modulus_poly)` and replays either all `binom(n, t)` supports or,
after verifying exact `λ`-constacyclic row-space invariance, every fixed-weight
necklace orbit summing to `binom(n, t)`. If recognition fails the enumeration limits apply.

Run `./certify verify-diff` for the full replay, including digest bindings,
math and propagation. Running `.venv/bin/python scripts/certify_cut_ranks.py`
reconstructs and checks the witnesses and writes stronger lower bounds,
their consequences and synchronized paper claims. The explicit circulants
cover parameters in arXiv:0801.3773, Table 6. The binary length-28 construction
uses arXiv:quant-ph/9608006, Table II and Theorem 12. Two shortenings of the
binary length-30 graph are checked directly so the proof graph remains
acyclic even with historical bounds retained.

## Additional explicit matrices

For pure field-linear binary and ququart tableaux above one million supports,
`binary_supports.cpp` traverses all increasing sets of d−1 sites. The validated
prime-field expansion has at most 60 rows. Each binary column fits in one
64-bit word. A qubit contributes two consecutive columns and a ququart four.
Elimination uses the lowest nonzero bit as pivot. An independent column
occupies an empty pivot without modifying the existing basis. Removing
the pivots introduced by one site restores the previous basis exactly.
A dependent prefix has a dependent completion. Success requires exit code
zero and the full binomial count, up to 54,627,300 sets for n=30 and d=12.
This path accepts only pure distance. It leaves the criteria for graph
states, binary-additive interpolation and degenerate codes unchanged.

Run `scripts/certify_binary_projection_split.py` followed by
`scripts/certify_additional_rows.py` with the project Python environment.
The latter reads the [29 frozen tableaux](../../evidence/literature-matrices/additional-rows.json).
Each entry records a table URL or repository commit, the source file digest
and the rows needed for offline reconstruction. For the 24 table entries the
digits 0, 1, 2, 3 at q=4 denote 0, 1, a, a² with a²=a+1. The script accepts
alternate ququart rows as a field basis only after equality of the original
and expanded binary row spaces. Other prime-field X and Z rows are read
directly. For the length-16 ququart record, let t⁴=t+1 in GF(16).
Use a=t²+t and identify 0, 1, a, a² with the binary encodings 0, 1, 6, 7.
Take each source row and its t-multiple and write each symbol as x+t z.
The resulting GF(4) rows undergo the same independent rank,
commutation and support checks as the other tableaux.
