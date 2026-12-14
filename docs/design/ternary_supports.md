# Support rank certificates for explicit stabilizers

The inputs to `stabilizer_cut_rank` specify the field, the code parameters,
the distance convention and an explicit generator matrix. The validator
checks field encodings, dimensions, row rank and all trace commutators.
It expands the matrix over the prime field before the following tests.

## Distance tests

Write H for the expanded matrix with r independent rows. Each site has
w columns, twice the extension degree over the prime field. For a set T
of t sites, let H[T] denote the restriction to its columns. The space of
commuting errors supported within T has dimension

    w t − rank(H[T]).

Indeed the syndrome map on those coordinates is H[T] multiplied by an
invertible block diagonal matrix of local trace-symplectic pairings.
Every smaller support lies in a set of size t = d − 1. Thus full column
rank on every such set certifies pure distance at least d. This argument
also applies to self-dual states under the stabilizer minimum convention.

For positive-dimensional binary codes permitting degeneracy, the span of
stabilizer rows supported within T has dimension

    r − rank(H[complement of T]).

It is the image of the kernel of restriction to the complement under an
injective encoding. Commutation puts it inside the commuting error space.
Equality of dimensions is therefore necessary and sufficient for the
absence of a logical error on T. For full-rank H[T] both dimensions are
zero. The checker explicitly evaluates the complementary rank whenever
the first dimension is positive. Only the binary positive-k path accepts
this distance mode, with at most one million supports. The rank test for
purity is unchanged.

## Exhaustive replay

For ternary additive matrices with more than 10,000 supports the L2
checker compiles `src/certbounds/ternary_supports.cpp` with a C++17
compiler. Each consecutive pair of columns is one site. A column has
disjoint bit masks for entries equal to 1 and 2. Negation exchanges
them. Addition uses the cases 1+0, 0+1, 2+2 for a result of 1 and
2+0, 0+2, 1+1 for a result of 2. With at most 30 rows the masks fit
in 32 bits.

The recursive traversal selects sites in strictly increasing order.
Insertion normalizes the first remaining nonzero entry to 1. An existing
pivot with that leading position cancels it. An independent new column
occupies exactly one previously empty pivot, without modifying earlier
columns. Clearing just the two occupied pivots after visiting all
children restores the prefix. A dependent prefix stays dependent in every extension.
The checker must exit successfully and report exactly the binomial
coefficient counting supports. Build failure, a malformed matrix or a
partial traversal prevents certification. Trust includes the compiler,
integer operations, validator and traversal.

Large pure binary matrices can use the existing necklace traversal.
First the rank of the stack of H and its simultaneous one-site rotation
must equal r. Both matrices have rank r, so the rotation acts by an
invertible change of row basis. Column ranks are constant on rotation
orbits. The checker visits each support necklace and sums its least
period, requiring the full binomial count. At length 29 and t = 10 this
gives 690,690 orbits and 20,030,010 supports. A broken symmetry is a
verification failure on this path.

## Reconstructing the inputs

The two imports and the subsequent DOI checks are in
`scripts/certify_literature_matrices.py`. The files under
`evidence/literature-matrices/` have pinned SHA-256 digests.
Each text header gives q, n, k, the certified minimum distance, the
mode and the source identifier. The next n−k lines give X followed by Z
in the registry field encoding. The Hermitian JSON contains the original
extension-field generator rows. Every resulting matrix is checked from
scratch. A proof that meets a paper's parameters may use different
generators. The registry makes no claim of equivalence or priority.

* The matrix for q3-n18-k7 uses the ten rows of the indicated length-18
  dimension-eight source and an extra X row `212201000000000000`
  with zero Z. The additional row is a local subcode construction.
* The lengths 26 and 27 from the twisted construction use the corrected
  supplement identified in `evidence/literature/additive.yaml`. For
  lengths 25, 26 and 30 the state generator has identity X and symmetric
  Z. The length-28 double circulant uses the GF(9) basis 1, i with
  i squared equal to −1. The projected lengths 27 and 29 retain rows
  whose first X coordinate vanishes and then erase that site.
  These six independent witnesses prove lower bounds for
  [arXiv:2312.12288v2, Table 1](https://arxiv.org/pdf/2312.12288v2#page=3).
  The attained MDC column reports 10 for each. Larger witness values do
  not change the transcribed distances.
* At q4-n18-k4 the source is the binary additive q4-n17-k5 tableau.
  Take two hyperbolic pairs in its symplectic orthogonal space, made
  mutually orthogonal by projection after each pair. Pair their four
  rows with the standard trace-dual basis vectors at the new site.
  The two Gram matrices cancel in characteristic two. Checks on the
  original sites are retained. The four new columns are independent
  modulo the old rows on every support containing the new site.
* For [10.5281/zenodo.24624905](https://doi.org/10.5281/zenodo.24624905)
  the length-18 and length-19 matrices are the archived Hermitian rows.
  Each pure subcode in `subcodes.txt` starts with the parent's rows
  and their multiples by the extension generator in symplectic
  coordinates. The last row is an independent commuting GF(4) vector.
  A smaller normalizer preserves the pure distance bound.
* For the remaining displayed ternary consequences the script explicitly
  eliminates both X and Z on each shortened site before deleting it.
  It also constructs a subcode by adjoining a vector of the symplectic
  kernel outside the original span. Direct witnesses avoid reversing
  historical propagation dependencies.

Rebuild with the repository interpreter in the following order.

```sh
.venv/bin/python scripts/certify_ququart_short.py
.venv/bin/python scripts/certify_literature_matrices.py
.venv/bin/python scripts/certify_paper_bounds.py
.venv/bin/python scripts/index_additive.py --write
.venv/bin/python scripts/paper_bound_accounting.py --by paper
```

Run the full repository gate before accepting generated records. The
accounting export identifies the proof for each row when run without
the grouping option.
