# Reading the additive supplement

[additive.yaml](additive.yaml) lists the unassisted stabilizer claims selected
from 38 additional source identifiers. The unit is a source, cell and
direction. Several sources can support the same cell. The two releases
[10.5281/zenodo.23303035](https://doi.org/10.5281/zenodo.23303035) and
[10.5281/zenodo.23481970](https://doi.org/10.5281/zenodo.23481970) contain
disjoint lists of codes. Their titles are abbreviated in the registry.

Each group specifies the alphabet, distance convention, direction and
passage. Read each row as length, logical dimension exponent, distance and
optional row detail. The year for an arXiv identifier is the first posting
year. The separate version field selects the text that was read. File hashes
refer to the original PDFs and ZIP archives. The online table at
[10.3934/amc.2023036](https://doi.org/10.3934/amc.2023036) has a row locator
instead of a file hash.

From the repository root, regenerate or check the records offline with

```sh
.venv/bin/python scripts/index_additive.py --write
.venv/bin/python scripts/index_additive.py --check
.venv/bin/pytest -q tests/test_additive_index.py
```

A legacy DOI can contain characters such as angle brackets and colons.
The registry and scorecard paths encode punctuation using a tilde and
two hexadecimal digits. The original DOI stays in the record and the
claim ID. External DOI links use standard URL percent encoding.

The generator checks the transcription against the generated YAML and
binds each finite table to the active registry. Every row must have an
assumption-free proof of sufficient strength, in a compatible family and
distance mode. The table takes the weakest trust level among those proofs.
A missing proof leaves an unreviewed table at L0. A changed manual review,
a dispute or a downgrade of a checked table requires inspection.

The claimed layer of the grid preserves the original L0 values. For tied
best values we retain all attaining sources from this supplement and
prefer a pure existence claim for propagation. The separate certified
layer uses the verified proofs. A matching proof can be a different
construction. It establishes the parameter inequality alone. See
[the support-rank checks](../../docs/design/ternary_supports.md) for the
matrix formats, coverage argument and replay commands.

## Selection limits

- A construction supplies a lower bound. An exclusion supplies an upper
  bound only within the family it covers. The argument in
  [arXiv:2401.06618v2](https://arxiv.org/abs/2401.06618v2), Section 5.2,
  covers additive stabilizers via binary symplectic geometry. At length
  seven Singleton equality forces purity. At length eight the projection
  in Lemma 49 excludes the putative pure state.
- In [arXiv:2202.08084v1](https://arxiv.org/abs/2202.08084v1), Section 3
  identifies the zero-ebit inner codes. Tables 1 and 2 use net transmission
  for the outer codes. For instance, the apparent ququart length-17
  dimension-one entry comes from a dimension-five code consuming four
  ebits. Only the explicit unassisted inputs enter the supplement.
- In [arXiv:1906.04964v1](https://arxiv.org/abs/1906.04964v1), the opening of
  Example 6, the field of order nine and the two ternary consequences agree.
  The later binary subscript is inconsistent with those data. We omit
  the two state rows of Table I to avoid inferring a pure distance from
  unspecified state conventions.
- In [arXiv:2405.15057v2](https://arxiv.org/abs/2405.15057v2), Section VI,
  the extension parameter counts coordinates. In Table IV, the row for
  length 18 and dimension eight gives index two, co-index seven and two
  extra coordinates, totaling 16. The authors’ accompanying generator
  record instead starts at length 16 and adds two positions. We retain
  the printed quantum bound in a separate claim with this discrepancy
  disclosed. We exclude the comparison list in Table I.
- In [arXiv:1602.00413v4](https://arxiv.org/abs/1602.00413v4), Examples 1
  and 2 give exclusions. Example 3 retains a possible weight distribution,
  so it supplies no exclusion for length 23 and dimension one.

## Graph codes and Hermitian subfamilies

The 107 selected graph-code lower bounds use prime alphabets. We retain the
coding groups in [arXiv:0709.1780v1](https://arxiv.org/pdf/0709.1780v1#page=4)
and the stabilizer instances in
[arXiv:0801.0831v1](https://arxiv.org/pdf/0801.0831v1#page=6).
For [arXiv:0712.1979v4](https://arxiv.org/pdf/0712.1979v4#page=5) we use
the bar graphs and selected rows in Tables I–III. We exclude nonadditive
entries and the binary dimension 20, which is not a power of two. A search
table supplies existence alone. For 28 of these rows, the
primary registry proof allowed degeneracy. We added 21 pure witnesses
without changing the primary bounds.

Run `.venv/bin/python scripts/certify_graph_tables.py` to regenerate these
witnesses. They use 17 wheels, three bar graphs and a pentagon. For a
symmetric adjacency matrix A and a linear space of labels L, use checks
(x, xA) for x in the dot-product annihilator of L. Symmetry gives zero
symplectic pairings. The checker verifies the rank on every set of d−1
sites. This proves purity even for errors that fix a graph basis state.
The independently chosen wheel labels establish the parameters without
claiming equivalence to the original codes.

The next three sources supply 22 Hermitian lower bounds. The paper scorecard
checks that narrower scope separately from the additive grid.
[arXiv:1907.04391v5](https://arxiv.org/pdf/1907.04391v5) supplies six
extended Reed–Solomon cases for q in {2, 3, 4} and ten cases from the
two length-ten codes in Section 6. Theorem 9 uses pure quantum propagation.
Our checks shorten the Hermitian matrices directly. The alphabet of
the classical code is GF(q²), as in Theorem 9. For the generator
(λI | M), orthogonality requires λ^(q+1) = −H₀. The proof of Theorem 10
on page 10 drops the minus sign. We use the sign from the theorem
statement and check the Gram matrix in both fields. Section 6 credits
Glynn and Grassl–Gulliver for the original length-ten examples.

[arXiv:2208.13389v3](https://arxiv.org/pdf/2208.13389v3#page=24) supplies
five ternary cases by taking t equal to one or two and shortening on
zero through t positions.

For the length-15 ternary example in
[arXiv:2110.00769v2](https://arxiv.org/pdf/2110.00769v2#page=10) we use
Example 7(1), Lemma 6 and the numerical entry in Table III.
The independent witness in
[certify_literature_matrices.py](../../scripts/certify_literature_matrices.py)
evaluates 1, x and y on the 15 affine points of y³ − y = x² over GF(9).
The multiplier norm at x is the reciprocal derivative of the polynomial
with the distinct abscissae as its simple roots. The certificate checks
Hermitian orthogonality and full syndrome rank on every pair of sites.
This verifies the finite bound only. Run
`.venv/bin/python scripts/certify_literature_matrices.py` to replay the
matrix supplements, including the restored Hermitian certificates.

## Hermitian truncations and the length-55 endpoint

[arXiv:2108.08088v1](https://arxiv.org/pdf/2108.08088v1#page=5),
Examples 5–7 and 13, contributes 21 lower bounds in the grid. Run
`.venv/bin/python scripts/certify_cyclic_truncations.py` to reconstruct
the checks. For a cyclic divisor g of degree h, the shifts of g span the
cyclic code. The script generates its Euclidean dual by prescribing the
first h coordinates and solving the orthogonality recurrence. It verifies
that the recurrence closes after the stated period. Example 7 gives the
matrix directly. We take e² = e + 1 in GF(9).

A nonzero digit in a norm vector selects a column of the check matrix.
Scale that column by an element of the given norm. If the columns are
cᵢ and the digits are wᵢ, the Hermitian product matrix after scaling is
the sum of wᵢ cᵢ cᵢ* over the selected sites. The checker verifies that
it vanishes. Dropping dependent rows preserves the stabilizer. At length
nine the classical rank falls to four, and the registry already contains
a matching Hermitian proof from the circulant family.

The length-30 ternary check code also gives a direct pure [[29, 17, 5]]₃
witness. First take the kernel of the projection to coordinate zero.
Deleting that zero coordinate leaves six independent Hermitian checks.
Appending a fixed ancillary qutrit preserves the logical distance but
introduces weight-one stabilizers, so the length-30 dimension-17 entry
allows degeneracy. These two consequences have separate cell proofs.

### Checking Example 13

[Page 8](https://arxiv.org/pdf/2108.08088v1#page=8) uses coordinates 1–60
of the dual of a length-73 cyclic code. It reports puncture words of every
weight from 26 through 55. Expanding each weighted product equation into
two ternary equations gives a kernel of dimension 11. The 177,147 words
have nonzero weights **25 through 54**, including eight words of weight
25 and none of weight 55. The paper rows at lengths 26–30 remain valid.

Keeping coordinates 1–62 instead gives dimension 13. The nonzero weights
are **24 through 56**, including 36 words of weight 55. This change
recovers the missing endpoint. The length-24 and length-25 certificates
are separate consequences of the verification. Neither is counted as a
numerical row from the paper.

Run `.venv/bin/python scripts/check_puncture_endpoints.py` for both full
weight distributions and one pure [[n, n−14, 6]]₃ witness per nonzero
weight in each case. The check is separate from the 30-site registry.

1. The parent has rank seven and its row space is invariant under cyclic
   shifts. A row basis change preserves every column rank. Checking the
   rotation orbits therefore covers all 15,020,334 five-column sets.
2. Every such set is independent. Restriction and nonzero column scaling
   preserve that fact. For each chosen word the script checks rank seven
   and Hermitian self-orthogonality, giving pure distance at least six.
3. A dependent six-column set gives a dual word there by conjugating a
   column relation. The complementary columns have rank seven. A row
   combination supported on those six sites must therefore be zero.
   The dual word is logical and proves distance six for this witness.

The [replay script](../../scripts/check_puncture_endpoints.py) prints
norm vectors and zero-based logical supports in the retained coordinates.
Exact distance of a witness does not give a universal ceiling.

## Recovering the ternary constructions

[arXiv:2412.13613v3](https://arxiv.org/pdf/2412.13613v3#page=11) gives
four in-grid ternary codes in Table 1. Rows O3 and O5 give length 23 with
dimension 12 and distance at least five, and length 30 with dimension
three and distance at least ten. Both have explicit generator coefficients
in Table 11. We credit this construction without assigning priority.

For [10.1002/(SICI)1520-6610(2000)8:3&lt;174::AID-JCD3&gt;3.0.CO;2-T](https://doi.org/10.1002/%28SICI%291520-6610%282000%298%3A3%3C174%3A%3AAID-JCD3%3E3.0.CO%3B2-T)
we separate the two binary examples in the author manuscript from the
corrected 2020 author supplement. Use the supplement’s GF(3) table
(QTBCHTab3.html), lengths 26 and 27, with kappa three. Its index
identifies corrected entries and links the earlier errors. None of these
eleven rows appears in the errata. Theorem 7 gives pure BCH bounds for
the specified intervals. For a row marked `e`, Theorem 8 increases length
and distance by one and reduces the dimension by one. The PDF, index,
table and errata hashes are recorded separately in the YAML.

### Matrix cross-check

The optional command below reads three public construction pages.
It makes no changes to the registry.

```sh
.venv/bin/python scripts/check_ternary_sources.py --fetch
```

To replay offline, pass the saved HTML files as positional arguments.
The script pins the X and Z entries by SHA-256 and checks the rank and
symplectic products over GF(3). The eight columns on each four-position
support must have full rank. This excludes every nonzero commuting error
of weight at most four, including any stabilizer of that weight.

| Ternary parameters | Use of the cross-check |
| --- | --- |
| `[[18,8,5]]` | Resolves the length question for the explicit bound in Table IV. The printed co-index remains inconsistent. |
| `[[22,11,5]]` | Matrix only. The original table attributed to 10.1109/LCOMM.2020.2974731 is [UNVERIFIED]. No paper claim was added. |
| `[[23,12,5]]` | Separate corroboration of the parameters. We use O3 for the paper claim and make no assertion that the two matrices are equivalent. |

The cross-check establishes no upper bound or historical attribution.
The corresponding table claims use the independent cell proofs.

### Testing the length-23 parent

[arXiv:2410.17754v3](https://arxiv.org/pdf/2410.17754v3#page=3) explains
why reducing both length and dimension by one does not automatically
preserve distance. To check one possible construction, run

```sh
.venv/bin/python scripts/check_ternary_sources.py --o3
```

The script reconstructs O3 from [arXiv:2412.13613v3](https://arxiv.org/pdf/2412.13613v3#page=24),
Table 11. For each pair of generator rows it forms the 23 local symplectic
products. A puncture word assigns weights to these products so that every
weighted sum is zero. Deleting one coordinate and applying invertible local
maps elsewhere would give a word of weight 22, with each retained weight
equal to the local determinant. The matrix of products has rank 22 over
GF(3). Commutation puts the all-ones word in its kernel, so only weights
0 and 23 occur. This calculation rules out that route for O3 alone.

## New source checks

- [arXiv:2312.12288v2](https://arxiv.org/pdf/2312.12288v2#page=3), Table 1,
  gives attained distances for multidimensional circulant graphs alongside
  comparison intervals. For example, at length 30 the graph gives distance
  ten. Neither endpoint of the comparison interval 12–14 enters the claim.
- [arXiv:2106.08251v2](https://arxiv.org/pdf/2106.08251v2#page=32),
  Appendix C, and [arXiv:2410.17754v3](https://arxiv.org/pdf/2410.17754v3#page=23),
  Figure 3, print generators for the inputs credited to earlier tables.
  We record the lower bounds without assigning priority. For the binary
  punctures, the largest populated delta in each row of Figure 2 gives
  the recorded distance by equation (13).

The two deposits [10.5281/zenodo.25160261](https://doi.org/10.5281/zenodo.25160261)
and [10.5281/zenodo.25167765](https://doi.org/10.5281/zenodo.25167765)
each bear version 1.5.0. They provide different generators. To check the
six in-grid matrices, pass the original ZIP files in either order.

```sh
.venv/bin/python scripts/check_gf9_archives.py boolean-circuits-v1.5.0.zip coding-theory-records-v1.5.0.zip
```

The script checks the archive hashes, generator ranks and Hermitian
self-orthogonality over GF(9). Every set of d−1 columns must be independent
to exclude nonzero Hermitian dual words of weight below d. This suffices
for the pure lower bounds. The three lengthening corollaries in the second
deposit are separate lower bounds with no purity assumption. We use none of
the comparisons with earlier tables to claim novelty or optimality.


## Source overlap and theorem scope

The two earlier construction credits now have explicit parameter tables.
[10.5281/zenodo.23295497](https://doi.org/10.5281/zenodo.23295497)
contributes six binary rows and one ternary row. For
[10.5281/zenodo.24624905](https://doi.org/10.5281/zenodo.24624905)
the v1.2.1 archive contains a v1.2.0 impact report. Within the grid it
lists sixteen parents, six pure subcodes and three extensions. The
extensions append an ancilla. Their individual purity flags are false
even though the array is named `transitive_pure_cells`. Count each
parameter once per identifier. Three preexisting credits are now scored
as claims. The 32 rows add 29 occurrences to the accounting total.

The supplementary binary checks include
[arXiv:quant-ph/9605005v3](https://arxiv.org/pdf/quant-ph/9605005v3#page=4),
Example 5. The X and Z halves are the indicator vectors of the nonzero
quadratic residues and nonresidues modulo 13 or 29. Use the first n−1
simultaneous cyclic shifts. For the first length-22 row of
[arXiv:quant-ph/9802061v2](https://arxiv.org/pdf/quant-ph/9802061v2#page=12)
the fixed-point-free map in the enlargement is multiplication by a root
of x⁶ + x + 1 over the binary field.

The two six-ququart state descriptions in
[arXiv:1506.08857v1](https://arxiv.org/pdf/1506.08857v1#page=8)
and [arXiv:1701.03359v2](https://arxiv.org/pdf/1701.03359v2#page=11)
give the same linear support after interchanging sites one and three.
The superposition over a linear code C is stabilized by translations by C
and phases from its trace annihilator. Closure under field multiplication
makes this annihilator the field dual. Independence on every half-set
excludes short words in both components. These rows therefore have the
required stabilizer interpretation.
