# Ququart stabilizers at the Singleton limit

The finite slice of [doi:10.5281/zenodo.24613225](https://doi.org/10.5281/zenodo.24613225)
has 29 parameter triples. The source is the classification table in
[7fe9451](https://github.com/Brsanch/ququad-qmds-classification/blob/7fe94519df903b802b6a7f4a86b720f3c9390155/paper/ququad_qmds_classification.tex).
Here is an independent check of the 25 exclusions. It covers stabilizers
linear over F4, including the Hermitian F16 subclass. Some of these
parameters admit additive codes over F2. The narrower ceilings belong in
`subfamily_bounds` and leave the general grid unchanged.

## From distance to nonsingular projections

Write r = d − 1, n = k + 2r and m = n − r. An F4-linear stabilizer S
has dimension 2r over F4. The ordinary symplectic form vanishes on S
because the trace form vanishes even after scaling one argument by every
field element. The same argument identifies the two perpendicular spaces.

Suppose the distance is at least r+1. Write s(A) for the dimension of
the stabilizers supported on A, and p(A) for the rank of projection onto A.
For any r sites A, the perpendicular words supported there form a space
of dimension 2r − p(A). All are stabilizers by the distance condition.
Rank-nullity also gives s(Aᶜ) = 2r − p(A).

Suppose p(A) < 2r. For k = 0, purity gives s(A) = 0, a contradiction.
Otherwise s(Aᶜ) > 0, so take a nonzero word there. Choose r sites B in
Aᶜ missing a site of its support, possible since k > 0. Then
s(B) < s(Aᶜ) = s(A) ≤ s(Bᶜ) = s(B). These are the two rank-defect
cases checked by the integer duals. The variables in order are p(A),
p(B), s(A), s(B), s(Aᶜ), s(Bᶜ). For k = 0 take B = Aᶜ.

Thus every r-site projection is invertible. The minimum site weight of
S is at least m+1, since a nonzero word cannot vanish on r sites.
Shortening at a site means keeping words zero there and deleting it.
This preserves isotropy, reduces r and n by one each, preserves m and
leaves every projection onto r−1 remaining sites invertible.

## The finite search

At block rank R, put R sites in systematic form. Each site has two
columns. In the m remaining columns of blocks every square block minor
is invertible, by completing it with systematic sites. Row basis changes
and invertible local changes put one further column in all-identity
form and make the first block of each remaining column the identity.
Indeed, left multiply each block row by the inverse of its chosen
block, restore the axes by local basis changes, then normalize each
column on the right. Write I for the two by two identity.

Local changes scale the alternating form by the determinant. Thus
isotropy in some local bases is equivalent to nonzero weights w on the
columns. For each pair of distinct block rows i,j the sum over tail
columns h of w(h) M(i,h) adj(M(j,h)) must vanish, by multiplying the
cross pairing by the inverse alternating form. The axis weight for row
i is the sum of w(h) det(M(i,h)) and must also be nonzero. The checker
reduces the off-diagonal equations over F4, enumerates every nonzero
free coefficient up to common scaling, and checks the remaining
coefficients and axis weights. Every choice of local matrices of a
given determinant differs by local isometries, so diagonal matrices
with entries (weight,1) suffice.

For R = 3 enumerate (I,A,B) over GL(2,4). Check invertibility of
each block and each difference within the column. Two columns X,Y
pass the two-row minors iff the ratios X(i)⁻¹Y(i) have pairwise
invertible differences. Three columns X,Y,Z pass the three-row test
iff the difference of their two slopes relative to Z is invertible.
For X the slope is (Bₓ + B𝓏)(Aₓ + A𝓏)⁻¹, by column elimination.
For R = 4 over an embedded F16 the checker uses the same two-row test,
all scalar three-row minors and the scalar four-row determinant after
subtracting one column from the others. The depth-first search tests
each new minor when its last two tail columns are combined.

The frame consists of the axes and the all-identity column. The search
permutes its axes and exchanges the first axis with the all-identity
column by adding the first block row to the others. Each operation is
followed by normalization. Simultaneous conjugation and Frobenius
preserve existence of weights. In rank four use the field squaring
map. To see why the pruning covers every case, choose a frame and an
extra column with the least orbit representative over **all** frame
choices. Move this extra column to its representative. Every other
column must have orbit minimum at least as large, even after choosing
the representative as the new all-identity column. The latter test
left multiplies row i by the inverse of block i in the representative.
The rest can be tried in increasing order. This selects a covering
list, with possible repetitions of equivalence classes.

## Passing from three to four block rows

In normalized form a field arc means all blocks belong to one embedded
copy of F16. This property is invariant under changing the frame. Over
the field one can choose any new systematic sites, normalize on any
extra site and normalize the first block of every column. Two such
forms for the same ordered frame related by local maps are conjugate
by a single two by two matrix. In fact the axes force the row change
to be block diagonal, the all-identity column makes these blocks equal,
and the first blocks determine all remaining column maps.

A nonscalar element in such a field generates it over F4. Its span
with I is closed under multiplication by Cayley-Hamilton, so testing
invertibility of all 15 nonzero elements recognizes these fields. There
are six, all conjugate by identifying the two-dimensional vector space
with the one-dimensional space over the extension. Distinct fields
share only scalars.

The rank-three search finds no weighted nonfield arcs at lengths 9 or
11, and no nonfield arcs at length 12 even without weights. Longer
arcs are field arcs too. A failure of the common-field test is already
visible on one block lying in no field or two nonscalars generating
different fields. Keep these columns and the frame in a 12-site subset.
At length 10 every weighted nonfield arc fails the lift test below.

Consequently each one-site shortening of a putative rank-four parent
at lengths 10 through 16 is a field arc. In its normalized matrix,
deleting any one of the last three systematic block rows leaves the
other two and the first row in a common field. The shared nonfirst
row between such triples contains a nonscalar, since its m blocks
have invertible differences and F4 has only three nonzero scalars.
The fields therefore coincide. This justifies the scalar rank-four
search without an external classification theorem.

## Lifts and the parameter range

Let a shortened code have block rank R. Systematize a putative
extension on the R axes and the new site. Each added row vanishes
on the old axes. On the tail it is orthogonal to every shortened row.
This kernel has dimension 2m−2R since any R tail sites have full rank.
For a nonzero added row every translate by a shortened codeword must
have weight at least m on the old sites, since the new site contributes
only one. The checker enumerates the projective points of this kernel
by setting the last nonzero free coordinate to one. For each it finds
a translate of weight below m. This excludes even one added row.
No choice of the second row can help.

The nonfield rank-three search tests 2,045 weight solutions at length
10, each on 21,845 points. The scalar rank-four search finds no
weight solution at lengths 10 and 12 through 16. At length 11 it
finds 140 normalized weighted candidates and tests 1,365 points on
each. Neither lift search has a survivor. Thus m = 6 and 8 through 12
are excluded by shortening to rank four. For m = 7 the rank-four
root exists but all ranks at least five are excluded by the failed
lift. The four positive parameters are checked separately by the
registry. Run `.venv/bin/python scripts/certify_paper_bounds.py` to
reconstruct the scoped certificates and claim links. The checker
compiles the committed C++17 source and recomputes the searches, with
one in-process cache. This is L2, with the reductions above, the
finite-field implementation, compiler and integer-dual verifier in
the trust base.

## Classification status and ternary tail

The two aggregate claims remain literature-cited under the registry's
L3 rule for multi-cell classifications. Their finite rows are checked
individually, including every ququart parameter in the stated range.

[Theorem 3(1)](https://doi.org/10.5281/zenodo.24613225) requires
existence over both F16 and F4. For the four positive rows the registry
requires a Hermitian F16 witness. Expansion gives an F4 witness as well.
In particular, a systematic Hermitian length-10 self-dual generator
matrix has first column the first unit vector. Taking its last four
rows and deleting that coordinate yields the length-nine witness.
All 126 four-site restrictions have full syndrome rank. The separate
F4-linear primary witness is retained. For the 25 negative rows an
F4-linear exclusion covers both families.

For the ternary classification,
[Corollary 1 and Table 2](https://doi.org/10.5281/zenodo.24603361)
cover the complete classification. Theorem 2 supplies the length-15
exclusion. The registry checks eight existences and fourteen exclusions
for lengths 2 through 23.

To justify the cutoff, let n = 2m + e, e in {0, 1}. An AME stabilizer S
over F3 is self-dual and contains no nonzero vector supported on at most m
sites. Projection onto any set of at most m sites is onto, since otherwise
a nonzero vector orthogonal to its image would extend by zero to a short
word of S. For a prescribed set T of m+j sites, j in {1, 2}, restriction
to its complement therefore has a kernel of dimension 2j−e. This kernel
consists of all words supported within T. For j = 2 remove the zero word
and the nonzero words supported on each of the m+2 subsets of size m+1.
Those nonzero sets are disjoint by minimum weight. The number with exact
support T is

    3^(4−e) − 1 − (m+2)(3^(2−e) − 1).

For even n this is 8(8−m), negative for n ≥ 18. For odd n it is
2(11−m), negative for n ≥ 25. This rules out every length beyond
the finite rows. The argument is a written proof without a Lean
declaration. The aggregate classifications retain their original status.

## Reproduce the accounting

After the verification gate, run
`.venv/bin/python scripts/paper_bound_accounting.py --by paper`.
Use `--by claim` for individual claims or `--by bound` for the certificate
ID of each direction. To compare the same obligations with an older
checkout of the same papers, append `--compare PATH`. Classification
rows are evaluated on both registries at their declared scope. A
witness-specific upper cap counts only toward that exact-distance
claim. Citation-only credits have no claim ID. Repeated occurrences
across claims are counted separately.
