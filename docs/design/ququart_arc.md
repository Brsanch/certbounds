# Ququart ceilings from binary subspace arcs

Let k > 0, n − k = 2t, t ≥ 4 and n − t ≥ 14. An additive
ququart stabilizer has distance at most t, allowing degeneracy.
The finite obstruction is a statement about binary matrices.

> There cannot be 18 four-dimensional subspaces of a binary
> 16-dimensional vector space such that any four sum directly.

This covers prime-field additivity. Theorem 16 of
[arXiv:2012.06183](https://arxiv.org/abs/2012.06183) treats additive MDS
codes over the 16-symbol alphabet under the extra hypothesis of linearity
over the four-element field. The plane step below is related to Theorem
2.10 of [arXiv:2402.19211](https://arxiv.org/abs/2402.19211), which
classifies the pseudo-ovals in PG(11,2). The replay requires neither a
classification database nor either result as a premise. No assertion of
priority or bound on general nonadditive codes is intended.

## Reduction including degeneracy

Let S be the stabilizer in the binary symplectic label space. Each site
has four binary coordinates and S has dimension 2(n − k) = 4t.
Suppose d ≥ t+1. Write s(A) for the dimension of the subspace of S
supported on A. For any t-set A, the symplectic annihilator of the
projection of S to A extends by zero to precisely that subspace.
Indeed such words commute with S, so the distance puts them in S.
The projection has dimension both 4t − s(A) and 4t − s(A complement).
Thus s(A) = s(A complement).

Take disjoint t-sets A and B. Containment yields s(B) ≤ s(A complement)
= s(A), and the reverse inequality follows by interchange. Therefore
every stabilizer supported off A is supported on every such B. Their
intersection is empty since n − t > t. Hence s(A complement) = 0.

In a generator matrix the four columns at each site span a four-space,
and any t such spaces sum directly. Quotient by t−4 of them. Every four
of the remaining n−t+4 spaces still sum directly, in dimension 16.
Keep any 18. This argument uses no propagation rule requiring field
linearity.

## Two successive projections

Write V for the four-dimensional binary space. Project the putative
18 spaces from one member. There are now 17 four-spaces in V³ with
any three summing directly. Project from one more member P. In V²
the resulting 16 spaces meet pairwise only at zero. They extend to a
spread, a partition of the nonzero vectors by 17 four-spaces.

To see this, take one of the 16 spaces as the vertical axis.
The other 15 are graphs of maps from V to V. At each nonzero input
their outputs are distinct. The missing output is the sum of the 15
outputs because all 16 vectors sum to zero. Thus the missing map is
linear and uniquely determined.

Now use the missing space as the vertical axis. The 16 graphs have maps
Mᵢ with pairwise invertible differences. Subtract one map from every
map and multiply on the left by the inverse of a second resulting map.
The list contains 0 and I. We will show that the completed spread comes
from the lines of a two-dimensional space over GF(16).

### Exhausting the spreads

[The checker](../../src/certbounds/ququart_arc.cpp) uses the four
columns of a binary matrix as successive nibbles, low first. It tabulates
all 65,536 matrices and inverts the 20,160 bijections. It computes the
336 conjugates of the field of scalar multiplication maps for GF(16)
in the basis modulo X⁴ + X + 1. This polynomial has neither a binary
root nor a factor X² + X + 1.

* A third matrix A can be any bijection with A + I invertible. There
  are 5,824 possibilities. Choose one per conjugacy orbit by explicitly
  running through all basis changes.
* Among the remaining matrices choose the smallest B achievable by
  conjugations fixing A. Thus B is minimal in its orbit, and a remaining
  candidate C must have orbit minimum at least B. These minima are
  computed by enumerating the centralizer.
* Retain matrices having invertible difference with every chosen matrix.
  For a nonzero input, every output must occur once at completion. Branch
  on an unfilled input-output pair with fewest candidates, trying every
  candidate for it. A missing output without a candidate prevents completion.
* At a completed set, previously tested images can be skipped. The images
  used are simultaneous conjugations of (X+Y)⁻¹(Mᵢ+X) for distinct
  members X,Y. They are induced by invertible binary coordinate changes
  on V². Such changes lift to V³ fixing P and preserve field equivalence.
  No untested representative is discarded.

This traversal visits 3,470 completed lists. After the image checks it
tests four field lists and 80 other lists. These are counts of visits
in the stated algorithm. They need not count isomorphism classes.

### Testing lifts without assuming a field

Choose coordinates with P the last summand. The other spaces in V³ have
columns (I, Mᵢ, Nᵢ) written vertically. By adding a linear combination
of the first two coordinates to the third, set N₀ = N₁ = 0, indexing
the matrices 0 and I by 0 and 1. For every nonzero row a on V define
uᵢ = aNᵢ. At any three indices there cannot be a common solution (w,v)
of the equations

    w + v Mᵢ = uᵢ.

Otherwise the nonzero row (w,v,a) annihilates three spaces. In
particular every uᵢ for i ≥ 2 is nonzero. The intersection of the
equations for i and j has second coordinate

    vᵢⱼ = (uᵢ + uⱼ)(Mᵢ + Mⱼ)⁻¹.

For fixed i these 15 values must be distinct, since v determines w
on that equation. For i = 0 let c be the missing value. It is nonzero
because v₀₁ = 0. It equals the sum of the 15 values, hence depends
linearly on a. Extending by zero gives an invertible linear map a ↦ c.

For every spread outside the scalar list, the checker enumerates possible
tuples of labels u for a given c. It assigns the 14 nonzero labels in
order and keeps the used intersection coordinates at each equation,
reserving c only at equation zero. A missing list rejects the spread.
If all lists are nonempty there must be an additive choice of one tuple
per c. Try all choices at c = 1,2,4,8 and require all their XOR sums
in the corresponding lists. No non-field representative passes. A
positive control checks every label of the actual lift Nᵢ = Mᵢ² + Mᵢ
on a scalar spread, for which v₀ᵢ = a(Mᵢ+I) and c = a.

## Aligning the fields

Choose four spaces of the original 18 as the coordinate axes in V⁴.
Every remaining space projects bijectively to each coordinate, so use
the first coordinate as parameter. By changing bases on the other axes
normalize one of the 14 graphs to (I,I,I,I). Write the graphs as

    (I, Xᵢ, Yᵢ, Zᵢ).

For any pair of axes the completed spread from projection away from
the other two is field-equivalent by the preceding check. In these
coordinates it contains both axes and the diagonal. In the field model
we may map those three ordered lines to the axes and diagonal by a
field-linear transformation. Indeed the first two give a basis and
the third has both coefficients nonzero, so rescale the basis. A
binary transformation fixing the two axes and the diagonal acts by
the same invertible binary map on both coordinates. Thus the finite
slopes in this frame belong to one of the 336 conjugate scalar fields.

In particular Xᵢ, Yᵢ, Yᵢ Xᵢ⁻¹ belong respectively to fields A, B, C.
Each list has 14 distinct nonzero matrices. Two different fields intersect
in a proper subfield of size at most four by the tower law. If two of
A,B,C are equal then the third list also belongs to that field by
multiplication and inversion, so all three fields coincide. Otherwise
fix A up to conjugacy and test all distinct B,C. The maximum number of
nonzero X in A admitting a nonzero R in C with RX in B is six. This
is too few. Applying the same argument to X and Z puts all blocks in
a single scalar field.

## The scalar obstruction

We now need 18 points in projective three-space over GF(16) with any
four independent. Four are the axes. Normalize the other 14 to
(1,x,f(x),g(x)). All x are distinct and nonzero. Scale the second
coordinate to make the omitted nonzero value 1. Scale the last two
coordinates independently to make f(2) = g(2) = 1, where 2 denotes
the polynomial basis element X.

For either function, the values and the ratios to x must each be
distinct by independence with two axes. In the affine graph every
three points must be noncollinear by independence with the omitted
axis. Enumerate the 14 values in order, rejecting repetitions of values,
ratios or slopes at a point. There are 2,058 possibilities. For a pair
of functions their pointwise ratios must also be distinct. Both
(f,g) and (f/x,g/x) must have no collinear triple by projection from
the second and first axes respectively. Test all pairs. None survives
these necessary conditions. As a length-17 control, the two graphs
x/(x+1), x/(x+15) on x = 2,…,14 pass the pair tests. The four axes
together with these points are a twisted cubic, as seen by clearing
denominators and using the four independent cubics with values on
the axes at 0, infinity, 1 and 15.

## Registry replay

Run `.venv/bin/python scripts/certify_ququart_arc.py`. The profile
`ququart_binary_arc_v1` checks the finite exclusion once per process
and requires an exact integer Farkas contradiction from the ordinary
general-code rows at t+2 for the larger-distance case. The profile
and rebuilt rows are bound to the certificate hash. The L2 trust
boundary includes the written reduction, C++17 compiler and exhaustive
checker, Python profile and integer dual verifier. The prior upper
bounds remain in cell history.
