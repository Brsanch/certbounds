# Eleven checks over the ternary field

**Theorem.** An unassisted additive qutrit stabilizer has distance at most five
at [length 22 with 11 logical qutrits](../../cells/q=03/n=0022/k=0011.yaml)
and [length 23 with 12 logical qutrits](../../cells/q=03/n=0023/k=0012.yaml).
This includes degenerate codes.

The proof uses three finite checks. The first shows that a hypothetical
distance-six code gives two-dimensional subspaces in eleven dimensions
with every five independent and every seven spanning. The second eliminates a
configuration of seven sites called a pencil. At length 23 such a pencil is
unavoidable. At length 22 the third check excludes the remaining arrangements
of projective planes.

## Syndrome space and degeneracy

Work over the field of three elements. Each site is a symplectic plane and
weight counts nonzero sites. Let S be the eleven-dimensional isotropic
stabilizer and N its symplectic orthogonal. The syndrome map sends a word to
its symplectic products with a basis of S. Its kernel is N. Each site gives a
pair of syndrome columns. Independence of five pairs means that their ten
columns are independent.

Suppose the distance is at least six. For a site set A write S[A] and N[A]
for the words supported inside A. For at most five sites, N[A] = S[A], since
every word in N outside S has weight at least six. We first establish a
finite bound that applies to syndrome columns without any isotropy hypothesis.

### A seven-site frame in ten dimensions

Take seven sites spanning a space H of dimension ten, with every five pairs
independent. The kernel V on these sites has dimension four and minimum
weight at least six. Its projection on any two sites is an isomorphism, since
a kernel word zero there has weight at most five. Choose the first two site
values u,v as coordinates on V. Each other site has the form Au + Bv with
A and B invertible by the same projection property. Change coordinates on
u,v so site three is u + v. Change basis at each later site to make the
coefficient of u the identity. Thus
```
V = { (u, v, u+v, u+M₁v, u+M₂v, u+M₃v, u+M₄v) }.
```
The four maps and the identity must be invertible with every pairwise
difference invertible. Conversely these tests suffice by eliminating u in
the projection onto any two graph sites. The changes preserve site weights.
We can sort the last four maps by permuting their sites.

Identify H with the quotient by V. The **depth** of a class is the minimum
weight of a representative. Subtracting the unique word of V that clears
the first two sites shows that depth is at most five. Use the last five
sites of this representative as coordinates in H.

Consider additional sites for which every five pairs in the enlarged
family are still independent. Every projective point of such a site lying
in H has depth five, since a representative on at most four frame sites would
give a forbidden relation. Points from different sites are distinct. For two
such points represented by x and y, both x + y and x − y must have depth
at least four. Indeed, a representative on three frame sites would give a
relation on at most five sites. If the two points come from the same site,
each sum has depth five by the single-site test.

Make a graph on the projective points of depth five with this two-sum
condition as adjacency. The points contributed by all additional sites
form a clique. [frames.cpp](../../src/certbounds/rank11/frames.cpp) enumerates
the 48 invertible maps by their ordered basis images, then all increasing
four-subsets satisfying the difference tests. For each frame it visits all
supports of size at most four and all eight nonzero values at each selected
site. It records the least weight seen, leaving the unvisited classes at
depth five. For each opposite pair of such classes it takes the smaller
base-nine encoding. The clique recursion either uses a vertex and continues
among its remaining neighbors or discards it. It stops when the number of
remaining vertices cannot improve the best size already found at that node.

| Projective points | Maximum clique | Frames |
|---|---|---|
| 28 | 4 | 105 |
| 36 | 12 | 105 |
| 48 | 9 | 70 |
| 60 | 4 | 210 |

In particular **eleven sites in ten dimensions** with every five independent
are impossible. Any seven would span ten dimensions, and the other four
would contribute four projective points each, exceeding the maximum of 12.

### Excluding short stabilizers

If a nonzero short word of weight at most five exists in N, place its support
inside a five-set A. Put E equal to the complement and let t = dim S[A].
Then 1 ≤ t ≤ 5, since S[A] is isotropic in a nondegenerate ten-dimensional
space. The projection of S onto A has annihilator N[A] = S[A], so its
dimension is 10 − t. Its kernel K = S[E] has dimension 1 + t ≤ 6.

Select a basis of the coordinate functionals on K from the scalar coordinates
in E. They span the dual because all coordinates together distinguish words.
The sites carrying this basis form a set J of size at most six on which K
projects injectively. At least n − 5 − 6 ≥ 11 sites remain in E outside J.
Any relation on five of them would belong to S by the distance hypothesis,
hence to K, and vanish on J. Thus every five pairs are independent. Yet all
these columns lie in a hyperplane, since the nonzero check on A annihilates
every column on E. This contradicts the eleven-site bound.

We now have every five pairs independent everywhere. If any seven span
only ten dimensions, every other site meets that span in at least a vector
line by codimension one. These give at least n − 7 ≥ 15 distinct vertices
of a clique in the same graph, again impossible. Thus **every seven span
eleven dimensions**.

## Contracting four sites

Let F be the direct sum of four sites, of dimension eight. In the
three-dimensional quotient Q every other site maps injectively onto a
two-dimensional subspace. Its annihilator gives a point of the dual
projective plane with 13 possible labels. A label occurs at most twice,
since three occurrences would put seven sites in dimension ten.

A line of labels describes the four quotient planes containing a common
nonzero vector p. Call the corresponding sites a pencil. We next exclude
any pencil with at least seven sites. Taking exactly seven forces the
multiplicities 2, 2, 2, 1 in some order.

### Lifts of the common vector

Split the syndrome space as F ⊕ Q. Each of the seven sites has a unique
lift Yⱼ = (yⱼ,p) of p. Regard the yⱼ as columns of four rows of ternary
pairs. Each row has seven distinct entries, since equal entries would
cancel two lifts modulo at most three sites of F.

Independent affine changes in each row preserve the problem. The linear
part changes the basis of that row and the translation comes from adding a
linear map from Q into the row evaluated at p. Index (x,y) by x + 3y. Take
the first two entries to 0,1 and minimize the row lexicographically over the
six remaining affine maps. This gives 420 rows. Each has five collinear
triples, as can also be seen by deleting two points from the twelve affine
lines. The three entries on such a triple sum to zero. Two rows sharing a
triple would give a relation on three lifts and at most two sites of F.
In particular the four rows are distinct and may be sorted.

The three doubled groups can be permuted and their members swapped. Among
the 48 simultaneous permutations, renormalize the rows and sort them. A
least sorted quadruple must have its first entry minimal among all images
of every row. Its second entry must be minimal among its images under
permutations fixing the first row. The function `frames` in
[anchor.py](../../src/certbounds/rank11/anchor.py) uses just these necessary
conditions and disjointness of the triples. It retains 353,627 quadruples.

For s = 4,5, test all signed sums on s distinct columns with coefficients
adding to zero modulo three, fixing the first sign by overall negation.
If the sum vanishes on at least s − 1 rows then at most 5 − s sites of F
can cancel the remainder. Excluding these leaves 115,277 quadruples.

### Differences within doubled groups

For a doubled group i, subtract the first site's lift map from the second
on their common quotient plane. The difference Dᵢ takes values in F.
Each row of Dᵢ is invertible, since a nonzero input vanishing in that row
would give a relation on two exterior and at most three interior sites.
Choose wᵢ independent of p in that plane. Put vᵢ = Dᵢ(wᵢ).

For each row, let g be the affine map taking the two y entries of the
group to 0 and (1,0), with linear part taking the row of vᵢ to (0,1).
There are six possibilities, one for each value off the axis through
Dᵢ(p). In the first row we can fix any one of the six, since replacing
wᵢ by ±wᵢ + cp acts transitively on these choices, independently per group.

Take a signed combination of s = 1,2,3 columns outside the pair. If the
sums of their g images agree in at least s + 1 rows on a common value
off the first axis, a forbidden relation follows. In the pair, choose the
two coefficients of Y to cancel the total coefficient of p. This cancels
the affine translations in all rows. The coefficient of the second Y
remains free to cancel the first component of the common value. Opposite
nonzero coefficients on the two lifts of wᵢ cancel the second component.
The remaining rows require at most 4 − (s + 1) sites, giving at most five
in total. The checker uses one bit per signed combination and off-axis
value. Overall sign again does not affect this test.

There are 12,492 row quadruples with choices for all three groups, giving
42,138 tuples of differences. For each pair of groups, combine a sum from
each of them with either relative sign. In group i the possible sums are
vᵢ plus the span of its two Y lifts, up to overall sign. The two groups use
four sites, so the sum cannot be canceled by one site of F or one more Y
lift. This test retains 6,308 rows of seven Y lifts and three v differences.

### Coupling all groups

Modulo p, the four planes give the four projective directions in a
two-dimensional space. Fix the first representative u₁ and choose the
sign of u₂ so the third direction is that of u₁ + u₂. Choose
u₃ = −u₁ − u₂ and u₄ = u₁ − u₂. This requires trying both signs on the
second and third differences. The singleton has no difference.

Use the first members' transverse lifts in groups 1 and 2 to complete a
basis of F plus the line through p. In this splitting the first transverse
lifts for the four groups have offsets 0,0,A,B from u₁,u₂,u₃,u₄, where
A and B range freely over nine trits in F plus the line through p.
Second members add vᵢ to the corresponding offset.

For a relation, let bᵢ be the total transverse coefficient in group i.
Transverse cancellation forces b₁ = b₃ − b₄ and b₂ = b₃ + b₄. The nonzero
possibilities for (b₃,b₄), up to overall negation, are (1,0), (0,1),
(1,1), (1,2). Their unknown offsets are A, B, A + B, A − B. Testing these
four cases suffices for exclusion even if earlier filters allowed extra
configurations with a relation having zero transverse totals.

For each case [couple.cpp](../../src/certbounds/rank11/couple.cpp)
enumerates the two Y coefficients and second transverse coefficient d in
each doubled group. The first transverse coefficient is bᵢ − d. The
singleton has a free Y coefficient. Count a site as occupied exactly when
its two coefficients are not both zero. Each nonzero case uses at least
three groups. For s occupied sites with 3 ≤ s ≤ 5, the unknown offset must
avoid the ball of radius 5 − s around the negative known sum on the four
F rows, keeping the p trit fixed. Two successive radius-one changes,
including zero, generate the full radius-two ball.

The 25,232 orientations yield 49 allowed A values in 47 orientations.
For these 47 there are 768 B values in total. All four allowed sets are
nonempty in 43 orientations, giving 732 ordered pairs (A,B). **None**
passes both the sum and difference tests. This rules out a seven-site
pencil.

## Consequences for the two lengths

At length 23 the 19 exterior sites force a double label. The four lines
through this label have total multiplicity 19 + 3·2 = 25, so some pencil
has at least seven sites. This finishes length 23.

At length 22 let D and e count double and empty labels. The 18 exterior
sites imply D − e = 5. On a line let d and z count double and empty labels.
By the pencil bound, 4 + d − z ≤ 6. Counting ordered pairs of doubles and
then double-empty pairs gives
```
D(D−1) = Σ d(d−1) ≤ Σ d(1+z) = 4D + De = D(D−1).
```
Equality forces each line with doubles to have (d,z) = (2,0) or (3,1).
If e = 0, a point outside the five doubles would partition them into pairs.
Otherwise each empty label partitions the doubles into triples. Since
D + e ≤ 13, exactly two patterns remain.

* **Type A** has six doubles in two triples on lines through the unique
  empty label, and six singles.
* **Type B** has nine doubles and four empties. Any two empties span a line
  avoiding doubles, so all four empties are collinear.

### Nineteen dual planes

Contract just three sites instead. The other 19 sites give pairwise
disjoint projective lines in a five-dimensional vector space, by five-site
independence. No hyperplane contains four of them by the seven-site result.
Their annihilators are projective planes Pᵢ in the dual space, meeting
pairwise in points with no four concurrent. Let h count planes through a
point. Within Pᵢ each intersection with Pⱼ is exactly the label of j after
also contracting i, by pulling back the annihilator along the quotient map.
Thus h is one plus label multiplicity on Pᵢ.

If b planes have type B, the number of triple points is
(6(19 − b) + 9b)/3 = 38 + b. Inclusion-exclusion gives
121 − 19·13 + 171 − (38 + b) = 7 − b uncovered points, so a type A plane
P exists. Choose coordinates in its vector space P₀ with the empty label
at (0,0,1) and the two double lines given by x = 0 and y = 0.

Write the dual five-space as P₀ ⊕ U with dim U = 2. The four projective
directions of U give four affine slices outside P. For a representative u
identify the slice with the 27 points (x,u) for x in P₀. Every other plane
projects onto U with kernel its point at infinity on P. It cuts each slice
in a line whose direction is that point. Lines of the same direction are
distinct because the planes intersect in just a point. Hence each slice
has 18 lines with the following directions for r in the ternary field.

| Multiplicity | Directions |
|---|---|
| Two | (1,0,r), (0,1,r) |
| One | (1,1,r), (1,−1,r) |

### Occupancy of a slice

The occupancy at an affine point is h. On a type A plane, the four lines
through its central empty label have h patterns 3331 twice and 2221 twice.
Every other line has pattern 3322. On a type B plane the empty line has
pattern 1111 and the others 3331. For each plane other than P, its four
slice lines extended to the point at infinity x are the four distinct
lines through x. Deleting x gives the following unordered affine patterns.

* A double direction has h(x) = 3 and allows 331 or 322.
* A single direction has h(x) = 2 and requires 122 once and 332 three
  times across the four slices.

In one slice let t count 122 lines and let a,b,c count points of occupancy
one, two, three. Counting incidences of occupancy one, the line counts
for 331, 322, 122, 332 are a − t, 12 − a + t, t, 6 − t. Counting incidences
of occupancy two gives 2b = 30 − 2a + 3t. The total occupancy is 54, so
c = 8 + a/3 − t and there are 4 − a/3 − t/2 uncovered points.
Thus t is even, a is divisible by three, and t ≤ a ≤ 12 − 3t/2. This
leaves t = 0,2,4 with a + b = 15 + 3t/2. The four t values sum to six.
We will exclude t = 4 and then need only the three t = 2 slices.

### Enumerating the positive-t slices

Reduce occupancy modulo three to a function f on the 27 points. Its inner
product over the field with every polynomial of degree at most two is zero.
Constants and linear terms sum to zero on each line. A quadratic monomial
XᵢXⱼ sums to −dᵢdⱼ on a line with direction d. Summing over the indicated
directions cancels all these contributions. Within each family of three
values of r only the last diagonal can contribute, and there the family
multiplicities sum to 2 + 2 + 1 + 1 = 6.

Reduced monomials with each exponent at most two form a basis of functions
by interpolation in each variable. The 17 of total degree at most three
annihilate the ten of degree at most two, since each product has some
exponent zero or one. By dimension these 17 span the orthogonal complement.
Since a + b ≤ 21, a translation places a zero of f at the origin, removing
the constant term.

[slices.cpp](../../src/certbounds/rank11/slices.cpp) evaluates the 3¹⁶
remaining polynomials using two tables of eight monomials each. Bit masks
encode residues one and two. The search retains the required counts and
a lexicographically least translate, allowing ties. Any smaller translate
must also vanish at the origin. For a double direction choose two distinct
parallel lines of residues 001 or 022. For a single direction choose one
line of residues 122 or 002. Each direction has nine lines. The search
increments occupancies and rejects values exceeding three or the target
for a nonzero residue. It also rejects points unable to reach their target
with the remaining directions. A partially covered point of residue zero
must reach three. At completion it tests the two residue masks for equality
and recovers the actual line patterns from the occupancies.

| t | Minimal functions | All directions eligible | Functions with solutions | Arrangements |
|---|---|---|---|---|
| 2 | 603,408 | 77,526 | 602 | 3,456 |
| 4 | 31,668 | 5,348 | 0 | 0 |

### Joining three slices

Mark the unique point of each affine line whose occupancy differs from
that of its other two points. For a fixed plane other than P, these marks
lie on one projective line avoiding its infinity point x. In type A, of
the two central lines whose noncentral occupancy is h(x), take the one
avoiding x. It meets the central line through x at the center, the mark
there. On every other line through x its intersection has occupancy h(x),
while the other two affine points have the other noncentral occupancy.
In type B take the line of empty labels.

This marked line is disjoint from P, so its vector space is the graph of a
linear map U → P₀. Its mark is therefore linear in the slice representative.
Subtracting the mark of the first single direction from every mark in a
slice preserves linearity and cancels independent slice translations.

The three directions with t = 2 admit representatives u, v, u + v by
choosing signs. Both signs are covered since negating affine coordinates
preserves the direction list and all counts. Across these three slices the
sets of 122 directions partition the six singles. The normalized marks must
add from u and v to u + v. For each ordered pair with disjoint sets, the
checker looks up possible third slices by the complementary set and the
five free single marks. For each double it then tests both matchings for
equality of the unordered pair of sums with the third pair of marks.

Finally take any two planes with directions d,e and differences x,y of
their respective marks in the first two slices. If d = e they already
intersect at infinity. Neither x + y nor x − y can lie in the span of d,
since the affine lines would then coincide in the corresponding slice.
If d and e differ, x and y cannot both lie in their span, as this would
give distinct intersections in the first two slices. The checker tries
all 64 ways to match the six doubled pairs between the first two slices
for this test, even allowing the earlier sums to use other matchings.
This relaxation retains every genuine configuration.

Of 4,865,184 ordered pairs with disjoint sets, the single marks give
220,176 triples. The doubled sums leave 2,160 triples. **None** passes
the intersection test. This finishes length 22.

## Replay and trust

The [profile](../../src/certbounds/ternary_rank11.py) is
`ternary_rank11_v1`. To replay both finite exclusions in an installed
checkout with Python 3.11 or newer and a C++17 compiler named `c++`, run

```sh
.venv/bin/python -c 'from certbounds.ternary_rank11 import TARGETS, census_sha256
for target in TARGETS:
    print(target, census_sha256(*target))'
```

The checker compiles the required sources in temporary storage, enforces
assertions and validates the generated table and exact integer counts.
It hashes the transcripts, including the full lift table. Only successful
stages are shared within a process. Length 23 needs the frame and pencil
checks. Length 22 also needs the slice check. The L2 argument depends on
the reductions above, the checker programs, the compiler and the Python
runtime.
