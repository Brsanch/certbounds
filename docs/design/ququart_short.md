# Two short additive ququart ceilings

The optimal additive stabilizer distances for (n,k) = (7,1) and (8,0)
are respectively 3 and 4. The lower bounds already have registry proofs.
The following computation reproduces both exclusions in
[arXiv:2401.06618](https://arxiv.org/abs/2401.06618), v2, section 5.2.
Both exclusions use binary matrix calculations. No assumption
of linearity over the four-element field or of a site symmetry is needed.
No priority or nonadditive exclusion is asserted.

## Reduction to subspaces with alternating forms

Write V for the four-dimensional binary label space at a site. Its
commutator is a nondegenerate alternating pairing, from the trace
symplectic form. Write t = (n−k)/2. A ququart stabilizer has 4t
independent binary rows. Suppose the distance is at least t+1.

For k positive and a t-set A, let s(A) be the stabilizer dimension
supported on A. A vector on A annihilating the projected stabilizer
extends by zero to a commuting vector of weight at most t. By distance
it lies in the stabilizer. Conversely all stabilizer vectors supported
on A give such vectors. Thus the projection rank is both 4t−s(A)
and 4t−s(A complement). For disjoint t-sets A,B we get s(B) ≤ s(A)
by inclusion, and equality by interchanging the sets. Every stabilizer
supported off A must then be supported on every such B. Since n−t>t
their intersection is empty. All projections on t sites have full rank.
For k=0 use the self-dual minimum-weight convention. A nonzero kernel
of projection on t sites would be supported on the complementary t sites.

Consequently each site's four columns of the generator matrix span a
four-space, and any t sites sum directly. Represent its columns by a
basis matrix H_i. A change of basis transfers the commutator to a
nonsingular alternating matrix K_i by congruence. The equation for
commuting rows is

    sum_i H_i K_i H_i^T = 0.

We allow all nonsingular alternating K_i. They are all congruent by
choosing a symplectic basis. Applying a quotient to both sides kills
the summand for the site quotiented out, keeps the remaining K_i, and
decreases the directness requirement by one site. Thus (8,0) reduces to
the same seven-site problem as (7,1). At each step the lifted axes
can be taken as basis blocks.

## The eight-dimensional projection

Project until any two remaining spaces are complementary in V².
There are six spaces left. Normalize three to the vertical
axis, the horizontal axis and the graph of I. Every other space is a
graph of an invertible matrix. All pairwise differences must be
invertible. Matrix addition is binary XOR. The checker encodes rows
from low to high in successive four-bit groups.

For each ordered frame of three spaces send the pole v to infinity.
For finite v the change (x,y) → (y+vx,x) replaces each other finite
matrix z by (z+v)⁻¹ and infinity by 0. For an infinite pole leave the
matrices unchanged. Translate the second image to 0, then left-multiply
by the inverse of the translated third image. The remaining freedom
fixing these three spaces is simultaneous conjugation.

Keep lexicographically least sorted residual tuples. To find a smaller
tuple one only needs to move some entry to its least conjugate, using
all transporters to that conjugate. The checker tabulates them using all
20,160 invertible matrices, of which 5,824 also have invertible difference
from I. A smaller normalized prefix would yield a smaller full tuple
by applying its transformation and reinserting the extra entries in
sorted order. Hence pruning a nonminimal prefix loses no orbit. The
counts at sizes four through six are 3, 22 and 341.

## Lifting graphs

After a lift to V³ use the three coordinate axes and graphs
H_i = (I, M_i, N_i) written vertically, with M_0 = N_0 = I.
Here the first two axes are lifts of the axes in V². The third is
the kernel of projection. The third coordinate of the diagonal graph
is invertible by directness, so changing the third basis achieves the
normalization. For triple independence the following tests are necessary
and sufficient, by eliminating the first or second coordinate.

* Every N_i is invertible.
* Both lists N_i and N_i M_i⁻¹ have invertible pairwise differences.
* For three graphs i,j,k the difference between the two slopes
  (N_i+N_j)(M_i+M_j)⁻¹ and (N_i+N_k)(M_i+M_k)⁻¹ is invertible.

### Seven sites

First decorate the four graphs in V². There are 28 possible forms per
graph. Choose three. The equation sum K_i M_i^T = 0 determines the
fourth. Require all four forms and both diagonal sums, `Σ K_i` and
`Σ M_i K_i M_i^T`, to be nonsingular alternating. The diagonal sums
are exactly the two axis forms. Of 341 partial spreads, 245 admit
assignments, with 1,311 assignments in all.

Set X_i = K_i N_i^T. Now X_0 = K_0. Choose N_3. The equations
sum X_i = sum M_i X_i = 0 determine X_1 and X_2 uniquely because
M_1+M_2 is invertible. Test the recovered N_i as above. There are
861 surviving lifts. For every one, sum N_i K_i N_i^T has rank zero.
This cannot give the nonsingular third axis form.

## Replay and trust

Run `.venv/bin/python scripts/certify_ququart_short.py` to regenerate
the certificates. The profile `ququart_short_projection_v1` reruns
the finite search from scratch once per process and checks the
traversal counts. It also requires an exact integer Farkas contradiction
for the ordinary general-code rows at the next larger distance. The
old Singleton proofs remain in history. The L2 trust boundary includes
this reduction, the C++17 compiler and exhaustive program, and the
Python profile and rational-dual checker.
