# Two obstructions for a distance-nine ququart construction

A pure [[30,12,9]]₄ stabilizer has a 36-dimensional binary check space.
Its projection onto any eight sites must be onto. Otherwise the orthogonal
complement of the projected space gives a nonzero commuting word supported
there. This necessary condition does not depend on the choice of nonsingular
local alternating forms. Invertible binary relabeling of the sites also
preserves surjectivity.

We exclude two classes of evaluation maps below. The first result applies
to every smooth genus-two curve over K = GF(16). The second allows
binary-linear maps which need not come from a curve. Neither gives a
universal upper bound.

## Complete degree-ten spaces on genus-two curves

Let L be a line bundle of degree ten on a smooth projective geometrically
integral curve of genus two over K. Evaluate its full nine-dimensional
space of sections at 30 distinct rational points in arbitrary fiber bases.
Then **some eight-site projection fails**.

Write A for the canonical bundle. Its pencil gives a degree-two map to the
projective line. Indeed it has two sections and no geometric base point by
Riemann–Roch, since a degree-one divisor cannot have two independent
sections on this curve. At most 17 rational base points occur and each has
at most two distinct points above it. At least 13 fibers therefore contain
two evaluated points.

If L is isomorphic to A⁵, six independent sections come from homogeneous
forms of degree five on the base. On four double fibers these contribute
rank at most four and the remaining three sections raise it to at most
seven. Otherwise L ⊗ A⁻⁴ has just one independent section s by
Riemann–Roch in degree two. Its zero divisor contains no whole geometric
fiber, since that would give L isomorphic to A⁵. In L ⊗ A⁻³ choose a
section t outside the two-dimensional space s times the linear forms.
This is possible by Riemann–Roch in degree four. Every section of L has
the form

    s f₄ + t g₃,

with f₄ and g₃ binary forms on the base, meaning homogeneous polynomials
in two variables over K of the indicated degrees. For independence,
if t/s were pulled back from a rational section of O(1) with a pole, its
polar divisor would contain a whole fiber. This is impossible by the
choice of s. A regular section downstairs is excluded by the choice of t.
So the displayed space has dimension 5+4=9.

For a site above [u:v] with s nonzero, use compatible fiber bases to put
the evaluation in the form f₄(u,v)+y g₃(u,v). Associate the plane point
[u:v:y]. Two identical plane points already give dependence. At most one
site can have s zero if every eight sites are independent. Indeed two
such sites and three disjoint double fibers would have rank at most
3+4=7. Add the point [0:0:1] to the plane set coming from s nonzero.
There are now at least 30 distinct points. A line through this last point
contains at most two others. By arXiv:1201.2260, Theorem 1, a plane set
with no four collinear has size at most 28 over K. The theorem applies
by extending such a set to a complete arc. A set with no three collinear
would already have size at most 18 by counting lines through one point.

Thus four sites on distinct fibers satisfy y=cu+dv. Take two further
double fibers disjoint from those four, avoiding any fiber containing a
zero of s. If either pair is dependent, we are done. Otherwise vanishing
on the two pairs requires both forms to vanish at their two base points.
After removing the two common linear factors the remaining functions
are a quadratic and a linear form. On the four sites their combination
is a quadratic since y=cu+dv. These four sites add rank at most three to
the four from the pairs, as required.

Every nonzero check word here has weight at least 20 by the degree bound.
Consequently a commuting word of weight at most eight cannot be absorbed
by degeneracy. This exclusion covers arbitrary point deletions down to 30
and arbitrary invertible binary coordinate maps on the retained evaluations.

## Binary maps on paired fibers

On each x in K* use two independent local choices indexed by i=0,1.
The messages are f of degree at most four and g of degree at most three
over K. The two outputs are

    f(x) + L_{x,i}(g(x)),

where the maps L:K → K are binary-linear. The difference of each pair
must be invertible for surjectivity onto both sites.

Let H be the order-five subgroup of K*. Call a coset tH rotational here
if at x=ty the unordered pair can be written

    { yᵃ L₀(yᵇ z), yᵃ L₁(yᵇ z) }    for y in H,

as functions of z, with a,b modulo five and any two binary-linear maps.
The exponents and maps may vary between cosets. Replacing t by another
representative just changes the two maps.

**If any two of the three cosets have this form, some eight-site projection
fails, even with completely arbitrary maps on the third coset.** In fact
each individual rotational coset must use only scalar maps in a putative
solution. The proof uses finite elimination described below. With all
pair differences invertible a nonzero g gives at least one nonzero symbol
on at least twelve fibers. A nonzero f alone is nonzero on at least eleven
fibers. Hence degeneracy cannot rescue such a projection failure either.

### The four-single-site test

Pick four distinct x-values for single sites and take both sites at two
other values u,v. Vanishing on the pairs forces f and g to be divisible
by R(X)=(X−u)(X−v). On dividing the four remaining outputs by R(x),
the f terms range over all quadratic evaluations. Their span is the kernel
of the single K-linear equation with coefficients

    λₓ = 1 / ∏_{z≠x}(x−z),

where z runs over the other three single sites. This follows by interpolation.
For the eight outputs to be onto, the following binary map K² → K must
have rank four for every choice of the four sites.

    (A,B) ↦ Σ λₓ Lₓ(R(x)(A+xB)) / R(x).

Here Lₓ is the chosen map at x. The program encodes the images of eight
binary basis vectors in eight nibbles. A rank deficiency means that one of
the fifteen nonzero binary linear functionals annihilates all eight images.
For scalar Lₓ with multipliers yₓ, failure is equivalent to the four points
(x,yₓ) being collinear. In fact both yₓ and xyₓ must interpolate by
quadratics, so the quadratic for yₓ has zero quadratic coefficient.

### Finite elimination

Run the following from the repository root in a leased build environment.

    .venv/bin/pytest -q -s tests/test_elliptic_punctures.py -k binary_maps

The regression test builds in a private temporary directory. It checks
exit zero and compares the captured output against these two rows.

    9810 300 70
    2610 1170 210

1. Normalize a rotational coset to H by scaling the base variable in f,g.
   For each of 25 exponent pairs enumerate all 65,536 binary maps by
   their four basis images. On the first four elements of H in power order,
   use all 55 choices of u,v. First require success when the same map is
   selected at all four sites. Pair the survivors with invertible difference
   and require all sixteen choices by Gray order. Deduplicate the resulting
   lists of five unordered pairs. Of 9,810 lists passing this necessary
   test, 300 consist entirely of scalar multipliers.
2. The other 9,510 lists reduce to 70 under common nonzero input and output
   scalings of the maps. These are changes of scale of g and of f and the
   output, so they preserve the test and permute unrestricted outside maps.
   For each representative, try every binary map at one outside site,
   taking three single sites inside H. Use all triples, all choices of their
   maps and all disjoint pairs of additional base values for u,v. No
   outside map survives at x=2 or x=4 in polynomial encoding modulo
   X⁴+X+1. These two tests use the availability of the other double fibers.
3. With two rotational cosets, scale to H and 2H, ordered cyclically in
   K*/H. Only scalar lists remain. Examine all 300² ordered choices.
   Discard sets of twenty plane points with four collinear. For each of
   the five remaining x-values exclude every slope value y for which (x,y)
   lies on a line through three of the twenty. In 2,610 cases all five
   sites have zero available values. In 1,170 cases each has one, and in
   210 each has two. No other case survives.

To justify the last exclusion for arbitrary binary maps, consider three
old sites with y=cu+d on their base coordinate u, and the new site at x.
Subtract the interpolating scalar maps with this same affine formula
from all four maps. The displayed test is unchanged since these extra
terms give a quadratic. The first three terms now vanish, so the test
requires Lₓ−(cx+d)I to be invertible. Thus for every nonzero z the
ratio Lₓ(z)/z must be among the available values. A binary-linear map
whose ratios lie in a set of size at most two must be scalar. Otherwise
the vector space would be a union of at most two proper eigenspaces,
which is impossible. Two distinct scalars are required per fiber. Even
when two values remain, all 30 sites would now be scalar with no four
collinear, contrary to the same plane bound.

The necessary test leaves open assignments without two rotational cosets,
as well as non-paired constructions. No exclusion here assumes that
isotropy alone would guarantee distance.

[Two cycles](two_cycles.md) gives a separate obstruction based on cyclic
symmetry and a projection inequality for additive permutation groups.
