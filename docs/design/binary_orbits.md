# Binary extensions of a fifteen-site block

Consider 30 four-dimensional binary subspaces in a 36-dimensional binary
space, with every eight in direct sum. These are the syndrome spaces of
the sites required by a pure [[30,12,9]]₄ code. The arguments below use
only this direct-sum condition. In particular, we can change each site's
binary basis independently.

Here are three restrictions beyond [the field-linear case](two_cycles.md).

1. Fifteen sites cannot form the degree-seven rational normal curve
   evaluated at the nonzero elements of K=GF(16) in a copy of K⁸.
   The other fifteen sites can be arbitrary binary subspaces.
2. If a binary automorphism permutes the sites in two 15-cycles, a
   full-rank first cycle cannot be a K-linear cyclic block with the
   ordinary K-linear shift. The second cycle may be binary-additive.
3. For an order-fifteen shift acting by permutations in fixed local bases,
   each cycle must contribute at least four primitive irreducible copies
   to its own binary span. The two primitive types have dimension four
   each. This condition makes no prior assumption of K-linearity.

In part 2 the shift has order fifteen on the full syndrome space, as
follows from its specified action there. We also prove a version for a
partial constant component. We do not exclude general binary orbits,
or degenerate witnesses lacking these projection ranks.

## Rank eight and the secant count

Write C(t)=(1,t,…,t⁷) in K⁸ and let C(∞) be the last coordinate vector.
The first fifteen sites X are the K-lines of C(t) for t nonzero and
finite. The calculation below gives the following small classification
of **projective** vectors in their K-span.

* Two lie outside the span of every seven X sites, namely C(0) and C(∞).
* Exactly 2,779 lie outside the span of every six X sites.

We identify the entire second set. Over the algebraic closure a divisor
of length at most eight on the parameter line gives that many independent
columns, using jets at repeated points. Indeed forms of degree seven
vanishing on the divisor are divisible by its equation. Thus the span
of a divisor of length at most two has a unique minimal supporting divisor
for each of its nonzero vectors. For a rational vector this divisor is
defined over K by uniqueness.

In addition to the two missing points, take the following projective
vectors of minimal support length two.

| Support | Number |
|---|---:|
| Unordered distinct rational points, at least one missing | 31 · 15 |
| Tangent at any rational point, omitting that point | 17 · 16 |
| Pair conjugate over K, neither rational | 120 · 17 |

A conjugate pair spans a rational projective line with 17 rational
points and neither endpoint rational. Every listed vector is outside
each six-site span, since the total length of the two divisors is at
most eight and the minimal support is not contained in the six points.
The count is 2+465+272+2040=2779, exhausting the computed list.

### Why arbitrary additional sites fail

Let V be the binary 32-space of X and project the fifteen other sites
to the four-dimensional quotient by V. Each kernel lies on one of the
two missing K-lines. Indeed its nonzero elements avoid every seven-site
span, and a sum mixing the two lines lies on neither. On each line the
sum of kernel dimensions is at most four. Otherwise at most five sites
already contradict directness. Consequently at most eight dimensions
are lost in total. A site with kernel dimension k contributes 2^(4−k)−1
nonzero quotient values, losing at most 8k. Thus there are at least
225−64=161 incidences among fifteen nonzero values. Some value occurs at
r≥11 sites.

Choose one representative per such site and translate them all by the
first representative. This gives r distinct vectors in V including zero,
every pairwise difference lying in the 2,779-point list up to scalar.
Sums of distinct even subsets of sizes zero, two or four are all distinct
by directness on eight sites. Translation does not change these sums.
Hence the vectors cannot lie in an affine K-plane, since
1+binom(11,2)+binom(11,4)>256.

To see the remaining possibility, work with the minimal divisors above.
If every vector has length at most one they lie in the plane of the two
missing points. A vector of conjugate-pair or tangent support forces
every other vector into its plane too. A different support cannot cancel
a conjugate pair or a jet of order one in a difference while adding a
new point. This uses independence on the union of the three divisors
for the two vectors and their difference, of total length at most six.

We may therefore take a vector aP+bQ with distinct rational endpoints
and nonzero coefficients, using P,Q also for fixed representatives.
Every vector outside their plane must be aP+cR or bQ+cR with a new
endpoint R and c nonzero. Otherwise its difference from aP+bQ would
require length at least three. If both types occur, comparisons across
types force a common cR, so there is just one of each. Comparing with
both leaves only zero and aP+bQ in the plane, impossible. If only the
first type occurs, each vector in the plane is on KP or aP+KQ. After
translation by aP all vectors thus lie on individual rational curve
lines through zero. At most one vector is on an X line away from zero,
since two such vectors would have difference in at most two X sites.

At least ten vectors now lie in the plane of the missing points. Eleven
are impossible by the even-sum count. With exactly ten, the 256 sums of
sizes zero, two and four fill that plane. Some additional site has a
nonzero kernel, since otherwise all fifteen quotient images are full.
A nonzero kernel vector must equal one of those sums, giving a dependence
on at most five sites. Even if that site occurs in the sum, its chosen
representative has nonzero quotient and cannot cancel the kernel vector.
This proves part 1.

## Rank nine and the binary translate test

Use a primitive element u of K. In a cyclic block with frequencies A,
the label y at site j gives the vector with entries u^(ij)y for i in A.
Within a block the eight-site test leaves one affine spectrum of size
eight and ten of size nine. This follows by the enumeration below, as in
[two_cycles.md](two_cycles.md). In particular every rank-eight cyclic
block passing the test is equivalent to the one just excluded.

In the full-rank case normalize A by multiplying indices by a unit and
adding a constant. The first operation changes the generator of the
cycle. The second rescales the individual X columns. Keep track of the
latter in the **action** by trying every offset b. On the normalized
space the shift multiplies entry i by u^(i+b).

For any nonzero syndrome y in a Y site, and k distinct shifts J with
1≤k≤8, the vector

    ( yᵢ Σ_{j in J} u^((i+b)j) )_{i in A}

must avoid the span of every 8−k sites of X. This uses only a binary sum
of translates of y, with arbitrary K coefficients allowed on X.
For k=1 the test is independent of b. For larger k translates of J
give equivalent tests, because the shift permutes X.

Across the ten spectra and fifteen offsets, only two cases admit a vector
passing every test. Both have normalized spectrum
(10,9,8,7,5,3,2,1,0). Their entire sets of possible vectors have the
following coordinate restrictions, written as actual shift exponents.

| b | Union of supports |
|---:|---|
| 7 | 7, 8, 9, 10 |
| 13 | 5, 6, 7, 8 |

Thus all Y sites in any one case lie in the same binary 16-space,
contradicting directness already on five sites.

The same test handles a quotient of this nine-coordinate model by a
nonzero subspace of the constant coordinate, of binary dimension at most
three. Here the quotient models span(X) and the whole syndrome space
still has dimension 36. A Y site has a nonzero vector inside span(X)
by dimension. Every lift to the nine-coordinate model must pass the
translate test since the quotient intertwines the shift. One can choose
a lift with nonzero constant coordinate, impossible in either surviving
case. An eight-site dependence in the larger model would already descend
to one in span(X), so the spectrum test applies.

## Replay

Compile and run the following standalone calculation. Optional arguments
`i s` run just the spectra of index i modulo s, with indices starting
at zero. All shards are needed for the result.

```sh
c++ -O3 -std=c++17 scripts/check_binary_orbits.cpp -o /tmp/check_binary_orbits
/tmp/check_binary_orbits
```

The field uses x⁴+x+1. For rank n the initial filter computes two
annihilators of every (n−2)-site span by elimination. To enumerate
nonzero vectors, divide by the first nonzero entry. The next nonzero
entry need only run through representatives under multiplication by
powers of u to the difference of the two frequencies. These are cyclic
shifts followed by rescaling. If both entries normalize to one we can
also take lexicographic representatives under field squaring. This
permutes the tested site sets and sends shift indices j to 2j at the
same offset. The program expands the surviving vectors again under shifts
and squaring to count projective points. For rank eight it checks all
seven-site spans on the survivors. For rank nine it checks the binary
translate sums and the union of their allowed coordinates.

## A restriction without a field action on either cycle

We now prove part 3. Use one cycle X and write its sites in a 3 by 5
array by reducing their indices modulo 3 and 5. Write θ=u⁵, λ=u³,
β=θλ=u⁸. The binary cyclic representation on span(X) splits according
to the irreducible factors of x¹⁵−1. The nonprimitive factors have
orders 1,3,5 with multipliers 1,θ,λ. The two primitive factors are
represented by β and β⁻¹ over K. Raising the latter output to the
fourth power gives multipliers θʳλʲ and θ²ʳλʲ at (r,j).

For each factor, the syndrome at site zero is a matrix on the four
binary input bits with entries in the corresponding field. Its rows
are independent over that field since all shifts span the local space.
Stack the two primitive matrices in W after the power change above.

**The kernel of W over K contains only zero and vectors with four
binary-independent entries.** To see this, use identical labels xⱼ in
two different rows of the array with Σ xⱼ=0. This kills all nonprimitive
components. The primitive syndrome vanishes exactly when W kills
z=Σ λʲ xⱼ, since both differences of row multipliers are nonzero.
For each input bit this is an isomorphism from the even-sum space onto K,
by the minimal polynomial of λ. Omitting one column gives a binary
hyperplane of K. All such hyperplanes are scalar translates of this one
by the trace pairing. Hence a nonzero kernel vector with dependent entries
can be scaled into that hyperplane in all four positions. Its preimage
would give a dependence on at most eight sites.

This forces at least three primitive rows, since a kernel of dimension
two meets a coordinate hyperplane. Both primitive factors must occur.
If one is missing, fix one nonzero label and use the binary coefficients
Tr(zβ^(±i)) on the cycle, with z nonzero and sign chosen so the opposite
frequency orbit is missing. Summing the four geometric progressions
after expanding the trace kills every present factor. The binary trace
takes the value one eight times, contradicting directness.

### Reduction when there are three rows

Reverse the shift if necessary to have multiplicities two and one.
A binary change of input basis takes the kernel generator to (2,4,8,1)
in polynomial encoding. A K-basis change of the combined primitive
output takes W to the matrix U with columns e₁,e₂,e₃,(2,4,8)ᵀ.
The projection onto the last component in this new basis has form
P=nℓ/ℓ(n) for a projective point n and a projective linear form ℓ
with ℓ(n) nonzero. The primitive syndrome from label x at (r,j) is

    λʲ (θʳ Ux + (θʳ+θ²ʳ) P Ux).

Run `node scripts/check_primitive_orbits.cjs` for the following finite
tests. There are 273·256=69,888 choices of the projection, and 429
eight-site masks up to shift.

* On patterns with zero row and column sums only the primitive part
  contributes. Test injectivity there by binary elimination. For one
  bit write Rᵣ for the sum of λʲ in row r over its selected positions.
  Since Σ Rᵣ=0 the image on this bit is
  R₂ Ux + (R₁+R₂)(θ² Ux + P Ux). The same formula applies when the
  row sums are all equal and the column sums are all equal, using
  Σ λʲ=0. The latter test is necessary when there is no constant
  component. The basic test leaves 52 projections and the latter two.
* The order-three multiplicity must be four. Eight sites in three columns
  get at most twelve binary dimensions from the constant and order-five
  components together, and twelve from the primitive ones. The remaining
  eight must come from the order-three component, whose matrix has four
  input columns over GF(4).
* On zero-row-sum patterns the order-three and constant contributions
  vanish. Restrict to the binary kernel of the primitive part and form
  z=Σ λʲ xᵣⱼ. Nonzero patterns have nonzero z by the first test, since
  z=0 means equal column sums and row balance forces those sums to be zero.
  The K-kernel of the order-five matrix must avoid every resulting line
  Kz. The replay strikes these lines from the 4,369 projective points
  of K⁴. Fifty projections leave no line. The two that pass the
  no-constant test each leave three, forcing order-five rank at least
  three since a K-plane contains 17 lines.

If the order-five rank is four, the dimension is already 12+8+16=36
so the no-constant test applies. Otherwise the line test leaves the
same two possibilities.

### Recovering a field-linear block from the binary test

Use y=ℓ(Ux) as the local label. The replay checks that this is a binary
isomorphism in both cases. Pack the first nonzero entry normalized to
one and the other entries in successive nibbles, first entry low.
The verified row spaces are as follows.

| n | ℓ | Powers spanning (1−P)Ux | Possible missing order-five power at rank three |
|---:|---:|---|---|
| 3185 | 2481 | y⁴, y⁸ | y, y⁴, y⁸ |
| 3937 | 3793 | y², y⁴ | y, y², y⁴ |

Indeed the four power functions y,y²,y⁴,y⁸ are a K-basis for binary
maps K→K. Summing the output divided by a power over K* extracts its
coefficient. On the order-five part, each possible kernel line has a
nonzero pairing with exactly one of the four power rows evaluated on
the input basis. The other three then span the row space.

The full order-three part can be written as (θʳy,θʳy²) by a GF(4)-linear
identification of its output with K². The four input images span K²
over GF(4), since y₁+θ y₂=0 and y₁²+θ y₂²=0 imply y₁=y₂=0.
Applying inverse power maps on the output rows now makes each nonconstant
coordinate β^(ei)y. In this convention the one-dimensional primitive
component gives exponent 11, the other two give 2,4 or 8,4, the order-three
part gives 5,10 and the four possible order-five powers give 6,3,9,12.
All are distinct.

Thus if there are nine full coordinates, part 2 applies. If there are
eight with no constant component, part 1 applies. Otherwise there are
eight nonconstant coordinates with a constant binary map of rank one
through four. The latter is a quotient of a full constant coordinate,
so part 2 or its partial version applies. This contradiction proves
part 3 separately on each orbit. It gives no upper bound for the
unrestricted registry cell.
