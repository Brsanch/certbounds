# Two 15-cycles at length 30

Let K=GF(16). Every nine-dimensional K-linear space in K³⁰ invariant
under a permutation consisting of two 15-cycles fails the following test
for at least one set I of eight sites, where r denotes projection rank.

    r(I) = 8    or    r(I complement) < 9.

This rules out even **degenerate** [[30,12,9]]₄ stabilizers obtained
by arbitrary invertible binary relabelings of such a space. In fact the
test failure means there is a nonzero commuting word on I, since the
projection has binary dimension below 32, but no nonzero check on I.
Both statements about projection dimensions survive the relabelings.
In classical terms this also excludes a K-linear [30,21,9] code with
this permutation symmetry, by taking its dual. General additive check
spaces remain outside this argument.

## Reduction to two small rank tests

Call the blocks X and Y. Both projection ranks must be at least eight.
Otherwise, say r(X)≤7. The kernel of projection to Y has dimension at
most seven, as it injects into the X projection. Choose seven X sites
separating it by extending an information set. Their complement within X
violates the test. Thus the ranks are eight or nine.

The kernel of projection to either block now has dimension at most one.
If nonzero it is a cyclic eigenline on the other block and has full
support there. Consequently every eight sites within a block must be
independent. Moreover in either block projection, deleting at most two
sites preserves rank. A nonzero word supported on at most two sites
would have at most five zero Fourier coefficients. For a binomial this
follows because a nonzero exponent difference modulo 15 has gcd at most
five with 15. A monomial has none. The cyclic span would therefore have
dimension at least ten, an impossibility.

It follows that every test with seven or six sites in X and the remaining
one or two in Y has complement of full rank. Indeed at least thirteen
Y sites remain, and the kernel on Y is detected by any remaining X site.
Thus **any** dependence of one of these shapes suffices.

## Spectra and normalizations

Fix a primitive element u. In a cyclic block, frequency i has row
(u^(ij)) for j=0 through 14. The shift is diagonalizable with distinct
eigenvalues in one block. The two-block invariant space is therefore
a direct sum over frequencies of subspaces of K². Write A,B for the
frequencies occurring on X,Y. A two-dimensional constituent contributes
both private rows independently. A shared one-dimensional constituent
has amplitudes (1,u^zᵢ). The remaining constituents are private.

The rank pairs and the common one-dimensional frequencies are as follows.

* (9,9) requires A=B with all nine shared.
* (9,8) requires B contained in A with all eight in B shared.
* (8,8) has seven shared and one private frequency per block. The
  private frequencies can coincide, giving a two-dimensional constituent.

Simultaneous affine permutations i ↦ ai+b modulo 15 with a a unit
preserve projection ranks by site permutations and nonzero column
multipliers. Checking the eight-site test within one block leaves just
one affine orbit at rank eight and ten at rank nine. For (9,9) take one
representative per orbit. For the other cases put the rank-eight set in
standard form and try all choices for the other spectrum and private rows.

A common multiplier on Y and a cyclic shift of Y add an affine function
to the logarithms zᵢ, so normalize two entries to zero at a unit difference.
The replay checks the existence of such a pair in every case. Squaring
all field entries, then reindexing both cycles to restore the frequencies,
multiplies z by two. For (9,9) exchanging blocks also negates z. The
enumeration keeps the lexicographically least logarithm vector under
these operations by tracking the stabilizer of each prefix.

## Exact replay

For rank nine in X, test whether the Y column at zero lies in the
span of any seven X columns. This uses two independent annihilating
linear forms per seven-set, packed as two field elements in a byte.
For every survivor directly eliminate six X columns and the Y pair
at 0 and j for j=1 through 7.

For rank eight in X, cancel the private Y coordinate of frequency e
between the two Y columns. On shared frequency i the resulting entry is

    u^zᵢ (1 + u^((i−e)j)).

Its membership in the span of six X columns is exactly the required
dependence, again tested by two annihilators. The private X entry is
zero. One may stop at the first dependence for each vector.

| Ranks | Spectral cases | Vectors per case | Passing first test | Passing both |
|---|---:|---:|---:|---:|
| 9,9 | 10 | 21,368,008 | 26 | 0 |
| 9,8 | 7 | 2,847,839 | 11 | 0 |
| 8,8 | 10 | 189,905 | 0 | 0 |

Here the first test for (8,8) is already the pair test. Counts are for
the specified normalizations, with possible further equivalences. They
are not a count of inequivalent codes. The proof uses only exact field
operations modulo x⁴+x+1. The checker exits unsuccessfully on any survivor.

```sh
c++ -O3 -std=c++17 scripts/check_two_cycles.cpp -o /tmp/check_two_cycles
/tmp/check_two_cycles
```

## A separate restriction on binary permutation groups

For a pure witness, an untwisted group of site permutations preserving
the binary check space has 2-part at most four. This claim allows
binary-additive checks. It requires a common choice of local bases in
which the group acts by permutations alone.

More generally let a p-group G of order h permute the sites of a linear
code over GF(p), with b coordinates per site. Suppose any t sites have
surjective projection. Choose s regular orbits with sh≤t. For any list
of distinct orbits of lengths a₁≥…≥aₘ with total at most t,

    dim C ≥ b(sh + a_{s+1} + … + a_m),

with empty tail if m≤s. The two orbit selections may overlap.

Indeed the projection onto the regular orbits splits equivariantly.
Lift one basis vector per coordinate and regular orbit and take its
translates. These span a free summand of dimension bsh, leaving kernel M.
On the listed orbits take the sum in each coordinate. The free summand
contributes at most bs dimensions to these sums, which must jointly
be onto. If m>s, select b(m−s) individual sums independent on M.
Projection from M onto the corresponding whole orbit coordinates is
onto. Otherwise the nonzero quotient would have a nonzero invariant
functional, since the fixed vectors of its dual have cardinality
divisible by p by orbit counting. Pulled back, this is a dependence of
the selected sums, as every invariant functional is constant on each
orbit. Counting the shortest possible selected copies proves the bound.

Apply this with b=4, t=8, dimension 36. A nonidentity involution has at
least four transpositions. Otherwise choose a check nonzero at just one
moved site among those moved and subtract its translate, giving a
weight-two check contrary to purity. With s=4, six fixed sites would
force dimension at least 40. Hence at most four sites are fixed by parity.

Any order-eight subgroup has a regular orbit. Otherwise the fixed sets
of at most seven involutions cover all 30 sites, exceeding 7·4. Take
s=1. Two nonregular orbits of sizes at least two have total at most
eight and force dimension at least 40. If there is at most one such
orbit, at least six sites are in nonregular orbits since 30 is six
modulo eight. Choose that orbit and two singletons, or three singletons
when all are fixed. The same bound applies. This excludes every
order-eight subgroup, proving the assertion by Sylow's theorem.

For restrictions allowing genuinely binary-additive second blocks and
for the local primitive multiplicity bound see
[binary extensions](binary_orbits.md).
