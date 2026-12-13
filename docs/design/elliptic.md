# Elliptic evaluations and the field of linearity

The arguments below are for unassisted stabilizers. They give existence
results without a claim of priority. The registry update uses the nine
length-24 matrices and nine extensions at lengths 25 through 30. The separate
maximal-curve examples illustrate a theorem that also applies outside the
registry.

## A pure [[24,8,8]]₄ from a divisor with two poles

Over GF(16) in the basis of [curve_evaluations.md](curve_evaluations.md) use

    E : y² + xy = x³ + 6.

The affine partials cannot vanish simultaneously on the curve. The point O at
infinity is smooth, with x and y of pole orders two and three. Enumeration gives
23 affine points. At T=(0,7) the function x has a double zero and y+7 has a
simple zero, as follows from (y+7)²=x(x²+y). Thus (y+7)/x has a simple
pole there and at most a simple pole at O. Use the following basis of the
sections for 7O+T, independent by their pole orders and of full dimension
eight by Riemann–Roch.

    1, x, y, x², xy, x³, x²y, (y+7)/x

Take the last coordinate vector at T and the seventh at O. The 24 weights
in lexicographic affine order followed by O are `2ee446622ee55dd664433992`.
All are noncubes, and the square Frobenius moment vanishes by direct
multiplication. Any seven columns are independent since subtracting seven
distinct points leaves a divisor of degree one with a one-dimensional
section space. Evaluation is injective since 24 exceeds eight. The binary
alternating form construction in [curve_evaluations.md](curve_evaluations.md)
now applies.

The script `scripts/certify_elliptic.py` also gives eight explicit subcodes
by adding pairs of commuting independent binary checks. The cut-rank checker
replays all 3,114,936 seven-site tests across the nine matrices. For positive k
the tests exhibit eight-site logical operators by the dimension criterion
in [arcs.md](arcs.md). At k=0 only the lower bound is asserted.

Shortening the check space at T forces the coefficient of (y+7)/x
to vanish. The remaining columns are those of the earlier length-23
distance-seven elliptic construction. Its weights equal eight times the
remaining weights here. Since 8 = 2³ in this encoding, multiplication by
2 on each evaluation symbol identifies the corresponding binary forms.
Thus the earlier matrix is recovered up to local symplectic equivalence.

### Longer pure extensions

A pure binary-additive [[n,k,≥d]]₄ with k positive gives a pure
[[n+1,k−1,≥d]]₄. Let S denote its binary stabilizer. In the nondegenerate
symplectic space S⊥/S of dimension 4k, take two orthogonal hyperbolic pairs.
Lift them to S⊥. Append a zero site to S and append the four labels
(1,0), (0,3), (2,0), (0,1) in order to the four lifted rows. Here 1,2,3
are the nonzero elements of GF(4) in polynomial encoding. Their trace
symplectic pairings reproduce the two hyperbolic pairs and cancel the old
pairings. The four new rows are independent modulo S by their new site.
An operator commuting with the new checks must restrict on the old sites
to S⊥. If that restriction is zero the new site also vanishes, since the
four labels span it. Thus every nonzero commuting word has weight at least d.

The script implements this step repeatedly with binary elimination and
adds further commuting generators as needed. It gives explicit pure states
at lengths 25 through 30, and positive-dimension witnesses at (29,1),
(30,1) and (30,2). The latter avoid reversing existing proof dependencies. The nine extra
matrices contribute 12,439,530 more seven-site rank tests.

## Maximal elliptic curves in both characteristics

See [elliptic_punctures.md](elliptic_punctures.md) for the converse on
support sizes and the exact distances of the shorter codes.
[paired_evaluations.md](paired_evaluations.md) addresses other ququart
evaluation spaces at length 30.

Let q be any prime power, K = GF(q²), m = q+1 and N = m². Suppose E/K is
an elliptic curve with N rational points. Then there are pure stabilizers

    [[n, n−2m, ≥m]]_q

for n = N and for every n = N−N/r with r > 1 dividing m. The full-length
case extends the even-characteristic argument in [arcs.md](arcs.md).
In particular the theorem also gives a family of shorter lengths by a
subfield trace. The proof is included to specify which weights are available.

### The evaluation relation

Write A = E(K), O for the origin and D for the sum of the points of A.
The q²-power Frobenius π has trace −2q, so (π+[q])² = 0. Every nonzero
elliptic endomorphism is surjective, hence π = [−q]. Thus A = E[m],
isomorphic to two copies of the cyclic group of order m since m is prime
to the characteristic. The group sum of A is O, including when m is even.

Use G₀ = m(O), or G = G₀+(Q)−(O) for Q in A. Parentheses denote point
divisors. The elliptic divisor class criterion gives mG equivalent to D.
Evaluate sections of G in chosen K-bases of the rational fibers. For mG
use the induced tensor-power bases. The full section space of mG has
dimension N and evaluation kernel of dimension one. Dropping any point
still gives a one-dimensional kernel by Riemann–Roch in degree one.
Consequently there is a unique relation up to scaling among these N
evaluation functionals, with every coefficient nonzero. Write w_G for
the coefficients and normalize w_G(O)=1.

Modulo K* raised to the m-th power, which is GF(q)*, the ratios w_G(P)
are independent of the fiber bases. For G₀ they define a character χ₀
of A into K*/GF(q)*. Indeed, translation by any R in A preserves the
class of G₀. A K-isomorphism of the translated line bundle with the original
acts on its rational fibers by a permutation with K* factors. On the m-th
tensor power the factors are in GF(q)*. The transpose of this monomial
action preserves the line of relations. Modulo GF(q)* the ratio of the
coefficients at P+R and P is therefore independent of P. Taking P=O
proves multiplicativity.

### A fixed divisor works for full length

In fact χ₀ is trivial, even in odd characteristic. This specifies the
full-length divisor without having to search among the characters below.
Fix a nonzero P in A and choose a K-rational function F with divisor
m((P)−(O)). The reflection Z ↦ P−Z acts on sections of G₀ by

    s(Z) ↦ F(Z) s(P−Z).

Its square is multiplication by the constant F(Z)F(P−Z). Take a geometric
point R with 2R=P. In characteristic two choose R in A, possible since
A has odd order. The constant is F(R)² since R differs from O and P.
We will show that F(R) belongs to K.

Set B=mR. Then 2B=O and Frobenius takes R to R−B. If B=O the assertion
is immediate. Otherwise q is odd. Put a=m/2. Over the algebraic closure
there is a function u with divisor

    a((R)−(−R)) − (B) + (O),

since this divisor has degree zero and group sum 2aR−B=O. The functions
F(R+Z) and u(Z)/u(−Z) have the same divisor in Z and hence differ by a
constant. At O and B the latter quotient has the same value −1. Indeed
u has a simple zero at O and a simple pole at B, and inversion acts by
−1 on the tangent at either fixed point. Thus F(R)=F(R+B), proving the
assertion by Frobenius.

On the m-th tensor power the matrix acting on evaluations has the same
reflection permutation and its factors are norms in GF(q)*. Its transpose
preserves the relation line, and its eigenvalue there squares to F(R)^(2m).
Hence that eigenvalue is ±F(R)^m in GF(q)*. Comparing coefficients at O
and P gives w_G₀(P) in GF(q)* as claimed.

### An explicit derivative formula

Let U consist of the distinct affine x-coordinates of the rational points,
and put h(X)=∏_{α in U}(X−α). For the following maximal models one has

    h′(α) in GF(q)*   for every α in U.

For even q and y²+y=x³+c this proves the derivative condition of
arXiv:2110.00769, Assumption 1, since the norm K* → GF(q)* is onto.
For odd q take y² equal to a monic separable cubic in x.

Use ordinary evaluation at affine points and the coefficient of t^(−N)
at O on sections of NO, with t=x/y. In the even case x is unramified
on the affine curve, 2|U|=N−1, and dx/h(x) has residue 1/h′(α) above α.
At O, x has leading term t^(−2), and dt=(1+c/y²)dx. Thus dx/h(x)
has leading term t^(N−1)dt. The residue theorem applied after multiplication
by any section of NO gives the normalized evaluation relation above.

In the odd case the three affine branch points are rational because all
two-torsion is rational. Thus 2|U|=N+2. Take dx/(2h(x)), with leading term
−t^(N−1)dt at O. Above α it has residue e/(2h′(α)), where e is the
ramification index, either one or two, by the logarithmic derivative of
x−α. In both cases the indicated differential has no other poles. Writing
b(α) for the number of points of A above α, the normalized affine weights
are therefore 1/h′(α) in the even case and −1/(b(α)h′(α)) in the odd case.
The field assertion follows from the fixed divisor result. The verification
script checks the formulas for all five full-length examples.

### Changing the divisor realizes every character

Take a rational function f_Q with divisor m((Q)−(O)). Multiplication
by f_Q maps the sections of mG to those of mG₀. At a point P write
f_Q[P] for the leading coefficient in a rational local parameter, even
at a zero or pole. Using local parameters to define fiber bases shows that

    w_G(P) = w_G₀(P) f_Q[P] / f_Q[O]

in those bases. In particular the equality holds modulo GF(q)* in all
compatible bases. We show directly that the added factor ranges through
all characters. This is the division-function description of the Weil
pairing in this setting.

Let h=[m]. The divisor h*((Q)−(O)), with h* denoting pullback, is principal.
Indeed its two fibers are A and R+A with mR=Q, and their group sums differ
by m²R=mQ=O. Choose a K-rational function g with that divisor. The rational
functions used here exist over K since a rational principal divisor has a
generator over K, for example by computing its one-dimensional space of
sections over K. Up to rescaling f_Q by a K-constant we have f_Q ∘ h = gᵐ.
For U in A the ratio g(Z+U)/g(Z) is constant and defines a character
e_Q(U) with values in the m-th roots of unity.

For P in A take any Z with mZ=P. Since h is étale, the pullback of the
chosen parameter at P is a parameter at Z. Let b be the leading coefficient
of g there, so bᵐ=f_Q[P]. Frobenius sends Z to Z−P, taking this parameter
to the corresponding one at Z−P. Consequently

    f_Q[P]^(q−1) = b^(q²−1) = e_Q(−P).

This also gives 1 at O. Raising to q−1 identifies K*/GF(q)* with the
m-th roots of unity. Distinct Q give distinct characters. Otherwise
the quotient of their functions g is invariant under all translations by
A and descends through h, the separable quotient by A. Its divisor downstairs
would be the difference of two distinct points, impossible on an elliptic
curve. As there are N characters, all occur. Multiplication by χ₀ merely
permutes them.

### From characters to lengths

Choose the trivial character for full length. For a divisor r > 1 of m
choose a character with image of order r. The w_G(P) then occupy r distinct
one-dimensional GF(q)-subspaces of K, each on N/r points. Choose a nonzero
GF(q)-linear functional K → GF(q) whose kernel is one of those lines.
For full length choose a functional nonzero on the sole line.

To see why this preserves the required equations, write h_P for the
column of evaluations of a basis of sections of G at P. Products of one
section with the q-th tensor power of another are sections of mG. Thus

    Σ w_G(P) h_P (h_P^q)ᵀ = 0.

The conjugate transpose gives the same vanishing for the conjugate weights.
Every such functional is a trace of a scalar multiple, so applying it to
the weights preserves vanishing. Delete the zeros. Scale the remaining
columns by norm preimages of the resulting GF(q)* weights. The generator
is Hermitian self-orthogonal. All stated lengths are at least 2m, so the
evaluation rank remains m. Any m−1 columns are independent by the same
degree-one argument as before. The Hermitian dual therefore has distance
at least m. Apply arXiv:quant-ph/0508070, Corollary 19 to that dual.

### Optimal distances at full length and after shortening

Maximal elliptic curves as required above exist for every prime power q.
Over the square field of order q² the trace −2q occurs by
doi:10.24033/asens.1183, Theorem 4.1(2).

For every integer 0 ≤ t ≤ q−1, the optimal unassisted distance at

    n = (q+1)²−t,    k = q²−1+t

is exactly q+1−t. For the lower bound, shorten the full-length Hermitian
check code on t sites. Those columns are independent, so the check
dimension decreases by t. The shortened check code is still self-orthogonal.
Its dual is the puncturing of the old dual, with minimum distance at least
m−t. Equivalently one can apply arXiv:1907.07733, Theorem 2 repeatedly.

A distance one higher would meet the quantum Singleton bound with
distance at least three. But n+k = 2q²+2q, contradicting the bound
n+k ≤ 2(q²−1) for quantum MDS codes in arXiv:1907.07733, Theorem 10.
This upper bound includes nonstabilizer codes. The argument does not
assert optimality for all the other lengths N−N/r.

### Explicit examples

Run `.venv/bin/python scripts/check_elliptic_family.py`. It uses the pinned
fields of the repository. The displayed curves in that script are smooth
Weierstrass cubics. In odd characteristic 4a³+27b² is nonzero, and in even
characteristic the affine derivative with respect to y is 1. The script
counts all points, uses the sections of q(O)+(T), scales by norm preimages,
checks rank and Hermitian products, and checks a dependent set of m sites.
For finite T=(u,v) the extra function beyond the basis for q(O) is
(y+v+ε)/(x−u) on y²+εy=x³+ax+b. It has a simple pole at T, including
when T is a ramification point, and a removable singularity at a distinct
point above u. At infinity it has pole order one.

| q | Lengths | Distance |
|---|---|---|
| 3 | 8, 12, 16 | 4 |
| 4 | 20, 25 | 5 |
| 5 | 18, 24, 30, 36 | 6 |
| 7 | 32, 48, 56, 64 | 8 |
| 8 | 54, 72, 81 | 9 |

These particular examples attain distance m. The dependent set gives
a dual word of weight m. At n > 2m no nonzero evaluation word has that
weight since a section of G has at most m zeros. At n = 2m the code is
self-dual and the distance is the minimum nonzero stabilizer weight.
The lower distance argument uses the geometric proof, without enumerating
the large support sets.

## Distinguishing additive matrices from field-linear ones

On binary check labels let Aᵢ be the matrix of the trace symplectic form
pulled back from site i alone. Solve over GF(2) for X satisfying

    Aᵢ X = Xᵀ Aᵢ    for every i.

The solution dimension is invariant under check basis changes, permutations
and local binary symplectic transformations. A basis change gives simultaneous
congruence of the Aᵢ and conjugacy of the solutions. For a GF(4)-linear
stabilizer with n > k, the solution space has dimension at least two. Multiplication of the
checks by a primitive field scalar is self-adjoint for every local pairing
by bilinearity before taking the trace, and is independent of the identity.

The dimension is one for the matrix at (24,8,8) above and the following
twelve matrices from `scripts/certify_curves.py`.

| Distance | (n,k) |
|---|---|
| 5 | (25,15) |
| 6 | (21,9), (23,11), (24,12), (25,13) |
| 7 | (21,7), (23,9), (26,10), (27,11), (28,12), (30,14) |
| 8 | (30,12) |

Thus none is locally symplectically equivalent to a GF(4)-linear stabilizer.
The calculation in `tests/test_elliptic.py` also gives dimension two for
the linear (26,16) and (30,20) controls from `scripts/certify_arcs.py`.
This distinction applies to the matrices. In fact the (25,15,5) entry
also has a GF(4)-linear realization in the maximal elliptic family above.

## When no choice of binary coordinates can make a curve code field-linear

The previous test fixes the binary alternating forms. We can also exclude
**all** choices of local binary coordinates for eleven of the twelve curve
parameters above, even after changing which points are retained in their
respective evaluation pools. This includes coordinate changes that need
not preserve the original symplectic forms. The assertion concerns those
specified function spaces. It gives no upper bound for unrestricted codes.

### A linearity criterion

Let H have rank r ≥ 2 over K = GF(16), with n nonzero columns hᵢ. Write C
for its row space and D for the minimum distance of C over K. Assume

    2D > n    and    5D > 4(n−r+2).

There are binary-linear bijections from K to GF(4)² on the individual
coordinates that turn C into a GF(4)-linear isotropic stabilizer if and
only if there are nonzero cᵢ in GF(4) such that

    Σ cᵢ hᵢ (hᵢ⁴)ᵀ = 0.                                      (1)

**Proof of scalar rigidity.** Put H in systematic form by permuting
columns and changing the row basis. Form a bipartite graph on the r
systematic positions and the other columns, joining j to i when hᵢ
has a nonzero j-th component. Disconnectedness would give two nonzero
codewords supported on disjoint components, contrary to 2D > n.

Consider any tuple of binary-linear maps K → K acting coordinatewise
and taking C into C. Each is uniquely a sum of terms aᵢ xˢ, for
s = 1, 2, 4, 8, by the polynomial root bound and dimension. Comparing
coefficients for each s separately in the systematic encoding gives

    aᵢ (hⱼᵢ)ˢ = hⱼᵢ aⱼ

at each edge. Thus for a fixed s the coefficients either vanish everywhere
or are all nonzero. For s=1 they are constant. Suppose a term with s>1
occurs. On a spanning tree, scale the rows and columns over K so that
each tree entry becomes one, rescaling the systematic columns to preserve
the identity. This is possible by assigning factors successively from
a root. Coordinate scaling conjugates each map by a nonzero scalar,
preserving the set of exponents present. In the new equations the tree
forces all coefficients for s equal, and every entry of H is fixed by
the s-power map. Its fixed field is contained in GF(4).

This would give a GF(4) code of dimension r and distance at least D by
taking GF(4) messages. Force r−2 systematic positions to zero. The five
projective messages in the resulting two-dimensional space have total
weight at most 4(n−r+2), since every nonzero coordinate functional
vanishes on one of the five lines. This contradicts the second hypothesis.
So every tuple above is multiplication by a single K-scalar.

**Proof of the criterion.** If the required bijections exist, multiplication
by a primitive element of GF(4) on the transformed code pulls back to a
tuple as above. The common scalar must satisfy X²+X+1=0, so the bijections
are all GF(4)-linear or all semilinear with the same conjugation. In the
second case compose them with simultaneous squaring on GF(4)². This
preserves isotropy. A GF(4)-linear stabilizer orthogonal for the trace
pairing is orthogonal for the GF(4)-valued pairing, by scaling either
argument and using nondegeneracy of the trace.

On K, a two-dimensional vector space over GF(4), every nondegenerate
alternating GF(4)-bilinear form is c(xy⁴+x⁴y) for some c in GF(4)*.
For any two words x,y of C, isotropy says that Σ cᵢ xᵢ yᵢ⁴ belongs
to GF(4). Scaling x by arbitrary elements of K forces this sum to vanish.
Applying this to the rows gives (1). Conversely such forms can each be
identified with the standard symplectic form by choosing a basis. Equation
(1) then ensures isotropy, as required.

### Application to the curve pools

Use the complete pools in `scripts/certify_curves.py` and the two-pole
columns in `scripts/certify_elliptic.py`. The table gives the rank over K
of the list of flattened matrices hᵢ (hᵢ⁴)ᵀ on each full pool. Full row
rank of this list rules out (1) on every subset. For each retained size n,
the divisor has degree r+g−1, so D ≥ n−r−g+1 by the zero bound for
sections. This suffices for both strict inequalities above.

| Curve | g | r | Pool size | Rank | Retained n |
|---|---:|---:|---:|---:|---|
| y²+y=x³+8 | 1 | 6 | 25 | 25 | 21, 23, 24, 25 |
| y²+y=x³+8 | 1 | 7 | 25 | 25 | 21 |
| y²+xy=x³+6 | 1 | 7 | 24 | 24 | 23 |
| y²+y=x⁵, extra pole | 2 | 8 | 33 | 33 | 26, 27, 28, 30 |
| y²+y=x⁵, extra pole | 2 | 9 | 33 | 33 | 30 |
| y²+xy=x³+6, extra pole | 1 | 8 | 24 | 24 | 24 |

The first five rows cover 5,653,514 choices of a pool and a subset at
the listed sizes, before any equivalence reduction. The last row adds
the length-24 distance-eight construction. The excluded family does
not include all ways to realize the same parameters. In particular,
at (25,15,5) the analogous rank for r=5 is only 24 out of 25, and
the full-length residue weights actually solve (1). This explains why
the earlier additive matrix and a field-linear one can share even the
same evaluation space. The ranks and size counts are reproduced by
`tests/test_elliptic.py`.
