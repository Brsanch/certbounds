# Binary trace quotients of odd-degree evaluations

Let q = 2^s, m = 2s+1 and K = GF(2^m). Take r ≥ 1 and

    3r−1 ≤ n ≤ 2^m,    h = ceil(mr/s) ≤ n.

There is a pure additive stabilizer with parameters

    [[n, n−h, ≥ r+1]]_q.

Smaller nonnegative logical dimensions are also possible. At q = 4
the construction uses GF(32). For example at length 30 it gives
dimensions 5, 7, 10, 12, 15 and 17 with respective guaranteed
distances 11, 10, 9, 8, 7 and 6. In particular the r = 8 construction
uses 40 binary checks. A dimension-12, distance-nine code at that
length would require only 36 checks.

## Local alternating forms

Choose n distinct points D in K. Write P(X) for the monic polynomial
with those simple roots and put a_x = 1/P'(x). For each x use the
alternating binary form

    B_x(u,v) = Tr_{K/GF(2)}(a_x (u v² + u² v)).

For a = a_x the radical consists of the h' satisfying
a h'² + (a h')^(2^(m−1)) = 0, by trace invariance under squaring and
nondegeneracy of the trace pairing. Squaring gives a² h'⁴ + a h' = 0.
The cube map is bijective because m is odd. Thus the radical has
binary dimension one. Its quotient is symplectic of dimension 2s.
Choose a binary symplectic identification with the Pauli labels
GF(q)² under the absolute trace of the standard alternating form.
Write L_x for the resulting surjection from K.

## Global checks and distance

Take the binary span C of the evaluations (L_x(f(x))) over x in D
for polynomials f of degree below r. Lagrange interpolation expresses
the coefficient of degree n−1 of a polynomial F of degree below n as
the sum of a_x F(x). For F = f g² + f² g the degree is at most
3(r−1) ≤ n−2. Taking the trace proves isotropy of C.

Restriction to any r points is onto K^r before quotienting by the
local radicals, by ordinary interpolation. It remains onto the full
Pauli label space of these sites after quotienting. Hence no nonzero
word in the symplectic dual can be supported on r or fewer sites.

The dimension of C over GF(2) is at most mr. Extend any basis to an
isotropic space of dimension sh, or further to s(n−k) for 0 ≤ k ≤ n−h.
At each step below sn the orthogonal space has strictly larger dimension
than the current space, and each new vector is self-orthogonal. The
dual can only shrink. This also handles dependencies among the original
evaluation rows.

The classical orthogonality here is also a direct specialization of
[arXiv:2208.13389, Lemma 2.4](https://arxiv.org/pdf/2208.13389#page=5).
Take p = 2, e = 1, λ = 1 and the auxiliary polynomial 1. The weights
a_x are cubes v_x³, so applying the unweighted trace form to the scaled
evaluations v_x f(x) gives precisely the local forms above. The reduction
to Pauli labels uses the quotient by the one-dimensional radical.

## Concrete replay over GF(32)

Run `.venv/bin/python scripts/certify_trace32.py` to reconstruct the
matrices. Use the low bits for the coefficients in increasing order
modulo u⁵+u²+1. This polynomial has no root in GF(2) and has remainder
1 modulo u²+u+1, ruling out every possible proper factorization.
Take D = {0,…,n−1} in that encoding. Since X³²−X has derivative 1,
a_x equals the product of x+b over the omitted b. The nonzero radical
element is a_x^10. Two orthogonal hyperbolic pairs give the local
basis. For GF(4) with ω²+ω+1 = 0 the basis trace-dual to 1,ω is
ω+1,1. The listed matrices have independent evaluation rows, followed
when necessary by binary isotropic extensions.

The [cut-rank checker](cut_rank.md) first verifies the actual tableau
including its rank and trace commutation. For t = d−1 the first five
rows at each site determine a binary map from GF(32) to four bits.
The checker requires all 16 outputs. It infers the evaluation point
from the next five rows, requires distinct points, and verifies all
5t rows against the maps on the monomials. This proves surjectivity
on every t-site support by interpolation. The argument needs neither
the formula for the weights nor a claim about how the matrix was built.

## Exact witness distances and binary linearity

Run `.venv/bin/pytest -q tests/test_trace32.py`. The 90 matrices have
482,592,018 supports of size d−1 in total. The test also supplies a
support S of size d for each matrix. Let b(T) be the binary rank of
the columns on T. The normalizer supported on S has dimension
4d−b(S), and the stabilizer supported there has dimension
2(n−k)−b(S complement). For positive k the former is strictly larger.
For k = 0 the normalizer has a nonzero word on S. These are exact
distances of the individual matrices, with the pure convention at k = 0.

All 90 are genuinely binary-additive. Solve over GF(2) for the space
of block-diagonal endomorphisms M, one arbitrary four-by-four block
per site, with C M contained in C for the final stabilizer C. The test
imposes membership by reducing the image of each row against a basis
in reduced echelon form. For each matrix the dimension of this solution
space is one, exhausted by zero and the identity. Any GF(4)-linear
realization after site permutations and invertible local binary changes
would supply a further such endomorphism by conjugating multiplication
by ω. This obstruction allows even nonsymplectic local binary changes.

The results establish registry lower bounds. They do not assign priority
or prove optimality of the parameters.

## Maximality under inclusion at length 30

The particular dimension-ten, distance-nine code above lies in no
strictly larger quantum code of distance at least nine, including
nonadditive codes. This does not exclude a different dimension-twelve
construction.

In the 40-bit syndrome space take four disjoint groups of five sites
numbered 0–4, 5–9, 10–14 and 15–19. Each group spans 20 dimensions. Sitewise
multiplication by the invertible trace symplectic matrix leaves the
site spans unchanged, so one may use the binary tableau columns.
In each quotient by a group, enumerate the sums of vectors from three
other sites, allowing zero vectors. Every covered class lifts in full
to syndromes realized on at most eight sites by adjusting the five
group coordinates.

The last test in `tests/test_trace32.py` finds 510, 493, 487 and 495
missing classes respectively out of 2²⁰. The first two quotient maps
together have rank 40. Express the last two projections in these joint
coordinates. Of 510 × 493 pairs of omissions, 114 map to an omission
in the third quotient. All 114 are covered in the fourth quotient.
Thus every syndrome is realized.

Indeed suppose a larger distance-nine code contained the original
subspace Q. Each Pauli of weight at most eight compresses to a scalar
on the larger code. For any nonzero syndrome choose such a Pauli E.
It maps Q onto the entire corresponding stabilizer eigenspace since
the eigenspaces have equal dimension. Its scalar must vanish by
restriction to Q. Consequently the larger code is orthogonal to E Q
for every nonzero syndrome. The remaining eigenspace is exactly Q.

## Saving one check

Keep K, D, P and r as above. Allow weights a_x = g(x)/P'(x) for
a polynomial g of degree at most n−3r+1 with no zeros in D. The
degree bound still gives commutation by interpolation. A nonzero
polynomial f of degree below r is in the kernel of the evaluation
followed by the local quotients if it is nonvanishing on D and

    f³ g = P'.

For these weights the binary kernel has dimension exactly one.
Indeed if two different nonzero polynomials f and h were in the
kernel, f h (f+h) would vanish at each point because the local
radical has just two elements. Its degree is at most 3(r−1) < n,
which is impossible in a polynomial ring over a field. This argument
bounds the kernel even for polynomials with zeros. The displayed
identity is also necessary for an everywhere nonzero kernel word,
since both sides have degree less than n and coincide on D.

### Two cosets on the norm-one group

Put M = |K|. Take a proper divisor L > 1 of M+1, and let

    n = 2L,    t = floor((L−1)/3),    r = 2t+1.

The resulting stabilizer has parameters

    [[2L, 2L−ceil(((2s+1)r−1)/s), ≥ r+1]]_(2^s).

Indeed 3r−1 ≤ n, and the displayed dimension is nonnegative since
(2s+1)r−1 ≤ s(3r−1). Let α be quadratic over K, β = α^M, and
H = (X−α)(X−β). The fractional linear map (x−α)/(x−β) takes the
projective line over K bijectively to the norm-one group in the
quadratic extension. Its values have norm one and both sets have
M+1 elements. Choose two distinct cosets of the order-L subgroup
avoiding 1, so their preimages are finite. Let u and v be their
respective L-th powers. Up to a nonzero scalar, P is

    ((X−α)^L − u(X−β)^L) ((X−α)^L − v(X−β)^L).

The pure powers of degree 2L have zero derivative. The cross term
gives P' = c H^(L−1) with c nonzero in K because L is odd, u ≠ v
and H' = α+β ≠ 0. Take f = H^t and g = c H^(L−1−3t).
Then deg g = n−3r+1. This gives the rank saving and the claimed
distance by the same interpolation and isotropic extension argument.

For s = 2 and L = 11 this yields a pure `[[22,5,8]]_4`. The example
uses H proportional to 22X²+19X+19 in the polynomial encoding above.
The two cosets are the complement of the subgroup of order 11.

### Four explicit matrices

Run `.venv/bin/python scripts/certify_trace_kernel.py` to regenerate
the matrices and `.venv/bin/pytest -q tests/test_trace32.py` to check
the polynomial identities and distances. The table uses masks in
which bit j denotes omission of the field element encoded by j.
The generators use a_x = f(x)^(−3). Each independent row basis
is checked directly by enumerating all supports of size d−1.

| n | k | d | Omitted mask | f |
|---:|---:|---:|---:|---|
| 22 | 5 | 8 | 537031751 | (22X²+19X+19)³ |
| 20 | 13 | 4 | 605234595 | 16X²+19X+3 |
| 22 | 15 | 4 | 68248867 | 7X²+14X+15 |
| 24 | 17 | 4 | 1122599 | (28X+19)² |

Each of these matrices also has a one-dimensional algebra of local
binary endomorphisms. In the last three rows the certified upper
bound is four, proving optimality for the registered parameters.
