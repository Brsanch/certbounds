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
