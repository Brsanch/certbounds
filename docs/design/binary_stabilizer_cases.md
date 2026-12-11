# Exact binary stabilizer upper bounds

The L2 `lp_farkas_exact` profile `binary_stabilizer_cases_v1` rules out
**additive binary stabilizer codes** only. Each leaf starts from the
[general MacWilliams and shadow rows](lp_farkas_general_v1.md). The proof
uses the following additional facts for a binary isotropic subspace S of
dimension `m = n - k`. Write A for the integer weight counts in S. The
normalizer is its symplectic orthogonal. These arguments use the additive
setting of arXiv:quant-ph/9608006, Section 7, and the unused syndromes of
arXiv:0901.1968.

## Exhaustive cases

For two binary Pauli labels, the parity of the weight of their sum equals
the sum of their weight parities plus their symplectic product modulo two.
This follows site by site, since distinct nonidentity symbols anticommute.
On S the product vanishes. Thus weight parity is a linear functional.

For k positive, either S has zero odd words or exactly half of S is odd.
Within either case the sum of A at weights 1 through d−1 is zero or at least
one. The latter includes all impure codes. The former gives a pure code
since the base distance constraints exclude every low-weight normalizer
word outside S. Only that former case uses the geometric rows below.

For k zero the registry uses pure distance. The symplectic pairing is
nondegenerate, so there is a vector v inducing the parity functional on S.
The coset v + S-perp has weight counts

```
C_j = sum_i (-1)^i K_j(i) A_i / 2^m.
```

Indeed the character average over S of the sign of the pairing with x + v
is the indicator of this coset. Summing over x of weight j gives this
formula with the quaternary Krawtchouk coefficients. The C_j are integers.
For length 25 split the integer `220 C_1 + 55 C_3 + 10 C_5 + C_7` at 343.
For other supported lengths split `6 C_1 + C_3` at 9. Each split uses the
two inequalities at most b and at least b+1. Both require exact duals.

## Additional rows in the pure positive-k case

For d at least three every single error has a distinct nonzero syndrome in
the binary m-space. A collision gives a normalizer word supported on at
most two sites. At site i the three columns are a, b and a+b. Their outer
products sum to `ab^T + ba^T` over GF(2). Summing over sites gives zero by
commutation. The outer products over the entire syndrome space also sum to
zero since each diagonal has count `2^(m-1)` and each off-diagonal has
count `2^(m-2)`, with m at least four.

The matrix of the h unused nonzero columns therefore has self-orthogonal
row space and rank at most floor(h/2). At least `2^(m-floor(h/2)) - 1`
nonzero functionals annihilate it when h is less than 2m. Each such
functional is one on half of all syndrome vectors, all among the used
columns, and corresponds to a distinct stabilizer. It is one on exactly
two columns per occupied site of that stabilizer, so the stabilizer has
weight `2^(m-2)`. This gives a lower bound on that weight count.

For d at least five, distinct members of the parity coset differ by a
nonzero normalizer word of weight at least five. There is at most one
weight-one word. If present, it excludes all weight-three words. Otherwise
no two weight-three words can agree on a nonzero symbol at a shared site,
since their difference would have weight at most four. The 3n site-symbol
pairs therefore accommodate at most n triples. In both cases
`C_3 + n C_1 <= n`. This supplies a direct check of the binary length-17
ceiling in arXiv:2610.37894, Section VII-A1.

For d at least four, quotient by the two-dimensional syndrome space of any
one site. Singles on all other sites remain distinct and nonzero. A
collision would give a nonzero normalizer word on at most three sites.
When `2^(m-2) = 1 + 3(n-1)` these singles exhaust the nonzero quotient.
Each nonzero stabilizer missing a site induces a nonzero functional on
that quotient. Counting its ones gives weight `delta = 2^(m-4)`.

The M full-weight words form a ternary code of minimum distance at least
delta when delta is at most n, by taking differences in S. The sum of
ordered pair distances is at least `delta M(M-1)` and at most
`2n M^2 / 3` by the sum of squares of the three symbol counts at each
site. Hence `(3 delta - 2n) M <= 3 delta`, also true for M zero.

## Replay

The trusted row generator in `src/certbounds/binary_lp.py` reconstructs
both self-dual cases or all four positive-k cases in the order above
(even first, impure first within each parity). The row digest is SHA-256
of a compact JSON array containing the profile name and the ordered
general-row digests after adding the case constraints. Each multiplier
vector concatenates the case vectors in order. Each case must separately
pass the integer Farkas check with strictly negative combined right side
and nonnegative column sums. Missing or trailing entries fail.

Run `.venv/bin/python scripts/certify_binary_cases.py` to generate the duals
using exact fractions. Run `./certify verify-diff` to check the stored
certificates independently of that solver. All new evidence is L2.
