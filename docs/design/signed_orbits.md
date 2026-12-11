# A signed orbit construction on fourteen qutrits

Let V = GF(3)⁷. Place two syndrome columns x and z at each site.
The seven rows commute exactly when the sum of x ∧ z is zero,
since its components are the pairwise symplectic products of rows.
A normalizer element on a set of sites is a linear dependence of
their paired columns, with the local coefficient pairs exchanged
and one sign reversed. Thus full rank six on every triple excludes
every nonzero normalizer word of weight at most three.

Use the order-six map

    T(a,b,c,d,e,f,g) = (a+b, b+c, c, d, f−e, g−f, −g).

For each row of the following table start at the stated x,z and
apply (x,z) ↦ (Tx,−Tz) for the indicated number of sites, including
the initial pair. The vector encoded by h has entries given by its
seven base-three digits, least significant first.

| Sites | x | z |
|---:|---:|---:|
| 2 | 82 | 305 |
| 6 | 128 | 1229 |
| 6 | 285 | 738 |

After two steps the first pair is (x,z+x), giving the same wedge.
The other pairs return after six steps.
Each step acts by the negative exterior square on the wedges.
This sign allows cancellation across the three orbits. The actual
sum is tested through the row pairings. The combined matrix has
rank seven and all 364 triples have rank six. Hence it gives a
pure [[14,7,4]] over GF(3), meeting the recorded upper bound.

For an independent distance calculation, let A and B count stabilizer
and normalizer words by weight. Enumerating all 2187 row combinations
gives A with constant term 1 and coefficients 84, 392, 686, 504, 520
in degrees 10 through 14. For each stabilizer word, the sum of additive
characters over the eight nonzero local labels is 8 on its zero sites
and −1 elsewhere. Averaging these products over the stabilizer gives
the normalizer indicator by character orthogonality. Thus

    2187 B(y) = Σ_w A_w (1+8y)^(14−w) (1−y)^w.

The coefficients of B in degrees 1 through 4 are 0, 0, 0, 2254.
These checks are reproduced by `tests/test_ternary_planes.py`.
The [cut-rank verifier](cut_rank.md) uses the expanded matrix without
any assumption about the orbit symmetry. The direct sum with the
length-16, dimension-nine witness raises the length-30, dimension-16
lower bound to four. This last bound is derived.
