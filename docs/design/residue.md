# Residue classes forced by uniform projections

This gives a short proof of the extra constraint used to certify the binary
upper bounds 4 at (27,15) and 5 at (28,14). Both nonexistence results
already appear in arXiv:1602.00413, Examples 1 and 2. The replay below
uses one residue inequality in place of refined enumerators.

## Finite difference lemma

Let an array of N rows on n sites over an alphabet of size Q ≥ 2 with a
distinguished zero have uniform projections onto every 2s sites,
where 1 ≤ 2s ≤ n. Count weight by nonzero sites. Write M = N/Qˢ.
For each prime ℓ not dividing M, the weights occupy at least
min(ℓ,s+1) residue classes modulo ℓ.

In fact, take 1 ≤ t ≤ s. On t chosen sites prescribe either zero or
a fixed nonzero symbol at each position. There are 2ᵗ such prescriptions.
Each selects N/Qᵗ rows. For any polynomial P of degree t with integer
coefficients, sum P(weight) in each selection, with sign (−1)^(t−b)
when the prescription has b nonzero symbols.

Write weight as b+Y, where Y counts the remaining nonzero positions.
The average of each power of Y through degree t is independent of
the prescription. Expanding a power involves at most t more positions,
so this follows from uniformity. The alternating sum is therefore
(N/Qᵗ) times the t-th forward difference of P, a constant equal to
t! times its leading coefficient.

If only t < min(ℓ,s+1) residues occur, take P to be the product of
(X−a) over them. All sums are zero modulo ℓ. The difference formula
gives (N/Qᵗ)t!, nonzero modulo ℓ because Q divides M by uniformity
on 2s sites. This is a contradiction.

## Stabilizer application

In a pure binary code of distance at least five, every four-site
projection of its stabilizer S is surjective. Otherwise a nonzero
symplectic annihilator on the four sites would commute with S.
The projection is linear over the binary field, so the fibers are
uniform. Apply the lemma with Q = 4, s = 2 and ℓ = 3. The size
of S is 2^(n−k). In particular Σ Aⱼ over j ≡ 2 modulo 3 is at least
one, where Aⱼ counts stabilizer words. Equivalently, apply the mixed
difference directly to binom(weight,2). The alternating sum is
|S|/16 and at least one summand is nonzero modulo three.

The checker reconstructs the four branches of the binary stabilizer
profile. It adds this inequality only to the two pure branches and
leaves both impure branches unchanged. Every branch has an integer
Farkas contradiction. The resulting upper bounds include degenerate
stabilizer codes. No claim about general nonadditive codes is needed.

Regenerate with `.venv/bin/python scripts/certify_residue.py`.

## Shadow packing at length 19

The length-19 stabilizer-state ceiling uses a different constraint.
Let C be binary self-dual in the symplectic space of Pauli labels,
with minimum weight at least eight. Weight parity on C is linear.
Indeed its polar form is the symplectic product, as is seen on one
site by checking whether the two symbols are distinct and nonzero.

Choose a Pauli label z representing this linear functional by
symplectic pairing. The shadow z+C is a single coset since C is
self-dual. Its weight counts satisfy

    Sⱼ = 2^(−n) Σᵢ (−1)ⁱ Kⱼ(i) Aᵢ.

To see this, average the characters (−1)^(wt(c)+⟨c,v⟩) over c in C.
The average is the indicator of v in the shadow. Summing over v of
weight j gives the coefficient of Xʲ in (1+3X)^(n−i)(1−X)ⁱ for each
word c of weight i, with the parity sign outside the coefficient.

Any two distinct shadow words differ on at least eight sites.
There is at most one word of weight one or three in total. A
weight-one word forbids all words of weight five. A weight-three
word forces every weight-five support to avoid its three positions.
For each weight-five word mark the ten unordered pairs in its
support and attach the symbol on the smaller site to each pair.
Repeated marks would give two words whose union has size at most
eight and which agree at one occupied site, contrary to the distance.
Thus there are at most 3 binom(n,2) marks, or 3 binom(n−3,2) when a
weight-three word occurs. At n = 19 the single valid inequality is

    513 S₁ + 153 S₃ + 10 S₅ ≤ 513.

Adding it to the self-dual weight enumerator equations and shadow
inequalities gives an exact Farkas contradiction. The profile applies
only to the pure stabilizer-state case. It is independent of the
finite difference argument.
