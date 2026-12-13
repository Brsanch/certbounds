# Polynomial evaluations with a common binary kernel

There are pure additive ququart stabilizers with parameters

    [[n,n−7,4]]₄ for every 16 ≤ n ≤ 32,
    [[30,18,6]]₄.

This gives nine new exact cells in this registry. The distance-four additions
have lengths 21, 23 and 25 through 30. Lengths 31 and 32 lie outside the grid.
The construction varies the symplectic pairing on a fixed quotient. Compare
the variable radicals in [the trace construction](trace32.md).

## Evaluation and commutation

Let K = GF(32) in the polynomial basis modulo u⁵ + u² + 1. Project onto
V = K / GF(2) by dropping the constant bit. Evaluate every polynomial f of
degree less than r at n distinct points and apply this projection. For
n > 2(r−1) the kernel consists of the two constants 0 and 1. Indeed, if
all values lie in GF(2), then f(f+1) has more roots than its degree and
vanishes identically. Thus there are 5r−1 independent binary checks.
Interpolation on any r points surjects onto their r copies of V.

Write Eᵢ for the evaluation map to site i and Bᵢ for a nonsingular alternating
form on V. Commutation requires exactly

    Σ Eᵢᵀ Bᵢ Eᵢ = 0.

Encode the upper triangle of B in order 01, 02, 03, 12, 13, 23 starting at the
low bit. It is nonsingular precisely when its Pfaffian

    b₀ b₅ + b₁ b₄ + b₂ b₃

is one. Decompose B = a ∧ b + c ∧ d into binary functionals. The site
coordinates X = a + ωc and Z = (1+ω)b + d realize B under the binary
trace of the ququart symplectic form, where ω² = ω+1. These invertible
maps preserve the surjections. Thus no nonzero error on at most r sites
commutes with all checks. The dimension in ququarts is n−(5r−1)/2.

## Extending a quadratic construction

Whenever each component of the evaluation of each check is affine over
the binary point space, one can adjoin a disjoint binary affine flat of
dimension at least three with a common nonsingular form. Each entry of
the added commutation matrix is a sum of polynomials of degree at most
two on the flat. Each monomial misses a variable and sums to zero.
The existing rank is preserved. To retain the distance guarantee the
enlarged point set must still have the interpolation property.

For r = 3 this applies because squaring is binary linear. Use integer
encodings with u represented by 2. Take b = 16 + (n mod 8) and use
points 0 through b−1 with the masks in
[the generator](../../scripts/certify_binary_quotients.py).
Append the last n−b points of 0 through 31 with mask 12. These are
zero, one or two disjoint cosets of the space spanned by 1, u and u².
For r = 5 take 0 through 29 and use the fifteen listed forms, one for each
pair {2i, 2i+1}.

[The tests](../../tests/test_trace32.py) check commutation, full rank
and every support of size r for each construction. On the first r+1
sites the dimension of the commuting errors exceeds that of stabilizers
supported there, proving equality of the witness distances. The algebra
of all block-diagonal binary endomorphisms preserving each row space
has dimension one. This excludes GF(4) linearity even after invertible
binary changes at individual sites, since a field action would contribute
at least two independent endomorphisms.

## An obstruction for quartics

For r = 5 every commuting choice of nonsingular forms on a subset of K
has even length. This assertion concerns the specified common kernel.
Extend the forms by zero on omitted points. The map from 32 × 6 binary
entries to the 276 upper triangle entries on the 24 checks has rank 136.
On its 56-dimensional kernel the sum of the 32 Pfaffians is identically
zero. The finite calculation in test_quartic_parity performs binary column
elimination, checking the quadratic on each basis element and on each
pairwise sum. These tests determine all linear and cross terms. Each
retained site contributes one and each omitted site contributes zero,
which proves the claim.

## Separate constructions using a published parent

For comparison, save the [codetables_url for the length-32
parent](https://www.codetables.de/QECC/QECC.php?q=16&n=32&k=25) locally and run

    .venv/bin/python scripts/check_binary_parent.py parent.html

The script pins the matrix by the digest of its entries. It verifies
alternative distance-four lower bounds for lengths 22, 26, 28 and 30
by keeping the first n sites and multiplying Z by a nonzero GF(4)
scalar at each. All scalar choices on the parent that give commuting
rows, allowing zero for deletion, form a 32-dimensional binary space.
The parity of the support vanishes there. The script checks this by
the same basis and pair test, using the quadratic x+y+xy for the
indicator of a nonzero two-bit symbol.

At lengths 21, 23, 25, 27 and 29 the script instead keeps the first n
sites and changes the alternating forms using all four local bits.
These deductions from the parent are separate from the polynomial
certificates in the registry. Neither the parent nor the present table
comparison establishes historical priority for the resulting parameters.
