# Weighted curve evaluations

The matrices in `scripts/certify_curves.py` are for unassisted stabilizers.
The parameter claims below concern existence. No claim of priority is made.

## A reusable sufficient condition

Let 2 ≤ d ≤ n. Take n columns hᵢ in F₁₆ʳ, spanning the space, such that every d−1 are
independent. Find a vector of nonzero noncubes cᵢ satisfying

    Σᵢ cᵢ hᵢ (hᵢ²)ᵀ = 0

where the square is componentwise. Then a pure binary-additive
[[n,n−2r,≥d]]₄ exists. One may solve the linear equations on a larger
pool and discard zero multipliers before testing the rank conditions.

Indeed, identify the binary row labels with F₁₆ʳ by the trace pairing.
At site i evaluate a label a as aᵀhᵢ. Use the local alternating form

    Bᵢ(x,y) = Tr(cᵢ(xy² + x²y)).

The noncube condition gives nondegeneracy by the radical argument in
[frobenius.md](frobenius.md). The moment equation gives zero total
pairing for every pair of labels. Spanning gives binary dimension 4r.
Every d−1 sites give surjective evaluation, so no nonzero Pauli error
on those sites commutes with all rows. A symplectic basis identifies each
site with a ququart. This argument requires only prime-field linearity.

## Evaluation pools

In the polynomial basis modulo X⁴+X+1 the first two pools are

* y²+y = x³+8 with 24 affine points,
* y²+xy = x³+6 with 23 affine points for the length-23 distance-seven seed.

Append infinity. Use the functions of indices j = 0,2,3,…,d, taking
x^(j/2) for even j and y x^((j−3)/2) for odd j. At infinity use the
coefficient of index d. Varying the support of the multipliers gives
[[n,n−10,≥5]]₄ and [[n,n−12,≥6]]₄ throughout 20 ≤ n ≤ 25, and
[[21,7,≥7]]₄ and [[23,9,≥7]]₄.

The third pool is y²+y = x⁵ with 32 affine points and infinity.
Use indices 0,2,4,5,…,m and replace 3 by 5 in the odd formula.
Start with m = d+2. For d = 8 and for d = 7 at lengths above 25,
decrease m by one and add (y+1)/x. Its coordinate at (0,1) is zero
by (y+1)y = x⁵. At (0,0) retain only the added coordinate, set to 1.
At infinity retain only the coordinate of index m, set to 1.
This gives r = d+1. The additional function allows support sizes
26 through 29 at distance seven in a single pool. The resulting seeds
include [[n,n−16,≥7]]₄ for 25 ≤ n ≤ 30 and [[30,12,≥8]]₄.

## Ternary quadrics

In F₉ = F₃[i] with i² = −1 use (1,x,y,x²+(1+i)y²).
The norm of 1+i is −1, so it is a nonsquare. The quadratic part has
no nontrivial zero as −1 is square. A line through two distinct affine
points therefore meets the graph at most twice, by restriction to a
quadratic with nonzero leading coefficient. Thus every triple of columns
is independent. For the signed supports the Hermitian sum
Σᵢ wᵢ hᵢ (hᵢ³)ᵀ vanishes. Its imaginary component gives isotropy after
multiplying the second ternary coordinate at i by wᵢ. The eight rows
give pure [[n,n−8,≥4]]₃ codes for 20 ≤ n ≤ 30.

## Replay

Run `.venv/bin/python scripts/certify_curves.py` from the repository root.
Each accepted matrix passes the full tableau, trace and exhaustive
support checks. Binary elimination reuses the basis on each common
prefix. The increasing tuples still visit every support on success.
Only the ququart distance-eight tableau case extends the previous
million-support budget, to at most binom(30,7) = 2,035,800.
No algebraic geometry bound is assumed by the checker.

The 73 explicit certificates include four intermediate distance-six
entries later superseded by distance-seven lengthenings in the same
series. The history retains them. The logical supports in
`tests/test_curves.py` also certify the actual distance for each matrix.
For support S, binary or ternary row rank R and local prime-field width
w, the supported normalizer has dimension w|S|−rank(H_S), while the
supported stabilizer has dimension R−rank(H_complement). A strict
inequality witnesses a logical operator. This upper check applies only
to the displayed code. It gives no universal ceiling.
