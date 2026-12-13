# Additive quantum MDS codes from Frobenius pairings

We use the unassisted additive stabilizer convention. The following construction
gives an infinite family and explicit binary-additive examples on ququarts.
The registry certifies each concrete matrix independently of the construction
argument. No priority claim is made.

## Two evaluation lengths

Let q = pᵐ with p prime, Q = q², and s = (Q−1)/(p+1).
There are pure additive quantum MDS codes

* [[Q, Q−2t, t+1]] over q for every 1 ≤ t ≤ s,
* [[Q+1, Q+1−2(s+1), s+2]] over q.

Here and below the stabilizer is linear over the prime field. For q=4
the last code is [[17,5,7]], and the first family includes [[16,6,6]]
and [[16,8,5]].

Choose a nonzero c in F_Q which is not a (p+1)st power. Such elements
exist since p+1 divides Q−1. Write Tr for the absolute trace. Give the
symbol space F_Q the alternating F_p-bilinear form

    B(x,y) = Tr(c(x yᵖ − xᵖ y)).

It is nondegenerate. In its radical, the coefficient of y under the trace
is zero by nondegeneracy of the trace pairing. Thus
(cx)^(Q/p) = c xᵖ. Taking pth powers gives cx = cᵖ x^(p²).
For x nonzero, c x^(p+1) would be in F_p*. Every element of F_p*
is a (p+1)st power in F_Q*, since (Q−1)/(p−1) is divisible by p+1.
This contradicts the choice of c. By a symplectic basis change this local
space is the ordinary trace-symplectic Pauli space F_q² over F_p.

Evaluate polynomials of degree at most t−1 over F_Q at all Q elements.
In the second case take t = s+1 and append the coefficient of degree s
as the evaluation at infinity. For two such polynomials f and g, the
polynomial f gᵖ − fᵖ g has degree at most (p+1)(t−1). The sum over F_Q
of any monomial of degree below Q−1 vanishes, including the constant
monomial. At degree Q−1 the sum is −1, by cyclicity of the nonzero field
elements. In the extended case the contribution at infinity cancels
exactly the negative leading coefficient. The evaluation space is
therefore isotropic under the sum of the local forms.

Evaluation at any t sites is bijective onto F_Qᵗ by interpolation. If
infinity is used, fixing the top coefficient leaves a polynomial of degree
at most t−2 to interpolate on the finite sites. The stabilizer has size
Qᵗ = q^(2t) and hence encodes n−2t qudits. No nonzero Pauli label
supported on at most t sites can commute with the entire stabilizer,
since the local pairing is nondegenerate and the projection is onto.
This proves purity and distance at least t+1. Singleton gives equality.

## Finite ququart matrices

Run `.venv/bin/python scripts/certify_frobenius.py` from the repository
root. It emits the following nine MDS cases, additional subcodes, two
families of longer codes and the [ternary ceilings](ternary_spread.md).

| Distance | (n,k) with n−k = 2(d−1) |
| --- | --- |
| 4 | (13,7), (15,9), (17,11) |
| 5 | (12,4), (13,5), (15,7), (16,8) |
| 6 | (16,6) |
| 7 | (17,5) |

Write F₁₆ in the basis of powers of X modulo X⁴+X+1, with constant
coefficient in the lowest bit. A projective column h of length t gives
the four binary syndrome columns h, Xh, X²h, X³h in dimension 4t.
Take h=(1,x,…,x^(t−1)) on the first n field elements in integer order,
using the last unit vector for position 17. At (15,9) use the first
14 finite points and the nucleus (0,1,0) instead. Two different finite
arguments have different squares, so any triple involving the nucleus
is independent. For the other cases independence follows from the
Vandermonde determinant, also with infinity by expansion.

For each site choose a nonsingular binary alternating 4 by 4 matrix M.
Write H for its binary column block. Commutation requires

    Σ H M Hᵀ = 0.

This equation is linear in the six upper-triangular entries per site.
A mask in `FORMS` packs these entries in order 01,02,03,12,13,23.
Its Pfaffian is m₀₁m₂₃ + m₀₂m₁₃ + m₀₃m₁₂. To search, one can take
a binary nullspace basis of the displayed equation and select combinations
with Pfaffian one at every site. Each mask is a witness, so replay
requires no random search. In the constant cases mask 14 gives the
Frobenius pairing with c=6 in the trace-dual basis (9,4,2,1). Indeed
the coordinates of a binary functional applied to (h,Xh,X²h,X³h)
are the dual-basis coordinates of its field evaluation. Here 6⁵ = 7,
so 6 is a noncube.

The script splits M as a∧b + c'∧e using binary vectors of length four.
It takes Ha and Hc' as X components in the basis (1,ω) of F₄, and
Hb and He as Z components in the trace-dual basis (1+ω,1), where
ω²=ω+1. The [rank checker](cut_rank.md) checks generator rank,
trace commutation and every support of d−1 sites from the resulting
matrix. These witnesses use the additive family. In particular no
F₄-linearity assumption enters the proof.

To construct subcodes the script adds a pair of independent commuting
binary rows per unit decrease of k. At each step it finds a vector
orthogonal to all current rows and outside their span by binary
elimination. Such a choice exists while the isotropic subspace has
dimension less than half the ambient dimension. Enlarging the stabilizer
shrinks its orthogonal space, preserving the exclusion of low weights.

## Sharing a two-dimensional space between two cubic blocks

Use two of the distance-five blocks of lengths 12, 13 or 15. In each
F₁₆⁴, let U be spanned by the omitted columns at 15 and infinity.
The projection of columns onto the quotient by U is

    (1,x,x²,x³) ↦ (x+15, x²+15²),

where integers denote the specified field encodings. Keep separate
quotient coordinates and identify the two copies of U, using the first
and last coordinates as coordinates on U. This places both blocks
in F₁₆⁶. Each embedding is injective. Each block separately contributes
zero to the commutation equation, since applying a binary matrix A to
all its columns replaces its sum by A times that sum times Aᵀ.

The two embedded spaces meet exactly in U. A nontrivial mixed dependence
on at most four columns must represent a nonzero vector of U in each
block. At least one side has at most two columns, impossible since these
and the two omitted points are independent. Each side spans its four-space
so the union spans the six-space. Thus these are [[a+b,a+b−12,≥5]]₄ codes.
The script uses (a,b) equal to (12,12), (12,13), (13,13), (12,15),
(13,15) and (15,15).

## Two conics for distance four

For 21 ≤ n ≤ 30 use two planes in F₁₆⁴ with points (1,x,x²,j) for
j=0 or 1. The two conics share the infinity point (0,0,1,0). A triple
in one plane is independent and a finite point of the other plane lies
outside it. Both planes are spanned. A weight string in `linear_seeds`
lists the elements of F₄ using (0,1,6,7) in F₁₆. Zero discards a point.
For each string the weighted sum of h times its conjugate transpose
(fourth-power conjugation) vanishes. This can be checked by substitution
or by replaying the resulting trace tableau. The last weight is one.
For even n the two infinity terms cancel. For odd n scale the second
string by 6 and include the shared point once with weight 1+6.

For each field row and its X multiple, split each entry in the F₄-basis
(1,X) of F₁₆. Multiply its second component by the site weight. This
gives ordinary F₄ symplectic rows, since the determinant of two coordinate
pairs is proportional to u v⁴ + u⁴ v by a fixed nonzero scalar. Each
matrix is checked as an F₄-linear construction. These give [[n,n−8,4]]₄.
