# All Hermitian punctures at the maximal elliptic length

This extends the construction in [elliptic.md](elliptic.md). We determine
the whole weight space, including its zeros, for each divisor class. The
scope is fixed elliptic evaluations with arbitrary coordinate scalings and
deletions. Other embeddings and general additive codes lie outside it.
The results here do not assert historical priority.

## Statement

Let K = GF(q²), m = q+1 and N = m². Let E/K be an elliptic curve with N
rational points. Write A = E(K) = E[m] and O for its origin. For Q in A
let L be the line bundle of q(O)+(Q). This lists every degree-m class.
Evaluate a basis at every point P of A in rational fiber bases, giving
columns h_P. The Hermitian puncture code consists of the GF(q) vectors c
satisfying

    Σ c(P) h_P (h_P^q)ᵀ = 0.

Its supports are exactly the retained sets on which some nonzero column
scalings give Hermitian self-orthogonality, by surjectivity of the norm.
For the general dimension relation with Hermitian forms see
arXiv:2108.08088, Theorem 9.

* At Q=O the dimension is one. Every nonzero word has weight N.
* For Q of order r>1 the dimension is two. Of the q+1 projective words,
  r have weight N−N/r. Their zero sets are the r cosets of a subgroup of
  A of index r. Each other projective word has weight N.

Each projective word gives q−1 nonzero scalar multiples. The shorter
supports all attain distance m as unassisted stabilizers, except at q=2
where they give pure [[6,0,4]]₂. Full supports have distance m by the
optimality argument in [elliptic.md](elliptic.md).

## Rank by a product of elliptic curves

Work over an algebraic closure for rank computations. Put E′ equal to the
q-power conjugate curve, F:E → E′ and F′:E′ → E the relative q-power
Frobenius maps. Then F′F and FF′ are multiplication by −q by maximality.
Write O′ for the origin of E′ and L′ for the conjugate bundle.

On X = E × E′ define the isogeny

    π(U,V) = (a(U,V), b(U,V)) = (U−F′V, V−FU).

The kernel is Δ = {(P,FP) : P in A}. Indeed b=O′ forces V=FU and then
a=mU. The differential is the identity, hence this is a separable
isogeny of degree N. The evaluations of all sections of the exterior
product M = L ⊠ L′ at Δ are spanned by the rows of the Hermitian product
matrix. This follows by taking the products of basis sections and their
conjugates. The space of sections has dimension m²=N.

For S in A the following effective divisor on X belongs to the class of M.

    D_S = a*((Q+S)) + b*((−FS))

Here each term denotes the pullback of a point divisor. On E × {V} write
V=FZ. The two summands restrict to (Q+S+F′V) and q(Z+S), since F is
purely inseparable of degree q. Their sum has degree m and group sum Q:
F′V=−qZ and mS=O. On {O} × E′ the restrictions are q(−F(Q+S))
and (−FS), with group sum FQ. Thus the asserted class follows by the
see-saw principle. Equivalently, after dividing out M the bundle is trivial
on every first-factor fiber, so the direct image along the second projection
is a line bundle whose evaluation is an isomorphism by base change. The
restriction at O makes this line bundle trivial too.

Choose one section s_S with divisor D_S for each S. Translation by Δ
preserves every such divisor. On dividing the sections by s_O one obtains
rational functions transforming by characters of Δ, since the translate of
each function divided by itself has trivial divisor. The characters are
distinct. Otherwise a ratio for two distinct S,T would be invariant and
descend through π, the quotient by Δ. Its divisor downstairs would be

    pr₁*((Q+S)−(Q+T)) + pr₂*((−FS)−(−FT)).

Restriction to a general first-factor fiber would make the difference of
two distinct points principal on E, which is impossible. Thus the N
sections are independent by character independence, and form a basis.

A section s_S vanishes on all of Δ exactly when S=−Q or S=O. All other
sections are nowhere zero there. Divide the evaluations of the surviving
sections by any one surviving evaluation, point by point. The resulting
vectors are nonzero multiples of distinct characters on Δ, hence are still
independent. The product rank is therefore N−1 at O and N−2 elsewhere.
This rank is unchanged over K. The kernel over K is invariant under
q-power conjugation because conjugation permutes the matrix rows.
Its reduced row echelon basis is fixed by conjugation, giving the same
dimension over GF(q) for the puncture code.

## Supports and exact distances

Use the full-support relation w on sections of the m-th tensor power of
L from [elliptic.md](elliptic.md). The projective weight lines of w are
the values of the character χ_Q on A in K*/GF(q)*. It has order r and
χ_Q(Q)=1. For clarity these two facts can be read off from the division
functions there, without a choice of pairing convention.

Indeed the character for Q is identified, up to inversion, with the
translation character of a function g having divisor [m]*((Q)−(O)).
The character map is injective by descent through [m] as shown there.
It is a homomorphism because (Q)+(T)−(Q+T)−(O) is principal, and the
pullback of its generating function is invariant under A. To see that Q
itself is in the kernel, pass to E/⟨Q⟩. Both fibers in the divisor of g
are unions of cosets of ⟨Q⟩. Downstairs their group sums differ by the
image of (N/r)R for mR=Q. This equals the image of (m/r)Q, hence is zero.
The difference divisor downstairs is principal, so g is pulled back up to
a constant. This proves the claim.

For Q nonzero the entries of w span K over GF(q). Applying all
GF(q)-linear functionals K → GF(q) to them therefore gives a space
of dimension two. These words satisfy the moment equations by conjugate
transpose and the trace formula. By the rank just proved they exhaust
the puncture code. A nonzero functional kills precisely one projective
line. The fibers of χ_Q give the claimed partition. For Q=O the
normalized relation is already over GF(q).

For a short support, a set of m distinct columns is dependent exactly when
the corresponding points sum to Q, by the degree-zero divisor criterion.
Translate to arrange that the deleted coset is the kernel. This leaves
all m-point sums unchanged. Choose coordinates on A = (Z/m)² in which the
kernel is x=0 modulo r. Such coordinates follow by taking the Smith normal
form of the preimage of the kernel in the integer lattice, since the
quotient is cyclic of order r. Write Q=(u,v), where u=0 modulo r.

For m≥4 and u nonzero choose m−1 distinct points at x=1 and one at
x=1+u. The last y-value can realize any desired sum. For u=0 take m−2
distinct points at x=1 and two more at x=1+c and x=1−c. Use c=r if
r<m, and c=2 if r=m. Both new x-values are retained and differ from 1.
Choose the last two y-values with the required sum, distinct if the two
x-values coincide. At most two of the m choices give equality. This
constructs m distinct retained points summing to Q.

At m=3 the retained set is two cosets of size three. A triple with first
coordinate sum zero must be one whole coset, whose sum is O rather than Q.
The self-dual length-six check code thus has distance four by Singleton.
For m≥4 all shorter lengths satisfy n≥2m. When n=2m the code is
self-dual and the minimum nonidentity stabilizer weight is m. Otherwise
the dependent set gives a dual word outside the check code, whose own
minimum weight is at least n−m>m. Independence on m−1 sites follows from
Riemann–Roch as in the construction.

## Replay

Run `.venv/bin/python scripts/check_elliptic_punctures.py`. This eliminates
the full Hermitian product matrices for all 231 divisor classes on the six
curves at q=2,3,4,5,7,8. It computes point orders by addition, checks each
projective weight and the partition of the deleted sites, and checks every
retained triple in the six-site case. The universal rank and distance
claims use the proofs above.

## Scope and antecedents

The translated-section method has a general antecedent in
arXiv:1512.09296, Lemma 2.1, Definition 2.2, the proof of Proposition 2.3
and Remark 2.4. In that setting take the product polarization on E×E′,
n=m and the two isogenies (U±F′V,V±FU) with matching signs. Their
composites are [m]. The kernels are graphs of ±F on E[m], isotropic
since the pairing multiplier of F is q≡−1 modulo m. For either graph
of T, a complementary isotropic graph is that of TJ, with J the matrix
with rows (0,−1) and (1,1) on a torsion basis. Both J and I−J have
determinant one. The theta divisor given by the two point fibers Q
and O′ meets the graph of −F in one or two points, respectively at
Q=O or Q≠O. The cited argument thus gives the corresponding rank upper
bounds. Independence of the surviving characters above gives equality.
This comparison concerns the method and finite rank. The subfield
support calculation is a separate step.

See [positive defect](elliptic_defect.md) for the analogous question
on every nonmaximal elliptic curve and for the other degrees at maximal
length.
