# Hermitian punctures away from maximal elliptic length

Let E be an elliptic curve over K = GF(q²), with origin O. Put

    m = q+1,    R = E(K),    N = |R|,    δ = m²−N.

Use every rational point and allow independent choices of rational fiber
bases. For a rational line bundle L, let h(P) be the column evaluating
a basis of sections. The puncture code consists of the GF(q) weights w
satisfying

    Σ w(P) h(P) (h(P)^q)ᵀ = 0.

A nonzero weight permits Hermitian self-orthogonality on its support
after coordinate scaling, since the norm onto GF(q)* is surjective.
The dimension is N minus the rank of the products over K. Indeed the
kernel is conjugation-stable by transposition, so its reduced echelon
basis descends to GF(q).

## The criterion at degree m

For δ=0 see [the maximal case](elliptic_punctures.md). Suppose δ>0.
Parametrize all degree-m classes by Q in R using L = O_E(q(O)+(Q)).

* In ordinary characteristic two the puncture code is zero for every Q.
* In all other cases a nonzero puncture exists for some Q **if and only
  if |R[m]| = δ**.
* When equality holds, exactly N/δ classes work. They are one coset of mR,
  identified explicitly below. Each has a one-dimensional puncture code.
  The supports are translates of each other and unions of R[m]-cosets.
  In odd characteristic a point P with mP=Q is always a zero of the word.

Thus a point count and a torsion count decide whether it is worth looking
for weights on the curve at all. The theorem concerns complete evaluation
spaces. It does not classify arbitrary subspaces or additive encodings.
No historical priority is asserted.

## Two graphs

Work over an algebraic closure. Write E′ for the conjugate curve,
F from E to E′ and F′ from E′ to E for relative q-power Frobenius,
π=F′F, and hats for dual isogenies. Put

    S = F′ + F̂,    T = Ŝ = F + (F′)̂.

Then ST=[δ] and F′T=π+[q]. Indeed π+π̂ is multiplication by the trace
q²+1−N. In particular S and T have degree δ. On X=E×E′ use the maps

    a=x−F′y,    b=y−Fx,    c=x+F̂y,    d=y+(F′)̂x.

Let A, B, C, D be the fibers a=O, b=O′, c=Q, d=FQ respectively.
A and B intersect transversally along Δ, the graph of F on R, since
the differentials of a,b are dx,dy. The products in the rank problem
are evaluations of all sections of M=L ⊠ L′ on Δ, by the tensor product
description of global sections and the choice of conjugate bases.

On each horizontal fiber M(−B) has degree one and point sum Q−F̂y,
as does O(C). Here the pullback of a point by F is concentrated at its
single preimage with multiplicity q. The quotient is pulled back from
the second factor by see-saw. On x=O the two restrictions have group
sums FQ and FQ+τ, where τ is the group sum of the kernel divisor of F̂.
This follows by translating the kernel by any preimage of Q. In the
supersingular case this divisor is concentrated at the origin. Otherwise
the kernel is cyclic étale of order q and τ is nonzero exactly in
characteristic two.

When τ is nonzero, M(−B) in coordinates (c,y) is an exterior product
with a nontrivial degree-zero bundle on the second curve. All cohomology
vanishes. Sections of M therefore surject onto B, then onto Δ because
the residual degree on B is m²−N>0. This proves the first case.

Henceforth τ=0. Applying also the conjugate computation gives

    M ≅ O(B+C) ≅ O(A+D),    H = M(−A−B) ≅ O(C−A) ≅ O(D−B).

On a general horizontal fiber H has degree zero and sum Q−Sy, which
is nonzero generically. Neither H nor its inverse has a nonzero section.
So h²(H)=0 by duality. Also χ(H)=−δ. Indeed χ(M)=m², subtracting B
removes m² by the degree on B, then subtracting A removes δ since c on
A is S. Thus h¹(H)=δ.

## Why the torsion count is necessary

The complete intersection sequence is

    0 → H → O(C) ⊕ O(D) → I_Δ M → 0.

Each middle summand has h¹=1 in product coordinates. M has no higher
cohomology. The evaluation corank is therefore the cokernel dimension of

    (f,g) from H¹(H) to H¹(O(C)) ⊕ H¹(O(D)).

The components multiply by the sections cutting out A and B, up to sign.
Both are onto, since the quotient bundles on A and B have degree δ>0.
Consequently the corank is one when the two functionals are proportional
and zero otherwise.

Consider the finite subgroup schemes G₁=ker(a,c) and G₂=ker(b,d). Both
have order δ, parametrized by ker S on A and ker T on B. The descriptions
of H by C−A and D−B give lifts of translations to H for G₁ and G₂
respectively. These actions preserve f and g respectively. For example,
in coordinates (c,y), G₁ translates only y, acting trivially on H¹(O(C))
by invariance of a regular differential and duality. This holds after base
change, including infinitesimal translations.

If f and g are proportional, the two lifts commute and agree on the
intersection. Indeed two lifts of the same translation differ by a scalar,
since global functions on X after any base change come from the base.
A scalar fixing the common surjective functional must equal one. Apply
this both to the commutator and to translations in the intersection.
Hence the product action factors through the sum G₁+G₂, by faithfully
flat descent along the addition map to its image.

Now H descends to the quotient abelian surface by G₁+G₂. The Euler
characteristic of a line bundle on an abelian surface is half its
self-intersection by Riemann–Roch. Pullback therefore multiplies it by
the degree of the quotient map. It follows that |G₁+G₂| divides δ.
As each group has order δ, they coincide. This argument includes
inseparable kernels.

Their intersection is contained in the reduced scheme Δ. There y=Fx,
c=mx and d=Tx with F′Tx=mx. Since F′ is injective on geometric points,
the intersection is precisely the graph on R[m]. Thus equality of
the two groups is equivalent to |R[m]|=δ. In this case the common
group G is étale of order prime to the characteristic.

## The exceptional coset

Assume |R[m]|=δ. Proportionality is now equivalent to agreement of the
two lifts. For sufficiency the quotient by G via (a,c) is E×E, with H
descending under the first lift to the product of the line bundles of
−(O) and (Q). Its first cohomology has dimension one by Künneth.
Averaging over G identifies this with the invariants upstairs, and
the invariant functionals also form a line.

The ratio of the lifts is, up to inversion, the character by which G
translates a rational function with divisor A+D−B−C. Cancel its generic
pole on B using the pullback by b of a uniformizer at O′. This preserves
the character. Restricting to B gives a nonzero function on E with divisor

    Σ_{P in R} (P) + T*((FQ)) − [m]*((Q)).                         (1)

Since ker T=R[m], factor [m]=UT and put α=U−F′. Then αT=1−π. Both U
and α are separable, of degrees m²/δ and N/δ. The divisor in (1) is
pulled back by T from

    Σ_{Z in ker α} (Z) + (FQ) − U*((Q)).

The character is trivial exactly when this last divisor is principal.
Indeed an invariant function descends, and conversely pulling back a
function with that divisor gives the required function up to a scalar.
Writing σ for the sum of a kernel, the group-sum criterion becomes

    (F−Û)Q = σ(U)−σ(α).                                          (2)

The right hand side lies in ker S by (1) at Q=O, since pullback of
degree-zero classes by T is S. Further, S(F−Û)=π−1, so F−Û is separable
of degree N/δ and takes R onto ker S. Its kernel there contains mR
since SÛ=[m] and ÛS=[m]. The orders agree, proving the coset claim.
Translation by P in R carries the class Q to Q+mP and transports the
support, since the relation is unique up to a scalar. In particular R[m]
preserves that support.

## Detecting zeros by a trace on E

On B, identify M with [m]*O_E((Q)) using the normal trivialization from
b. The image of global sections is the trace kernel for [m]. Indeed
(b,c) is an isogeny of degree m², with kernel the graph on E[m]. The
invariant sections of M descend to sections of the exterior product of
the two point bundles downstairs, all vanishing on b=O′. Averaging
commutes with restriction to B, so the image has zero trace. This is
equality because h⁰(M(−B))=1, both spaces before restriction have
dimension m², and trace onto the one-dimensional target is surjective.

Evaluation on R from the full space on B is onto by positive residual
degree. For an exceptional class the trace factors through this evaluation,
since the image of its kernel has codimension one. The relation vanishes
at P exactly when a section interpolating a nonzero value at P and zero
elsewhere on R has zero trace.

In odd characteristic suppose mP=Q. Reflection about P on E covers
reflection about Q under [m] and preserves R. Downstairs the canonical
section of the point divisor (Q) is fixed, whereas the action on the
fiber there is −1 by the derivative at Q. The interpolated delta at P
therefore changes sign under reflection. Its trace is fixed and changes
sign, so is zero.

## Other degrees

For **any** E as above, let the degree be e>0. If e<m and me<N,
the rank is e². Indeed restriction to B is injective. The kernel bundle
on X restricts horizontally with degree e−q, negative for e<q and
generically nontrivial of degree zero for e=q by the varying term −F̂y.
Evaluation on B is injective by the degree me.

For e>m the rank is N. Write the bundle as a degree-m bundle times the
bundle of (e−m)(O). Then the kernel bundle for restriction to B is the
product of O(C) with an exterior product of positive-degree bundles,
including the possible degree-zero twist computed above. That exterior
product has vanishing higher cohomology. Adding C preserves this by
the restriction sequence since its restriction to C has positive
degree and C has trivial normal bundle. Restriction to B and evaluation
on R are consequently onto. Together with the maximal result these
formulas cover every positive degree on maximal curves. For positive
defect they leave open the range e<m with me≥N.

## Replay

Run `.venv/bin/python scripts/check_elliptic_defect.py`. The script
eliminates the product matrices directly. At q=5, for example, the
33-point model gives eleven classes of support 24, while the 34-point
model gives seventeen of support 32. It checks translation of every
successful support on the odd models, including the reflection zeros.
These are examples of the theorem and do not establish new registry bounds.

## Counting all the curves before searching

We can remove the curve from the existence test. Continue to assume
δ>0. If q is even, **no curve works**. The ordinary case was proved
above. In the supersingular case there is no geometric point of order
two, so N is odd. Then δ is even and |R[m]| is odd.

For odd q the possible defects are **exactly the divisors δ of m² with
0<δ<4q**. For such a defect put

    a = δ/gcd(δ,m),     D = δ(δ−4q).

A curve with that defect works precisely when all its a-torsion is
rational. There are H(D/a²) such K-isomorphism classes. Here H is the
unweighted Kronecker class number, summing ordinary class numbers over
the overorders. Each representative gives m²/δ−1 successful rational
divisor classes. This counts classes on a chosen representative, without
quotienting by curve automorphisms or identifying equivalent codes.

Indeed |R[m]|=δ implies δ divides m² by the order of E[m]. The Hasse
bound gives δ≤4q, and 4q cannot divide m². Conversely a divisor in this
range gives ordinary trace t=δ−2q, since the characteristic does not
divide δ. The discriminant is t²−4q²=D. The integer a divides m and a²
divides δ, hence also N. Thus a divides q²−1 and a divides N/a. An
elliptic curve with group Z/a × Z/(N/a) exists by the ordinary case
of arXiv:1003.3000, Lemma 8, applied over K.

To verify the torsion equivalence, at a prime dividing m write u for
its valuation in m and v for its valuation in δ. Write i≤j for the
two exponents of the corresponding primary part of R. When v<2u we
have i+j=v, so min(i,u)+min(j,u)=v exactly when j≤u, equivalently
i≥max(0,v−u). When v=2u we have i+j≥2u and equality of the truncated
sum with v requires and suffices that i≥u. In both cases this is precisely
full rational torsion at the prime power dividing a. This also proves
that the group just constructed works.

For the count, arXiv:1003.3000, Lemma 9 and its proof identify full
rational a-torsion with containment of the order of discriminant D/a²
in the endomorphism ring, under the divisibilities just checked.
The ordinary endomorphism-ring count in the proof of Theorem 1, §4.1,
assigns to each overorder its ordinary class number at this fixed trace.
Their sum is H(D/a²). The convention for H is given just before Lemma 7.

One can also decide whether the exceptional coset contains O from the
two invariant factors s dividing t₀ of R alone. Write i,j,u for the
2-adic valuations of s,t₀,m. The origin **fails** exactly when

    i < u ≤ j    or    i ≤ u < j.

In (2), the kernels of U and α have consecutive orders m²/δ and
m²/δ−1, so at most one has nonzero sum. A finite abelian group has
nonzero sum precisely when it has a unique involution. By factoring
through T the kernels are isomorphic to E[m]/R[m] and mR respectively.
Their two pairs of 2-primary exponents are
(u−min(i,u),u−min(j,u)) by Smith normal form and
(max(i−u,0),max(j−u,0)). This gives the two alternatives.

For a replay, `.venv/bin/python scripts/check_elliptic_counts.py`
compares reduced positive binary quadratic forms, including imprimitive
forms, with a separate enumeration of curves and their rational torsion.
In characteristic above three it uses short Weierstrass equations.
In characteristic three every ordinary model after completing the square
has a nonzero quadratic coefficient. A unique x-translation kills the
linear coefficient, giving y²=x³+A x²+C with A,C nonzero. The remaining
model changes are scalings with weights 2 and 6, or 4 and 6 in the
short models. Supersingular traces cannot pass for odd q because they
are divisible by the characteristic.

| q | Compatible curves | Successful classes summed over the curves |
|---:|---:|---:|
| 3 | 7 | 39 |
| 5 | 16 | 152 |
| 7 | 20 | 332 |
| 9 | 28 | 641 |
