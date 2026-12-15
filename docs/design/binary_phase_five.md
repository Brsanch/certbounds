# Excluding a unique short word of weight five

Suppose a rank-14 binary isotropic space S on 21 sites has a unique nonzero normalizer word below weight six, a stabilizer h of weight five. We finish the [singleton proof](binary_singleton_phase.md) by excluding all ten shortened cases.

## Reduction to a five-dimensional shortening

At each site use the two Pauli bits (x,z) and their standard symplectic product. Weight counts nonzero sites. Change symbols locally so that h is Z on five internal sites and zero on sixteen exterior sites. Write H for the perpendicular of the internal all-Z word in the ten internal bits. The projection of S onto those bits is H, since its perpendicular consists of normalizer words supported internally, precisely 0 and h. Let K consist of the exterior parts of checks vanishing internally. Thus K has dimension five. The full exterior projection U of S has dimension 13 since its kernel is spanned by h. The exterior dual U⊥ has minimum weight at least six by extending its words by zeros. Also K is orthogonal to U.

The quotient Q = U/K is identified with H modulo h. Its 256 elements correspond to internal x of even weight and z modulo complementation. Write c = wt(x), and b for the smaller of the number of Z symbols off x and its complement among those 5−c positions. Group the 256 elements by g=(b,c) in the order

    (0,0), (1,0), (2,0), (0,2), (1,2), (0,4).

Their multiplicities n_g are 1,5,10,40,120,80, given by binom(5,c) binom(5−c,b) 2^c. Each exterior word in one coset corresponds to two checks of S, one having b internal Z symbols and the other 5−c−b.

For an exterior Pauli error e, let u be its syndrome restricted to K. If u=0, its pairing with S factors through H and vanishes on h. Nondegeneracy on H modulo h supplies a unique internal correction (x,z) modulo h, linear in e, making the combined error a normalizer word. For nonzero e it follows that

    wt(e) + c + b ≥ 6.

Every exterior single has nonzero u since b+c≤4. Two singles with the same u must occur at distinct sites, since otherwise their sum would be a single of syndrome zero. Their sum requires c=4. Three cannot share u since two weight-four masks on five bits have sum of weight at most two.

Call a repeated label a double. Color each double by the missing position of its correcting x. Two doubles of one color give, by addition, a nonzero exterior error of weight at most four with correcting x zero. Indeed the two pairs cannot be identical as Pauli words because their single labels differ. Consequently the combined exterior weight is four and the correcting z has folded weight two. Within one color, represent z modulo complementation by its unique even vector. The resulting vectors differ pairwise by weight two. Translate one to zero. The other vectors are pairwise intersecting two-subsets of five positions, at most four, since they either share a point or lie in a triangle. Hence there are at most five doubles per color.

All 48 exterior singles cannot be paired. Otherwise for each internal i lift Z_i to a check of S, possible by the internal projection. Pair its exterior part with all singles. Their evaluations sum to zero in the field since each site's three singles sum to zero. Each double contributes one except at its own color, by the defining normalizer correction. Hence 24 minus the number of doubles of each color is even. The five colors would then account for at most twenty doubles.

## Ten possible weight functions on K

Identify K and its dual with five-bit vectors in dual bases. Write Y for the set of singleton labels and D for missing nonzero labels. If there are m doubles then |Y|=48−2m≤14, since m≥48−31. The indicator of Y is orthogonal modulo two to every polynomial of degree at most two. Its constant and linear moments vanish by the total count and site triples. Its second moments are the sum over sites of the local symplectic pairings of checks of K, zero by isotropy. In fact each site's three single evaluations are two binary linear forms and their sum, whose products at two checks sum to the local pairing.

The sixteen square-free monomials of degree at most two on five bits are independent by multilinear interpolation. Their pairwise products sum to zero over all inputs modulo two since no such product involves all five variables. Hence their span is self-dual, and the indicator of Y is quadratic and zero at zero.

The alternating polar form has rank 0, 2 or 4. A nonzero linear restriction to its radical gives weight sixteen. Otherwise, choosing symplectic pairs and completing products expresses the indicator as the sum P of one product per pair, translated by a vector t, plus a constant. The constant must vanish since the support has size less than sixteen and the signed sum for a single product is positive. Thus P(t)=0. The linear involution v ↦ v+B(v,t)t, for B the polar of P, has the same effect on P as translation by t. The zero function has already been excluded. We can therefore normalize Y as the support of either

    u₁u₂                 of size 8,
    u₁u₂ + u₃u₄          of size 12.

Bits are numbered from the least significant. There are 7−|Y|/2 missing nonzero labels. In the first normalization the eight representatives for D, in decimal, are

    (4,8,12), (4,8,16), (1,4,8), (1,2,4),
    (1,4,5), (1,4,9), (1,2,5), (1,5,9).

In the second they are (16) and (1). The function orbits in `binary_phase_five.py` uses involutions u ↦ u+a(b·u) with b·a=0 preserving Y. Starting from the representatives it closes under these linear transformations and verifies disjoint coverage of every allowed D. The orbit sizes under these moves are 7,28,336,448,56,336,448,112 and 1,18.

For v≠0 in K the weight is

    w(v) = 16 − #{u∈D : u·v=1} − #{u∈Y : u·v=1}/2.

Indeed sixteen ambient labels evaluate to one at v and each nonzero exterior site contributes two. Set w(0)=0. The representatives give nine distinct weight histograms. The only equal pair, (1,4,9) and (1,2,5), has respectively one and zero members in the difference space of Y, namely the space with both low bits zero. Thus those two are inequivalent under every linear map preserving Y. No realization of a listed weight function is assumed.

## Phases and derivative bounds

For each of the 48 exterior singles use its symplectic pairing α as a linear form on U. Integer values of bits are zero or one. Then 2 wt(y) is the sum of α(y). For y∈U and v∈K,

    wt(y+v) = wt(y) + w(v) − Σα α(y) α(v).

The last sum is even since its parity is the symplectic product. Let P_y(v) be half that sum modulo two. This is quadratic on K because for an even integer m one has m/2 ≡ binom(m,2) modulo two. Its polar is

    T(y,v,t) = Σα α(y) α(v) α(t)    modulo two,

by expanding the half-sum at v+t. The polar is alternating on K and linear in y.

Let E be the even-weight subspace of K. Parity is linear on an isotropic space, so E has dimension four or five. For each nonzero k∈E we use

    β(k) = average over y∈U of i^(wt(y+k)−wt(y)) ≤ b_k,
    b_k = 1/4 for w(k)=10,12,14 and 1/2 for w(k)=16.

Here i denotes the imaginary unit. These are the only possible nonzero even weights by the preceding enumeration. The average is unchanged if taken over S, since the two lifts have identical changes in weight. The [derivative lemmas](binary_phase_derivatives.md) prove the bounds at weights twelve, fourteen and sixteen.

For weight ten, use the length-ten obstruction in [the same argument](binary_phase_derivatives.md#weight-ten). The projection of U on the ten active sites has rank at least twelve. Otherwise its symplectic perpendicular in twenty bits has dimension at least nine and minimum weight at least six since it extends by zeros into U⊥. The obstruction rules this out. The exponent sign for β(k) is (−1) to the power w(k)/2 + P_y(k), quadratic in y. Its polar is T(k,y,z). On the twenty active bits this is a nonsingular symmetric bilinear form, the dot product of the two independent evaluations at each site having α(k)=1. Restriction to a projection of rank r has rank at least 2r−20≥4, and pulling back preserves that rank. The absolute signed average of a quadratic of polar rank d is at most 2^(−d/2). Indeed on squaring the average and grouping by difference, every difference outside the radical gives a zero linear character sum. This proves the required bound.

## Linear image of the cosets

Represent alternating forms on K by their ten entries above the diagonal, indexed lexicographically from bit zero. Put sq(v) equal to the ten products of the corresponding pairs of bits. A representative quadratic with polar a is a·sq(v). Changing y by an element k of K adds to the polar of P_y the form

    a_k = Σ_{u∈Y} (u·k) sq(u),

since double labels cancel modulo two. The a_k form a subspace R. Thus q=y+K ↦ polar(P_y) modulo R is a linear map from Q into the space of alternating forms modulo R. Write L for its image. Every point of L occurs on 256/|L| cosets.

The function representatives chooses for each quotient class the least integer in it, using the ten entries as bits. It traverses these representatives in ascending order, adjoining a new basis class whenever outside the current span. When adjoining a basis element it appends translates in the same order as the current list, reducing modulo R. Thus list indices are linear coordinates in the quotient. Its size is 128 or 32 for the two normalizations respectively.

All subspaces of these index spaces are enumerated by spaces. For each subspace H in the coordinate hyperplane, include H itself and every extension by a vector with top bit one, using the least representative of each lower-bit coset modulo H. These are exhaustive by intersecting a subspace with the hyperplane. There are 29,212 and 374 possibilities respectively.

For each q choose y in it whose polar equals the selected representative a, possible by the definition of R. The phase at y+v then has the form

    i^wt(y) i^f(v),    f(v) = w(v)+2(a·sq(v))+2(l·v) modulo four,

for a linear term l, because the quadratic difference has zero polar and zero constant. The verifier tries every l. The sum of phases on the coset has real and imaginary parts F₀,F₁ with absolute values, in some order, A≤B given by the absolute real and imaginary parts of Σ_v i^f(v). The global phase factor only rotates by a multiple of a right angle.

For nonzero k∈E define

    d_k = (1/4) Σ_v i^(f(v+k)−f(v)).

These quantities are real since v and v+k have the same weight parity, also after a shift by y. The verifier checks divisibility by four of the signed sums. Adding 2(l·v) to f simply multiplies each d_k by (−1)^(l·k). For every polar class, phase_options collects all possible tuples (A,B,d), dropping duplicate tuples. The aggregate derivative inequalities read

    Σ_{q∈Q} d_k(q) = 2048 β(k) ≤ 256 c_k,    c_k = 8 b_k.

No integrality of a prospective numerical optimization is used.

## Character inequalities

Use variables N_{a,b,c} counting exterior words y∈U of weight a with internal class (b,c). These are the bins in `binary_phase_five.py`. There is one identity word in (0,0,0) and all other allowed bins satisfy a+b+c≥6 by the singleton hypothesis. Every y contributes two checks of S.

For test errors with exterior weight i, internal Z count j and X/Y count l, write K_i(a) for the coefficient of t^i in (1+3t)^(16−a)(1−t)^a. The corresponding internal character sum for a check with b Z and c X/Y symbols is zero if l>5−c, otherwise

    I(b,c;j,l) = 2^l [t^l](1−t)^b(1+t)^(5−b−c)
                     [t^j](1−t)^c(1+t)^(5−c−l).

Indeed summing X/Y tests on a site with an X/Y check gives zero. On the remaining sites X/Y tests contribute twice the sign determined by Z. Subsequent Z tests have negative sign exactly at the c X/Y positions.

For l even and i+j+l≤5 the following row has dot product zero with N,

    16384 [ (a,b,c)=(i,j,l) ] − K_i(a) ( I(b,c;j,l)+I(5−b−c,c;j,l) ).

Only j≤(5−l)/2 is used. Summing characters over S counts 16384 per normalizer word in the test class. Below weight six the only such representative is the identity, since h has five Z symbols. The row tags begin with B.

For l odd and i+j+l≤8 we use rows tagged C with dot product at most zero,

    − (−1)^(a+b+c) K_i(a) ( I(b,c;j,l)−I(5−b−c,c;j,l) ).

Indeed the weight parity sign is a character on S, and for the two lifts the signs are opposite. Summing the twisted characters counts 16384 per error in the corresponding shadow class, a nonnegative number, before the minus sign. Each row tag ends with the three single digits i,j,l.

## Integer certificates

Each cut in the `five` array of `binary_phase_cuts.json` consists of three lists of coefficients, the first stored by row tag. They specify an integer combination C of character rows, six group offsets z_g, and nonnegative derivative multipliers μ_k in increasing nonzero even k order. The multipliers of rows tagged C are nonnegative. Consequently

    C·N + Σ_k μ_k (Σ_q d_k(q) − 256 c_k) ≤ 0.                     (1)

Here C·N denotes the full combined row evaluated on N. The offsets are unrestricted integers. We bound the left side below as follows.

For each group g and residue r modulo four, take u_{g,r} to be the smallest coefficient of the combined row on nonidentity bins of this group and exterior weight congruent to r. All these lists are nonempty. For the single identity contribution also use u_{(0,0),0} and add back the difference δ between the true identity coefficient and this surrogate.

For a coset of K let m_p be its number of words of exterior parity p, and F_p the signed difference between its numbers of words of weights p and p+2 modulo four. These are the real and imaginary parts described above. Thus the contribution using the surrogate coefficients u in group g is

    (1/2) Σ_{p=0,1} [ m_p (u_p+u_{p+2}) + F_p (u_p−u_{p+2}) ].

The parity on y+K is a translate of parity on K by the overlap formula. When K is even all 32 words have a single parity and A=0. Writing e_p=|u_p−u_{p+2}|, a lower bound for the contribution is

    J_g(A,B) = (1/2) min_p [ 32 (u_p+u_{p+2}) − B e_p ].

When K has mixed parity each m_p=16, and a lower bound is

    J_g(A,B) = (1/2) [ 16 Σ_r u_r − A min(e₀,e₁) − B max(e₀,e₁) ].

This allows either order and both signs of the two absolute values.

Define J(A,B)=min_g (J_g(A,B)−z_g). The known counts of cosets in each group permit adding Σ_g n_g z_g back to the total. For polar index x let

    V_x = δ + Σ_g n_g z_g − 256 Σ_k μ_k c_k
          + 256 min_{(A,B,d) at x} [ J(A,B) + Σ_k μ_k d_k ].

Uniform occurrence of the polar indices in L now bounds (1) below by the mean of the V_x over L. Thus a single cut with strictly positive sum over L excludes that image. The function verify_case starts with all subspaces and removes only those with such a positive sum. Every subspace is removed in every case. This contradicts (1).

The [verifier](../../src/certbounds/binary_phase_five.py) applies 195, 62, 10, 4, 13, 11, 7, 42, 28 and 19 integer cuts in the stated order of cases. They cover 8·29,212 + 2·374 = 234,444 images.
