# Length fourteen

This is the first branch of the [rank-thirteen proof](ternary_rank13.md). We first bound the dimension supported on any six sites, then consider a shortest nonzero check. If it is short, it either has a disjoint short partner or it does not. Both cases lead to impossible lifts. Finally we exclude the pure case.

## Six-site lemma

Let S be isotropic of dimension 13 over F₃ on 14 symplectic planes, N=S⊥, and assume every word of N on at most six sites lies in S. Write C[T] for the subspace of C supported inside T. For every six-set A we prove

    t(A) = dim S[A] ≤ 1.

For E the eight-site complement of A write K=S[E] and V=N[E]. The projections of S and N onto A have annihilators N[A] and S[A] respectively. These coincide, so both projections have rank 12−t(A). Thus

    dim K = 1+t(A),     dim V = 3+t(A).

The injection V/K → N/S is an isomorphism of symplectic planes since both sides have dimension two. Write D=V/K and choose a linear section σ from D to V. Every nonzero class L in D has all representatives of weight at least seven, so no σ(L)+k for k in K vanishes on two sites.

## Directions

At a site i where K has rank one, use a local symplectic basis so that

    k_i = (c_i(k),0),     σ(L)_i = (a_i(L),b_i(L)).

Here c_i is a nonzero functional on K, and a_i,b_i are linear forms on D. Group such sites by proportionality of c_i. For sites in different groups the two b forms are linearly independent. Otherwise a common nonzero L in their kernels could be cleared on both sites by adding a suitable k. There are only four projective directions on D.

Orthogonality of K and V gives, whenever all sites of K have rank at most one,

    ∑ c_i ⊗ b_i = 0

over the rank-one sites. Within a group normalize c_i to the same functional by reciprocal scalings of symplectic basis vectors. If b_i are all proportional and nonzero on a group, then the group has at most three sites. Indeed take a nonzero L in their common kernel. The a_i(L) must be distinct, since equal values could be cancelled together by adding k.

## Consequences of a large maximum

Suppose m=max t(A) ≥ 2 and choose A attaining it. For any pair P of E put B=E∖P. Projection of K to P has rank 1+m−t(B), which is at most two since S[A]⊆S[Bᶜ] gives m≤1+t(B). It is at least one by maximality. Since dim K≥3, no site can have rank two. Otherwise that site and some additional site would have rank at least three. Consequently the nonzero sites of K fall into at least three and at most four groups by the direction argument.

There is a pair P of rank one, since eight sites with at most four groups must contain a repeated group or a zero site. Then t(B)=m. Applying the same conclusion to B shows that S[Bᶜ], and hence S[A], has rank at most one at every site.

Now choose x,y from two different groups of E. The pair has rank two in K, so B=E∖{x,y} has t(B)=m−1. Hence S[Bᶜ]=S[A]. Use the direction argument on Bᶜ=A∪{x,y}, with K'=S[A], V'=N[Bᶜ], D'=V'/K'. At x,y the space V' is confined to the respective lines of K by orthogonality to K and independence of the two c forms on K. The scalar projections on D' along these lines are independent because they cannot vanish together on a nonzero class. For any rank-one site i of S[A], its b_i direction must avoid both these directions. Otherwise a nonzero L vanishes at x or y and can also be cleared at i by adding a member of S[A]. Thus only two directions remain. S[A] has at least m groups, so m=2 and S[A] has exactly two groups. Each uses just one b direction and has size at most three. Their c forms are independent, so the tensor identity gives ∑ b_i=0 separately on each group. Thus each group has size two or three and is precisely the support of one check. This holds for every maximizing six-set.

## Counting the groups

Return to K on E. It has dimension three. With three groups their c forms are independent, so each group has at least two sites by the tensor identity. With four groups all b forms within a group have the same direction. The tensor identity again forces their sum to vanish in each group. Indeed each component of the four sums is a multiple of the unique dependence among the four c forms. If any sum were nonzero then all nonzero sums would have the same direction, occurring in at least two groups. This contradicts independence of directions between groups.

Four groups therefore have size two each. Choose three groups on which the unique dependence has three nonzero coefficients, possible since the four c forms are pairwise nonproportional. Their union is a six-set supporting a dimension-two subspace of K obtained by zeroing the fourth group. The three remaining functionals on that subspace remain pairwise nonproportional since their only relation uses all three. This contradicts the two-group description of maximizing sets.

With three groups, each alone supports a check by independence. Each pair fits into six sites since the remaining group has size at least two. The description of maximizing sets therefore bounds each size by three. We now have five disjoint check groups, two on A and three on E, of size two or three. There cannot be three groups of size two, since their union would have t≥3. Thus at least two have size three.

## Contradiction

Take the union of two size-three groups as the maximizing A and again choose x,y in distinct groups of its complement as above. In V' on Bᶜ=A∪{x,y}, each of the two groups on A has normalized c values, a common nonzero b direction, and ∑ b_i=0. Its three b forms must therefore be equal. Take nonzero L in their kernel. The three distinct a_i(L) sum to zero, so ∑ a_i is proportional to the common b. The contribution of the group to the symplectic form of the section σ is ∑ a_i ∧ b_i = 0. Both groups give zero and the sites x,y have rank at most one, so the form on D' would vanish. This contradicts its nondegeneracy and proves the claim.

## A shortest short word with no disjoint short partner

Let h be a globally shortest nonzero check of weight w≤6. Suppose no nonzero short word has support disjoint from h. Choose any six sites A containing its support. Write E for the other eight sites, K=S[E] and V=N[E], where S is the stabilizer, N=S⊥. Short words of N are in S and no nonzero such word is supported on E. Thus V has minimum seven or more. If t is the dimension of S[A]=N[A], then K has dimension 1+t and V has dimension 3+t by projection. Any two sites give an injective projection of V. Therefore t=1 and V has dimension four. On V the pairing has radical K since V/K embeds into N/S with equal dimension two.

The common projection of S and N to A is H, the perpendicular of h on A. Completing u in H to a word of S gives an exterior value f(u) in V⊥/K. This is well-defined, linear and reverses the symplectic pairing by isotropy. Its kernel is the span of h, since an exterior value in K can be completely cleared. For an exterior class q with representative r in V⊥ put

    U(q) = min wt(r+k) for k in K,
    D(q) = min wt(r+v) for v in V outside K.

For nonzero u of weight j, U(f(u))≥w−j by minimality. Also D(f(u))≥7−j because adding a member of V outside K gives a logical word. In particular a single local error at any site in A outside h has U≥6 as well as D≥6, since a short completion would be disjoint from h. Each such site thus gives a nondegenerate two-dimensional plane of classes with U,D≥6 on its four projective points. Distinct such sites give orthogonal, hence distinct, planes.

The [eight-site coverage argument](ternary_rank13_long.md#finite-lemma) shows why the three MDS representatives from [eight.py](../../src/certbounds/rank13/eight.py) cover V up to permutation and local basis changes. Restore the choices of symplectic orientation by multiplying each second column by ±1, fixing the first positive since simultaneous negation preserves all tests. Keep only the 112 choices with radical of dimension two. For each, [exterior.py](../../src/certbounds/rank13/exterior.py) constructs a basis of K followed by two representatives generating V/K and a basis of V⊥ modulo K, the latter by clearing the two pivot coordinates of K. The program [single.cpp](../../src/certbounds/rank13/single.cpp) enumerates all 59,049 quotient classes and computes U,D from the nine and 72 respective shifts directly.

For every orientation there is at most one nondegenerate plane with U,D≥6 on all its nonzero points. The loop counts unordered pairs of distinct projective points spanning such a plane. Each plane contributes exactly six pairs, and zero or six are found. This rules out w≤4.

For w=5,6 choose one nonzero multiple of the local h component on each site of its support. Their images are projectively distinct by the kernel description, mutually orthogonal, with U≥w−1 and D≥6. Both sums and differences across two sites have D≥5. For w=5 the same pairing and sum tests apply between any such image and all points of the extra plane. The replay checks these necessary clique conditions. No orientation has a six-clique for w=6, or a five-clique compatible with an extra plane for w=5. This excludes every case.

## A shortest short word with a disjoint short partner

Let S be an isotropic ternary space on fourteen pairs of dimension thirteen, N=S⊥, and suppose that all words of N of weight at most six are in S. Suppose a globally shortest nonzero word h of S has weight w≤6 and some nonzero word of S of weight at most six has support disjoint from h. Choose a six-set A containing the support of h while avoiding that other support. Put E=Aᶜ, K=S[E], V=N[E]. The six-site lemma gives S[A]=N[A]=span(h), dim K=2, dim V=4. The radical of V is K and the pairing on D=V/K is nondegenerate. Every nonzero class of D has all representatives of weight at least seven.

Write r for the minimum nonzero weight of K. We have w≤r≤6 and w+r≥7, since two independent checks cannot fit inside six sites. Every pair of sites of E has rank one or two in K, as the shortening of K there has dimension at most one. The projection of V to that pair has precisely two more dimensions, because only elements of K can vanish on both sites.

## Local descriptions

Choose independent coordinates k∈F₃² on K and L∈F₃² on D with a fixed linear section. Each site is a linear map of (k,L) to the ternary symplectic plane. We first enumerate these maps up to invertible output basis changes. At the end restore the orientation by a determinant factor of ±1 for each site.

Let t be the number of sites where K has rank two and z the number with K of rank zero. Then t≤r≤6, z≤1. Also t≠1 by isotropy of K. The local maps have the following forms.

* A rank-two site maps to k+fL for a 2×2 matrix f. The differences between distinct such matrices are invertible, by the pair projection formula.
* A rank-one site maps to (ck+aL,bL) for normalized nonzero row forms c,b on F₃² and an arbitrary row form a. The form b is nonzero since some other site together with this one has rank two in K and hence rank four in V. Normalization takes a nonzero row to (1,0), (0,1), (1,1) or (1,2) up to sign. Adding multiples of b to a does not affect the local kernel, so the parameter is precisely α=det(a,b)∈F₃.
* A rank-zero site of K sees just L. The map either has rank two and may be normalized to L, or has rank one and may be written (eL,0) for a projective row e. Rank zero on V is impossible. There is a rank-one site of K since t≤6 and z≤1, and the projection of V to this pair must have rank three.

Sites sharing the same b must share c, since independent c forms require rank four on the pair. Within each b group the α values are distinct. The presence of k+fL forbids α=det(cf,b), since otherwise setting k=−fL and choosing a nonzero L in the kernel of b would clear both sites. A rank-zero site of K with rank one on V requires t=0 by the pair ranks and its e must avoid every b, so the two sites have joint rank three. Finally for some nonzero k to have weight at most six in K, at least 2−z sites must have the same c.

## Generating representatives

The script [orient.py](../../src/certbounds/rank13/orient.py) works with row vectors as functionals, represented by columns of a four-row generator. The routine spreads handles t≥2 by making two matrices 0,I through translation of k by a linear function of L and basis change. It lists the remaining distinct matrices in sorted order with every difference invertible. To reduce repetition it also takes any two current matrices x,y to 0,I by f↦g(f−x)(g(y−x))⁻¹ for invertible g, and deletes normalized tables covered by this equivalence.

The routine layouts uses the rank-one parameters above. For t=0, independent basis change on k can take the sequence of distinct c directions in order of first occurrence to the initial segment of the displayed four directions. Indeed any ordered triple of distinct projective points on a ternary line is a projective frame, with the last point then forced. With t=0, translation of k by ML changes α by det(cM,b). These shifts can be chosen independently for the first two b directions (1,0) and (0,1), as they constrain separate columns of M. Thus a group of size n in either of these directions may use the initial n values 0,…,n−1. In F₃ all subsets of a fixed size are translates.

Each rank-two local map on V has two orientations. The induced alternating form is the wedge of the two generator columns times that sign. The routine oriented meets the first and last four sites by the sums of these signed wedges. The first five independent entries, those pairing K with V, must vanish. The last must be nonzero. Simultaneous sign reversal is immaterial for orthogonality, nondegeneracy and weights, so the first sign is fixed. A rank-one projection on V needs no sign, since symplectic basis change can move a nonzero local image vector to any other.

The script [orbit.py](../../src/certbounds/rank13/orbit.py) reduces repetition further. Candidate changes need only cover some symmetries. We explicitly reject singular matrices in the calculation of row changes. It removes a case only by matching the sorted local wedge tokens up to global sign after an invertible change on the four generator rows preserving K. In functional coordinates the transformation is (a,b)↦(ag,bh+au) for invertible g,h. A nonzero wedge determines the column plane and the determinant of a basis, so matching tokens permits local determinant-one changes of basis. A zero wedge receives a separate token for the projective column direction. Only coverage is needed. For each retained case [orbit.py](../../src/certbounds/rank13/orbit.py) prints the two K rows, two more V rows, then ten representatives of a basis of V⊥/K obtained by imposing zero coordinates at the two pivots of K.

A rank-zero site i of K having rank two on V is in fact impossible. On C=E∖{i} we have dim S[C]=dim N[C]=2. On the complementary seven sites H, annihilator dimensions give dim S[H]=13−14+2=1 and dim N[H]=15−14+2=3. Projection to a site of h must kill a nonzero word of N[H], which has weight at most six and thus lies in S[H]=span(h), an impossibility at that site.

## Restrictions on lifts

Projection of S to A is the perpendicular of h on A. A projected vector u has a well-defined exterior completion f(u) in V⊥/K since lifts are orthogonal to V and their differences lie in K. This linear map has kernel span(h), and reverses the alternating pairing by isotropy. For a class x represented by p define

    U(x) = min wt(p+k) over k in K,
    D(x) = min wt(p+v) over v in V outside K.

For nonzero u on j sites, D(f(u))≥7−j since these completions are logical words. Also U(f(u))≥w−j by minimality of h.

At each occupied site of h take u equal to the local component there alone. When w≥3 their images are projectively distinct since a dependence of two would be in the kernel. They are mutually orthogonal and sum to zero. For w≥2 each must have U≥7−w in addition to U≥w−1. Indeed if a single-site completion used at most 6−w exterior sites, it and h would be independent checks supported on a common six-set. At each of the 6−w unoccupied sites, all local errors map to a nondegenerate plane. Every projective point of such a plane has U≥6−w by the same union argument and U≥w−1 by minimality.

All these single-site points have D≥6, and those from different sites are orthogonal with D≥5 on both sum and difference. Sums of three points from distinct sites with any signs have D≥4. These are necessary conditions only.

## Finite lift test

The C++ program [disjoint.cpp](../../src/certbounds/rank13/disjoint.cpp) enumerates all 3¹⁰ classes of V⊥/K. It tabulates U and D directly using the first nine and remaining 72 vectors of V in basis order. It retains a projective point by the smaller integer representative of the two signs. For each possible w, the routine lines lists planes for unoccupied sites via their two smallest projective points. The two generators must pair nontrivially and the points represented by their sum and difference must also pass the single-site tests.

The routine planes chooses 6−w such planes in increasing order. The routine walk chooses w projective points for the occupied sites if w≥3. For w=1 the local h component has image zero, so no additional point is needed. For w=2 there is one projective point from the two occupied sites, since their images are nonzero and sum to zero. The search checks the pair and triple conditions among selected points from distinct sites, including U≥w−j for j=2,3. For w≥3 the selected axes must admit signs making their sum zero. Fixing the first sign is sufficient because the whole sum may be negated.

One further test for w≥3 uses an internal vector on two occupied sites i,j with local pairings against h equal to +1 and −1 respectively. It belongs to the projected hyperplane. Its exterior image t must pair nontrivially with the two corresponding axes x,y and vanish under pairing with all other selected axes and extra planes. Each t+span(x,y) element completes a vector on these same two sites, so U≥w−2 and D≥5 on all nine elements. Adding or subtracting any point chosen for a third site requires D≥4. The routine transverse checks for such a class up to sign for each pair independently.

## Disjoint-pair census

Of 496 retained cases, 395 have the impossible rank-zero K site with rank two on V. The other 101 have r=2,3,4,5,6 with respective counts 13,4,6,53,25. The 17 cases with r≤3 have no possible w. Across 374 choices of case and w satisfying w≤r and w+r≥7, only the case (t,z,index)=(0,0,13) with w=6 reaches the final tests for signed dependence and transverse vectors. It has 420 candidate sets after the pair and triple tests. No set survives. Thus a shortest h of weight at most six cannot have any disjoint short check.

The verifier [check.py](../../src/certbounds/rank13/check.py) matches the generated bases to the corresponding search outputs. It rejects any surviving lift or omitted case. This finishes the proof of purity.

## Pure case

Now N has minimum at least seven. Since N has dimension 15, the [diagonal lemma](ternary_rank13_diagonal.md) for a=7 rules out a stabilizer word of weight seven. Thus the minimum in S is at least eight.

## Reduction to oriented planes in three dimensions

Shorten S on five specified sites A. By purity the projection is onto, so the shortening C on the nine remaining pairs has dimension three. Each of those pairs gives rank two by surjectivity on six sites. No two pairs can span less than three dimensions, since then there would be a nonzero word of C supported on at most seven sites.

For each pair of columns x,y of a three-row generator of C its cross product x×y is a nonzero normal vector to their plane. The nine projective normal vectors are distinct. The sum of the nine cross products vanishes exactly when C is isotropic. In PG(2,3) the four omitted points are either collinear, exactly three collinear, or a projective frame. Projectivities are transitive in each case by basis choice. Each projectivity is available on the normal vectors since row changes act on them by inverse transpose up to a common scalar. Thus [seed.py](../../src/certbounds/rank13/seed.py) may use the three displayed complements. We take all signs satisfying zero sum with the first fixed positive. Simultaneously reversing all signs negates all pairings and preserves weights. A specified nonzero cross product determines a basis of the plane up to a local determinant-one transformation, preserving all weights and pairings.

## Necessary restrictions on lifts

The exterior parts of all checks lie in C⊥. For each internal site we get a linear map from its full local space to C⊥/C, by completing on the exterior with other internal sites zero. Isotropy implies that this map reverses the symplectic form, so its image is a nondegenerate plane. Different internal sites have mutually orthogonal images. All lifts of a fixed internal word occur by adding C.

Every projective point in any image plane is represented by a coset of minimum weight at least seven, else the corresponding one-site completion would violate minimum eight. Similarly the sums and differences of any two projective representatives from two different image planes must have minimum weight at least six. These conditions are necessary for all ten pairs of sites in A.

The seed generator gives a basis for the quotient by setting three pivot coordinates of C to zero in C⊥. In [lift.cpp](../../src/certbounds/rank13/lift.cpp) the minimum weight of each quotient class is taken directly over all 27 translates. Enumerate nonzero projective classes with minimum at least seven, choosing the smaller of each vector and its negative. An admissible plane is generated by its smallest two classes x and y. The other two are represented by x+y and x−y. Retain the plane if its generators pair nontrivially and all four classes pass. Test all unordered pairs of planes for orthogonality and both minimum-six conditions on every pair of points.

The 31 signed configurations reduce to six by a change of row basis and a possible simultaneous reversal. For each configuration the function `key` tries every ordered basis of three signed normals, expresses the nine normals in that basis and sorts them. The lexicographically first list is its key. Equal keys give an explicit invertible transformation M between the normals up to permutation. The corresponding row change by inverse transpose acts on normals by M times a common determinant sign. That sign is immaterial as above.

The six representatives give respectively 18,432, 10,683, 16,554, 18,754, 15,960 and 15,369 admissible single planes. None has a compatible pair. Two of the five internal sites already give a contradiction.
