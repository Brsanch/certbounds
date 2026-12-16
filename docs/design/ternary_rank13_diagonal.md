# Seven exterior sites and the completion graph

The [rank-thirteen proof](ternary_rank13.md) uses the following lemma at two different lengths. Work with ternary vector spaces on pairs of coordinates. The occupied weight of a vector counts its nonzero pairs.

**Lemma.** For a = 7 or 9, a subspace N of dimension 2a+1 on a+7 sites with minimum weight at least seven cannot have a word h of weight a in its symplectic dual.

Suppose h has support A with exterior E. The projection onto A is contained in the hyperplane orthogonal to h. Its kernel V has dimension at least two. Projection of V to any one exterior site is injective, since a kernel word would have weight at most six. Thus dim V=2 and the projected space on A is precisely this hyperplane.

## Completion classes

By independent invertible basis changes on E, normalize V to the diagonal of seven copies of the ternary plane F. No symplectic form is needed for any further tests on E. Let W=F⁷/V. Define d(v) as the smallest weight in a class v of W. This is seven minus the largest multiplicity of an entry in any representative. For each vector in the projection of N on A its completions in N form one exterior class in W. The map to this class is linear. A nonzero vector of support size r on A requires d≥7−r for its completion class.

At each i in A choose a basis aᵢ,bᵢ with aᵢ nonzero in the local kernel of the functional induced by h, and bᵢ of functional value one. The projection onto A consists precisely of sums of these basis vectors whose total b-coefficient is zero. Write yᵢ for the completion class of aᵢ. With site 1 as reference, write zᵢ for the completion class of bᵢ−b₁, so z₁=0. Then zᵢ−zⱼ completes bᵢ−bⱼ.

For every set J of r sites in A, the yᵢ on J and the r−1 differences of zᵢ with a fixed site of J are the images of a basis of the 2r−1 dimensional projected subspace supported on J. For r≤6 these images must be independent, and every nonzero combination must have d≥7−r. It suffices here to use this necessary condition for single sites, every pair and certain triples.

The condition d(yᵢ)≥6 means that all seven entries are distinct. Each yᵢ can be negated individually by changing aᵢ. The program represents each class with first coordinate zero, encoding the six remaining pairs by twelve ternary digits. A projective yᵢ is represented by the smaller of its two unsigned integer indices. There are 10,080 projective choices.

A common invertible transformation of F and a permutation of the seven sites preserve the diagonal and the metric on W. They act transitively on the projective choices. Indeed the two omitted elements in the plane can be matched to any other two by an affine map. Translation disappears in the diagonal quotient, and the seven distinct entries determine a site permutation that aligns the transformed entries with a given target.

## Enumerating the first two sites

Fix the first axis x. For the second axis use the smallest orbit label among all remaining axes, breaking ties arbitrarily. The 3,888 possible projective second axes satisfy d(x±y)≥5. A basis vector bᵢ with functional value one can always be changed by adding a multiple of aᵢ. This permits shifting the first transverse class t by any element of span(x,y). Reversing the defining functional allows a simultaneous change of sign. All nine elements of t+span(x,y) must have d≥5. Later axes may adjust their own bᵢ but cannot change the now fixed b₁. Hence the offsets by x must be restored for them.

The verifier [diagonal.cpp](../../src/certbounds/rank13/diagonal.cpp) fixes x to the sequence 0,1,2,3,4,5,6 in the plane where the integer i+3j denotes the point (i,j). Affine maps preserving the missing pair 7,8 fix its midpoint 6. The 12 maps used have linear parts sending the standard basis to (a,0),(b,c) with a,c nonzero. Each induces a permutation of the seven sites and fixes x after quotienting by the diagonal. The second axis y is chosen to have least representative under this stabilizer and sign among the remaining axes. All later axes u have representative at least y. This procedure does not use pair swapping or any order comparison on the pair (y,u).

Every completion class splits uniquely as L(v)+kx where k is its low trit and L(v) inserts a zero low trit in an eleven-trit vector. Write p(u) for its residual v and k(u) for k. The list transverse for u contains one v modulo p(u) for which the entire coset L(v)+span(x,u) has d ≥ 5. The first transverse class is L(t) modulo both x and y and overall sign. A further class is L(h)+kx with all three k restored.

For fixed y, valid[v] means d ≥ 4 throughout L(v)+span(x,y). Bit k of masks[v] requires valid[v] and d ≥ 5 throughout L(v)+kx+span(y). Rotating the masks by k(u) implements the coefficient change when adding u. For each u the test on masks[p(u)] and valid[p(u) ± t] checks the axis pair and its triple conditions. For each transverse h the program checks valid[h+βp(u)+δt] for all β,δ in the ternary field. At δ=−1 it also requires the bit k+βk(u) of the corresponding mask. These are exactly the necessary second-to-third pair and triple conditions. Each surviving vertex is checked again by direct enumeration of the 242 nonzero coefficient vectors and both pairs. All other pair conditions give graph edges. For a clique of size k, its largest index has k−1 earlier neighbors forming a clique. The recursive test uses that observation to compute the maximum across all graphs.

## Contradiction

The 339 choices of second axis give 99,339 graphs with 1,729,561 vertices and 62,726 edges in total. The largest clique has size three. The remaining a−2 sites would give distinct pairwise adjacent vertices, since each site must satisfy the triple constraints with the first two and the pair constraints with each other site. This requires five or seven vertices. Both cases are impossible.
