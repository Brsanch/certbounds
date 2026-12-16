# Bounds on derivatives of the weight phase

Use the [singleton hypotheses](binary_singleton_phase.md). Each nonzero normalizer word of weight below six is the same h in S, of weight four or five. Let K consist of checks vanishing on the sites of h. For k∈K of even weight define

    β(k) = average over s in S of i^(wt(s+k)−wt(s)).

Here i is the imaginary unit. We prove β(k)≤1/4 at weights ten, twelve and fourteen. At weight sixteen we prove β(k)≤1/2 when h has weight five.

## Weight ten

There is no binary linear subspace C of (F₂²)¹⁰ of dimension nine and minimum Pauli weight at least six. No commutation assumption is made.

For a set J of sites let C_J consist of words vanishing there. A triple J gives dimension r ≥ 9−6 = 3. Each remaining site is nonzero on at most three quarters of the 2ʳ words, with equality precisely when its projection is onto F₂². Thus

    6(2ʳ−1) ≤ Σ_{x ∈ C_J} wt(x) ≤ 7·3·2ʳ⁻².

At r ≥ 3 equality is necessary and r = 3. Every nonzero word in every triple shortening has weight six. In particular A₇ = 0. The triple projection from C has rank six, and adding a fourth site increases the rank by two because that site projects fully on C_J. Therefore all projections on up to four sites are onto.

For any pair P of sites, C_P has dimension five and all weights lie in {0,6,8}. Weight parity polarizes to the symplectic product, directly on each two-bit symbol. Consequently C_P is isotropic. For a weight-six word x partition its zero set into disjoint pairs P,Q. Then x is orthogonal to C_P and C_Q, whose sum has dimension 5+5−1 = 9 by the four-site projection result. Thus x is orthogonal to C.

The weight-six words span C. Indeed for any pair P take different triples containing P. Their shortenings span C_P since 3+3−1 = 5. Two disjoint pairs then suffice as above. Hence C is isotropic and weight parity on C is linear. It vanishes on the weight-six spanning set, so every weight in C is even.

Counting nonzero words vanishing on triples, pairs and singles in turn gives

    4A₆               = 120·7,
    6A₆ + A₈          = 45·31,
    4A₆ + 2A₈ + A₉    = 10·127.

These yield A₆ = 210, A₈ = 135 and A₉ = 160, a contradiction.

## Application

Any binary additive space U on a larger set of sites with dual minimum weight at least six must have projection rank at least twelve on every set of ten sites. Otherwise the symplectic orthogonal of that projection contains a nine-dimensional space C as above, because padding its elements with zeros gives words of the full dual. In particular a nondegenerate bilinear form on those twenty bits has restriction rank at least 2·12−20 = 4 on the projection. Its radical within the projection has dimension at most the codimension of the projection.

Thus projection of S onto the ten active sites has dimension at least twelve. Its symplectic perpendicular otherwise contains such a subspace by extension by zeros. As in the [second moment](binary_singleton_phase.md#a-second-moment), the polar rank is at least 2·12−20=4, giving the bound.

## Weight twelve

## Active labels

On each of the twelve occupied sites of k take the two single errors that anticommute with the local symbol of k. Each pair is a basis for that site's binary Pauli space. There are 24 binary columns, the syndromes of these errors on S. They lie in the 13-dimensional annihilator of h and each evaluates to one on k. Denote the kernel of the column map by D and its binary row space by C. Binary weight counts bits. Paired weight counts occupied pairs and is exactly Pauli weight in these bases. Every nonzero word in D has paired weight at least six since all twelve sites are external.

The 24-bit all-ones vector belongs both to C by evaluation on k and to D since the sum of the two selected symbols at each site is the local symbol of k. Hence both C and D are even. For s giving evaluation c in C one has

    wt(s+k)−wt(s) = 12−wt_binary(c).

At a site a zero, identical or different nonzero symbol of s contributes 0, 2 or 1 binary ones. Averaging over s averages uniformly over C. Binary character orthogonality gives

    β(k) = 2^(−12) Σ_{d in D} (−1)^(wt_binary(d)/2).

Indeed the unnormalized Fourier transform of (−i)^wt at d is (1−i)^24 i^wt(d) = 2^12 i^wt(d).

If β(k)>1/4 then D contains an eleven-dimensional doubly even subspace H containing the all-ones word. To see this, let q be half the binary weight modulo two on D. Its polar form is the dot product. A nonzero signed sum requires q zero on its radical. On the nonsingular quotient, a positive signed sum yields a decomposition into hyperbolic planes. In positive dimension, positivity gives a nonzero singular vector, which one pairs to one with another vector made singular by adding the first if necessary. This plane has signed sum two and the argument repeats on its perpendicular. Thus if the radical has dimension r and there are b planes, the signed sum is 2^(r+b), and a totally singular subspace of dimension r+b contains the radical, including the all-ones vector. The assumed strict inequality forces r+b≥11. Take H inside this subspace.

## The finite obstruction

For any such H on twelve pairs, call an even class in the binary quotient by H deep if its minimum paired weight is at least five.

**Lemma.** No two distinct deep even classes have a deep sum, provided H has dimension eleven, is doubly even, contains all ones and has paired minimum weight at least six.

Here is why this suffices. Write d for the dimension of D, so d≥11. The nonzero classes in D/H are all deep and even. If d≥13 they already contradict the lemma. If d=11, the 24 columns span the annihilator of h. There are at least four exterior sites outside the support of k. At any one of these sites, each of the three nonzero local errors has a syndrome there, evaluating to zero on k. It is therefore represented by an even class modulo D. Every representative has paired weight at least five since adding the local error makes a nonzero external normalizer word. These three classes sum to zero, a contradiction. If d=12 the active span has codimension one inside the annihilator of h. At least one of the three nonzero errors of any other external site has syndrome in that span. Its even class modulo D splits into two deep even classes modulo H. Their sum is the nonzero class in D/H, again impossible.

We prove a stronger binary statement.

**Lemma.** Let H be a doubly even binary linear code of length 24 and dimension 11 containing the all-ones vector, with minimum Hamming weight at least eight. No three even cosets of H of minimum Hamming weight at least six sum to H.

For any partition of the positions into twelve pairs, this proves the desired obstruction to three deep even cosets. Indeed ordinary weight dominates the number of occupied pairs. Minimum paired weight at least six on H implies minimum Hamming weight at least eight by double evenness. Minimum paired weight at least five on an even coset implies minimum Hamming weight at least six.

## Finding an extension without weight-four words

Write w for Hamming weight. Double evenness implies binary self-orthogonality by the formula for the weight of a sum. The all-ones vector in H ensures that H⊥ is even. The sign i^w is constant on each coset of H in H⊥ because every intersection of supports with a word of H has even size. Its sum over H⊥ is

    |H|⁻¹ ∑_{h∈H} (1+i)^(24−w(h)) (1−i)^w(h) = 4096.

This follows by expanding the indicator of H⊥ in binary characters. Each term in the average equals 4096 since (1−i)/(1+i) = −i. The four classes of H⊥/H thus have sign sum 4096/2048 = 2. Exactly two nonzero classes have positive sign. Each gives a doubly even self-dual extension E of dimension twelve by adjoining one representative. The two positive classes pair to one under the dot product, since their sum has negative sign.

In any such E the number of weight-four words through a position is constant. To show this, choose positions a,b. Write r_j for the difference between their incidence counts among words of weight j. Complementation gives r_(24−j)=−r_j. For uniform x in E put s_j = (−1)^x_j, L = ∑ s_j and Δ = s_a−s_b. The mean of a product of the signs is one if the set of indices occurring oddly is a word of E, and zero otherwise, by self-duality. Since E has no words of weight two, the mean of ΔL is zero. The mean of ΔL³ is 6r₄. Indeed the terms with all indices occurring evenly cancel by symmetry, and each weight-four support through the distinguished position contributes six permutations of the other positions. Grouping these means by w(x) gives

    0   = −4(16 r₄ + 8 r₈)/4096,
    6r₄ = −4(16³ r₄ + 8³ r₈)/4096.

Thus r₈=−2r₄ and 6r₄=−3r₄, forcing r₄=0.

All weight-four supports (tetrads) in one extension come from its single class outside H. Two distinct such tetrads are disjoint, since their sum is a nonzero word of H. By the constant incidence just proved, if any exist there are six and they partition the positions. A tetrad in the other extension would have odd intersection with each of these six disjoint tetrads, which is impossible. Hence at least one extension G has minimum weight at least eight.

## Choosing three small representatives

Let V be the even-weight subspace of length 24. The quotient V/G has 2048 elements. The zero word and the 276 words of weight two have distinct classes, separate from the tetrad classes by the minimum weight of G. Distinct tetrads in one class are disjoint for the same reason. Since

    1 + 276 + binom(24,4)/6 = 2048,

every class has a representative of weight at most four, and each tetrad class has exactly six disjoint tetrads covering all positions.

Take any three classes A,B,C in V/G summing to zero. They admit representatives of weight at most four summing to zero. It suffices to pick representatives of two classes whose sum has weight at most four. This is immediate with a zero class or two classes represented by weight-two words. With one weight-two support and two tetrad classes, choose a tetrad meeting that support.

It remains to consider three tetrad classes. If two tetrads from different classes meet in at least two positions, their sum suffices. Otherwise choose one tetrad in each class through a common position. Each pair meets at exactly that position. The sum has weight 1+3·3=10 and belongs to G, contrary to double evenness.

## Lifting back to H

Suppose three even cosets of H of minimum weight at least six sum to H. Project them to V/G and choose the three small representatives above. In V/H, each original coset differs from its chosen representative modulo H by the unique nonzero element of G/H, since the chosen word is too light to lie in the original coset. The sum of the original cosets is therefore three times that nonzero element, which is nonzero. This is a contradiction.

## Weight fourteen

## Binary evaluation code

On each site of k, choose the two nonzero symbols which anticommute with its local symbol. Let C be the space of evaluations of S against these 28 single errors, using the symplectic form. Each local pair forms a basis and C has dimension at most thirteen since h evaluates to zero. Its binary dot-product dual D consists of the coefficient vectors of normalizer words on the selected sites. Thus each nonzero word in D occupies at least six pairs. The all-ones vector lies both in C, by evaluating k, and in D, since the selected errors sum to k. Both spaces are therefore even.

If s gives evaluation v, each site with symbol zero, identical to k or different nonzero contributes respectively 0, 2 or 1 ones. Thus wt(s+k)−wt(s)=14−wt_binary(v), and

    β(k) = − average over v in C of (−1)^q(v),
    q(v) = wt_binary(v)/2 mod 2.

The polar form of q is the dot product, with radical H = C ∩ D. A nonzero signed average requires q to vanish on H, by translating by a radical vector. Squaring the average and summing in the difference variable gives |H|/|C| in this case, since each nonradical difference gives a vanishing linear character sum. The rank of the alternating polar form is even. If β(k)>1/4, the signed average must therefore be −1/2. The value −1 is impossible because q(0)=0. It follows that |H|=|C|/4, and that exactly |C|/4 words of C have q=0. Since q vanishes on H these are precisely H.

## Character certificate

For v in C let a count pairs with one bit set and b pairs with both bits set. Put δ=1 if a+2b is divisible by four and δ=0 otherwise. Only even a occur. If δ=1, then v and its complement both lie in H and each either vanishes or occupies at least six pairs. Thus

    min(a+b,14−b) is zero or at least six whenever δ=1.

Write K(c,d) for the binary dot-product character of v summed over the vectors with c single and d double pairs. It is the coefficient of X^c Y^d in

    (1+2X+Y)^(14−a−b) (1−2X+Y)^b (1−Y)^a.

Equivalently it is 2^c times the product of the coefficients of X^c in (1+X)^(14−a−b)(1−X)^b and of Y^d in (1+Y)^(14−a−c)(1−Y)^a, with the product zero for c>14−a. These expressions follow by summing the four symbols locally and selecting the c single pairs first.

Use the following integer function.

    P = 50 − 20(4δ−1)
        +18 K(0,1) +14 K(0,2) +3 K(0,3)
        +12 K(2,0) +8 K(2,1) +2 K(2,2)
        +2 K(4,0) + K(4,1)
        −δ(16 K(0,2) +8 K(2,1)).

Summed over C, the term with 4δ−1 vanishes. Each term with a positive multiple of K sums to zero since D has no word of the indicated nonzero paired weight below six. The final two terms sum to nonpositive values by character orthogonality on H, since δ is its indicator. Consequently

    Σ_{v in C} P(v) ≤ 50|C| ≤ 409600.

The function `check_fourteen` enumerates the 54 remaining pairs (a,b). All scores are nonnegative. The zero and all-ones words score 245760 each, giving a lower bound 491520 and the contradiction.

## Weight sixteen when h has weight five

Let S be a fourteen-dimensional isotropic binary Pauli space on 21 sites. Assume h belongs to S, has weight five and is the only nonzero word below weight six in the symplectic dual of S. Call its sites internal and normalize h to Z at all five. Write K for the shortening of S on the internal sites, and U for the projection of S onto all sixteen external sites. For k in K of weight sixteen,

    β(k) = average over s in S of i^(wt(s+k)−wt(s)) ≤ 1/2.

We give a proof independent of shortened weight histogram enumeration.

## Two facts about the single-error syndromes

The internal projection of S has perpendicular space ⟨h⟩ by the short-word hypothesis. Hence its dimension is nine and K has dimension five. The kernel of the external projection is ⟨h⟩, so U has dimension thirteen. The radical of the symplectic form on U is K. Indeed the internal projection is h-perp with radical ⟨h⟩, and the internal and external forms agree on lifts from S by isotropy. A radical word of U therefore lifts with internal part in ⟨h⟩ and can be made zero there.

Each of the 48 nonzero external single errors gives a syndrome u in the five-dimensional dual K*. We need two facts.

1. Each syndrome is nonzero and occurs at most twice.
2. Some syndrome occurs exactly once.

For any nonzero external error of weight a with zero K syndrome, its syndrome on S factors through the internal projection. Thus there is an internal correction (x,z) putting the sum in the symplectic dual, unique modulo h. The binary vector x records X or Y, and z records Z or Y. The vector x is even by commutation with h. If b counts the z bits off the support of x, minimizing over h gives

    a + wt(x) + min(b,5−wt(x)−b) ≥ 6.

The internal contribution is at most four, and for wt(x)≤2 it is at most three. This proves nonzero single syndromes. A pair of distinct singles of the same syndrome must occupy different sites and its correction has x of weight four. Three such singles cannot share the syndrome since the three pair corrections have x sum zero, whereas two weight-four masks differ in at most two positions.

Call a repeated syndrome a double and color it by the position missing in the pair correction x. For two distinct doubles of the same color the sum of their pairs has x zero and occupies at most four sites. The sum is nonzero since the original pairs are distinct two-site errors. The inequality forces their z labels, taken modulo ones, to differ by a class of minimum weight two. At most five labels can have all pairwise differences of this form. Translate one to zero and represent the others by two-subsets. Any two must meet in one point. Such a family either has a common point or lies in a triangle, giving at most four two-subsets.

If all singles were paired, there would be 24 doubles. For each internal position j choose s in S projecting internally to the symbol Z at j alone, possible since that pattern commutes with h. The evaluations of s against the external single errors sum to zero modulo two since the three symbols at a site sum to zero. Each double contributes x_j from its pair correction, equal to one except for doubles of color j. The number of doubles of each color is therefore even, hence at most four. This contradicts the total 24. Both facts follow.

## Polarization

Normalize k to Z at all sixteen external sites. Write u=(x,z) for a word of U and X(u)=x for its X or Y mask. The binary evaluations of u on the two labels X,Y at every site form c(u)=(z,x+z). They have even total weight by commutation with k. Directly at a site, a zero symbol, Z or another nonzero symbol contributes 0, 2 or 1 ones. Thus the change of weight upon adding k is 16−wt_binary(c(u)), and

    β(k) = average over u in U of (−1)^q(u),
    q(u) = wt_binary(c(u))/2 mod 2.

Its polar form B(u,v)=q(u+v)+q(u)+q(v) is

    c(u)·c(v) = symplectic(u,v) + X(u)·X(v).

If the signed average exceeds 1/2, then B=0. Indeed squaring the average and summing first at fixed difference w leaves only w in the radical of B by character orthogonality. A nonzero alternating form has rank at least two, so that radical would occupy at most one quarter of U.

Assume B=0. Then ker X lies in the radical K of U. It contains k. If an independent k′ in K also lay in ker X, the sixteen external single Z errors would all annihilate both k and k′, since both use only Z and zero. Their syndromes would occupy the seven nonzero elements of a three-dimensional space, each at most twice, impossible. Thus ker X=⟨k⟩.

Now X(U) has dimension twelve and X(K) has dimension four. By B=0 the latter equals the ordinary dot-product perpendicular of X(U). Since every X mask is even by commutation with k, X(K) contains the all-ones vector. Choose v in K with that mask. At every site the local symbols of k and v are independent, so no nonzero single error annihilates both. The 48 syndromes therefore lie outside their common annihilator, in a set of 32−8=24 elements. Each occurs at most twice, forcing 24 doubles. This contradicts the second fact and proves the bound.
