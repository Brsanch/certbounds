# Lengths sixteen and above

This branch of the [rank-thirteen proof](ternary_rank13.md) first proves purity at length sixteen, then gives the adjustment for longer lengths. The last steps concern the dual of an arbitrary nineteen-dimensional space on sixteen sites with minimum weight at least seven.

## Six sites

Write S for the isotropic stabilizer over F₃, of dimension thirteen, and N=S⊥ for the symplectic normalizer of dimension nineteen. Weight counts occupied sites, each a pair of ternary symbols. Every word of N on at most six sites belongs to S. Call the nonzero ones short.

Write t(A) for the dimension of the subspace S[A] supported inside a six-set A, and E for its complement. The projection of S on A has annihilator N[A]=S[A], hence rank 12−t(A). Thus dim S[E]=1+t(A). For any disjoint six-set B the analogous formula gives t(A)≤1+t(B). Therefore S[E] has rank 1+t(A)−t(B)≤2 on the four sites of E outside B. This holds for every four-set in E. Three independent coordinate functionals would fit inside such a set, so dim S[E]≤2 and t(A)≤1.

There are no short words of weight one. Otherwise every stabilizer projects onto that site in the one direction of the short word by commutation. Subtract multiples of the short word and delete the site. This leaves rank twelve on fifteen sites, with the same low-word hypothesis since a normalizer word extends by zero. The preceding argument now has 0 in place of 1. Both t(A)≤t(B) and its reverse hold, so the shortened space vanishes on every three-set of the complement, and t(A)=0. Every six pairs of check columns are therefore independent. Quotient the twelve-dimensional syndrome space by four pairs. The other eleven sites give pairwise disjoint two-spaces in dimension four, with 11·8>80 nonzero vectors, impossible.

## Disjoint short words

Suppose two short words have disjoint supports. Enlarge the support of the first to a six-set A disjoint from the second word b. Write K=S[E] and V=N[E] on the other ten sites. Then dim K=2. The annihilator of the projection of N on A is S[A], hence dim V=19−(12−1)=8. All short words in V belong to K.

Some site j in E outside supp(b) has nonzero projection of K, since otherwise both dimensions of K would be supported inside supp(b), contrary to t≤1. This projection has rank one and its kernel is the span of b. Shorten V at j and delete j, yielding W on nine sites of dimension at least six. For every triple T of sites there the kernel of projection of W on T consists only of short words and zero. It is exactly the span of b if T avoids supp(b), and zero otherwise. A triple meeting supp(b) gives dim W=6. Hence all triples of column pairs have rank six except precisely the triples inside the zero set of b, which have rank five. This zero set has size s=9−wt(b) between three and seven. The first finite lemma excludes all such W.

## A remaining short word

Take any short word h and a six-set A containing its support. Again V=N[E] has dimension eight and K=S[E] has dimension two. There are no disjoint short words, hence V has minimum weight at least seven. Every four pairs of its columns have rank eight. This is an additive MDS code of length ten on alphabet F₃².

Choose any nonzero single-site error e in A commuting with h. Since S[A] is spanned by h, e is in the projection of N on A. Its exterior completions form a coset y+V. Any completion of weight at most five makes the total word short, hence a stabilizer. Such exterior completions all lie in one affine translate of K if nonempty, so there are at most nine of them.

The second finite lemma states that every coset of V either contains a word of weight at most two or contains at least twelve words of weight at most five. Thus some completion makes a short word h' of total weight at most three. Now use the same argument with a six-set containing supp(h') and choose the single on an unused site of this six-set. A completion of weight at most two gives a short word disjoint from h', a contradiction.

## First finite lemma

For s=3,…,7 place the exceptional sites last. Among the first four there are at most two exceptional sites. Every triple from the four has full rank. Invertible row operations and invertible changes of basis within each site preserve all projection ranks. Take the first three sites as the three coordinate two-spaces in dimension six. The fourth has an invertible block in each, so scale the three row blocks independently and readjust the axes to make it (I,I,I) vertically. Each remaining site is (I,P,Q) with P,Q invertible because every pair of axes includes at least one ordinary site. For s=0 use the same normalization for all triples full.

For two graph sites (I,P,Q),(I,R,S), adjoining in turn the first, second and third axes gives ranks four plus the ranks of QP⁻¹−SR⁻¹, Q−S and P−R respectively. Only the third may be deficient, exactly when s=7. For three graph sites add (I,U,V). As S−Q and V−Q are invertible, elimination gives rank four plus the rank of

    (R−P)(S−Q)⁻¹ − (U−P)(V−Q)⁻¹.

The function arrays in [purity.py](../../src/certbounds/rank13/purity.py) enumerates every compatible set of the remaining five graph sites. At each step a future site must pass the pair test against the current choice and the triple test with the current choice and every earlier graph site. Labels within each ordinary or exceptional block after the fourth site are sorted, with no comparison across the boundary. The earliest index of a triple determines whether it lies in the exceptional suffix. There are zero completions for each s=3,…,7. For s=0 there are 126 normalized arrays.

## Second finite lemma

Normalize four coordinate two-spaces and one diagonal in dimension eight, then five sites (I,P,Q,R), using independence of every four sites. Sort the five by P, which is distinct at each site by adjoining the last two axes. Deleting the fourth row block and corresponding axis, or instead the third, gives two arrays from the s=0 list with the identical sequence of P matrices. The function lifts matches all 252 possibilities on 63 such sequences and checks rank eight on each four-set by ternary elimination. There are 126 lifts.

The function orbit starts with the lexicographically first lift. For selected ordered five-site frames it moves these to the front, makes the first eight columns the identity by row elimination, and normalizes the fifth site to the diagonal by inverse row blocks, implicitly restoring each coordinate axis by site basis changes. It normalizes the other first blocks to I and simultaneously conjugates all blocks by invertible two-by-two matrices, then sorts the last five sites. These transformations are all invertible linear equivalences preserving site support up to permutation. By the first 24 frames the resulting set contains all 126 lifts. This metric equivalence suffices because the coset lemma concerns only the additive code and Hamming weights.

For the representative, subtract the unique row combination clearing the first eight ternary entries, leaving a twelve-trit index for the coset. The function cosets precomputes each local contribution, then recursively generates every support through size five in increasing order with every nonzero pair value. It adds indices without carries using two six-trit addition tables. The number of visits is checked against the sum of binomial(10,j)·8^j through j=5. A separate depth-two pass marks 2,961 cosets among 531,441. Every unmarked coset has at least twelve visits. The verifier computes the histogram in memory and reports the number of cosets, the marked count and the minimum over unmarked cosets.

## Purity for n≥17

The six-site rank argument still applies. When A and B are disjoint six-sets, their common complement has n−12≥5 sites. The same dimension estimate on every such set forces t(A)≤1. The weight-one argument after deleting a site also works, with at least eleven sites left in the quotient by four pairs.

For two disjoint short words choose A, b, K and j as at length sixteen. Choose any nine sites off A and j containing the support of b. Every syndrome column there annihilates the first word, so the normalizer supported on these sites has dimension at least 18−12=6. Its short words all lie in K and vanish at j, hence are multiples of b. A triple meeting the support of b gives injectivity and thus dimension exactly six. The first finite lemma applies unchanged.

If a short word h remains, take six sites A containing it and any ten sites T outside A. The syndrome columns on T annihilate h. Thus N[T] has dimension at least eight. Its minimum is at least seven by the absence of disjoint short words. Projection to any four sites gives injectivity and therefore equality. The syndrome columns on T span the annihilator of h. Pick a single nonzero error on a further exterior site, possible because n≥17. Its syndrome can be cancelled on T. The second finite lemma gives a completion there of weight at most five. This yields a short word disjoint from h, a contradiction.

## The minimum weight in the dual on sixteen sites

Take any ternary linear subspace N of dimension nineteen on sixteen pairs with minimum weight at least seven. Write S for its symplectic dual. The following two arguments do not require S to be isotropic.

Suppose a nonzero h in S has weight at most eight. Let A be any eight sites containing its support and E the other eight. Write t=dim S[A] where square brackets denote the subspace supported in the indicated sites. The projection of N onto A has annihilator S[A]. Thus V=N[E] has dimension 19−(16−t)=3+t. Any two sites of E give an injective projection of V, since its kernel would be supported on at most six sites. Hence t=1 and V has dimension four.

At each of the eight sites of A choose a nonzero single-site vector commuting with h. This is possible even at a zero of h. Each chosen vector is orthogonal to S[A]=span(h) and therefore admits a completion in N by a vector on E. The completions of a fixed choice form one coset of V. Every word in this coset has weight at least six by purity. Any six of the eight cosets are linearly independent in the quotient. Otherwise the corresponding combination of single-site vectors, after subtracting the exterior component in V, is a nonzero word of N on at most six sites.

## Finite lemma

For every four-dimensional ternary additive code V on eight pairs with any two sites giving an injective projection, all cosets of minimum weight at least six together span dimension at most four. This contradicts the six independent cosets just obtained.

The script [eight.py](../../src/certbounds/rank13/eight.py) proves the finite lemma. Row basis changes on a generator, independent invertible basis changes on each site, and site permutations preserve all the metric and quotient rank conclusions in the lemma. Normalize any first two sites to coordinate axes. The third site has invertible blocks on both axes. Apply inverse block row transformations, restoring the axes by site basis changes, to make the third site the diagonal. Normalize the first block of each remaining site to the identity, giving vertical block matrices (I,P). Then P, P−I and all pairwise differences P−R are invertible. Conversely these tests suffice. The function spreads enumerates the 252 sorted possibilities for the five remaining sites.

The function equiv changes the ordered three-site frame, repeats normalization, simultaneously conjugates the remaining blocks by a common invertible matrix and sorts. Each resulting set is checked against the remaining list. This covers the list by three equivalence classes of sizes 21, 168 and 63. Only coverage by actual equivalences is needed.

For each representative, cosets subtracts the unique row combination clearing the first two sites and encodes the remaining twelve ternary entries in two six-trit indices. Enumerating increasing supports through size five and all eight nonzero values per chosen site, the recursion updates the smallest weight per index. Every index unvisited has minimum weight six since its cleared representative uses just six sites. The three counts of these cosets are 0, 0 and 16, and the ranks by ternary elimination are 0, 0 and 4 respectively.

Thus S has minimum at least nine. The [diagonal lemma](ternary_rank13_diagonal.md) with a=9 excludes weight nine as well.

## Every seven syndrome pairs span thirteen dimensions

Return to the original length n≥16. Every seven sites support at most two independent words of N, by injectivity on a single site. Extend the seven sites to sixteen and restrict to the words of N supported on those sixteen sites. Their dimension is at least 32−13=19. Take a nineteen-dimensional subspace containing all the words supported on the seven. Its dual has minimum at least ten by the preceding argument. Projection of this subspace onto the other nine sites is therefore onto. Its kernel has dimension 19−18=1. Thus the seven original pairs have syndrome rank 14−1=13.

Quotienting the syndrome space by the span of any four pairs gives a five-dimensional space. The remaining n−4 pairs are projective lines, pairwise disjoint by purity. Each triple spans by the seven-site argument.

## Cover of the twelve-line configurations

This step removes dependence on an external classification. The six candidate lists in [arcs.txt](../../src/certbounds/rank13/arcs.txt) come from [arXiv:2406.08916v6 section 10.3](https://arxiv.org/pdf/2406.08916v6#page=19). We check the coverage needed here, without requiring the lists to be inequivalent.

Take any twelve pairwise disjoint projective lines in PG(4,3), with every three spanning. Regard a line as a two-dimensional vector space. Choose one line A and project the rest into the three-dimensional quotient by A. Disjointness gives eleven planes there. They are distinct because any three lines including A span. Of thirteen quotient planes precisely two are missing. Their intersection is a one-dimensional space Z. Two present planes contain Z. Denote their lifts by B and C. The other nine planes are transverse to Z.

Choose z in B and w in C projecting to the same nonzero vector in Z. Then e=w−z is nonzero in A by disjointness. Choose d completing a basis of A. Select any of the transverse planes as origin. Choose nonzero u in B and v in C with projections in this plane. Thus e,d,u,v,z form a basis. In this basis B is spanned by u,z and C by v,z+e. The nine planes lift to lines spanned by

    u+a z+p,  v+b(z+e)+q,   a,b in GF(3),  p,q in A.

For each a,b there is one such line. Its labels p,q must both be nonzero to avoid B,C. There are 64 possible ordered pairs. Encode i e+j d by i+3j. Encode the pair by 8(code(p)−1)+code(q)−1.

Changing d preserves e and allows every invertible map on the label space fixing e. The function canonical takes the smallest pair code in that six-element action. Changing the transverse origin to the line at (a,b) by replacing u with u+a z and v with v+b w just translates the indices. Labels stay fixed. We may therefore put a pair with smallest canonical code at the origin and choose d to attain this minimum at the origin. Other pairs may tie.

The C++ enumeration starts with A,B,C and branches on the nine labels in lexicographic order of (a,b). Each line stores the four projective points it contains and the 26 nonzero linear functionals vanishing there. We reject lines sharing a point with an earlier line or a vanishing functional with two earlier lines. These implement exactly skewness and spanning by triples. The initial A,B,C already satisfy both tests.

For the second step, [cover.py](../../src/certbounds/rank13/cover.py) takes each listed representative. It chooses A and identifies the two special planes via the single projective point on just two of the projected lines. It tries both orders B,C, both choices of z, all transverse origins, both choices each of u and v, and all six choices of d. For each of the nine transverse planes the differences between matching lifts and their representatives in B,C recover p,q. Each generated array is therefore realized by the listed representative in an explicit basis. It suffices for the union of these arrays to contain every leaf of the first step.

## Lengths above sixteen

Any thirteen lines in such a family give an extension of a covered twelve-line configuration. The program [maximal.py](../../src/certbounds/rank13/maximal.py) generates the 121 projective points, joins every pair, and deduplicates the 1,210 lines. For each of the six arrays it tests all disjoint candidates against every old pair. None gives the required spanning triples. This excludes all n≥17.

## Length sixteen

For the original stabilizer on sixteen sites the minimum-ten conclusion requires a further test using isotropy. Suppose such a stabilizer exists.

Take four sites, shorten S there and let C be the resulting code on twelve pairs. Since the symplectic dual of S contains no nonzero word on four sites, the projection is onto and C has dimension five. Its minimum is at least ten, so any three sites have rank five. Any two sites have rank four by surjectivity on all six sites in S. Thus the column pairs of C form twelve skew lines in PG(4,3), no three in a hyperplane.

By the cover above, using the representatives given in arXiv:2406.08916v6 section 10.3, we may take one of six representatives, from that section in order A1 to A6, transcribed in [arcs.txt](../../src/certbounds/rank13/arcs.txt). Each line admits two orientations under local GL(2,3) modulo determinant-one changes. Commutation requires the signed wedge sum to vanish. Reversing all orientations preserves all orthogonality and distances, so fix the first positive. Of 2048 sign strings per representative, A1 has no solution and each other has exactly one. A signed representative multiplies the second column of each pair by its sign.

In the omitted four sites restrict to a single one and put zero on the other three. By surjectivity the full two-dimensional space of values occurs. The completions are cosets of C in its symplectic dual because S commutes. Any nonzero internal value requires every external completion to have weight at least nine. The induced map from the two-dimensional space to the quotient is linear and injective. This requires four distinct projective classes of cosets at minimum weight at least nine.

The verifier [extension.py](../../src/certbounds/rank13/extension.py) uses a transversal for C-perp modulo C by zeroing the five pivot coordinates of C. Solve five orthogonality equations and these five coordinate restrictions for its 14 free coordinates. For each of 495 four-subsets the kernel of the five by eight matrix has dimension three. The local projection of an exterior vector belongs to the projection of C precisely when these three functionals vanish on it. This is equivalent to a translate vanishing on all four sites. Remove all such vectors. To enumerate all 3^14 choices exactly we split them into a prefix and suffix of seven trits each. Each prefix removes the bit mask for suffixes giving the negative triple of evaluations. The zero vector is removed. Negation preserves the surviving set and fixes no nonzero vector over the ternary field. Each projective class therefore contributes two vectors. The verifier checks that the count is even and divides by two.

The projective counts at A2 through A6 are 0, 0, 2, 1, 0. None suffice, even ignoring the extra pairing constraints between the four classes.
