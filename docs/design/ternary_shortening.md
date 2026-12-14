# A three-site proof of the ternary (11,2) ceiling

For additive qutrit stabilizers the largest distance at length 11 and dimension parameter 2 is four. This value was [reported earlier](https://github.com/Brsanch/qutrit-stabilizer-ame/tree/a780e7c8c15fddf3abe7a888b2174dc6af1314f5). The proof here uses a different finite enumeration. The lower bound already has a separate witness. No exclusion of nonadditive codes is claimed.

## Short stabilizer words

Work over GF(3). Each site has the alternating form on a pair of labels. Suppose a nine-dimensional isotropic check space C satisfies d ≥ 5, so every word in C-perp of weight at most four belongs to C. Call a one-dimensional subspace of C of weight at most four a short line. Write s(A) for the dimension of the subspace of C supported on A, and π for projection. For |A| ≤ 4 the annihilator of π_A C on A extends by zero to precisely that subspace, so

    dim π_A C = 2|A| − s(A)
    s(Aᶜ) = 9 − 2|A| + s(A).

Every four-set A has s(A) ≤ 1. Otherwise the subspace supported on the complementary seven-set B has dimension 1+s(A) ≥ 3. Its projection onto any triple T in B has kernel of dimension s(B−T) = s(A∪T)−1 ≥ s(A)−1. Every such projection therefore has rank at most two. Three independent generator columns occupy at most three sites, a contradiction. In particular every seven-set supports at most two dimensions.

No two distinct short lines fit in a six-set X. If they did, s(X)=2. Every four-subset of the complementary five-set Y then supports a short line by the seven-set identity. Their supports have empty common intersection, so s(Y) ≥ 2. Now every four-subset of X supports a short line too. Every pair projection of the subspace supported on X has rank at most one, contradicting its dimension two.

Thus two short lines occupy at least seven sites. If they occupy exactly seven, a short line on the other four sites is forced. This gives the following exhaustive alternatives.

* There are no short lines, the pure case.
* A single short line has weight one to four. Any short of weight one or two occurs alone.
* Two shorts are disjoint fours.
* A three with another short forces disjoint supports of sizes 3, 4 and 4. These cover all eleven sites, so no further short can meet the seven-site union bound with each of them.
* Among fours, a pair meeting at one site forces a short on its complement. The preceding case rules out weight three there. These three fours cover all sites. A further four could meet each in at most one site, which is impossible.

## Eight-site frames

Shorten on a triple D by taking the subspace zero there and retaining the other eight sites. In the pure case all choices are available. With one or two short lines choose D disjoint from both supports. With three, take three sites from a four F disjoint from the other two. In each case s(D)=0, so π_D C is onto. The shortened space S has dimension three and rank 2−s(D∪{j}) at each remaining site j.

At a rank-two site the paired columns a,b of a generator of S have nonzero cross product a × b, spanning the kernel in coefficient space. The signed crosses sum to zero by isotropy. Two ordered pairs with the same cross differ by a local determinant-one transformation, preserving pairing and weight. Permuting sites is also harmless. A row change H acts by det(H) H⁻ᵀ, realizing all of SL(3,3). Reversing the local form at **all eleven sites together** negates every cross and the global form, preserving the normalizer condition. This supplies the remaining transformations of GL(3,3). The signs cannot be discarded individually.

When all eight sites have rank two, the number of times a projective direction occurs is exactly the number of zeros in the associated projective word. The checker visits every nondecreasing multiset of seven nonzero signed triples and forces the eighth by the sum. It rejects a zero or out-of-order final triple and removes all images of previously visited frames under the full group. A multiplicity of at least seven would give a word of weight at most one, handled separately. There are 101 pure frames with maximum multiplicity at most three and 32 other frames with maximum multiplicity four to six.

One site has rank one in each of the following exceptional cases. Its two proportional columns are determined up to local determinant-one transformations by their common column direction. All signs below are fixed up to simultaneous reversal.

* For a unique weight-one word choose it as row one, with other rows zero on that site. The seven crosses are along the first coordinate direction. Five signs agree and two are opposite.
* For three shorts the remaining site of F has rank one. Use the other shorts as rows one and two and complete with a third row nonzero there. On the other seven sites the two shorts are locally dependent, since at a single shared site their local pairing must vanish by commutation. The seven crosses lie in the first two coordinate directions' span. For disjoint shorts the multiplicities are four and three. The four signs split evenly, and the other three agree. For overlapping fours the multiplicities are three, three and one. Scale the basis so the mixed direction is the sum of the two axes. Give it negative sign. The signs on each axis then split two positive to one negative. The rank-one column is along the third axis in both cases.

## Lifting three sites

A lift of a label u on D in C defines an element F(u) in Q = S-perp/S. The ambiguity is precisely S. Pairing the lifts shows that F negates the pairing on D. Its three site images are mutually orthogonal nondegenerate planes in the ten-dimensional Q. All 27 representatives of an image occur as the remaining part of a lift. Write w(v) for the least weight of a representative of v.

Each nonzero point in one site plane has w ≥ 4 since no short meets D in just one site. For **any** nonzero v in Q choose a minimum representative. Append the unique label z on D satisfying [z,u] = −[v,F(u)] for all u. The resulting word commutes with C. The weight of z equals the number of site planes detected by v, meaning those on which pairing against v is nonzero. Therefore w(v) plus the number detected must be at least five, except for a short line meeting D. Only the line on the special four F can be exceptional. It has a representative of weight one outside D and detects all three planes. The enumeration checks the following requirements.

1. Each plane detects every point of weight two and the exceptional weight-one point if present.
2. Each pair of planes jointly detects every point of weight three.
3. The three planes together detect every point of weight four.

For pure codes choose D minimizing the frame's position in a fixed ordering over all triples. A candidate site plane together with S reconstructs the nine-site space obtained by restoring that site. Choose paired labels there to cancel the pairing of a basis of the plane. Any other such choice is locally equivalent. Shortening this space on each of its eight original sites must give a frame no earlier than the chosen one. The checker computes these eight kernels by row elimination. The permutation in the source is a search heuristic, checked to contain every index once. The impure check uses no such pruning.

## Enumeration and trust boundary

The four projective points of a candidate plane are a,b,a+b,a−b up to sign. Use the two least points as generators, requiring nonzero pairing. Join vertices exactly for orthogonal planes passing the weight-three test. The checker packs ternary pairings into two bit masks and evaluates orthogonality on blocks of 64 vertices. Splitting the ten coefficients into halves uses the identity that two partial sums add to zero exactly when the first equals the negative of the second. Intersecting increasing adjacency lists visits each triangle once. Only the weight-four condition remains to be tested on each triangle.

| Cases | Frames | Planes | Orthogonal pairs | Edges | Triangles | Survivors |
|---|---:|---:|---:|---:|---:|---:|
| Pure | 101 | 10,130,271 | 11,621,438,118 | 1,449,591 | 20 | 0 |
| Impure | 35 | 931,844 | 329,626,462 | 5,704 | 0 | 0 |

Counts are visits summed over frame representatives. No candidate survives these necessary tests. The profile `ternary_three_site_shortening_v1` requires both the finite check and an independent integer [Farkas contradiction](lp_farkas_general_v1.md) at d ≥ 6. The certificate hash binds the profile and regenerated LP rows. This L2 check trusts the reduction above, the Python and C++17 checkers, the compiler and the exact-integer dual verifier. It does not require the earlier classification, any external search log or a solver.

Run `.venv/bin/python scripts/certify_ternary_shortening.py` to recompute the certificate in memory and print its digest. When the installed upper bound already meets the target, the script skips writing the artifact. Run `./certify verify-diff` to check the stored certificate and replay the registry. The checker compiles the bundled source with `c++` (GCC or Clang), requires every row of the census and rejects any surviving triangle. It can take several minutes per process. No previous-process result is reused.
