# Seven checks over the ternary field

**Theorem.** At length n ≥ 23 an unassisted additive qutrit stabilizer with
k = n − 7 has distance at most three, including degenerate codes.
The profile `ternary_rank7_v1` applies this bound at lengths 23 through 29.

We prove a geometric obstruction. There cannot be 23 two-dimensional
subspaces of a ternary seven-space with every three in direct sum. A
hyperplane containing five of the subspaces would force one of 1,784
impossible configurations. With at most four per hyperplane, a second
enumeration excludes all 8,451,588 remaining lists of directions.

## Reduction to 23 sites

Let S be the seven-dimensional isotropic stabilizer. Each physical site
is a symplectic plane over the ternary field. The syndrome map takes the
symplectic products with a basis of S and has kernel S⊥. At distance at
least four, every kernel word supported on at most three sites belongs to S.
Call a nonzero such word short.

Two independent short words vanish on a common set of b ≥ n − 6 sites.
The syndrome image there has dimension at most five, by taking the two
words first in a basis. Any three of these sites therefore support a short
word. Choose one, discard a site on which it is nonzero and repeat until
only two sites remain. Each discarded site is zero on all later words, so
the b − 2 words are independent. This exceeds seven.

If there is just one short word up to sign, the syndrome map is injective on
any triple outside its support. Otherwise we obtain another short word.
The images of these sites are two-spaces in a space of dimension at most
six, annihilated by that short check. Quotient by one image. There are now
at least n − 4 disjoint projective lines in at most four vector dimensions.
Each needs four projective points and there are at most 40, a contradiction.

Thus all triples have injective syndrome maps. Their site images are
two-spaces in seven dimensions, summing directly on triples. Retain any
23 images. This step uses only linear independence. Commutation after
deleting physical coordinates is unnecessary.

## Coordinates and transverse conditions

Call the site images lines, in projective terminology. A point is a
one-dimensional vector subspace. For a hyperplane H containing four lines,
the first three split H into three copies of a two-space U. Each component
of the fourth line is an isomorphism by directness with the other two axes.
Choose coordinates making the fourth line the diagonal (t,t,t).
These four are the base lines. In the first enumeration we also take
a fifth base line.

Choose a point represented by yᵢ in the intersection of every further line
with H. Such a point lies in no sum of two base lines. For distinct choices
yᵢ and yⱼ, both yᵢ ± yⱼ avoid every base line, including zero. No three
chosen points are collinear. Each condition follows by excluding a
dependence on at most three lines.

A line outside H has generators (yᵢ,0) and (zᵢ,1) in H ⊕ F₃. Call zᵢ its
offset. Let T be the union of the base lines as vector spaces and all the
chosen point spans, including points on any lines wholly inside H. For
distinct exterior indices a,u,p we need

    zᵤ − zₐ ∉ T + span(yₐ,yᵤ)
    zᵤ + zₐ + zₚ ∉ span(yₐ,yᵤ,yₚ).

Indeed we can shift each second generator by multiples of its first.
A forbidden difference could then be canceled on at most one more site.
Even if that site is a or u the two transverse coefficients remain nonzero.
A forbidden sum gives a relation since 1 + 1 + 1 = 0.

### Common offset search

[The offset checker](../../src/certbounds/rank7/offsets.hpp) represents H
by six little-endian trits. The first four base lines exclude points
(a,b,c) with a zero component or two equal components, leaving
8 · 7 · 6 / 2 = 168 projective directions. For each pair it partitions H
into 81 classes modulo the span of both directions by adding all nine
linear combinations. Classes meeting the first four base lines get the
reserved label 63. The program checks that at most 62 other classes remain
and labels them in opposite pairs. It removes both signs of every other
point of T, including the four points of the fifth base line when present.
This leaves exactly the allowed differences.

Choose a pair a,b with fewest allowed classes. A shear fixing H sets zₐ = 0.
Translation of all offsets by any multiple of yₐ preserves that normalization
up to changing generators at a. Reflection in the transverse coordinate
negates all offsets together after restoring last entries to one. Therefore
at b one representative per opposite pair of allowed classes suffices.
At every other site u each allowed class relative to a supplies three
representatives modulo yᵤ, obtained by adding multiples of yₐ.

At each step choose a smallest remaining domain and try all its values.
When fixing a new offset zₐ, filter each unassigned site u by its difference
from zₐ. For every previously fixed p also remove the classes of
zₐ − zₚ + λyₚ for all three λ. These are precisely the forbidden differences
from the triple condition because −2 = 1 in F₃. An empty domain ends that
branch. The program fails if any branch reaches six fixed offsets with all
remaining domains nonempty. Every completion would reach that depth.

## Five lines in H

The fifth line has the form (t,At,Bt). Directness with the axes and
diagonal is equivalent to invertibility of A, B, A − I, B − I and A − B.
Swapping the last two axes allows A < B in lexicographic order.
[The five-line checker](../../src/certbounds/rank7/five.cpp) enumerates 195
pairs from 27 individual matrices.

To identify equivalent frames, order the target lines by a permutation.
Send each diagonal vector with parameter t to the fourth target line
with parameter gt for an invertible two-by-two matrix g. Decomposing this
image in the first three target lines specifies the images of the three
axis vectors with parameter t. Each component is invertible by triple
directness. Test that the two generators of the fifth line map into the
fifth target line. Every accepted map extends invertibly over the ambient
space. Applying the same test to a frame and itself supplies automorphisms.

For each remaining frame, explicit addition leaves 84 points outside all
base pair spans. We need 18 of them. Join two if both signed sums avoid
the base lines. Selecting a point restricts candidates to its neighbors
and removes edges making collinear triples with it. Every completion must
be a clique in the current graph. The search greedily colors by removing
independent sets. A prefix with c colors contributes at most c points.
If even all uncolored vertices cannot make up the deficit, return.
Otherwise branch backwards on the last vertex of a completion in color
order. An insufficient prefix can be skipped as a source of last vertices.
Its vertices stay available to later branches. At a leaf retain the least
subset mask under the frame automorphisms.

An additional line wholly in H could have supplied any of its four points
with all other choices unchanged. For each chosen point i, compute the set
of valid replacements using all pair and triple conditions. If it contains
a projective line through i, omit the offset requirement for i while
retaining its point in T. This relaxation covers every possible additional
internal line.

| Frame | Automorphisms | Direction sets | Offset searches | One offset omitted |
|---|---:|---:|---:|---:|
| 1 | 24 | 84 | 8 | 0 |
| 2 | 64 | 52 | 4 | 0 |
| 3 | 160 | 120 | 5 | 0 |
| 4 | 240 | 207,920 | 1,767 | 228 |

No case omitted more than one offset. At depths one through six the
search visits 1,784, 8,560, 96,317, 700, 0 and 0 nodes respectively.
Thus every five lines span the whole space.

## Exactly four lines in H

Quotient the seven-space by the sum of any two lines. The other 21 lines
map injectively to two-spaces in three dimensions. There are only 13 such
two-spaces. A repeated one has a hyperplane H as preimage, containing
exactly four lines by the preceding result. All 19 remaining sites are
exterior.

### The first projection

Quotient instead by the first base line. The other 22 lines are pairwise
skew by triple directness. They leave 121 − 4 · 22 = 33 uncovered points
in projective four-space. A hyperplane contains at most three whole lines
and meets every other line once. So it has at least 40 − 22 − 3 · 3 = 9
uncovered points. The four hyperplanes through any projective plane
partition its exterior. If the plane has h uncovered points, the four
counts sum to 33 + 3h ≥ 36. Every plane therefore has at least one.

The image of H contains three whole lines and exactly nine uncovered points.
After the two axes and diagonal are removed, its 28 available points are
represented by pairs (b,c) of distinct nonzero vectors of U, up to common
sign. The nine uncovered points meet all 40 planes in this projective
three-space. Their complement among the 28 points consists of the 19
projected directions.

Represent H as four copies of U modulo the diagonal, writing a direction
as (a,b,c,0) after subtracting the last entry. The four coordinate images
are precisely the four base lines. We can permute them or simultaneously
change basis on U. Fixing the first axis leaves permutations of the other
three entries and a common invertible map up to sign. These 144 actions on
projected points extend to H and then to the seven-space.
[The seed generator](../../src/certbounds/rank7/seeds.py) tries every
nine-subset and marks images of emitted subsets under those actions.
It finds 2,981,304 subsets meeting all planes and emits 21,166 representative
complements.

### Restoring the directions

Each projected point (b,c) has six lifts (a,b,c) since a must differ from
0,b,c. For each base line the projections of the 19 directions must be
distinct. In order these projections are

    (b,c), (a,c), (a,b), (a−c,b−c).

The last pair uses the third coordinate as origin after deleting the fourth.
[The four-line checker](../../src/certbounds/rank7/four.cpp) maintains six
bits per projected point and branches on a smallest remaining domain.
Each selection removes coincident projections and the two further points
on every join with an earlier selection, represented by their sum and
difference. An empty domain excludes that branch.

For each five-dimensional subspace W of H containing t base lines, the
three ambient hyperplanes through W other than H each contain at most
4 − t exterior lines. Each exterior line with direction in W spans exactly
one of those hyperplanes together with W. Hence at most 3(4 − t) directions
lie in W. The checker tests all 364 projective linear forms on H.

For each axis, encode the projected point set as a 28-bit mask, ordering
points by the smaller trit encoding of their two representatives.
Its key is the least mask under the 144 actions above. Permuting the four
base lines permutes the four keys, since after removing one entry the
remaining three differ only by a permutation and a choice of origin.
The simultaneous basis changes also preserve each key. Thus any completion
can label a minimum-key axis first and still move its projection to the
emitted representative. The checker keeps ties and passes each surviving
list directly to the offset search.

| Check | Even seed index | Odd seed index |
|---|---:|---:|
| Direction search nodes | 1,296,585,132 | 1,304,360,548 |
| Full lists | 53,616,993 | 54,070,273 |
| Within capacities | 17,005,106 | 17,137,108 |
| First key minimal, one offset fixed | 4,230,358 | 4,221,230 |
| Two offsets fixed | 42,614,865 | 42,525,624 |
| Three | 706,330,915 | 704,823,110 |
| Four | 140,918,727 | 140,613,703 |
| Five | 1,605 | 1,712 |
| Six | 0 | 0 |

These are traversal counts, with possible equivalences. Neither parity
admits a completion. This proves the geometric obstruction and the theorem.

## Replay and trust

From an installed checkout run `./certify verify cells/q=03/n=0023/k=0016.yaml`.
The [profile](../../src/certbounds/ternary_rank7.py) recompiles both programs
in a temporary directory and regenerates every seed. It compares the
transcripts and seed digest, then hashes the actual outputs in fixed order.
All seven parameter pairs use this same computation, shared only within
one Python process. The default uses one worker. Set `CERTBOUNDS_RANK7_WORKERS=2`
to check even and odd seed indices in parallel with the same transcript order.
The registry separately verifies an integer LP dual
for distance five at each pair. The geometric check covers distance four.

This L2 proof relies on the written reductions, exact integer enumeration,
Python 3.11 or later and a C++17 compiler named `c++` with unsigned 128-bit
integers and assertions enabled.
