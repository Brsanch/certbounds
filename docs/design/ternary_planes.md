# Coupled projections of ternary stabilizer states

The profile `ternary_coupled_planes_v1` excludes pure stabilizer states
of distance at least 6 on 11 qutrits and at least 8 on 15 qutrits.
These exclusions agree with the classification stated at
[commit a780e7c](https://github.com/Brsanch/qutrit-stabilizer-ame/tree/a780e7c8c15fddf3abe7a888b2174dc6af1314f5).
The proof below uses no external classification. Its scope is additive
stabilizers over GF(3).

## Three remaining checks

Write n = 2t+1 with t in {5,7}. A candidate stabilizer C is a
self-dual subspace of the symplectic space with one pair of coordinates
per site. All its nonzero words have weight at least t+1. Projection
onto any t sites is surjective. A nonzero vector annihilating that
projection would extend by zeros to a member of C perpendicular to C
of weight at most t.

Fix t−1 sites D. Restrict C to words zero on D and delete D, giving a
space S of dimension n−2(t−1) = 3 on t+2 sites. Projection of S to
each remaining site is onto, by surjectivity on that site together
with D. Write a,b for the two columns there in a generator of S.
The nonzero vector a × b spans the kernel of this site in the
three-dimensional coefficient space. Two equal projective kernels
would give a nonzero word with two further zeros and weight at most t.

The three components of the sum of all crosses are exactly the
symplectic pairings of generator rows (2,3), (3,1), (1,2). Thus we
need t+2 distinct projective points, each with a sign, summing to zero
in GF(3)³. Two pairs giving the same cross have the same span and
differ by a determinant-one change of local basis. This preserves
weight and symplectic pairing. The checker picks one pair per cross.

A row basis change M acts on the crosses by det(M) times its inverse
transpose. This realizes all of SL(3,3). Simultaneously negating all
crosses is also allowed, by reversing the local form at **every**
site including D. The global form changes sign, preserving isotropy.
The Python enumeration chooses subsets of the 13 projective points,
tries every sign pattern up to simultaneous negation, and removes only
images under these transformations and permutations of sites.
There are three representatives for t = 5 and six for t = 7.

## The compatibility graph

For a label x on D choose any lift in C. Its remaining part belongs to
S-perp and is determined modulo S. This defines a linear map to
Q = S-perp/S. The pairing of the images of x and y equals the negative
of their pairing on D, so the map is injective by nondegeneracy.
Both spaces have dimension 2(t−1). Each deleted site therefore gives
a nondegenerate plane in Q, orthogonal to the other site planes.

Write w(v) for the minimum weight of the 27 representatives of v in
S-perp. All representatives occur in the lift. A label on exactly j
sites requires w(v) ≥ t+1−j. Two consequences suffice.

* Each site plane has four projective points of weight at least t.
  For any independent a,b in Q these points are represented by
  a, b, a+b and a−b. The checker takes a,b to be the two least points
  in the plane and requires their pairing to be nonzero.
* Join two planes if they are orthogonal and every pair x,y of their
  projective representatives satisfies both w(x+y) ≥ t−1 and
  w(x−y) ≥ t−1. This checks both relative signs. The deleted sites
  must give a clique of size t−1.

The counts below are per frame representative, before quotienting by
any symmetries of that frame.

| t | Eligible projective points | Nondegenerate planes | Required subset tested | Exists |
|---|---:|---:|---|---|
| 5 | 1054 | 5300 | four-clique | no |
| 5 | 1011 | 4275 | four-clique | no |
| 5 | 1038 | 4452 | four-clique | no |
| 7 | 17967 | 15960 | edge | no |
| 7 | 18180 | 16554 | edge | no |
| 7 | 18346 | 18754 | edge | no |
| 7 | 18006 | 15369 | edge | no |
| 7 | 18756 | 18432 | edge | no |
| 7 | 17877 | 10683 | edge | no |

At t = 7 the absence of an edge excludes a six-clique. At t = 5
the recursion chooses vertices in increasing order, retaining only
later common neighbors and pruning when too few vertices remain.
At t = 4 each of the three positive-control frames admits a triangle.
A clique is only a necessary condition.

## Verification boundary

Run `.venv/bin/pytest -q tests/test_ternary_planes.py` for the counts,
control and mutations. Run `.venv/bin/python scripts/certify_rank_seven.py`
to regenerate the bounds, then `./certify verify-diff` to replay the registry.
A C++17 compiler named `c++` with the GCC or Clang population-count
intrinsics is required. The checker builds the bundled source in a
temporary directory and rejects missing or failed execution.

The finite argument already covers every distance at least t+1.
The registry splits off the strictly larger distances for a second
check by the ordinary [integer Farkas verifier](lp_farkas_general_v1.md)
at t+2. Acceptance requires **both** the plane exclusion and that
dual. The hash commits to the profile and regenerated LP rows.
The written reduction, Python frame and basis generation, compiled
enumeration, compiler and integer dual checker are trusted at L2.
