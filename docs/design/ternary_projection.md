# Two length-eleven ternary stabilizer ceilings

The profile `ternary_mds_projection_v1` checks the additive exclusions
[[11,5,4]] and [[11,3,5]] over GF(3). The parameters are also excluded in
[arXiv:2610.37894, Section VI-D](https://arxiv.org/abs/2610.37894).
Here we use a small projection argument. The proof applies only to
stabilizer codes. The field is prime, so the stabilizer S is a linear
space of dimension 11−k over GF(3) with two coordinates at each site.
The distance requirement is at least d.

If a nonzero stabilizer has weight below d, its negative is distinct
and has the same weight. Adding this lower bound of two to the
[ordinary rows](lp_farkas_general_v1.md) gives an exact integer Farkas
contradiction for each parameter set. Thus assume purity. Write
h = d−2, so dim S = 2(h+1). Projection to any h+1 sites is onto.
Otherwise an annihilator under the nondegenerate symplectic form
would give a nonzero normalizer word below distance d. By dimension
the projection is bijective. A nonzero word has at most h zero sites.

## Two outside sites

For k = 5 fix arbitrary nonzero labels on two sites. The fiber has
nine words. On each of the other nine sites exactly one word has
zero label, by bijective projection. These nine zeros are distributed
among words with at most two zeros each. Since nine is odd, some word
has exactly one zero. This forces A_10 ≥ 1, incompatible with the
ordinary rows and A_1 through A_8 zero. A second exact dual checks
this contradiction.

## Three outside sites

For k = 3 choose three outside sites. Their projection kernel has
dimension two. It maps isomorphically to each of the eight inside
sites, since adding any one gives a bijective projection. Choose
a kernel parameter z and one linear lift for each outside label.
At inside site j the result has the form

```
M_j (z + T_j x + U_j y + V_j t)
```

where x,y,t are the outside labels. Every M_j is invertible. Write
e_j = det M_j in {1,−1} and J for the ordinary alternating matrix.
The identity M_jᵀ J M_j = e_j J and commutation give

* sum e_j = 0 from kernel pairs,
* sum e_j T_j = 0 from kernel and first-site pairs,
* sum e_j det T_j ≠ 0 from first-site pairs, since the outside site
  contributes a nondegenerate alternating form,
* sum e_j T_jᵀ J U_j = 0 from two distinct outside sites.

The same laws apply under permutation of the three outside sites.

Take x nonzero and y=t=0. The eight values T_j x must be distinct.
An equality lets us choose z to obtain two inside zeros in addition
to the two outside zeros. The missing ninth value equals
−(sum T_j)x since all nine vectors sum to zero. Shift the kernel
parameter by that linear function of x, making the missing value zero.
Do this independently for each outside label. These are changes of
lifts preserving all commutation laws. Each list now consists of eight
invertible matrices with pairwise invertible differences, summing to zero.

The possible positive-sign counts are 1, 4, 7 modulo the constraint
sum e_j = 0 on eight signs. A singleton sign is impossible by
sum T_j = sum e_j T_j = 0 and invertibility. Order the positive sites
first. Independently change each outside basis to make its first map
the identity. The outside alternating form may be rescaled, which
preserves its nonvanishing. Sort the other three positive and four
negative sites by their T maps, keeping the other lists aligned.
This uses only permutations within each sign.

The verifier enumerates the 48 invertible two-by-two matrices and all
72 unordered sets of eight with pairwise invertible differences. Each
recursion chooses the next matrix in increasing order and retains
every later compatible one. After requiring the identity and imposing
the sign and determinant conditions there are three possibilities for
the sorted first list. For the second list retain all 3! · 4! orders
per possibility. Besides cross-commutation, require that T_j x + U_j y
never occurs three times for any nonzero x,y. Three occurrences give
three inside zeros for some z, and setting t=0 gives a fourth.

For each first list exactly **one** second list survives. The third list
must pass the same tests against the first, hence V=U. Taking x=0,
t=−y with y nonzero and z=0 makes all eight inside labels vanish,
a contradiction.

## Trust boundary

Replay in `src/certbounds/projection_lp.py` enumerates the normalized
matrix lists and their compatible partners. It rejects any first list
with two or more possible partners. The LP checker also regenerates
the parameter-specific rows and verifies the integer multipliers. The
reduction to these tests, including the fiber argument, is a written
mathematical proof and part of the trusted L2 reasoning.
