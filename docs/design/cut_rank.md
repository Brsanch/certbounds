# Pure distance from exact rank checks

A `stabilizer_cut_rank` artifact certifies a **pure L2 cell lower bound**.
It stores the full generator matrix and field specification. The verifier
recomputes all ranks from that matrix. It accepts no asserted ranks, lists of
orbits, solver answers or external proof files. A positive result proves
existence at the target distance. It gives no upper bound or novelty claim.

## What the checker proves

Write `t = d_target - 1`. Every error of weight at most `t` is supported
inside some set of size exactly `t`. The common tableau checker validates the
field, dimensions, rank, commutation and stated linearity first.

For a graph state over GF(q), the checker requires `k = 0` and the canonical
matrix `[I | G]` with symmetric, loopless G. The row space is
self-dual under the trace symplectic pairing. Indeed it is isotropic by
symmetry and has size `q^n`. A word `(x, xG)` is supported in T exactly when
x vanishes outside T and `x[T] G[T, complement(T)] = 0`. Full row rank of
this cut excludes every nonzero such word. For a circulant G, simultaneously rotating the two
index sets just permutes the cut. The checker generates one fixed-weight
binary necklace per orbit and checks that the sum of their least periods is
`binom(n,t)`. In the necklace recursion a prefix of period p can copy the
symbol p positions back or increase it and begin a new period. Only periods
dividing n give a complete necklace. Tests expand the orbits and compare
with the full support sets for small n. For any noncirculant graph, the
checker visits every support without symmetry reduction and enforces a
limit of 100,000 supports. In particular the two-block length-16 qutrit
witness requires all 8,008 six-site cuts.

For a linear stabilizer over GF(q), including positive k, let q = p^m.
Expand the generators into their prime-field basis, including every
basis multiple. At each site there are 2m columns. The trace-symplectic
syndrome map differs from this tableau by an invertible local change
of coordinates. Indeed the field trace pairing is nondegenerate and
the symplectic swap with one sign change is invertible. Thus on every
set of t sites rank 2mt over GF(p) excludes all nonzero normalizer words
there, including stabilizers. The characteristic-two check uses packed
binary elimination even over GF(4). The qutrit check uses GF(3) elimination.

## Short linear codes

The matrices in `scripts/certify_short_codes.py` were found by searching
tableaux of the form [X | XG] with G symmetric. Symmetry gives isotropy
because XGXᵀ is symmetric. Simultaneously rotate the full blocks of
length L, leaving any trailing site fixed. We took the row space of X
invariant under this permutation and chose entries of G constant on
its orbits on unordered pairs. The table lists the resulting pure
witnesses. The final column counts normalizer words at the target
distance by independent enumeration and the MacWilliams transform.

| q | n | k | d | L | Fixed sites | Words at d |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 16 | 7 | 4 | 8 | 0 | 452 |
| 3 | 12 | 2 | 5 | 3 | 0 | 486 |
| 3 | 12 | 5 | 4 | 6 | 0 | 1224 |
| 3 | 14 | 6 | 4 | 7 | 0 | 686 |
| 3 | 15 | 4 | 5 | 5 | 0 | 540 |
| 3 | 15 | 7 | 4 | 7 | 1 | 938 |
| 3 | 16 | 5 | 5 | 5 | 1 | 790 |
| 3 | 16 | 9 | 4 | 8 | 0 | 4120 |
| 4 | 15 | 5 | 5 | 5 | 0 | 2613 |
| 4 | 16 | 3 | 6 | 4 | 0 | 1344 |
| 4 | 16 | 6 | 5 | 5 | 1 | 3423 |

Only the explicit matrices are needed. The checker examines every
support for these witnesses, independently of the shift symmetry.
Run `.venv/bin/python scripts/certify_short_codes.py` to rebuild them
together with the [refined binary](refined_shadow.md),
[binary section](binary_sections.md) and [ternary projection](ternary_projection.md)
upper certificates. All bounds concern registry coverage. They make
no claim to priority.

## Cyclic ideals and symplectic neighbors

Run `.venv/bin/python scripts/certify_cyclic_neighbors.py` after the
short-code script above. It reconstructs six cyclic tableaux and two
symplectic neighbors, checks their full sets of cuts and applies the
same propagation rules.

For a cyclic seed let X consist of the first n−k shifts of the
coefficient vector of a monic divisor g of degree k of tⁿ−1. These
rows are independent by their distinct polynomial degrees. For a
symmetric circulant matrix G with zero diagonal, take Z = XG as
before. The search enumerates g and the first floor(n/2) off-diagonal
entries of G. Since G commutes with shifts, storing the first row of
each of X and Z suffices for replay. This includes repeated-root
cases, for example g = 1 + t² for the binary length-14 code.

For neighbor search choose a vector u nonzero at two sites, one
inside a failing cut and one outside. For a nonzero field element c,
replace every row v by

```
v + c (x_v · z_u − z_v · x_u) u .
```

This is invertible with inverse obtained by negating c. The cross
terms in the alternating form cancel and the self-pairing of u is
zero. Thus each step preserves dimension and commutation. We keep
moves that do not increase the number of deficient cuts. We make
no symmetry assumption about the final tableau.

## Replay and trust

The trusted computation is the Python tableau validator, support enumeration
and exact elimination in `src/certbounds/cut_rank.py`. Binary elimination
uses XOR. Other fields use the declared field operations. The verifier limits
q to 2, 3 or 4, n to 30 and d to 12. Except for binary circulants, it limits
the number of supports before symmetry reduction to one million.

Run `./certify verify-diff` for the full replay, including digest bindings,
math and propagation. Running `.venv/bin/python scripts/certify_cut_ranks.py`
reconstructs and checks the witnesses and writes stronger lower bounds,
their consequences and synchronized paper claims. The explicit circulants
cover parameters in arXiv:0801.3773, Table 6. The binary length-28 construction
uses arXiv:quant-ph/9608006, Table II and Theorem 12. Two shortenings of the
binary length-30 graph are checked directly so the proof graph remains
acyclic even with historical bounds retained.
