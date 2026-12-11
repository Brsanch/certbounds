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

For binary linear stabilizers the checker also accepts a general tableau,
including positive k. On T the syndrome map has matrix given by the
`2t` columns for those sites, with X and Z swapped locally. Column swaps
preserve rank. Full column rank on **every** such support therefore excludes
all nonzero normalizer words of weight below d, including stabilizer words.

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
