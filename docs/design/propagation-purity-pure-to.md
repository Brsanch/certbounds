# Stabilizer purity through lower propagation

For a stabilizer S, let delta(S) be the minimum symplectic weight of a nonzero
element, with delta({0}) = infinity. A witness is pure to weight t when
delta(S) >= t. `pure_to` tracks a lower bound on delta(S) for the witness behind
a certified distance lower bound; it is independent of whether an intermediate
record uses `distance_mode: degenerate`. See arXiv:quant-ph/9703048 and
arXiv:quant-ph/9608006, Theorem 6.

A non-propagation seed has `pure_to = infinity` when k = n, `pure_to = value`
when its distance mode is pure or k = 0, and `pure_to = 1` otherwise. The pure-mode
distance CNF excludes every nonzero normalizer vector below the target weight,
including stabilizer vectors, so it certifies this seed purity guarantee.

The lower-direction rules carry this guarantee as follows:

- Lengthening from [[n,k]] to [[n+1,k]] adds a weight-one ancilla stabilizer,
  resetting `pure_to` to 1.
- Puncturing to [[n-1,k]] lowers stabilizer weights by at most one, giving
  `max(1, parent_pure_to - 1)`. Infinity remains infinity.
- Subcoding to [[n,k-1]] adds stabilizer elements from the parent's logical
  normalizer cosets, whose weights are at least the premise distance value.
  The result has `min(parent_pure_to, premise_value)`.
- For puncturing and subcoding, a derived k = n stabilizer is trivial and has
  infinite purity.

Subcoding from k = 1 into k = 0 needs `parent_pure_to >= derived_value`, as well
as `derived_value <= premise_value`. The derived distance mode must remain
pure. A standalone validator call infers purity from the premise record when
no chain guarantee is supplied. The graph validator instead memoizes purity
along valid lower propagation chains, taking the largest guarantee among
valid premise candidates. Active bounds use active premises; historical bounds
may also use historical premises. Recursion stops on cycles, which retain their
separate cycle diagnostics.

Backfill and display closure carry purity with each BFS fact and retain facts
with different purity guarantees even at equal distance values. Into k = 0,
they propose the minimum of premise distance and available purity. Purity is
internal bookkeeping and does not change the stored bound schema or confer
certification on computed or literature display results.

Upper-direction contrapositives retain their existing acceptance rules and
require degenerate premise and derived distance modes. Pure shortening from
[[n,k,d]] to [[n-1,k+1,d-1]] is absent from the v1 rule set.

Backfill proposals are filtered against the propagation graph validator before
they are returned. The BFS can reach a cell through an alternative in-memory
chain that is purer than the bound recorded in the immediate premise cell (for
example when the recorded premise is a lengthening, which poisons purity). Since
a written `propagation_step` names only its immediate premise cell, a proposal is
kept only if the graph validator accepts it against the recorded bounds and the
other kept proposals.

So that such children are not lost, the backfill may also re-record a premise
cell whose active lower bound is an L2 `propagation_step` of the same value but
lower validator purity, replacing it by the purer in-memory step (the old step
moves to `history`). A purity rewrite is kept only when another proposal depends
on it; directly certified bounds and L3 bounds are never rewritten. Among
proposals of equal value and family the purer one is preferred.
