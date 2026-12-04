# Shortening, pure k = 0 puncturing, and direct sums

Source: arXiv:quant-ph/9608006, Theorem 6 and section 4.

## Rules

| rule | premise | derived | guards | derived `pure_to` |
|---|---|---|---|---|
| `puncturing` at k = 0 (Thm 6(d)) | pure [[n, 0, d]] | pure [[n-1, 0, d']] | n >= 2, d >= 2, d' <= d - 1; non-prime q needs an F_q-linear premise | max(1, pure_to - 1) |
| `shortening` (Thm 6(b)) | [[n, k, d]] with `pure_to >= d` | degenerate [[n-1, k+1, d']] | n >= 2, k + 1 <= n - 1, d >= 2, d' <= d - 1; same family rule | d - 1 (infinity if k + 1 = n - 1) |
| `direct_sum` (section 4) | [[n1, k1, d1]], [[n2, k2, d2]] | [[n1+n2, k1+k2, d']] | d' <= min(d1, d2); pure exactly when k1 + k2 = 0; k_i = 0 premises must be pure | min(pure_to1, pure_to2) |

The existing puncturing rule name covers k = 0 because Theorem 6(d) has no k > 0
requirement; only the derived distance mode changes (pure at k = 0). Shortening and
direct sums are lower-direction only.

Shortening needs normalizer purity at the premise distance: degenerate distance d
plus stabilizer purity `pure_to >= d` gives it (`Replay.to_pureLowerBound`), so the
guard is the purity inequality, not the distance-mode label.

Families: the derived family may be `additive_stabilizer` / `general_quantum`, or
`fq_linear_stabilizer` when every premise is F_q-linear. Hermitian and CSS labels
are not propagated by these rules (the Lean proofs cover omega-closure only).

## Two premises in the registry (schema 1.2, backward compatible)

`PropagationSpec` keeps `parent_cell_id` required and gains an optional
`second_parent_cell_id`, required exactly when `rule == "direct_sum"` and forbidden
otherwise (`allOf` if/then/else). `direct_sum` and `shortening` require
`direction: lower`. Every record valid before this change stays valid, so
`schema_version` stays `"1.2"`: the change only adds an optional property and two
enum values. A separate field was chosen over a `parent_cell_ids` list so that the
first premise is not stored twice and every existing reader of `parent_cell_id`
still sees a real premise.

The graph validator adds both premises as edges (cycle detection), validates every
pair of premise candidates with `validate_direct_sum_step`, and takes the minimum of
the premise purities. Trust monotonicity is against the weaker premise.

## Lean

* `PropagationExtra.lean` (generic p, m): `puncturing_gen` (no k >= 1 hypothesis),
  `shortening`, `directSum` (`PauliBlock.lean` block join), `of_lower`.
* `LinearPropagationExtra.lean`: the same three constructions preserve omega-closure.
* `ReplayStep.lean` / `LinearReplayStep.lean`: `Rule.shortening`, the lifted puncturing
  guard, `checkSum` / `sum_sound` (two premises), and `Meta.HoldsAt p m` /
  `step_sound_at` / `sum_sound_at` for the qubit replay.
* The replays are generated from the recorded steps by `scripts/lean_replay_sync.py`
  (`generate`), and replayed cells are promoted with `promote --lean-commit <sha>`.
  `certbounds.lean_replay` binds the replay to the registry: both summands of a direct
  sum must match the recorded premises and be L3 for a derived L3 bound.
