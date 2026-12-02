# graph_state_selfdual_v1 class-existence encoding

This note pins the DIMACS emission used by `class_nonexistence_lrat`
certificates with `encoding_profile: graph_state_selfdual_v1`. An
UNSAT cake_lpr proof against the CI-regenerated CNF establishes that no
code in the encoded class has distance at least `d_target`, hence
`d_upper = d_target - 1` (v1.2).

## Scope

The profile is defined only for:

- prime fields: `field_spec.m == 1` and `parameters.q == field_spec.p`
- `parameters.k == 0`
- `parameters.distance_mode == "pure"`
- `parameters.d_target >= 2`
- `nonexistence_unsat.code_family` in `{graph_state, additive_stabilizer}`

Other schema-listed profiles (`systematic_rref_pivots_v1`,
`canonical_seed_cubes_v1`) fail closed until their DIMACS contracts are
pinned the same way. Multi-case certificates (`len(cases) >= 2`) also
fail closed: the schema requires `cover_tautology_lrat_sha256`, but the
cover CNF itself is not pinned, so CertBounds will not treat a case
split as a complete class cover.

## Mathematical contract

A k=0 additive stabilizer over a prime field F_p is represented by a
symmetric adjacency matrix Γ ∈ F_p^{n×n} (diagonal included). The
associated stabilizer is

    S(v) = X(v) Z(Γ v)    for v ∈ F_p^n,

i.e. generator i has X-part e_i and Z-part equal to row i of Γ. This
is a full-rank abelian stabilizer (the X-block is the identity), so it
describes a unique [[n, 0, d]]_p code whose distance is the minimum
symplectic weight of S(v) over v ≠ 0.

Every k=0 additive stabilizer state over a prime field is local-Clifford
equivalent to a (weighted) graph state, and local Clifford preserves
((n, d)). Therefore UNSAT of this encoding is nonexistence of any
additive stabilizer [[n, 0, d_target]]_p code, not merely of a graph
state already written in this normal form. The same CNF is emitted for
`code_family: graph_state` and `code_family: additive_stabilizer`.

The formula is SAT iff there exists a symmetric Γ such that every
nonzero v has wt(S(v)) ≥ d_target.

## Variables (allocation order)

1. Off-diagonal upper-triangle entries Γ_{ij} for 0 ≤ i < j < n, in
   lexicographic order on (i, j). Each entry is a p-bit one-hot F_p
   tuple allocated by `_CnfBuilder.alloc_fp` (ALO plus lexicographic
   AMO, same as qecc-dist-cnf-v1.2 Variant 2).
2. Diagonal entries Γ_{ii} for i = 0, …, n−1, each likewise one-hot.

`fixed_entries` may pin Γ_{row,col} = Γ_{col,row} = val by a unit
clause on the corresponding one-hot literal. Only `part ∈ {x, z}` is
accepted (the two parts are treated identically as adjacency pins);
`part: h` is reserved for fq2_hermitian encodings.

## Constraints, per canonical vector

Enumerate every nonzero v ∈ F_p^n whose first nonzero coordinate is 1,
in lexicographic order on (v_0, …, v_{n-1}) obtained by big-endian
base-p decomposition of `idx = 1, …, p^n − 1`. Scalar multiples are
omitted because wt(S(λv)) = wt(S(v)) for λ ≠ 0.

For each such v and each qudit j:

- z_j = (Γ v)_j is the F_p sum of v_i · Γ_{ij} over i with v_i ≠ 0,
  using the same one-hot scale-and-add gadgets as qecc-dist-cnf-v1.2
  Variant 2 (`scale_onehot`, then p² clauses per addition).
- The support bit w_j is constantly true when v_j ≠ 0, constantly false
  when v_j = 0 and z_j is the constant 0, and otherwise equivalent to
  (z_j ≠ 0).

Require n_const_true + sum(w_vars) ≥ d_target. If this is already
implied, emit nothing. If it is impossible, emit a two-clause
contradiction on a fresh variable. Otherwise, with m = |T| non-constant
support bits and need = d_target − n_const_true, every subset of T of
size m − need + 1 has at least one true bit; subsets are enumerated
with `itertools.combinations` on the qudit-order index list of T.

## Checking

CI regenerates the CNF from the certificate parameters and
`fixed_entries`, checks `expected_cnf_sha256`, and runs cake_lpr on the
referenced LRAT (local file or sha256-pinned Release asset). A hash
mismatch or a failed check is fatal.
