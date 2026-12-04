# L3 replay of a lower-bound propagation DAG

Design only. This note proposes new Lean definitions, construction lemmas, and
Python integration; it does not implement a replay checker or confer L3 status
on any cell. The arithmetic follows
[`propagation-purity-pure-to.md`](propagation-purity-pure-to.md) and
[`propagation.py`](../../src/certbounds/propagation.py). The construction
references are [arXiv:quant-ph/9608006](https://arxiv.org/abs/quant-ph/9608006),
Theorem 6, and
[arXiv:quant-ph/9703048](https://arxiv.org/abs/quant-ph/9703048).

## Statements must carry purity of the same witness

A node represents one code-existence statement. Leaves refer to kernel-checked
seed theorems. Each internal node applies one lower-direction rule to one
earlier node. An integer `pure_to` records a lower bound on the weight of every
nonzero stabilizer vector; a separate infinity constructor represents a
trivial stabilizer. Thus the mathematical type is `ℕ∞`, with finite values
serialized as integers. This is the Phase 1 guarantee, not a promise that every
intermediate cell has `distance_mode: pure`.

For `k = 0`, `Spec.LowerBound` cannot express the registry's pure-distance
convention. With prime `p`, positive `m`, and `k ≤ n`, the rank and isotropy
conditions make a `k = 0` stabilizer Lagrangian. Its normalizer equals itself,
so the set quantified over by `Spec.DistAtLeast` is empty. A theorem of type
`Spec.LowerBound p m n 0 d` therefore supplies no pure-distance guarantee.

Add the following definition in a **new** module, for example
`CertBounds/PropagationSpec.lean`, importing `CertBounds.Pure`. Leave the pinned
`Spec.lean` and `Comparator.lean` unchanged:

```lean
def PureLowerBound (p m n d₀ : ℕ) : Prop :=
  ∃ C : CertBounds.Spec.AdditiveStabilizerCode p m n 0,
    CertBounds.Pure.PureDistAtLeast C.S d₀
```

For infinity-valued bookkeeping, define `StabilizerPureTo S t` by
`∀ v ∈ S, v ≠ 0 → t ≤ (Spec.wt v : ℕ∞)`. Define the analogous
`DegenerateDistTo S d` over normalizer vectors outside `S`. Use:

```lean
def HasCodeWithPurity (p m n k : ℕ) (d pure_to : ℕ∞) : Prop :=
  ∃ C : CertBounds.Spec.AdditiveStabilizerCode p m n k,
    (if k = 0 then StabilizerPureTo C.S d
     else DegenerateDistTo C.S d) ∧
    StabilizerPureTo C.S pure_to
```

Both guarantees concern the **same** existential witness. Separate existence
of a distant code and a pure code is insufficient. For finite `d`, this
predicate projects to `Spec.LowerBound` when `k > 0` and to `PureLowerBound`
when `k = 0`. An infinity purity guarantee is equivalent to `S = ⊥`.

A degenerate-distance seed theorem alone supplies purity only to 1. To start a
chain with `pure_to = d`, export a strengthened seed theorem proving the pure
normalizer statement, or a theorem of `HasCodeWithPurity` directly. The F16 witness checker exports
`CertBounds.Witnesses.q4_n11_k3_pure_normalizer`, which proves that every
nonzero normalizer vector of its particular stabilizer has weight at least 5,
alongside the exact `q4_n11_k3_d_lower` theorem. A future replay seed adapter
should package that same stabilizer with both guarantees. Merely attaching the integer 5 to the
latter declaration would not establish the stronger premise.

## Proposed construction lemmas

The following are proposed signatures, not compiled declarations. Assume
`[Fact p.Prime]`, `0 < m`, `1 ≤ n`, and `k ≤ n`. The distance inputs in registry
nodes are positive finite naturals; their coercions below have type `ℕ∞`.
Purity inputs may be infinite. Define

```lean
def puncturePurity (n k : ℕ) (t : ℕ∞) : ℕ∞ :=
  if k = n - 1 then ⊤ else max 1 (t - 1)
```

Here `n` is the parent length, so `k = n - 1` means that the derived code has
`k = n'`. Subtraction satisfies `⊤ - 1 = ⊤`. Check the trivial-stabilizer case
before finite subtraction, as Phase 1 does.

Lengthening has the implication

```lean
HasCodeWithPurity p m n k d t →
  0 < k → 1 ≤ d' → d' ≤ d →
  HasCodeWithPurity p m (n + 1) k d' 1
```

Append a qudit in a fixed state. On Pauli spaces take the old stabilizer direct
sum a local Lagrangian of dimension `m`. This raises stabilizer rank by `m`,
preserves isotropy, and leaves the encoded dimension unchanged. A normalizer
vector outside the new stabilizer has an old component outside the old
stabilizer; deleting the appended coordinate cannot raise its weight.
The ancilla introduces a weight-one stabilizer vector, giving the guarantee
1. Require `k > 0` and a degenerate derived mode, matching Phase 1.

Puncturing has the implication

```lean
HasCodeWithPurity p m n k d t →
  2 ≤ n → 1 ≤ k → k ≤ n - 1 → 2 ≤ d →
  1 ≤ d' → d' ≤ d - 1 →
  HasCodeWithPurity p m (n - 1) k d' (puncturePurity n k t)
```

The construction is a symplectic reduction followed by coordinate deletion,
not the unrestricted image of `S` under deletion. Here is the rank argument
that the Lean proof must supply. At the deleted coordinate let `Vᵢ` be its
`2m`-dimensional local symplectic space, `U = S ∩ Vᵢ`, and `W` the local
projection of `S`. The assumption `d ≥ 2` implies `W⊥ = U`: any weight-one
normalizer vector must lie in `S`. Choose a local Lagrangian `L` containing
`U`. Then `L ⊆ W`, and the image of
`T = S ∩ {v | vᵢ ∈ L}` after deletion has dimension
`dim S - m`; its projection kernel is `U`. Local pairings on `L` vanish,
so the image is isotropic. A child normalizer vector has a parent normalizer
lift with its deleted coordinate in `L`. If the child lies outside the child
stabilizer, that lift lies outside `S`. Weight drops by at most one.

Every nonzero child stabilizer vector has a nonzero parent stabilizer lift,
so its weight is at least `t - 1`, and independently at least 1. If the child
has `k = n'`, its rank is zero and its purity is infinite. These facts give
`puncturePurity`. Formalization must include the normalizer-lifting lemma,
the projection/kernel dimension calculation, and the finite-weight argument
for `t = ⊤`; integer arithmetic alone proves none of them.

Subcoding has the implication

```lean
HasCodeWithPurity p m n k d t →
  1 ≤ k → 1 ≤ d' → d' ≤ d →
  (k = 1 → d' ≤ t) →
  HasCodeWithPurity p m n (k - 1) d' (min t d)
```

For a lower-direction subcode the stabilizer **grows**. Choose an isotropic
`m`-dimensional subspace of the nondegenerate quotient `N(S) / S` and let
`S'` be its inverse image. Then
`S ⊆ S' ⊆ N(S') ⊆ N(S)`, and `dim S' = dim S + m`.
For prime local dimension this is a one-dimensional extension. For `q = 4`
it adds two dimensions over `F₂`, or one over `F₄` in a compatible linear
model. Equivalently, `S` has codimension `m` in `S'` over `F_p`.
Taking a codimension-one subspace **of** `S` would enlarge the normalizer and
increase `k`; it proves the opposite direction and cannot justify this rule.

A child normalizer vector outside `S'` is outside `S`, so it retains the
parent degenerate-distance bound. A nonzero vector of `S'` either belongs to
`S`, with weight at least `t`, or belongs to `N(S) \ S`, with weight at least
the parent distance `d`. Hence the purity guarantee is `min t d`, using the
premise value rather than a weakened child value. When `k = 1`, the child is
Lagrangian: its pure distance is at least `d'` only if both `d' ≤ d` and
`d' ≤ t`. Its serialized mode must be pure. This is exactly the Phase 1
guard on the transition to `k = 0`.

The additive constructions above describe proposed existence proofs. Replay
must also retain Phase 1's **scope** restrictions: puncturing and subcoding
currently require prime `q` with a stabilizer premise, or an
`fq_linear_stabilizer` premise at non-prime `q`. If a derived record claims a
linear or CSS family, carry a refined `HasCodeWithPurityIn family ...` predicate
whose existential witness includes the relevant structure, and prove that
the chosen construction preserves it. A family label is not evidence. At
`q = 4`, this means supplying a compatible `F₄` action and form when the
linear-family route is used. An additive existence theorem can always target
the broader additive family, but cannot silently supply narrower-family
claims. Lengthening has its own existing family-closure restrictions.

At `q = 4` the refined predicate is `F4Linear.LinearHasCodeWithPurity`, which
adds `OmegaClosed C.S` to the same-witness distance/purity predicate. The
linear rule lemmas (`LinearPropagation.lean`) keep the additive distance and
purity arithmetic and guards, and additionally show that the chosen
constructions are ω-closed: the Z-type ancillary Lagrangian for lengthening,
an isotropic F₄ line `span{v, ω v}` for subcode, and an ω-closed local
Lagrangian between `S.comap insert` and `S.map last` for puncturing.
`LinearReplayQ4.lean` mirrors `ReplayQ4.lean`; the registry binding checks
that both replays have the same nodes, steps and seeds. The L3 obligation for
a lower bound is generated from the scope family, so an
`fq_linear_stabilizer` scope requires a linear declaration and an
`fq2_hermitian` scope requires the Hermitian-family declaration.

## Certificate format and replay invariant

Use a finite seed enumeration tied to actual Lean declarations, with a
proved statement for every constructor. A string naming a theorem is only
serialization metadata until the generator resolves and checks its exact
type. Store seed parameters, scope, distance mode, and their proved purity
guarantee; check these against each referenced leaf.

Represent a tree initially by an inductive `PropagationCert`; its constructors
are a seed, lengthening of a parent, puncturing of a parent, and subcoding of a
parent. Serialize sharing as `List Node`, with a selected root index. Every
internal `Node` has one parent index, its rule tag, `(p,m,n,k,d,pure_to)`, and
scope/mode metadata. Require the parent index to be strictly less than the
node's index. Leaves have no parent. This topological order excludes cycles
and permits multiple children to reuse a parent proof.

A decidable `replay : List Node → Bool` checks, in order:

1. Every node has valid prime-power parameters, positive finite distance,
   valid scope and mode, and either an integer purity guarantee or infinity.
2. Each leaf exactly matches an allowed seed statement, including purity.
3. Each internal node references an earlier node, preserves `p,m`, satisfies
   the corresponding rule's parameter and scope conditions, and has the
   correct purity arithmetic. Require equality to the computed purity in
   the initial format; allow explicitly proved weakening only later.
4. A subcode reaching `k = 0` passes the parent-purity comparison and uses
   pure mode. Lengthening and puncturing do not accept a `k = 0` premise.

Reject malformed or out-of-range indices before lookup; default values must
never turn a missing parent into a seed. Store infinity with a tagged value,
not a floating-point infinity or a sentinel integer. The Lean computation
does not require `Classical` instances; existential code constructions may
use classical linear algebra in the soundness proof.

The proof invariant for a successfully checked prefix is that **every** node
in the prefix has its `HasCodeWithPurityIn` statement. Induct on the list:
resolve a seed proof or use the already-proved parent statement and one of
the three construction lemmas. This yields the proposed theorem

```lean
replay cert = true →
  root < cert.length →
  HasCodeWithPurityIn (cert[root].family)
    (cert[root].p) (cert[root].m) (cert[root].n) (cert[root].k)
    (cert[root].d) (cert[root].pure_to)
```

The displayed indexing is schematic; an implementation should use a bounded
index or `getElem` with its explicit bound proof. Reject an empty certificate
and a missing root. The final exported theorem projects to the canonical
finite-distance statement appropriate to `k`.

## Comparator and Python integration

For `k > 0`, export a theorem whose stored type is exactly
`Spec.LowerBound p m n k d`; feed that declaration and the independently
generated canonical statement to `#certbounds_l3_check`. The comparator uses
syntactic type equality and an allow-list of foundational dependencies. A theorem with an undischarged
checker assumption will fail this exact-type requirement.

For `k = 0`, export the new `PureLowerBound` type. The current degenerate
lower-bound route is not an acceptable comparator obligation for a pure
cell. Generate the new pure statement explicitly, with positive/negative
controls that distinguish it from vacuous `Spec.LowerBound ... 0 ...`.
The pinned comparator can compare a new imported type without changing its
implementation. Existing pure Singleton **upper** statements are separate
and already have their own `PureUpperBound` route.

Python integration needs a reviewed new certificate kind for DAG replay, or
an explicitly supported `lean_theorem` route with archived DAG data and its
Lean theorem. Today `l3_obligation` accepts only
`closed_form_bound` / `quantum_singleton` on `d_upper`; it fails closed on
`lean_theorem` and on lower-direction propagation. `canonical_statement`
also currently generates `Spec.LowerBound` for lower bounds at `k = 0`, so
the new route must fix that semantic mismatch before enabling such records.
Keep unsupported combinations closed until their canonical statements,
certificate validation, CI import/build, and comparator controls exist.

The Python generator should archive the canonical node list and its digest,
resolve cell/pointer references to exact nodes, and bind the root's parameters,
scope, mode, value, theorem name, and source revision to the record. Existing
cycle checks and active/historical premise rules remain applicable. Replay
cannot promote an L2 leaf by changing its trust label; all leaves used for an
L3 root need Lean evidence. A proof of a finite replay computation must be
checked in the kernel, and the exact root theorem must pass the comparator.

## Phase 1 target chains

The four pure `k = 0` examples are `q4-n6-k0 ≥ 2`, `q4-n7-k0 ≥ 3`,
`q4-n8-k0 ≥ 4`, and `q4-n11-k0 ≥ 5`. Intended chains, with arrows pointing
from the derived node to its premise, are:

```text
q4-n6-k0 ≥ 2 ← subcode q4-n6-k1 ≥ 2
              ← puncturing q4-n7-k1 ≥ 3
              ← puncturing q4-n8-k1 ≥ 4
              ← puncturing q4-n9-k1 ≥ 5 (pure seed)

q4-n7-k0 ≥ 3 ← subcode q4-n7-k1 ≥ 3
q4-n8-k0 ≥ 4 ← subcode q4-n8-k1 ≥ 4

q4-n11-k0 ≥ 5 ← subcode q4-n11-k1 ≥ 5
               ← subcode q4-n11-k2 ≥ 5 (pure seed)
```

The first chain carries purity guarantees `5 → 4 → 3 → 2`, and the subcode
leaves retain the corresponding guarantee. The second carries at least 5
through both subcodes. These examples require their own L3 seed and family
evidence; the proposed `q4-n11-k3` theorem does not automatically supply either
listed seed. The target chains remain L2 until all needed seed proofs and
construction lemmas are checked.

Acceptance should include a successful root comparison, a wrong-distance
comparison, missing/forward/cyclic parent controls, a purity-poisoned chain
after lengthening, a failed `k = 1 → 0` purity guard, false seed metadata,
infinity serialization, and wrong pure/degenerate mode controls. These are
future replay tests; none are reported as executed here.

Review form: design author self-review against the current Phase 1 checker
and pinned Lean definitions; no independent mathematical review has run.
