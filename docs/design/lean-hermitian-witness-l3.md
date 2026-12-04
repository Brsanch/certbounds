# Kernel replay of an F16 Hermitian witness

The declaration `CertBounds.Witnesses.q4_n11_k3_d_lower` has the exact type
`CertBounds.Pure.PureLowerBound 2 2 11 3 5`. The witness uses the Hermitian matrix
in `sha256:a3f119a7cc222f6d0cfc56bbd2d0077c80965e94658df03ecaac8642ae19d047`.
No registry record or Python certificate route is changed by these modules.

## Field and coordinate conventions

`FiniteFields.lean` defines F16 by polynomial-basis integers 0 through 15,
with addition and multiplication tables for F₂[x]/(x⁴+x+1). `elt` constructs
an encoded field element; ordinary ring numerals instead mean prime-field
casts. The commutative ring laws, characteristic two, nonzero inverses,
conjugation as the fourth power, trace formula, and trace nondegeneracy are
proved by finite kernel computation. Matrix replay uses list folds, with
a proved equality to the mathematical finset sum, to reduce kernel cost.
The fixed subring of conjugation is F4, with elements encoded by 0, 1, 6, and 7; its generator satisfies
x²+x+1 = 0.

The table `psi` is the supplied F₂-linear bijection from F16 to two X bits
and two Z bits. The checker proves its local form identity with
`Tr(7 a conj(b))`, then sums that identity over qudits. The bijection takes
zero to zero and preserves qudit weight. The polynomial basis is {1,2,4,8}
in the integer encoding.

## Reusable systematic certificate

`HermitianWitness.Data r t` contains `r` generators on `r+t` coordinates
and a candidate dual basis of size `t`. The generator head block and dual
tail block must be identity matrices. These are explicit rank certificates:
the head restriction is a left inverse for generator encoding. The binary
stabilizer dimension is therefore `4*r`. This implementation uses that
systematic certificate instead of the supplied 16-by-16 binary inverse.
It supports systematic F16 witnesses with distance `r+1`; arbitrary distance
parameters and non-systematic rank certificates are outside this version.

Each `InfoCert (r+t) t` carries `t` coordinate indices and a square F16
left inverse. The checker verifies the coordinate-by-basis identity
`inverse * M = I`, where `M[i,j] = D[j,coord[i]]`. The concrete data retains
all 330 supplied `(B,L)` entries. Their stored convention was `L Mᵀ = I`;
the decoder transposes L and the kernel checks `Lᵀ M = I` independently.
No unproved transpose-inversion claim is used.

Coverage is a separate computational obligation. The checker enumerates
all length-`t` sublists of `List.finRange (r+t)` and requires an equal
coordinate list in the certificate. Every `t`-element finset has such a list:
filter the full coordinate list by membership; its length is its cardinality.
Thus every `t`-element finset must be the image of a certificate's coordinate
function.
The proof `coverage_sound` converts a successful boolean check to exactly
that statement. Certificate count alone is insufficient. Malformed typed
certificates can pass only if they still meet all structural, inverse, and
coverage obligations; the concrete integer tables are decoded into bounded
field elements and coordinate indices. The separate theorem
`q4_tables_well_formed` checks all raw matrix dimensions, entry bounds, the
330-entry count, and increasing information-set coordinates, ensuring the
concrete decoder needs neither default values nor modular wrapping.

`check` verifies systematic rank blocks, generator self-orthogonality,
generator/dual orthogonality, the parameter equation
`4*r = 2*((r+t)-k)`, every inverse, and coverage. Its theorem `sound` has no
undischarged mathematical hypotheses beyond `check = true`.

## Soundness from the pinned specification

The stabilizer is the range of the F₂-linear map obtained by F16 generator
encoding followed by coordinatewise Psi. `stabilizer_eq_span` identifies it
with the F₂-span of the `4*r` Psi-images of polynomial-basis multiples of the
generators. Injectivity of head restriction and the four-dimensional F₂
local space prove the rank. Hermitian self-orthogonality and the form identity
prove isotropy.

For the converse complement inclusion, test orthogonality against every
F16 scalar multiple of each generator. The checked trace-detection lemma
forces each full F16 Hermitian syndrome to vanish. `normalizer_iff` records
the equivalence. The systematic dual tail block gives a candidate expansion
of any vector in that complement; subtracting it leaves a zero tail, and
the systematic generator head forces the residual head to vanish.

If a nonzero normalizer vector had weight at most `r`, it would vanish on
at least `t` coordinates. Choose a `t`-element subset of those zero
coordinates, use coverage to find its certificate, and apply its checked
left inverse to the dual-basis coefficient vector. All coefficients vanish,
a contradiction. Thus every nonzero normalizer vector has weight at least
`r+1`, including stabilizer vectors. This is the pure statement exported by
`q4_n11_k3_d_lower`. Its degenerate consequence follows from
`Pure.lowerBound_of_pureLowerBound`, since an operator outside the stabilizer
cannot be zero. The pointwise theorem `q4_n11_k3_pure_normalizer` describes
the same normalizer distance for the explicit witness.

At `k = 0`, `Pure.normalizer_eq_self_of_k_eq_zero` proves that the normalizer
is the stabilizer itself, by nondegeneracy and dimension. The theorem
`Pure.pureLowerBound_k0_iff` identifies the exported pure existence statement
with a nonzero-stabilizer weight bound. No logical-distance statement at
`k = 0` is used to certify pure distance.

`Spec.lean` and `Comparator.lean` remain unchanged. Computational checks use
constructive decidability and kernel `decide`. Classical linear algebra is
confined to proofs. There is no external solver or compiler trust step.

## Verification

Verified on 2026-12-03 using Lean 4.29.0 and the existing mathlib cache.
Wall-clock timings include elaboration and kernel checking:

- `time lake env lean CertBounds/FiniteFields.lean`: 15.82 seconds.
- `time lake env lean CertBounds/HermitianWitness.lean`: 4.14 seconds.
- `time lake build CertBounds.Witnesses.Q4N11K3`: 93.82 seconds.
- `time lake build CertBounds`: 3.60 seconds after the module builds.

The full library build exited 0, with no mathlib rebuild and no warnings.
A direct Lean replay of the concrete module during development took 97.81
seconds; its inverse and coverage proofs each depended only on `propext`.

`#print axioms CertBounds.Witnesses.q4_n11_k3_d_lower` reports exactly
`[propext, Classical.choice, Quot.sound]`. The comparator emitted
`CERTBOUNDS_L3_OK CertBounds.Witnesses.q4_n11_k3_d_lower` for
`Spec.LowerBound 2 2 11 3 5` in that earlier run (exit 0; 3.66 seconds).
The current exported type is the pure statement above; comparator validation
for the current implementation must use that type. The negative control
with distance 6 emitted `CERTBOUNDS_L3_FAIL` for a statement mismatch and
exited 1. All computational obligations are discharged; there are no
remaining proof gaps for this seed.

The forbidden-construct scan returned no matches. The literal generator
matrix matches the archived JSON certificate; all dual and information-set
tables match the supplied data exactly. Pinned files, dependency manifests,
and registry/Python sources were unchanged. Python test suites and the
registry merge gate were not run in this Lean-only builder pass.

The house standards check reported no blocking failures. Its existing
nonblocking findings were the missing house-playbook link in the agent
entry file and the local feature branch having no upstream. No commits,
tags, or pushes were made.

## Additive witnesses and propagation

`AdditiveWitness.lean` checks arbitrary binary stabilizer and normalizer
bases on ququarts. A local symbol stores two X bits and two Z bits in the
archived polynomial basis; these are Pauli labels, so multiplication in F16
plays no role. The kernel checks the local symplectic table, both independent
coordinate-rank certificates, isotropy, stabilizer/normalizer orthogonality,
and the supplied stabilizer-in-normalizer coefficients. Dimension and
nondegeneracy identify the candidate normalizer with the full complement.

Information sets contain qudit lists, binary coordinate lists inside those
qudits, and binary left inverses. Packed XOR evaluates matrix products; a
proved bitwise identity connects the packed calculation to multiplication
over F₂, and every cached packed restriction row is checked against the
original decoded words. Coverage enumerates all length-`t` sublists. A
low-weight normalizer element vanishes on one covered information set,
whose inverse forces its coefficients to vanish. Both new seeds export
`Pure.PureLowerBound`: `q4_n9_k1_d_lower` and `q4_n11_k2_d_lower`, with distance
5. The two archived generator spans were independently recomputed over F₂.

`PropagationReplay.lean` carries distance and stabilizer purity on one code
witness. It treats `k = 0` by stabilizer weight, and represents infinite
purity by `WithTop ℕ`. Lengthening uses a local Lagrangian direct summand;
puncturing intersects with the inverse image of a local Lagrangian before
deleting a coordinate, with proved normalizer lifting and rank-nullity;
subcoding enlarges the stabilizer by `m` prime-field dimensions. A subcode
reaching `k = 0` requires the parent purity to meet the child distance. The
lengthening and subcode lemmas explicitly require valid `k ≤ n` parameters,
which the pinned structure itself does not enforce. The construction lemmas
also allow child distance zero; the registry step checker requires positive
finite distances. The proofs work for
prime `p`, including characteristic two.

`ReplayQ4.lean` composes these rules along the 33 recorded descendant links.
Its optional-parent step checker rejects missing premises, incorrect
parameter/distance changes, incorrect modes, and insufficient parent purity.
Every accepted step still requires a proof of the parent's existence. The
exports are explicit compositions; there is no serialized indexed-DAG loader.
Registry records and Python routing are handled separately.

The theorems described above establish **additive-family existence**. They
were superseded for the family-scoped records by the F₄-linear refinement
below.

## F₄-linear refinement

`F4Linear.lean` defines multiplication by ω on the polynomial-basis
coordinates of F₄, as an F₂-linear endomorphism of the Pauli space, and
`OmegaClosed S` (S is closed under ω). It proves ω² + ω + 1 = 0,
symplectic adjointness, `symp v (ω v) = 0`, that ω has no nonzero fixed
vector, and that ω-closure passes to normalizers and to spans whose
generators have ω-multiples in the span. The refined statements are

- `F4Linear.LinearLowerBound n k d`: an additive stabilizer code with
  ω-closed stabilizer and the degenerate distance bound;
- `F4Linear.LinearPureLowerBound n k d`: the same with pure distance;
- `F4Linear.HermitianPureLowerBound n k d` (`HermitianLower.lean`): the
  stabilizer is the ψ-image of an F₁₆-linear Hermitian self-orthogonal
  subspace, with pure distance. Hermitian-family membership implies
  ω-closure through the kernel-checked identity `ψ (ω a) = ω · ψ a`.

Each refined predicate implies the corresponding additive statement.

Seeds (`LinearSeeds.lean`): q4-n9-k1 and q4-n11-k2 are ω-closed by separate
kernel checks on each generator pair (ω·row₂ᵢ = row₂ᵢ₊₁,
ω·row₂ᵢ₊₁ = row₂ᵢ + row₂ᵢ₊₁). q4-n11-k3 is `HermitianFamily` by
construction of its F₁₆-linear encoder, hence ω-closed.

Rules (`F4Extension.lean`, `F4Local.lean`, `LinearPropagation.lean`):

- Lengthening appends the Z-type local Lagrangian {X part = 0}, which is
  ω-closed.
- Subcode adjoins an isotropic F₄ line: for v ∈ N(S) \ S,
  T = S ⊔ span{v, ω v} is ω-closed, isotropic, and has F₂-dimension
  dim S + 2, because ω v ∈ S + F₂·v would force v ∈ S.
- Puncturing chooses an ω-closed local Lagrangian L with U ≤ L ≤ W.
  When the closed isotropic U is nonzero it already has F₂-dimension two
  and is such a Lagrangian; when U = 0 the Z-type Lagrangian is used.

`LinearReplayQ4.lean` composes these rules along the same 36 nodes as
`ReplayQ4.lean` and exports `CertBounds.LinearReplay.q4_n<n>_k<k>_f4_linear`
with the linear statement matching each record's distance mode.

Review form: implementation checks and Lean kernel/comparator verification.
No independent mathematical review has run in this implementation pass.
