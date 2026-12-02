/-
SPDX-License-Identifier: MIT

Trusted specification for CertBounds L3 statements.

This file is pinned by SHA-256 in `src/certbounds/lean_l3.py`. The L3
comparator checks every L3 theorem against a statement generated from the
cell's parameters using only the definitions below, so any change here must
be reviewed and the pin updated deliberately.

Model. A qudit of local dimension `q = p^m` (`p` prime) carries an `X` part
and a `Z` part in `F_p^m`; a Pauli operator on `n` qudits, up to phase, is a
vector in `F_p^(2mn)`. The symplectic form is the standard qudit-local form
`Σ_i Σ_j (x_ij z'_ij - z_ij x'_ij)`. Any nondegenerate qudit-local alternating
`F_p`-form (for example the trace-symplectic form used for `F_q`-additive
codes) is carried to this one by a per-qudit change of basis, which preserves
qudit weights, so every additive stabilizer code in the CertBounds v1.2 sense
corresponds to an `AdditiveStabilizerCode` with the same `n`, `k`, and
distance.

An additive stabilizer code `[[n, k]]_q` is an isotropic `F_p`-subspace `S`
of dimension `m (n - k)`. Its (degenerate) distance is at least `d` when
every operator in the symplectic complement `N(S)` but outside `S` has qudit
weight at least `d`. For `k = 0` CertBounds uses pure distance instead; that
convention is not modelled here, and the comparator refuses `k = 0` cells.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Fin

namespace CertBounds.Spec

/-- Pauli operators (up to phase) on `n` qudits with `q = p^m`. -/
abbrev Pauli (p m n : ℕ) : Type := Fin n → (Fin m → ZMod p) × (Fin m → ZMod p)

/-- Qudit-local symplectic form. -/
def symp {p m n : ℕ} (u v : Pauli p m n) : ZMod p :=
  ∑ i, ∑ j, ((u i).1 j * (v i).2 j - (u i).2 j * (v i).1 j)

open Classical in
/-- Qudit weight: the number of qudits on which `v` acts nontrivially. -/
noncomputable def wt {p m n : ℕ} (v : Pauli p m n) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- Degenerate distance at least `d`: every element of `N(S) \ S` has weight `≥ d`. -/
def DistAtLeast {p m n : ℕ} (S : Submodule (ZMod p) (Pauli p m n)) (d : ℕ) : Prop :=
  ∀ v : Pauli p m n, (∀ w ∈ S, symp w v = 0) → v ∉ S → d ≤ wt v

/-- An additive stabilizer code with parameters `[[n, k]]_(p^m)`. -/
structure AdditiveStabilizerCode (p m n k : ℕ) where
  S : Submodule (ZMod p) (Pauli p m n)
  isotropic : ∀ u ∈ S, ∀ v ∈ S, symp u v = 0
  rank : Module.finrank (ZMod p) S = m * (n - k)

/-- Upper bound `d ≤ u`: no additive stabilizer `[[n, k]]_(p^m)` code has distance `≥ u + 1`. -/
def UpperBound (p m n k u : ℕ) : Prop :=
  ∀ C : AdditiveStabilizerCode p m n k, ¬ DistAtLeast C.S (u + 1)

/-- Lower bound `d ≥ d₀`: some additive stabilizer `[[n, k]]_(p^m)` code has distance `≥ d₀`. -/
def LowerBound (p m n k d₀ : ℕ) : Prop :=
  ∃ C : AdditiveStabilizerCode p m n k, DistAtLeast C.S d₀

end CertBounds.Spec
