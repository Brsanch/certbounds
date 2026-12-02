/-
SPDX-License-Identifier: MIT

Non-vacuity check for `CertBounds.Spec`: the definitions admit a code, so
`UpperBound` is not trivially true. The zero stabilizer on one qubit encodes
`k = 1` with distance `1`, hence `UpperBound 2 1 1 1 0` is false.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CertBounds.Spec

namespace CertBounds.Sanity

open Spec

/-- The trivial `[[1, 1, 1]]_2` code. -/
def trivialCode : AdditiveStabilizerCode 2 1 1 1 where
  S := ⊥
  isotropic := by
    intro u hu v hv
    rw [Submodule.mem_bot] at hu hv
    subst hu hv
    simp [symp]
  rank := by simp

theorem trivialCode_dist : DistAtLeast trivialCode.S 1 := by
  classical
  intro v _ hv
  have hne : v ≠ 0 := fun h => hv (by simp [trivialCode, h])
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hne (funext fun i => by
      by_contra hi
      exact h ⟨i, hi⟩)
  unfold wt
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

theorem lowerBound_trivial : LowerBound 2 1 1 1 1 := ⟨trivialCode, trivialCode_dist⟩

theorem not_upperBound_zero : ¬ UpperBound 2 1 1 1 0 := fun h => h trivialCode trivialCode_dist

end CertBounds.Sanity
