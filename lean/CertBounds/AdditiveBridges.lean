/- SPDX-License-Identifier: MIT -/
import CertBounds.AdditiveWitness

namespace CertBounds.AdditiveWitness
open Spec FiniteFields

/-- The archive's four bits give every local Pauli exactly once. -/
theorem loc_bijective : Function.Bijective loc := by decide

@[simp] theorem loc_zero : loc 0 = 0 := by decide

@[simp] theorem decode_zero {n : ℕ} : decode (0 : PW n) = 0 := by
  funext i
  exact loc_zero

/-- All four binary coordinates vanish exactly when the local symbol vanishes. -/
theorem loc_zero_iff_bits : ∀ a : F16,
    loc a = 0 ↔ ∀ j : Fin 4, bit a.val j.val = 0 := by decide

/-- The noncomputable weight in the specification agrees with symbol support. -/
theorem decode_weight {n : ℕ} (v : PW n) :
    wt (decode v) = (Finset.univ.filter fun i => v i ≠ 0).card := by
  classical
  unfold wt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decode]
  exact not_congr (loc_eq_zero (v i))

/-- A zero qudit forces each of its binary coordinate restrictions to vanish. -/
theorem binaryCoord_zero_of_qudit_zero {n : ℕ} (v : Pauli 2 2 n) (c : Fin (4*n))
    (h : v ⟨c.val / 4, by omega⟩ = 0) : binaryCoord c v = 0 := by
  change localBit _ (v _) = 0
  rw [h, map_zero]

end CertBounds.AdditiveWitness
