/- SPDX-License-Identifier: MIT -/
import CertBounds.Symplectic

namespace CertBounds.Split
open Spec Module
variable {p m n : ℕ} [Fact p.Prime]

/-- Delete the last qudit. -/
def drop : Pauli p m (n+1) →ₗ[ZMod p] Pauli p m n where
  toFun v i := v i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Project onto the last qudit, using the same Pauli model at length one. -/
def last : Pauli p m (n+1) →ₗ[ZMod p] Pauli p m 1 where
  toFun v _ := v (Fin.last n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reassemble the two coordinate blocks. -/
def join (u : Pauli p m n) (a : Pauli p m 1) : Pauli p m (n+1) := Fin.snoc u (a 0)

@[simp] lemma drop_join (u : Pauli p m n) (a : Pauli p m 1) : drop (join u a) = u := by
  ext i : 1
  simp [drop, join]

@[simp] lemma last_join (u : Pauli p m n) (a : Pauli p m 1) : last (join u a) = a := by
  ext i : 1
  have : i = 0 := Subsingleton.elim _ _
  subst i
  simp [last, join]

@[simp] lemma join_drop_last (v : Pauli p m (n+1)) : join (drop v) (last v) = v := by
  ext i : 1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [join, last]
  · simp [join, drop]

lemma symp_split (v w : Pauli p m (n+1)) :
    symp v w = symp (drop v) (drop w) + symp (last v) (last w) := by
  simp only [symp, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add, drop, last,
    LinearMap.coe_mk, AddHom.coe_mk]

lemma weight_split (v : Pauli p m (n+1)) :
    wt v = wt (drop v) + wt (last v) := by
  classical
  simp only [wt, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_castSucc,
    Fin.sum_univ_zero, zero_add, drop, last, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

lemma weight_last_le_one (v : Pauli p m (n+1)) : wt (last v) ≤ 1 := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The split map is a linear equivalence. -/
def equiv : Pauli p m (n+1) ≃ₗ[ZMod p] Pauli p m n × Pauli p m 1 where
  toFun v := (drop v, last v)
  invFun v := join v.1 v.2
  left_inv := join_drop_last
  right_inv v := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CertBounds.Split
