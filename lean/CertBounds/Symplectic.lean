/- SPDX-License-Identifier: MIT -/
import CertBounds.Singleton
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic

namespace CertBounds
open Spec Module
variable {p m n k : ℕ} [Fact p.Prime]

lemma finrank_pauli : finrank (ZMod p) (Pauli p m n) = 2 * m * n := by
  simp [Module.finrank_pi_fintype, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card]
  ring

lemma symp_alt (v : Pauli p m n) : symp v v = 0 := by
  simp [symp, mul_comm]

lemma symp_neg_swap (u v : Pauli p m n) : symp u v = -symp v u := by
  unfold symp
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma symp_nondegenerate : (sympBil p m n).Nondegenerate := by
  have hr : ∀ v : Pauli p m n, (∀ w, symp w v = 0) → v = 0 := by
    intro v hv
    ext i j
    · have h := hv (fun a => (0, fun b => if a = i then if b = j then 1 else 0 else 0))
      simpa [symp, ite_mul] using h
    · have h := hv (fun a => ((fun b => if a = i then if b = j then 1 else 0 else 0), 0))
      simpa [symp, ite_mul] using h
  constructor
  · intro v hv
    apply hr v
    intro w
    rw [symp_neg_swap, show symp v w = 0 from hv w]
    simp
  · exact hr

/-- The normalizer in the pinned Pauli model, as a subspace. -/
def normalizer (S : Submodule (ZMod p) (Pauli p m n)) := LinearMap.BilinForm.orthogonal (sympBil p m n) S

@[simp] lemma mem_normalizer {S : Submodule (ZMod p) (Pauli p m n)} {v : Pauli p m n} :
    v ∈ normalizer S ↔ ∀ w ∈ S, symp w v = 0 := Iff.rfl

lemma normalizer_antitone {S T : Submodule (ZMod p) (Pauli p m n)} (h : S ≤ T) :
    normalizer T ≤ normalizer S := LinearMap.BilinForm.orthogonal_le (B := sympBil p m n) h

lemma normalizer_normalizer (S : Submodule (ZMod p) (Pauli p m n)) :
    normalizer (normalizer S) = S :=
  LinearMap.BilinForm.orthogonal_orthogonal symp_nondegenerate
    (show (sympBil p m n).IsAlt from symp_alt).isRefl S

lemma finrank_normalizer (S : Submodule (ZMod p) (Pauli p m n)) :
    finrank (ZMod p) (normalizer S) = 2 * m * n - finrank (ZMod p) S := by
  rw [normalizer, LinearMap.BilinForm.finrank_orthogonal symp_nondegenerate, finrank_pauli]

lemma le_normalizer (C : AdditiveStabilizerCode p m n k) : C.S ≤ normalizer C.S :=
  fun v hv w hw => C.isotropic w hw v hv

lemma normalizer_sup (S T : Submodule (ZMod p) (Pauli p m n)) :
    normalizer (S ⊔ T) = normalizer S ⊓ normalizer T := by
  ext v
  constructor
  · intro h
    exact ⟨normalizer_antitone le_sup_left h, normalizer_antitone le_sup_right h⟩
  · rintro ⟨hS,hT⟩ w hw
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hw
    change sympBil p m n (s+t) v = 0
    have hs0 : symp s v = 0 := hS s hs
    have ht0 : symp t v = 0 := hT t ht
    simp only [map_add, LinearMap.add_apply, sympBil_apply, hs0, ht0, add_zero]

lemma normalizer_inf (S T : Submodule (ZMod p) (Pauli p m n)) :
    normalizer (S ⊓ T) = normalizer S ⊔ normalizer T := by
  have he := normalizer_sup (normalizer S) (normalizer T)
  rw [normalizer_normalizer, normalizer_normalizer] at he
  rw [← he, normalizer_normalizer]

@[simp] lemma normalizer_top : normalizer (⊤ : Submodule (ZMod p) (Pauli p m n)) = ⊥ := by
  rw [normalizer, LinearMap.BilinForm.orthogonal_top_eq_bot symp_nondegenerate]

end CertBounds
