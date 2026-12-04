/- SPDX-License-Identifier: MIT -/
import CertBounds.F4Linear
import CertBounds.PropagationReplay

namespace CertBounds.F4Linear
open Spec Module
variable {n : ℕ}

theorem omega_inverse {n : ℕ} (v : Pauli 2 2 n) :
    omegaScale (omegaScale v) + omegaScale v = v := by
  rw [omega_sq]
  calc
    (omegaScale v + v) + omegaScale v = (omegaScale v + omegaScale v) + v := by abel
    _ = v := by rw [vector_add_self, zero_add]

theorem omega_mem_iff {S : Submodule (ZMod 2) (Pauli 2 2 n)} (hS : OmegaClosed S)
    (v : Pauli 2 2 n) : omegaScale v ∈ S ↔ v ∈ S := by
  constructor
  · intro hv
    rw [← omega_inverse v]
    exact S.add_mem (hS _ hv) hv
  · exact hS v

/-- Adjoin a complete F₄ line, as two prime-field lines. -/
def pairSpace (S : Submodule (ZMod 2) (Pauli 2 2 n)) (v : Pauli 2 2 n) :=
  (S ⊔ (ZMod 2) ∙ v) ⊔ (ZMod 2) ∙ omegaScale v

theorem le_pairSpace (S : Submodule (ZMod 2) (Pauli 2 2 n)) (v : Pauli 2 2 n) :
    S ≤ pairSpace S v := le_sup_left.trans le_sup_left

theorem mem_pairSpace (S : Submodule (ZMod 2) (Pauli 2 2 n)) (v : Pauli 2 2 n) :
    v ∈ pairSpace S v := by
  have h : (ZMod 2) ∙ v ≤ pairSpace S v := le_sup_right.trans le_sup_left
  exact h (Submodule.mem_span_singleton_self v)

theorem omega_mem_pairSpace (S : Submodule (ZMod 2) (Pauli 2 2 n)) (v : Pauli 2 2 n) :
    omegaScale v ∈ pairSpace S v := by
  have h : (ZMod 2) ∙ omegaScale v ≤ pairSpace S v := le_sup_right
  exact h (Submodule.mem_span_singleton_self _)

theorem omegaClosed_pairSpace {S : Submodule (ZMod 2) (Pauli 2 2 n)}
    (hS : OmegaClosed S) (v : Pauli 2 2 n) : OmegaClosed (pairSpace S v) := by
  change pairSpace S v ≤ (pairSpace S v).comap omegaLinear
  apply sup_le
  · apply sup_le
    · exact fun w hw => le_pairSpace S v (hS w hw)
    · apply Submodule.span_le.mpr
      intro w hw
      have he : w = v := Set.mem_singleton_iff.mp hw
      subst w
      exact omega_mem_pairSpace S v
  · apply Submodule.span_le.mpr
    intro w hw
    have he : w = omegaScale v := Set.mem_singleton_iff.mp hw
    subst w
    change omegaScale (omegaScale v) ∈ pairSpace S v
    rw [omega_sq]
    exact Submodule.add_mem _ (omega_mem_pairSpace S v) (mem_pairSpace S v)

/-- The two new vectors are independent even modulo a closed subspace. -/
theorem omega_notMem_sup {S : Submodule (ZMod 2) (Pauli 2 2 n)}
    (hS : OmegaClosed S) {v : Pauli 2 2 n} (hv : v ∉ S) :
    omegaScale v ∉ S ⊔ (ZMod 2) ∙ v := by
  intro h
  obtain ⟨s,hs,w,hw,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have ha : a = 0 ∨ a = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
  rcases ha with rfl | rfl
  · simp only [zero_smul, add_zero] at he
    exact hv ((omega_mem_iff hS v).mp (he ▸ hs))
  · simp only [one_smul] at he
    have he' := congrArg omegaScale he
    rw [omega_add, omega_sq, add_comm (omegaScale v) v] at he'
    exact hv ((add_right_cancel he') ▸ hS s hs)

theorem rank_sup_line {S : Submodule (ZMod 2) (Pauli 2 2 n)}
    {v : Pauli 2 2 n} (hv : v ∉ S) :
    finrank (ZMod 2) (S ⊔ (ZMod 2) ∙ v : Submodule (ZMod 2) (Pauli 2 2 n)) = finrank (ZMod 2) S + 1 := by
  have hr := Submodule.finrank_sup_add_finrank_inf_eq S ((ZMod 2) ∙ v)
  rw [(Submodule.disjoint_span_singleton_of_notMem hv).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (show v ≠ 0 from fun he => hv (he ▸ S.zero_mem))] at hr
  exact hr

theorem pairSpace_rank {S : Submodule (ZMod 2) (Pauli 2 2 n)}
    (hS : OmegaClosed S) {v : Pauli 2 2 n} (hv : v ∉ S) :
    finrank (ZMod 2) (pairSpace S v) = finrank (ZMod 2) S + 2 := by
  rw [pairSpace, rank_sup_line (omega_notMem_sup hS hv), rank_sup_line hv]

theorem pairSpace_isotropic {S : Submodule (ZMod 2) (Pauli 2 2 n)}
    (hS : OmegaClosed S) (hiso : S ≤ normalizer S)
    {v : Pauli 2 2 n} (hv : v ∈ normalizer S) :
    pairSpace S v ≤ normalizer (pairSpace S v) := by
  have hP := Symplectic.isotropic_sup_line (sympBil 2 2 n) symp_alt S hiso hv
  apply Symplectic.isotropic_sup_line (sympBil 2 2 n) symp_alt _ hP
  change omegaScale v ∈ normalizer (S ⊔ (ZMod 2) ∙ v)
  rw [normalizer_sup]
  refine ⟨omegaClosed_normalizer hS v hv, ?_⟩
  intro w hw
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  change sympBil 2 2 n (a • v) (omegaScale v) = 0
  simp [symp_omega]

/-- A positive encoded dimension leaves room for one complete F₄ line. -/
theorem subcode_space {k : ℕ} (C : AdditiveStabilizerCode 2 2 n k)
    (hS : OmegaClosed C.S) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ T : Submodule (ZMod 2) (Pauli 2 2 n),
      OmegaClosed T ∧ C.S ≤ T ∧ T ≤ normalizer T ∧
      finrank (ZMod 2) T = 2 * (n - (k-1)) := by
  have hlarge : finrank (ZMod 2) C.S < finrank (ZMod 2) (normalizer C.S) := by
    rw [finrank_normalizer, C.rank]
    omega
  have hex : ∃ v ∈ normalizer C.S, v ∉ C.S := by
    by_contra h
    push Not at h
    have := Submodule.finrank_mono h
    omega
  obtain ⟨v,hv,hn⟩ := hex
  refine ⟨pairSpace C.S v, omegaClosed_pairSpace hS v, le_pairSpace _ _,
    pairSpace_isotropic hS (le_normalizer C) hv, ?_⟩
  rw [pairSpace_rank hS hn, C.rank]
  omega

end CertBounds.F4Linear
