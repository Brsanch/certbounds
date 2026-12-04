/- SPDX-License-Identifier: MIT -/
import CertBounds.LinearPropagation
import CertBounds.PropagationExtra

/-!
F₄-linear versions of puncturing at every `k`, shortening, the direct sum and the
degenerate seed lift. Each reuses the additive core lemma and adds ω-closure of the
named child stabilizer.
-/

namespace CertBounds.F4Linear
open Spec Pure Module Replay
variable {n k d d' : ℕ}

theorem omegaClosed_bot {a : ℕ} : OmegaClosed (⊥ : Submodule (ZMod 2) (Pauli 2 2 a)) := by
  intro w hw
  have hw0 : w = 0 := (Submodule.mem_bot (ZMod 2)).mp hw
  simp [hw0]

theorem omegaClosed_block {a b : ℕ} {S : Submodule (ZMod 2) (Pauli 2 2 a)}
    {T : Submodule (ZMod 2) (Pauli 2 2 b)} (hS : OmegaClosed S) (hT : OmegaClosed T) :
    OmegaClosed (Block.blockSpace S T) := by
  intro v hv
  rw [Block.mem_block] at hv ⊢
  exact ⟨hS _ hv.1, hT _ hv.2⟩

/-- Puncturing along a closed local Lagrangian, without the `1 ≤ k` restriction. -/
theorem puncturing_gen_succ {t : WithTop ℕ}
    (h : LinearHasCodeWithPurity (n+1) k d t)
    (hkn : k ≤ n) (hd2 : 2 ≤ d) (hdd : d' ≤ d-1) :
    LinearHasCodeWithPurity n k d' (puncturePurity (n+1) k t) := by
  obtain ⟨C,hclosed,hd,hpur⟩ := h
  obtain ⟨L,hLclosed,hUL,hLW,hL,hrL,hNL⟩ :=
    F4Linear.reduction_lagrangian C hclosed (distanceOK_degenerate C hd) hd2
  obtain ⟨C',hS,h1,h2⟩ := puncture_core C hd hpur hkn hd2 hdd L hUL hLW hL hrL hNL
  exact ⟨C', hS ▸ omegaClosed_reduced hclosed hLclosed, h1, h2⟩

theorem puncturing_gen {t : WithTop ℕ} (h : LinearHasCodeWithPurity n k d t)
    (hn : 2 ≤ n) (hkn : k ≤ n-1) (hd2 : 2 ≤ d) (hdd : d' ≤ d-1) :
    LinearHasCodeWithPurity (n-1) k d' (puncturePurity n k t) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact puncturing_gen_succ h (by omega) hd2 hdd

theorem puncturing_zero {t : WithTop ℕ} (h : LinearHasCodeWithPurity n 0 d t)
    (hn : 2 ≤ n) (hd2 : 2 ≤ d) (hdd : d' ≤ d-1) :
    LinearHasCodeWithPurity (n-1) 0 d' (puncturePurity n 0 t) :=
  puncturing_gen h hn (Nat.zero_le _) hd2 hdd

theorem shortening_succ {t : WithTop ℕ} (h : LinearHasCodeWithPurity (n+1) k d t)
    (hkn : k+1 ≤ n) (hd2 : 2 ≤ d) (ht : (d : WithTop ℕ) ≤ t) (hdd : d' ≤ d-1) :
    LinearHasCodeWithPurity n (k+1) d' (shortenPurity (n+1) k d) := by
  obtain ⟨C,hclosed,hd,hpur⟩ := h
  obtain ⟨C',hS,h1,h2⟩ := shorten_core C hd hpur hkn hd2 ht hdd
  exact ⟨C', hS ▸ omegaClosed_reduced hclosed omegaClosed_bot, h1, h2⟩

theorem shortening {t : WithTop ℕ} (h : LinearHasCodeWithPurity n k d t)
    (hn : 2 ≤ n) (hkn : k+1 ≤ n-1) (hd2 : 2 ≤ d) (ht : (d : WithTop ℕ) ≤ t)
    (hdd : d' ≤ d-1) :
    LinearHasCodeWithPurity (n-1) (k+1) d' (shortenPurity n k d) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact shortening_succ h (by omega) hd2 ht hdd

theorem directSum {n1 n2 k1 k2 d1 d2 : ℕ} {t1 t2 : WithTop ℕ}
    (h1 : LinearHasCodeWithPurity n1 k1 d1 t1) (h2 : LinearHasCodeWithPurity n2 k2 d2 t2)
    (hk1 : k1 ≤ n1) (hk2 : k2 ≤ n2) (hdd : d' ≤ min d1 d2) :
    LinearHasCodeWithPurity (n1+n2) (k1+k2) d' (min t1 t2) := by
  obtain ⟨C1,hc1,hd1,hp1⟩ := h1
  obtain ⟨C2,hc2,hd2,hp2⟩ := h2
  obtain ⟨C,hS,h,hp⟩ := directSum_core C1 C2 hd1 hp1 hd2 hp2 hk1 hk2 hdd
  exact ⟨C, hS ▸ omegaClosed_block hc1 hc2, h, hp⟩

lemma of_lower (h : LinearLowerBound n k d) (hk : 1 ≤ k) : LinearHasCodeWithPurity n k d 1 := by
  obtain ⟨C,hclosed,hC⟩ := h
  refine ⟨C, hclosed, ?_, fun v _ hn => WithTop.coe_le_coe.mpr (weight_pos hn)⟩
  rw [DistanceOK, if_neg (by omega)]
  exact hC

end CertBounds.F4Linear
