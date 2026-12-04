/- SPDX-License-Identifier: MIT -/
import CertBounds.F4Local

namespace CertBounds.F4Linear
open Spec Pure Module Replay
variable {n k d d' : ℕ}

/-- Distance, purity and F₄-linearity on the same stabilizer witness. -/
def LinearHasCodeWithPurity (n k d : ℕ) (t : WithTop ℕ) : Prop :=
  ∃ C : AdditiveStabilizerCode 2 2 n k,
    OmegaClosed C.S ∧ DistanceOK C.S k d ∧ StabilizerPureTo C.S t

lemma of_pure (h : LinearPureLowerBound n k d) : LinearHasCodeWithPurity n k d d := by
  obtain ⟨C,hclosed,hC⟩ := h
  refine ⟨C,hclosed, ?_, fun v hv hn => WithTop.coe_le_coe.mpr (hC v (le_normalizer C hv) hn)⟩
  by_cases hk : k = 0
  · simp only [DistanceOK, hk, if_pos]
    exact fun v hv hn => hC v (le_normalizer C hv) hn
  · simp only [DistanceOK, hk, if_false]
    exact fun v hv hn => hC v hv (fun hz => hn (hz ▸ C.S.zero_mem))

lemma to_lowerBound {t : WithTop ℕ} (h : LinearHasCodeWithPurity n k d t) (hk : 1 ≤ k) :
    LinearLowerBound n k d := by
  obtain ⟨C,hclosed,hd,_⟩ := h
  exact ⟨C,hclosed, by simpa [DistanceOK, show k ≠ 0 by omega] using hd⟩

lemma to_pureLowerBound_zero {t : WithTop ℕ} (h : LinearHasCodeWithPurity n 0 d t) :
    LinearPureLowerBound n 0 d := by
  obtain ⟨C,hclosed,hd,_⟩ := h
  refine ⟨C,hclosed,fun v hv hn => ?_⟩
  have hs : v ∈ C.S := normalizer_eq_self_of_k_eq_zero C ▸ hv
  exact (show PureDistAtLeast C.S d from by simpa [DistanceOK] using hd) v hs hn

lemma to_pureLowerBound {t : WithTop ℕ} (h : LinearHasCodeWithPurity n k d t)
    (ht : (d : WithTop ℕ) ≤ t) : LinearPureLowerBound n k d := by
  obtain ⟨C,hclosed,hd,hpur⟩ := h
  refine ⟨C,hclosed,fun v hv hn => ?_⟩
  by_cases hmem : v ∈ C.S
  · exact WithTop.coe_le_coe.mp (ht.trans (hpur v hmem hn))
  · exact distanceOK_degenerate C hd v hv hmem

/-- Add an isotropic F₄ line. The zero-dimensional child requires parent purity. -/
theorem subcode {t : WithTop ℕ} (h : LinearHasCodeWithPurity n k d t)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hdd : d' ≤ d)
    (hguard : k = 1 → (d' : WithTop ℕ) ≤ t) :
    LinearHasCodeWithPurity n (k-1) d' (min t (d : WithTop ℕ)) := by
  obtain ⟨C,hclosed,hd,hpur⟩ := h
  obtain ⟨T,hTclosed,hST,hT,hr⟩ := F4Linear.subcode_space C hclosed hk hkn
  have hNT : normalizer T ≤ normalizer C.S := normalizer_antitone hST
  have hTN : T ≤ normalizer C.S := hT.trans hNT
  have hdist := distanceOK_degenerate C hd
  have hp : StabilizerPureTo T (min t (d : WithTop ℕ)) := by
    intro v hv hn
    by_cases hmem : v ∈ C.S
    · exact (min_le_left _ _).trans (hpur v hmem hn)
    · exact (min_le_right _ _).trans (WithTop.coe_le_coe.mpr (hdist v (hTN hv) hmem))
  refine ⟨⟨T, (fun u hu v hv => hT hv u hu), hr⟩, hTclosed, ?_, hp⟩
  by_cases hz : k-1=0
  · simp only [DistanceOK, hz, if_pos]
    intro v hv hn
    have hgd := hguard (by omega)
    exact WithTop.coe_le_coe.mp ((le_min hgd (WithTop.coe_le_coe.mpr hdd)).trans (hp v hv hn))
  · simp only [DistanceOK, hz, if_false]
    intro v hv hn
    exact hdd.trans (hdist v (hNT hv) (fun hmem => hn (hST hmem)))

/-- Append the explicit Z-type ancillary Lagrangian; purity resets to one. -/
theorem lengthening {t : WithTop ℕ} (h : LinearHasCodeWithPurity n k d t)
    (hk : 0 < k) (hkn : k ≤ n) (hdd : d' ≤ d) :
    LinearHasCodeWithPurity (n+1) k d' 1 := by
  obtain ⟨C,hclosed,hd,_⟩ := h
  let L := zSpace
  have hL : L ≤ normalizer L := zSpace_isotropic
  have hrL : finrank (ZMod 2) L = 2 := zSpace_rank
  have hNL : normalizer L = L := zSpace_normalizer
  let T := appendSpace C.S L
  have hiso : T ≤ normalizer T := by
    rw [show T = appendSpace C.S L from rfl, append_normalizer]
    intro v hv
    exact mem_append.mpr ⟨le_normalizer C (mem_append.mp hv).1, hL (mem_append.mp hv).2⟩
  have hr : finrank (ZMod 2) T = 2 * (n+1-k) := by
    rw [append_rank, C.rank, hrL]
    have he : n+1-k = n-k+1 := by omega
    rw [he]
    ring
  refine ⟨⟨T, (fun u hu v hv => hiso hv u hu), hr⟩, omegaClosed_append hclosed zSpace_omegaClosed, ?_, ?_⟩
  · simp only [DistanceOK, show k ≠ 0 by omega, if_false]
    intro v hv hn
    have hparts : Split.drop v ∈ normalizer C.S ∧ Split.last v ∈ L := by
      have he := append_normalizer C.S L
      rw [hNL] at he
      exact mem_append.mp (he ▸ hv)
    have hnold : Split.drop v ∉ C.S := fun hm => hn (mem_append.mpr ⟨hm,hparts.2⟩)
    have hb := distanceOK_degenerate C hd (Split.drop v) hparts.1 hnold
    have hw := Split.weight_split v
    omega
  · intro v _ hn
    exact WithTop.coe_le_coe.mpr (weight_pos hn)

/-- Reduce along a closed local Lagrangian, then delete its coordinate. -/
theorem puncturing_succ {t : WithTop ℕ}
    (h : LinearHasCodeWithPurity (n+1) k d t)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hd2 : 2 ≤ d) (hdd : d' ≤ d-1) :
    LinearHasCodeWithPurity n k d' (puncturePurity (n+1) k t) := by
  obtain ⟨C,hclosed,hd,hpur⟩ := h
  have hdeg := distanceOK_degenerate C hd
  obtain ⟨L,hLclosed,hUL,hLW,hL,hrL,hNL⟩ := F4Linear.reduction_lagrangian C hclosed hdeg hd2
  let R := reducedSpace C.S L
  have hR := reduced_isotropic C L hL
  have hr : finrank (ZMod 2) R = 2*(n-k) := by
    have he := reduction_rank C hdeg hd2 L hUL hLW hrL
    have hsub : n+1-k = n-k+1 := by omega
    rw [C.rank, hsub, Nat.mul_add, Nat.mul_one] at he
    change finrank (ZMod 2) R + 2 = _ at he
    exact Nat.add_right_cancel he
  let child : AdditiveStabilizerCode 2 2 n k := ⟨R, (fun u hu v hv => hR hv u hu), hr⟩
  refine ⟨child, omegaClosed_reduced hclosed hLclosed, ?_, ?_⟩
  · simp only [DistanceOK, show k ≠ 0 by omega, if_false]
    intro v hv hn
    obtain ⟨w,hw,hdw,hlw⟩ := normalizer_lift C.S L hNL v hv
    have hnw : w ∉ C.S := by
      intro hmem
      apply hn
      exact Submodule.mem_map.mpr ⟨w,⟨hmem,hlw⟩,hdw⟩
    have he := hdeg w hw hnw
    have hwt := Split.weight_split w
    have hlast := Split.weight_last_le_one w
    rw [hdw] at hwt
    omega
  · intro v hv hn
    change v ∈ R at hv
    by_cases hzero : k = n
    · have hb : R = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hr,hzero,Nat.sub_self,Nat.mul_zero])
      exact False.elim (hn (by simpa [hb] using hv))
    · obtain ⟨w,hw,hdw⟩ := Submodule.mem_map.mp hv
      have hnw : w ≠ 0 := by intro hz; apply hn; rw [← hdw,hz,map_zero]
      have hpt := hpur w hw.1 hnw
      have hwt := Split.weight_split w
      have hlast := Split.weight_last_le_one w
      rw [hdw] at hwt
      have hpos := weight_pos hn
      cases t using WithTop.recTopCoe with
      | top => simp at hpt
      | coe r =>
        have hpr : r ≤ wt w := WithTop.coe_le_coe.mp hpt
        simp only [puncturePurity, Nat.add_sub_cancel, hzero, if_false, WithTop.map_coe]
        have hfinite : max 1 (r-1) ≤ wt v := by omega
        exact WithTop.coe_le_coe.mpr hfinite

/-- Registry-facing puncturing with the same distance and purity arithmetic. -/
theorem puncturing {t : WithTop ℕ} (h : LinearHasCodeWithPurity n k d t)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n-1) (hd2 : 2 ≤ d)
    (hdd : d' ≤ d-1) :
    LinearHasCodeWithPurity (n-1) k d' (puncturePurity n k t) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1, by omega⟩
  simpa using puncturing_succ h hk (by omega) hd2 hdd

end CertBounds.F4Linear
