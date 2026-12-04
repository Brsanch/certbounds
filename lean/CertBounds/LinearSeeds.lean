/- SPDX-License-Identifier: MIT -/
import CertBounds.F4Linear
import CertBounds.Witnesses.Q4N9K1
import CertBounds.Witnesses.Q4N11K2
import CertBounds.Witnesses.Q4N11K3

namespace CertBounds.F4Linear
open Spec AdditiveWitness

theorem additive_sound_linear {n sS sN k d t : ℕ} (W : Data n sS sN)
    (h : check W k d t = true) (hclosed : OmegaClosed (spanWords W.stab)) :
    LinearPureLowerBound n k d := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp,hs⟩,hn⟩,hiso⟩,horth⟩,hsub⟩,hi⟩,hc⟩ := h
  have hrS := spanWords_rank W.stab W.stabRank hs
  have hrN := spanWords_rank W.norm W.normRank hn
  have hle := orthogonal_spans W.stab W.norm horth
  have heq : normalizer (spanWords W.stab) = spanWords W.norm := by
    apply (Submodule.eq_of_le_of_finrank_le hle ?_).symm
    rw [finrank_normalizer, hrS, hrN]
    omega
  have his := orthogonal_spans W.stab W.stab hiso
  -- The checked coefficient rows additionally identify the stabilizer inside the candidate normalizer.
  have _hinc : spanWords W.stab ≤ spanWords W.norm := by
    rw [spanWords_eq_span]
    apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    exact ⟨W.stabInNorm i, hsub i⟩
  refine ⟨⟨spanWords W.stab, (fun u hu v hv => his hv u hu), hrS.trans hp.2.1⟩, hclosed, ?_⟩
  exact normalizer_distance W heq hi hc hp.2.2.1

theorem spanWords_omegaClosed {n r : ℕ} (G : Fin r → PW n)
    (h : ∀ i, omegaScale (decode (G i)) ∈ spanWords G) : OmegaClosed (spanWords G) := by
  rw [spanWords_eq_span]
  apply omegaClosed_span
  rintro v ⟨i,rfl⟩
  simpa only [← spanWords_eq_span] using h i

open FiniteFields HermitianWitness

/-- The witness encoder is linear over F₁₆ as well as over F₂. -/
def encodeF16 {n r : ℕ} (G : Fin r → Word n) : Word r →ₗ[F16] Word n where
  toFun := HermitianWitness.encode G
  map_add' a b := by ext i; simp [HermitianWitness.encode, add_mul, Finset.sum_add_distrib]
  map_smul' a b := by ext i; simp [HermitianWitness.encode, Finset.mul_sum, mul_assoc]

theorem stabilizer_hermitian_family {r t : ℕ} (W : HermitianWitness.Data r t)
    (hs : Structural W) : HermitianFamily (stabilizer W) := by
  refine ⟨LinearMap.range (encodeF16 W.G), ?_, ?_⟩
  · rintro u ⟨a,rfl⟩ v ⟨b,rfl⟩
    change hermitian (HermitianWitness.encode W.G a) (HermitianWitness.encode W.G b) = 0
    rw [hermitian_encode_left]
    simp [hermitian_encode_right, hs.2.2.1]
  · ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨HermitianWitness.encode W.G a, ⟨a,rfl⟩, rfl⟩
    · rintro ⟨u,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩

theorem hermitian_sound_linear {r t k : ℕ} (W : HermitianWitness.Data r t)
    (certs : List (HermitianWitness.InfoCert (r+t) t)) (h : HermitianWitness.check W k certs = true) :
    LinearPureLowerBound (r+t) k (r+1) := by
  simp only [HermitianWitness.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,hrank⟩,hi⟩,hc⟩ := h
  exact ⟨⟨stabilizer W, stabilizer_isotropic W hs, (stabilizer_rank W hs).trans hrank⟩,
    (stabilizer_hermitian_family W hs).omegaClosed,
    HermitianWitness.normalizer_distance W hs certs hi hc⟩

end CertBounds.F4Linear

namespace CertBounds.Witnesses
open Spec AdditiveWitness F4Linear
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Q4N9K1

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair0 :
    omegaScale (decode (witness.stab 0)) = decode (witness.stab 1) ∧
    omegaScale (decode (witness.stab 1)) =
      decode (witness.stab 0) + decode (witness.stab 1) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair1 :
    omegaScale (decode (witness.stab 2)) = decode (witness.stab 3) ∧
    omegaScale (decode (witness.stab 3)) =
      decode (witness.stab 2) + decode (witness.stab 3) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair2 :
    omegaScale (decode (witness.stab 4)) = decode (witness.stab 5) ∧
    omegaScale (decode (witness.stab 5)) =
      decode (witness.stab 4) + decode (witness.stab 5) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair3 :
    omegaScale (decode (witness.stab 6)) = decode (witness.stab 7) ∧
    omegaScale (decode (witness.stab 7)) =
      decode (witness.stab 6) + decode (witness.stab 7) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair4 :
    omegaScale (decode (witness.stab 8)) = decode (witness.stab 9) ∧
    omegaScale (decode (witness.stab 9)) =
      decode (witness.stab 8) + decode (witness.stab 9) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair5 :
    omegaScale (decode (witness.stab 10)) = decode (witness.stab 11) ∧
    omegaScale (decode (witness.stab 11)) =
      decode (witness.stab 10) + decode (witness.stab 11) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair6 :
    omegaScale (decode (witness.stab 12)) = decode (witness.stab 13) ∧
    omegaScale (decode (witness.stab 13)) =
      decode (witness.stab 12) + decode (witness.stab 13) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair7 :
    omegaScale (decode (witness.stab 14)) = decode (witness.stab 15) ∧
    omegaScale (decode (witness.stab 15)) =
      decode (witness.stab 14) + decode (witness.stab 15) := by decide +kernel

theorem stabilizer_omegaClosed : OmegaClosed (spanWords witness.stab) := by
  apply spanWords_omegaClosed
  have hgen (j) : decode (witness.stab j) ∈ spanWords witness.stab := by
    rw [spanWords_eq_span]
    exact Submodule.subset_span (Set.mem_range_self j)
  intro i
  fin_cases i
  · change omegaScale (decode (witness.stab (0 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair0.1]
    exact hgen 1
  · change omegaScale (decode (witness.stab (1 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair0.2]
    exact Submodule.add_mem _ (hgen 0) (hgen 1)
  · change omegaScale (decode (witness.stab (2 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair1.1]
    exact hgen 3
  · change omegaScale (decode (witness.stab (3 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair1.2]
    exact Submodule.add_mem _ (hgen 2) (hgen 3)
  · change omegaScale (decode (witness.stab (4 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair2.1]
    exact hgen 5
  · change omegaScale (decode (witness.stab (5 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair2.2]
    exact Submodule.add_mem _ (hgen 4) (hgen 5)
  · change omegaScale (decode (witness.stab (6 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair3.1]
    exact hgen 7
  · change omegaScale (decode (witness.stab (7 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair3.2]
    exact Submodule.add_mem _ (hgen 6) (hgen 7)
  · change omegaScale (decode (witness.stab (8 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair4.1]
    exact hgen 9
  · change omegaScale (decode (witness.stab (9 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair4.2]
    exact Submodule.add_mem _ (hgen 8) (hgen 9)
  · change omegaScale (decode (witness.stab (10 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair5.1]
    exact hgen 11
  · change omegaScale (decode (witness.stab (11 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair5.2]
    exact Submodule.add_mem _ (hgen 10) (hgen 11)
  · change omegaScale (decode (witness.stab (12 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair6.1]
    exact hgen 13
  · change omegaScale (decode (witness.stab (13 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair6.2]
    exact Submodule.add_mem _ (hgen 12) (hgen 13)
  · change omegaScale (decode (witness.stab (14 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair7.1]
    exact hgen 15
  · change omegaScale (decode (witness.stab (15 : Fin 16))) ∈ spanWords witness.stab
    rw [omega_pair7.2]
    exact Submodule.add_mem _ (hgen 14) (hgen 15)

end Q4N9K1

namespace Q4N11K2

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair0 :
    omegaScale (decode (witness.stab 0)) = decode (witness.stab 1) ∧
    omegaScale (decode (witness.stab 1)) =
      decode (witness.stab 0) + decode (witness.stab 1) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair1 :
    omegaScale (decode (witness.stab 2)) = decode (witness.stab 3) ∧
    omegaScale (decode (witness.stab 3)) =
      decode (witness.stab 2) + decode (witness.stab 3) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair2 :
    omegaScale (decode (witness.stab 4)) = decode (witness.stab 5) ∧
    omegaScale (decode (witness.stab 5)) =
      decode (witness.stab 4) + decode (witness.stab 5) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair3 :
    omegaScale (decode (witness.stab 6)) = decode (witness.stab 7) ∧
    omegaScale (decode (witness.stab 7)) =
      decode (witness.stab 6) + decode (witness.stab 7) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair4 :
    omegaScale (decode (witness.stab 8)) = decode (witness.stab 9) ∧
    omegaScale (decode (witness.stab 9)) =
      decode (witness.stab 8) + decode (witness.stab 9) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair5 :
    omegaScale (decode (witness.stab 10)) = decode (witness.stab 11) ∧
    omegaScale (decode (witness.stab 11)) =
      decode (witness.stab 10) + decode (witness.stab 11) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair6 :
    omegaScale (decode (witness.stab 12)) = decode (witness.stab 13) ∧
    omegaScale (decode (witness.stab 13)) =
      decode (witness.stab 12) + decode (witness.stab 13) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair7 :
    omegaScale (decode (witness.stab 14)) = decode (witness.stab 15) ∧
    omegaScale (decode (witness.stab 15)) =
      decode (witness.stab 14) + decode (witness.stab 15) := by decide +kernel

/-- One archived generator pair; this decision only checks two words. -/
theorem omega_pair8 :
    omegaScale (decode (witness.stab 16)) = decode (witness.stab 17) ∧
    omegaScale (decode (witness.stab 17)) =
      decode (witness.stab 16) + decode (witness.stab 17) := by decide +kernel

theorem stabilizer_omegaClosed : OmegaClosed (spanWords witness.stab) := by
  apply spanWords_omegaClosed
  have hgen (j) : decode (witness.stab j) ∈ spanWords witness.stab := by
    rw [spanWords_eq_span]
    exact Submodule.subset_span (Set.mem_range_self j)
  intro i
  fin_cases i
  · change omegaScale (decode (witness.stab (0 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair0.1]
    exact hgen 1
  · change omegaScale (decode (witness.stab (1 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair0.2]
    exact Submodule.add_mem _ (hgen 0) (hgen 1)
  · change omegaScale (decode (witness.stab (2 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair1.1]
    exact hgen 3
  · change omegaScale (decode (witness.stab (3 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair1.2]
    exact Submodule.add_mem _ (hgen 2) (hgen 3)
  · change omegaScale (decode (witness.stab (4 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair2.1]
    exact hgen 5
  · change omegaScale (decode (witness.stab (5 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair2.2]
    exact Submodule.add_mem _ (hgen 4) (hgen 5)
  · change omegaScale (decode (witness.stab (6 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair3.1]
    exact hgen 7
  · change omegaScale (decode (witness.stab (7 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair3.2]
    exact Submodule.add_mem _ (hgen 6) (hgen 7)
  · change omegaScale (decode (witness.stab (8 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair4.1]
    exact hgen 9
  · change omegaScale (decode (witness.stab (9 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair4.2]
    exact Submodule.add_mem _ (hgen 8) (hgen 9)
  · change omegaScale (decode (witness.stab (10 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair5.1]
    exact hgen 11
  · change omegaScale (decode (witness.stab (11 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair5.2]
    exact Submodule.add_mem _ (hgen 10) (hgen 11)
  · change omegaScale (decode (witness.stab (12 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair6.1]
    exact hgen 13
  · change omegaScale (decode (witness.stab (13 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair6.2]
    exact Submodule.add_mem _ (hgen 12) (hgen 13)
  · change omegaScale (decode (witness.stab (14 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair7.1]
    exact hgen 15
  · change omegaScale (decode (witness.stab (15 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair7.2]
    exact Submodule.add_mem _ (hgen 14) (hgen 15)
  · change omegaScale (decode (witness.stab (16 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair8.1]
    exact hgen 17
  · change omegaScale (decode (witness.stab (17 : Fin 18))) ∈ spanWords witness.stab
    rw [omega_pair8.2]
    exact Submodule.add_mem _ (hgen 16) (hgen 17)

end Q4N11K2

theorem q4_n9_k1_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 9 1 5 :=
  additive_sound_linear Q4N9K1.witness Q4N9K1.checked Q4N9K1.stabilizer_omegaClosed

theorem q4_n11_k2_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 11 2 5 :=
  additive_sound_linear Q4N11K2.witness Q4N11K2.checked Q4N11K2.stabilizer_omegaClosed

theorem q4_n11_k3_hermitian_family :
    CertBounds.F4Linear.HermitianFamily (HermitianWitness.stabilizer q4Witness) :=
  stabilizer_hermitian_family q4Witness q4_structure

theorem q4_n11_k3_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 11 3 5 :=
  hermitian_sound_linear q4Witness q4Info q4_check

end CertBounds.Witnesses
