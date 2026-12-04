import CertBounds.LinearSeeds

namespace CertBounds.F4Linear
open Spec

/-- Hermitian-family existence with pure distance: the stabilizer is the psi-image of an
F16-linear Hermitian self-orthogonal subspace. -/
def HermitianPureLowerBound (n k d : ℕ) : Prop :=
  ∃ C : AdditiveStabilizerCode 2 2 n k,
    HermitianFamily C.S ∧ Pure.NormalizerPureDistAtLeast C.S d

theorem HermitianPureLowerBound.to_linear {n k d : ℕ} (h : HermitianPureLowerBound n k d) :
    LinearPureLowerBound n k d := by
  obtain ⟨C, hH, hd⟩ := h
  exact ⟨C, hH.omegaClosed, hd⟩

theorem hermitian_sound_hermitian {r t k : ℕ} (W : HermitianWitness.Data r t)
    (certs : List (HermitianWitness.InfoCert (r+t) t)) (h : HermitianWitness.check W k certs = true) :
    HermitianPureLowerBound (r+t) k (r+1) := by
  simp only [HermitianWitness.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,hrank⟩,hi⟩,hc⟩ := h
  exact ⟨⟨HermitianWitness.stabilizer W, HermitianWitness.stabilizer_isotropic W hs, (HermitianWitness.stabilizer_rank W hs).trans hrank⟩,
    stabilizer_hermitian_family W hs,
    HermitianWitness.normalizer_distance W hs certs hi hc⟩

end CertBounds.F4Linear

namespace CertBounds.Witnesses
open CertBounds.F4Linear

theorem q4_n11_k3_hermitian : CertBounds.F4Linear.HermitianPureLowerBound 11 3 5 :=
  hermitian_sound_hermitian q4Witness q4Info q4_check

end CertBounds.Witnesses
