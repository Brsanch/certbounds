/- SPDX-License-Identifier: MIT -/
import CertBounds.F4Extension

namespace CertBounds.F4Linear
open Spec Module Replay
variable {n a b : ℕ}

theorem omegaClosed_map (f : Pauli 2 2 a →ₗ[ZMod 2] Pauli 2 2 b)
    (hf : ∀ v, f (omegaScale v) = omegaScale (f v))
    {S : Submodule (ZMod 2) (Pauli 2 2 a)} (hS : OmegaClosed S) : OmegaClosed (S.map f) := by
  rintro w ⟨v,hv,rfl⟩
  exact ⟨omegaScale v,hS v hv,hf v⟩

theorem omegaClosed_comap (f : Pauli 2 2 a →ₗ[ZMod 2] Pauli 2 2 b)
    (hf : ∀ v, f (omegaScale v) = omegaScale (f v))
    {S : Submodule (ZMod 2) (Pauli 2 2 b)} (hS : OmegaClosed S) : OmegaClosed (S.comap f) := by
  intro v hv
  change f (omegaScale v) ∈ S
  rw [hf]
  exact hS _ hv

theorem omegaClosed_inf {S T : Submodule (ZMod 2) (Pauli 2 2 n)}
    (hS : OmegaClosed S) (hT : OmegaClosed T) : OmegaClosed (S ⊓ T) :=
  fun v hv => ⟨hS v hv.1, hT v hv.2⟩

theorem drop_omega (v : Pauli 2 2 (n+1)) : Split.drop (omegaScale v) = omegaScale (Split.drop v) := rfl
theorem last_omega (v : Pauli 2 2 (n+1)) : Split.last (omegaScale v) = omegaScale (Split.last v) := rfl

theorem omega_join (u : Pauli 2 2 n) (v : Pauli 2 2 1) :
    omegaScale (Split.join u v) = Split.join (omegaScale u) (omegaScale v) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Split.join, omegaScale]

theorem insert_omega (v : Pauli 2 2 1) :
    insert (n := n) (omegaScale v) = omegaScale (insert v) := by
  change Split.join 0 (omegaScale v) = omegaScale (Split.join 0 v)
  rw [omega_join, omega_zero]

/-- The explicit |0⟩ ancillary stabilizer: X vanishes, Z is unrestricted. -/
def zSpace : Submodule (ZMod 2) (Pauli 2 2 1) where
  carrier := {v | ∀ i, (v i).1 = 0}
  zero_mem' := by intro i; rfl
  add_mem' := by intro u v hu hv i; simp [hu i,hv i]
  smul_mem' := by intro a v hv i; simp [hv i]

def zEmbed : (Fin 2 → ZMod 2) →ₗ[ZMod 2] Pauli 2 2 1 where
  toFun a _ := (0,a)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

theorem zEmbed_injective : Function.Injective zEmbed := by
  intro a b h
  exact congrArg (fun v : Pauli 2 2 1 => (v 0).2) h

theorem zSpace_range : zSpace = LinearMap.range zEmbed := by
  ext v
  constructor
  · intro hv
    refine ⟨(v 0).2, ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact Prod.ext (hv 0).symm rfl
  · rintro ⟨a,rfl⟩ i
    rfl

theorem zSpace_rank : finrank (ZMod 2) zSpace = 2 := by
  rw [zSpace_range, LinearMap.finrank_range_of_inj zEmbed_injective]
  simp

theorem zSpace_isotropic : zSpace ≤ normalizer zSpace := by
  intro v hv u hu
  change symp u v = 0
  simp [symp, show (u 0).1 = 0 from hu 0, show (v 0).1 = 0 from hv 0]

theorem zSpace_normalizer : normalizer zSpace = zSpace := by
  apply (Submodule.eq_of_le_of_finrank_le zSpace_isotropic ?_).symm
  rw [finrank_normalizer, zSpace_rank]

theorem zSpace_omegaClosed : OmegaClosed zSpace := by
  intro v hv i
  change mulOmega2 (v i).1 = 0
  rw [hv i]
  funext j
  simp [mulOmega2]

/-- A nonzero closed isotropic local subspace has dimension two. -/
theorem local_closed_rank {U : Submodule (ZMod 2) (Pauli 2 2 1)}
    (hU : OmegaClosed U) (hiso : U ≤ normalizer U) (hn : U ≠ ⊥) :
    finrank (ZMod 2) U = 2 := by
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hbot : OmegaClosed (⊥ : Submodule (ZMod 2) (Pauli 2 2 1)) := by
    intro w hw
    have hw0 : w = 0 := by simpa using hw
    simp [hw0]
  have hpair : pairSpace ⊥ v ≤ U := by
    apply sup_le
    · exact sup_le bot_le (Submodule.span_le.mpr (by simpa using hv))
    · exact Submodule.span_le.mpr (by simpa using hU v hv)
  have hlo := Submodule.finrank_mono hpair
  rw [pairSpace_rank hbot (by simpa using hv0), finrank_bot, zero_add] at hlo
  have hhi := Submodule.finrank_mono hiso
  rw [finrank_normalizer] at hhi
  omega

/-- Closed local reduction: the supported stabilizer is either zero or
already a Lagrangian. The zero case uses the explicit Z ancillary space. -/
theorem reduction_lagrangian {k d : ℕ} (C : AdditiveStabilizerCode 2 2 (n+1) k)
    (hS : OmegaClosed C.S) (hd : DistAtLeast C.S d) (hd2 : 2 ≤ d) :
    ∃ L : Submodule (ZMod 2) (Pauli 2 2 1),
      OmegaClosed L ∧ C.S.comap insert ≤ L ∧ L ≤ C.S.map Split.last ∧
      L ≤ normalizer L ∧ finrank (ZMod 2) L = 2 ∧ normalizer L = L := by
  let U := C.S.comap (insert (n := n))
  let W := C.S.map Split.last
  have hWU : normalizer W = U := local_image_orthogonal C hd hd2
  have hU : U ≤ normalizer U := by
    intro a ha b hb
    have he := C.isotropic (insert b) hb (insert a) ha
    change symp b a = 0
    simpa only [symp_insert, last_insert] using he
  have hclosed : OmegaClosed U := omegaClosed_comap insert insert_omega hS
  by_cases hz : U = ⊥
  · have hW : W = ⊤ := by
      have he := normalizer_normalizer W
      rw [hWU, hz] at he
      have hbot : normalizer (⊥ : Submodule (ZMod 2) (Pauli 2 2 1)) = ⊤ := by
        ext v
        simp [mem_normalizer, symp]
      rw [hbot] at he
      exact he.symm
    exact ⟨zSpace,zSpace_omegaClosed, by change U ≤ _; rw [hz]; exact bot_le,
      by change _ ≤ W; rw [hW]; exact le_top,
      zSpace_isotropic,zSpace_rank,zSpace_normalizer⟩
  · have hr := local_closed_rank hclosed hU hz
    have hNU : normalizer U = U := by
      apply (Submodule.eq_of_le_of_finrank_le hU ?_).symm
      rw [finrank_normalizer, hr]
    have hUW : U ≤ W := by
      have he : normalizer U = W := by rw [← hWU, normalizer_normalizer]
      exact he ▸ hU
    exact ⟨U,hclosed,le_rfl,hUW,hU,hr,hNU⟩

theorem omegaClosed_append {S : Submodule (ZMod 2) (Pauli 2 2 n)}
    {L : Submodule (ZMod 2) (Pauli 2 2 1)} (hS : OmegaClosed S) (hL : OmegaClosed L) :
    OmegaClosed (appendSpace S L) := by
  intro v hv
  rw [mem_append] at hv ⊢
  exact ⟨hS _ hv.1, hL _ hv.2⟩

theorem omegaClosed_reduced {S : Submodule (ZMod 2) (Pauli 2 2 (n+1))}
    {L : Submodule (ZMod 2) (Pauli 2 2 1)} (hS : OmegaClosed S) (hL : OmegaClosed L) :
    OmegaClosed (reducedSpace S L) :=
  omegaClosed_map Split.drop drop_omega (omegaClosed_inf hS
    (omegaClosed_comap Split.last last_omega hL))

end CertBounds.F4Linear
