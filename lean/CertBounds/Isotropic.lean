/- SPDX-License-Identifier: MIT -/
import CertBounds.Symplectic

namespace CertBounds.Symplectic
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (B : LinearMap.BilinForm K V)

/-- Isotropy as containment in the orthogonal complement. -/
def Isotropic (S : Submodule K V) : Prop := S ≤ B.orthogonal S

omit [FiniteDimensional K V] in
lemma isotropic_sup_line (hB : B.IsAlt) (S : Submodule K V) (hS : Isotropic B S)
    {v : V} (hv : v ∈ B.orthogonal S) : Isotropic B (S ⊔ K ∙ v) := by
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,hc,e,he,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp he
  have hac : B a c = 0 := hS hc a ha
  have hav : B a v = 0 := hv a ha
  have hvc : B v c = 0 := by
    rw [← hB.neg_eq, hv c hc, neg_zero]
  have hvv := hB.self_eq_zero v
  change B (c + s • v) (a + r • v) = 0
  rw [← hB.neg_eq]
  simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hac, hav, hvc, hvv]

/-- Extend an isotropic space by a prescribed number of dimensions, up to half
of the ambient dimension. This is constructive existence in finite-dimensional
linear algebra; it assumes no classification of symplectic spaces. -/
theorem exists_extension (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (S : Submodule K V) (hS : Isotropic B S) (a : ℕ)
    (ha : 2 * (finrank K S + a) ≤ finrank K V) :
    ∃ T : Submodule K V, S ≤ T ∧ Isotropic B T ∧ finrank K T = finrank K S + a := by
  classical
  induction a with
  | zero => exact ⟨S, le_rfl, hS, by omega⟩
  | succ a ih =>
    obtain ⟨T,hST,hT,hTr⟩ := ih (by omega)
    have hlarge : finrank K T < finrank K (B.orthogonal T) := by
      rw [B.finrank_orthogonal hnd, hTr]
      omega
    have hex : ∃ v ∈ B.orthogonal T, v ∉ T := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono h
      omega
    obtain ⟨v,hv,hvT⟩ := hex
    have hv0 : v ≠ 0 := fun h => hvT (h ▸ T.zero_mem)
    have hdis := Submodule.disjoint_span_singleton_of_notMem hvT
    have hr := Submodule.finrank_sup_add_finrank_inf_eq T (K ∙ v)
    rw [hdis.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0] at hr
    exact ⟨T ⊔ K ∙ v, hST.trans le_sup_left, isotropic_sup_line B hB T hT hv, by omega⟩

end CertBounds.Symplectic
