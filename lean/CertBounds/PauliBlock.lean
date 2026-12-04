/- SPDX-License-Identifier: MIT -/
import CertBounds.Symplectic

/-!
Two-block coordinate split `Pauli p m (a+b) ≃ Pauli p m a × Pauli p m b`, used by the
direct-sum construction. The symplectic form and the qudit weight are both additive over
the two blocks, and the normalizer of a block sum is the block sum of the normalizers.
-/

namespace CertBounds.Block
open Spec Module
variable {p m a b : ℕ}

/-- The first `a` qudits. -/
def left : Pauli p m (a+b) →ₗ[ZMod p] Pauli p m a where
  toFun v i := v (Fin.castAdd b i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The last `b` qudits. -/
def right : Pauli p m (a+b) →ₗ[ZMod p] Pauli p m b where
  toFun v i := v (Fin.natAdd a i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Juxtapose two operators on disjoint blocks. -/
def join (u : Pauli p m a) (v : Pauli p m b) : Pauli p m (a+b) := Fin.append u v

@[simp] lemma left_join (u : Pauli p m a) (v : Pauli p m b) : left (join u v) = u := by
  ext i : 1
  simp [left, join]

@[simp] lemma right_join (u : Pauli p m a) (v : Pauli p m b) : right (join u v) = v := by
  ext i : 1
  simp [right, join]

@[simp] lemma join_left_right (v : Pauli p m (a+b)) : join (left v) (right v) = v := by
  ext i : 1
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [join, left, right]

lemma join_add (u u' : Pauli p m a) (v v' : Pauli p m b) :
    join (u+u') (v+v') = join u v + join u' v' := by
  ext i : 1
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [join]

lemma join_smul (c : ZMod p) (u : Pauli p m a) (v : Pauli p m b) :
    join (c • u) (c • v) = c • join u v := by
  ext i : 1
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [join]

@[simp] lemma join_zero : join (0 : Pauli p m a) (0 : Pauli p m b) = 0 := by
  ext i : 1
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [join]

lemma eq_zero_of_parts {v : Pauli p m (a+b)} (hl : left v = 0) (hr : right v = 0) : v = 0 := by
  rw [← join_left_right v, hl, hr, join_zero]

lemma symp_block (v w : Pauli p m (a+b)) :
    symp v w = symp (left v) (left w) + symp (right v) (right w) := by
  simp only [symp, Fin.sum_univ_add, left, right, LinearMap.coe_mk, AddHom.coe_mk]

lemma weight_block (v : Pauli p m (a+b)) : wt v = wt (left v) + wt (right v) := by
  classical
  simp only [wt, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_add, left, right,
    LinearMap.coe_mk, AddHom.coe_mk]
  rfl

lemma symp_zero_left' {n : ℕ} (v : Pauli p m n) : symp (0 : Pauli p m n) v = 0 := by
  simp [symp]

/-- The block sum of two subspaces, as a range so that its rank is additive. -/
def blockMap (S : Submodule (ZMod p) (Pauli p m a)) (T : Submodule (ZMod p) (Pauli p m b)) :
    S × T →ₗ[ZMod p] Pauli p m (a+b) where
  toFun x := join x.1 x.2
  map_add' x y := by simp [join_add]
  map_smul' c x := by simp [join_smul]

def blockSpace (S : Submodule (ZMod p) (Pauli p m a)) (T : Submodule (ZMod p) (Pauli p m b)) :=
  LinearMap.range (blockMap S T)

lemma mem_block {S : Submodule (ZMod p) (Pauli p m a)} {T : Submodule (ZMod p) (Pauli p m b)}
    {v : Pauli p m (a+b)} : v ∈ blockSpace S T ↔ left v ∈ S ∧ right v ∈ T := by
  constructor
  · rintro ⟨⟨u,w⟩,rfl⟩
    constructor
    · simpa only [blockMap, LinearMap.coe_mk, AddHom.coe_mk, left_join] using u.2
    · simpa only [blockMap, LinearMap.coe_mk, AddHom.coe_mk, right_join] using w.2
  · rintro ⟨hu,hw⟩
    refine ⟨(⟨left v,hu⟩,⟨right v,hw⟩), ?_⟩
    change join (left v) (right v) = v
    exact join_left_right v

lemma blockMap_injective (S : Submodule (ZMod p) (Pauli p m a))
    (T : Submodule (ZMod p) (Pauli p m b)) : Function.Injective (blockMap S T) := by
  intro x y h
  have hu := congrArg left h
  have hv := congrArg right h
  apply Prod.ext <;> apply Subtype.ext
  · simpa [blockMap] using hu
  · simpa [blockMap] using hv

variable [Fact p.Prime]

lemma block_rank (S : Submodule (ZMod p) (Pauli p m a)) (T : Submodule (ZMod p) (Pauli p m b)) :
    finrank (ZMod p) (blockSpace S T) = finrank (ZMod p) S + finrank (ZMod p) T := by
  rw [blockSpace, LinearMap.finrank_range_of_inj (blockMap_injective S T), Module.finrank_prod]

lemma block_normalizer (S : Submodule (ZMod p) (Pauli p m a))
    (T : Submodule (ZMod p) (Pauli p m b)) :
    normalizer (blockSpace S T) = blockSpace (normalizer S) (normalizer T) := by
  ext v
  rw [mem_block]
  constructor
  · intro hv
    constructor
    · intro u hu
      have he := hv (join u 0) (mem_block.mpr (by simpa using And.intro hu T.zero_mem))
      change symp (join u 0) v = 0 at he
      change symp u (left v) = 0
      rw [symp_block, left_join, right_join, symp_zero_left', add_zero] at he
      exact he
    · intro w hw
      have he := hv (join 0 w) (mem_block.mpr (by simpa using And.intro S.zero_mem hw))
      change symp (join 0 w) v = 0 at he
      change symp w (right v) = 0
      rw [symp_block, left_join, right_join, symp_zero_left', zero_add] at he
      exact he
  · rintro ⟨hu,hw⟩ x hx
    change symp x v = 0
    have h1 : symp (left x) (left v) = 0 := hu _ (mem_block.mp hx).1
    have h2 : symp (right x) (right v) = 0 := hw _ (mem_block.mp hx).2
    rw [symp_block, h1, h2, add_zero]

end CertBounds.Block
