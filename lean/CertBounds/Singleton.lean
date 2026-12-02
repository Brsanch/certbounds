/-
SPDX-License-Identifier: MIT

Quantum Singleton bound `n - k ≥ 2 (d - 1)` for additive stabilizer codes
with `1 ≤ k ≤ n`, proved from the definitions in `CertBounds.Spec`.

Proof sketch (dimension counting). Write `s_X = dim (S ∩ V_X)` where `V_X` is
the space of operators supported on the qudit set `X`. If `|X| ≤ d - 1` then
every operator of `N(S)` supported on `X` lies in `S`, and rank–nullity applied
to `v ↦ (w ↦ symp w v)` on `V_X` gives
`2 m |X| + s_(Xᶜ) ≤ s_X + dim S`.
Apply this to disjoint `A`, `B` of size `≤ d - 1`, use superadditivity
`s_X + s_Y ≤ s_(X ∪ Y)` for disjoint sets, and add: `m (|A| + |B|) ≤ dim S =
m (n - k)`.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import CertBounds.Spec

namespace CertBounds

open Spec Module

variable {p m n : ℕ}

/-- `symp` as a bilinear map. -/
def sympBil (p m n : ℕ) : Pauli p m n →ₗ[ZMod p] Pauli p m n →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p) symp
    (by
      intro a b c
      simp only [symp, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring)
    (by
      intro r a c
      simp only [symp, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring)
    (by
      intro a b c
      simp only [symp, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring)
    (by
      intro r a c
      simp only [symp, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring)

@[simp] lemma sympBil_apply (u v : Pauli p m n) : sympBil p m n u v = symp u v := rfl

/-- Operators supported on the qudit set `X`. -/
def loc (p m : ℕ) (X : Finset (Fin n)) : Submodule (ZMod p) (Pauli p m n) where
  carrier := {v | ∀ i, i ∉ X → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v hv i hi
    simp [hv i hi]

lemma mem_loc {X : Finset (Fin n)} {v : Pauli p m n} : v ∈ loc p m X ↔ ∀ i, i ∉ X → v i = 0 :=
  Iff.rfl

lemma loc_mono {X Y : Finset (Fin n)} (h : X ⊆ Y) : loc p m X ≤ loc p m Y := by
  intro v hv i hi
  exact hv i (fun hX => hi (h hX))

lemma symp_loc_compl {X : Finset (Fin n)} {w v : Pauli p m n}
    (hw : w ∈ loc p m Xᶜ) (hv : v ∈ loc p m X) : symp w v = 0 := by
  unfold symp
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i ∈ X
  · have : w i = 0 := hw i (by simpa using h)
    simp [this]
  · have : v i = 0 := hv i h
    simp [this]

lemma wt_le_card {X : Finset (Fin n)} {v : Pauli p m n} (hv : v ∈ loc p m X) : wt v ≤ X.card := by
  classical
  unfold wt
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_contra hX
  exact hi (hv i hX)

section Field

variable [Fact p.Prime]

/-- Extension by zero from `X` into `V_X`. -/
noncomputable def extend (X : Finset (Fin n)) :
    (X → (Fin m → ZMod p) × (Fin m → ZMod p)) →ₗ[ZMod p] loc p m X where
  toFun g := ⟨fun i => if h : i ∈ X then g ⟨i, h⟩ else 0, by
    intro i hi
    simp [hi]⟩
  map_add' a b := by
    ext i : 2
    by_cases h : i ∈ X <;> simp [h]
  map_smul' c a := by
    ext i : 2
    by_cases h : i ∈ X <;> simp [h]

lemma extend_injective (X : Finset (Fin n)) : Function.Injective (extend (p := p) (m := m) X) := by
  intro a b hab
  funext i
  have := congrArg (fun v : loc p m X => (v : Pauli p m n) i.1) hab
  simpa [extend, i.2] using this

lemma finrank_loc_ge (X : Finset (Fin n)) : 2 * m * X.card ≤ finrank (ZMod p) (loc p m X) := by
  have h := LinearMap.finrank_le_finrank_of_injective (extend_injective (p := p) (m := m) X)
  have hdim : finrank (ZMod p) (X → (Fin m → ZMod p) × (Fin m → ZMod p)) = 2 * m * X.card := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    ring
  omega

/-- The key inequality for a correctable region `X` (`|X| ≤ u`, distance `≥ u + 1`). -/
lemma key (S : Submodule (ZMod p) (Pauli p m n)) {u : ℕ} (hd : DistAtLeast S (u + 1))
    (X : Finset (Fin n)) (hX : X.card ≤ u) :
    2 * m * X.card + finrank (ZMod p) (S ⊓ loc p m Xᶜ : Submodule (ZMod p) (Pauli p m n)) ≤
      finrank (ZMod p) (S ⊓ loc p m X : Submodule (ZMod p) (Pauli p m n)) + finrank (ZMod p) S := by
  classical
  -- ψ : V_X → Dual S, v ↦ (w ↦ symp w v)
  let ψ : loc p m X →ₗ[ZMod p] Module.Dual (ZMod p) S :=
    ((sympBil p m n).compl₁₂ S.subtype (loc p m X).subtype).flip
  have hψ : ∀ (v : loc p m X) (w : S), ψ v w = symp (w : Pauli p m n) (v : Pauli p m n) := by
    intro v w
    rfl
  -- W = S ∩ V_(Xᶜ), viewed inside S
  let W : Submodule (ZMod p) S := (loc p m Xᶜ).comap S.subtype
  have hW : finrank (ZMod p) W =
      finrank (ZMod p) (S ⊓ loc p m Xᶜ : Submodule (ZMod p) (Pauli p m n)) := by
    rw [← Submodule.finrank_map_subtype_eq S W, Submodule.map_comap_subtype]
  -- range ψ ⊆ annihilator of W
  have hrange : LinearMap.range ψ ≤ W.dualAnnihilator := by
    rintro φ ⟨v, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    rw [hψ]
    exact symp_loc_compl hw v.2
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hr := Submodule.finrank_mono hrange
  -- ker ψ ⊆ S ∩ V_X by correctability
  have hker : (LinearMap.ker ψ).map (loc p m X).subtype ≤ S ⊓ loc p m X := by
    rintro x ⟨v, hv, rfl⟩
    refine ⟨?_, v.2⟩
    by_contra hS
    have horth : ∀ w ∈ S, symp w (v : Pauli p m n) = 0 := by
      intro w hw
      have := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) ⟨w, hw⟩
      simpa [hψ] using this
    have h1 := hd _ horth hS
    have h2 := wt_le_card v.2
    omega
  have hk := Submodule.finrank_mono hker
  rw [Submodule.finrank_map_subtype_eq] at hk
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hloc := finrank_loc_ge (p := p) (m := m) X
  omega

lemma superadd (S : Submodule (ZMod p) (Pauli p m n)) {X Y : Finset (Fin n)} (hXY : Disjoint X Y) :
    finrank (ZMod p) (S ⊓ loc p m X : Submodule (ZMod p) (Pauli p m n)) +
        finrank (ZMod p) (S ⊓ loc p m Y : Submodule (ZMod p) (Pauli p m n)) ≤
      finrank (ZMod p) (S ⊓ loc p m (X ∪ Y) : Submodule (ZMod p) (Pauli p m n)) := by
  have hbot : (S ⊓ loc p m X) ⊓ (S ⊓ loc p m Y) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨_, hX⟩, ⟨_, hY⟩⟩
    rw [Submodule.mem_bot]
    funext i
    by_cases h : i ∈ X
    · exact hY i (Finset.disjoint_left.mp hXY h)
    · exact hX i h
  have hsup : (S ⊓ loc p m X) ⊔ (S ⊓ loc p m Y) ≤ S ⊓ loc p m (X ∪ Y) :=
    sup_le (inf_le_inf_left _ (loc_mono Finset.subset_union_left))
      (inf_le_inf_left _ (loc_mono Finset.subset_union_right))
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ loc p m X) (S ⊓ loc p m Y)
  rw [hbot, finrank_bot] at h1
  have h2 := Submodule.finrank_mono hsup
  omega

/-- Core counting step: two disjoint correctable regions `A`, `B`. -/
lemma core {k : ℕ} (C : AdditiveStabilizerCode p m n k) {u : ℕ} (hd : DistAtLeast C.S (u + 1))
    (A B : Finset (Fin n)) (hAB : Disjoint A B) (hA : A.card ≤ u) (hB : B.card ≤ u) :
    m * (A.card + B.card) ≤ m * (n - k) := by
  classical
  set S := C.S
  set R : Finset (Fin n) := (A ∪ B)ᶜ
  have kA := key S hd A hA
  have kB := key S hd B hB
  have hBR : Disjoint B R := by
    rw [Finset.disjoint_left]; intro i hi hR; simp [R] at hR; exact hR.2 hi
  have hAR : Disjoint A R := by
    rw [Finset.disjoint_left]; intro i hi hR; simp [R] at hR; exact hR.1 hi
  have sBR := superadd S hBR
  have sAR := superadd S hAR
  have mA : finrank (ZMod p) (S ⊓ loc p m (B ∪ R) : Submodule (ZMod p) (Pauli p m n)) ≤
      finrank (ZMod p) (S ⊓ loc p m Aᶜ : Submodule (ZMod p) (Pauli p m n)) := by
    apply Submodule.finrank_mono
    apply inf_le_inf_left
    apply loc_mono
    intro i hi
    simp only [Finset.mem_union, R, Finset.mem_compl] at hi
    simp only [Finset.mem_compl]
    rcases hi with hi | hi
    · exact Finset.disjoint_right.mp hAB hi
    · exact fun h => hi (Or.inl h)
  have mB : finrank (ZMod p) (S ⊓ loc p m (A ∪ R) : Submodule (ZMod p) (Pauli p m n)) ≤
      finrank (ZMod p) (S ⊓ loc p m Bᶜ : Submodule (ZMod p) (Pauli p m n)) := by
    apply Submodule.finrank_mono
    apply inf_le_inf_left
    apply loc_mono
    intro i hi
    simp only [Finset.mem_union, R, Finset.mem_compl] at hi
    simp only [Finset.mem_compl]
    rcases hi with hi | hi
    · exact Finset.disjoint_left.mp hAB hi
    · exact fun h => hi (Or.inr h)
  have hrank : finrank (ZMod p) S = m * (n - k) := C.rank
  have : 2 * (m * (A.card + B.card)) ≤ 2 * (m * (n - k)) := by
    have e1 : 2 * m * A.card + 2 * m * B.card = 2 * (m * (A.card + B.card)) := by ring
    omega
  omega

/-- **Quantum Singleton bound** for additive stabilizer codes: `2 (d - 1) ≤ n - k`
whenever `1 ≤ k ≤ n` and the (degenerate) distance is at least `d`. -/
theorem quantum_singleton {k d : ℕ} (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n)
    (C : AdditiveStabilizerCode p m n k) (hd : DistAtLeast C.S d) : 2 * (d - 1) ≤ n - k := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp
  obtain ⟨u, rfl⟩ : ∃ u, d = u + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := min u n) (by simp)
  have hAc : (Aᶜ).card = n - min u n := by
    rw [Finset.card_compl, Fintype.card_fin, hAcard]
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq
    (s := Aᶜ) (n := min u (n - min u n)) (by rw [hAc]; omega)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have := hBsub hiB
    simp at this
    exact this hiA
  have h := core C hd A B hAB (by omega) (by omega)
  have h' : A.card + B.card ≤ n - k := Nat.le_of_mul_le_mul_left h hm
  omega

/-- Cell-level corollary: the Singleton ceiling `(n - k) / 2 + 1` is an `UpperBound`. -/
theorem singleton_upperBound {k : ℕ} (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n) :
    UpperBound p m n k ((n - k) / 2 + 1) := by
  intro C hd
  have h := quantum_singleton hm hk hkn C hd
  omega

end Field

end CertBounds
