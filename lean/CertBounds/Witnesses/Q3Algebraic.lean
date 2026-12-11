/-
SPDX-License-Identifier: MIT

Parametric algebraic witnesses for qutrit (`q = 3`, so `p = 3`, `m = 1`)
`d = 1` seed cells:
* `q3_d1_pure n k : CertBounds.Pure.PureLowerBound 3 1 n k 1`
* `q3_d1_lower n k : CertBounds.Spec.LowerBound 3 1 n k 1`

Instantiates all 60 active `d = 1` `q = 3` seed theorems (`q3_n1_k0_d_lower`
in pure mode and the 59 `k ∈ {n - 1, n}` seeds in degenerate mode).
-/
import CertBounds.Pure

namespace CertBounds.Witnesses.Q3Algebraic

open CertBounds.Spec Module

/-- Linear embedding placing `Z`-only operators on the first `r` qudits. -/
def zEmbed {n : ℕ} (r : ℕ) : (Fin r → ZMod 3) →ₗ[ZMod 3] Pauli 3 1 n where
  toFun c i := (0, fun _ => if h : i.val < r then c ⟨i.val, h⟩ else 0)
  map_add' a b := by
    ext i : 1
    refine Prod.ext rfl (funext fun _ => ?_)
    by_cases h : i.val < r <;> simp [h]
  map_smul' s a := by
    ext i : 1
    refine Prod.ext rfl (funext fun _ => ?_)
    by_cases h : i.val < r <;> simp [h]

lemma zEmbed_injective {n r : ℕ} (hr : r ≤ n) : Function.Injective (zEmbed (n := n) r) := by
  intro a b hab
  funext j
  have h := congrFun (congrArg Prod.snd (congrFun hab ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩)) 0
  simpa [zEmbed, j.isLt] using h

lemma zEmbed_fst_zero {n : ℕ} (r : ℕ) (c : Fin r → ZMod 3) (i : Fin n) :
    (zEmbed (n := n) r c i).1 = 0 := rfl

lemma wt_pos_of_ne_zero {n : ℕ} {v : Pauli 3 1 n} (hv : v ≠ 0) : 1 ≤ wt v := by
  classical
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n => v j ≠ 0) := by
    simp [hi]
  exact Finset.card_pos.mpr ⟨i, hmem⟩

/-- Parametric pure `d = 1` witness for `[[n, k, 1]]_3`. -/
theorem q3_d1_pure (n k : ℕ) : CertBounds.Pure.PureLowerBound 3 1 n k 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let f := zEmbed (n := n) (n - k)
  refine ⟨⟨LinearMap.range f, ?_, ?_⟩, ?_⟩
  · rintro u ⟨a, rfl⟩ v ⟨b, rfl⟩
    unfold symp
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    simp [f, zEmbed]
  · rw [LinearMap.finrank_range_of_inj (zEmbed_injective (Nat.sub_le n k)),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, one_mul]
  · intro v _ hv0
    exact wt_pos_of_ne_zero hv0

/-- Parametric degenerate `d = 1` witness for `[[n, k, 1]]_3`. -/
theorem q3_d1_lower (n k : ℕ) : CertBounds.Spec.LowerBound 3 1 n k 1 :=
  CertBounds.Pure.lowerBound_of_pureLowerBound (q3_d1_pure n k)

end CertBounds.Witnesses.Q3Algebraic

namespace CertBounds.Witnesses

open Q3Algebraic

theorem q3_n1_k0_d_lower : CertBounds.Pure.PureLowerBound 3 1 1 0 1 := q3_d1_pure 1 0
theorem q3_n1_k1_d_lower : CertBounds.Spec.LowerBound 3 1 1 1 1 := q3_d1_lower 1 1
theorem q3_n2_k1_d_lower : CertBounds.Spec.LowerBound 3 1 2 1 1 := q3_d1_lower 2 1
theorem q3_n2_k2_d_lower : CertBounds.Spec.LowerBound 3 1 2 2 1 := q3_d1_lower 2 2
theorem q3_n3_k2_d_lower : CertBounds.Spec.LowerBound 3 1 3 2 1 := q3_d1_lower 3 2
theorem q3_n3_k3_d_lower : CertBounds.Spec.LowerBound 3 1 3 3 1 := q3_d1_lower 3 3
theorem q3_n4_k3_d_lower : CertBounds.Spec.LowerBound 3 1 4 3 1 := q3_d1_lower 4 3
theorem q3_n4_k4_d_lower : CertBounds.Spec.LowerBound 3 1 4 4 1 := q3_d1_lower 4 4
theorem q3_n5_k4_d_lower : CertBounds.Spec.LowerBound 3 1 5 4 1 := q3_d1_lower 5 4
theorem q3_n5_k5_d_lower : CertBounds.Spec.LowerBound 3 1 5 5 1 := q3_d1_lower 5 5
theorem q3_n6_k5_d_lower : CertBounds.Spec.LowerBound 3 1 6 5 1 := q3_d1_lower 6 5
theorem q3_n6_k6_d_lower : CertBounds.Spec.LowerBound 3 1 6 6 1 := q3_d1_lower 6 6
theorem q3_n7_k6_d_lower : CertBounds.Spec.LowerBound 3 1 7 6 1 := q3_d1_lower 7 6
theorem q3_n7_k7_d_lower : CertBounds.Spec.LowerBound 3 1 7 7 1 := q3_d1_lower 7 7
theorem q3_n8_k7_d_lower : CertBounds.Spec.LowerBound 3 1 8 7 1 := q3_d1_lower 8 7
theorem q3_n8_k8_d_lower : CertBounds.Spec.LowerBound 3 1 8 8 1 := q3_d1_lower 8 8
theorem q3_n9_k8_d_lower : CertBounds.Spec.LowerBound 3 1 9 8 1 := q3_d1_lower 9 8
theorem q3_n9_k9_d_lower : CertBounds.Spec.LowerBound 3 1 9 9 1 := q3_d1_lower 9 9
theorem q3_n10_k9_d_lower : CertBounds.Spec.LowerBound 3 1 10 9 1 := q3_d1_lower 10 9
theorem q3_n10_k10_d_lower : CertBounds.Spec.LowerBound 3 1 10 10 1 := q3_d1_lower 10 10
theorem q3_n11_k10_d_lower : CertBounds.Spec.LowerBound 3 1 11 10 1 := q3_d1_lower 11 10
theorem q3_n11_k11_d_lower : CertBounds.Spec.LowerBound 3 1 11 11 1 := q3_d1_lower 11 11
theorem q3_n12_k11_d_lower : CertBounds.Spec.LowerBound 3 1 12 11 1 := q3_d1_lower 12 11
theorem q3_n12_k12_d_lower : CertBounds.Spec.LowerBound 3 1 12 12 1 := q3_d1_lower 12 12
theorem q3_n13_k12_d_lower : CertBounds.Spec.LowerBound 3 1 13 12 1 := q3_d1_lower 13 12
theorem q3_n13_k13_d_lower : CertBounds.Spec.LowerBound 3 1 13 13 1 := q3_d1_lower 13 13
theorem q3_n14_k13_d_lower : CertBounds.Spec.LowerBound 3 1 14 13 1 := q3_d1_lower 14 13
theorem q3_n14_k14_d_lower : CertBounds.Spec.LowerBound 3 1 14 14 1 := q3_d1_lower 14 14
theorem q3_n15_k14_d_lower : CertBounds.Spec.LowerBound 3 1 15 14 1 := q3_d1_lower 15 14
theorem q3_n15_k15_d_lower : CertBounds.Spec.LowerBound 3 1 15 15 1 := q3_d1_lower 15 15
theorem q3_n16_k15_d_lower : CertBounds.Spec.LowerBound 3 1 16 15 1 := q3_d1_lower 16 15
theorem q3_n16_k16_d_lower : CertBounds.Spec.LowerBound 3 1 16 16 1 := q3_d1_lower 16 16
theorem q3_n17_k16_d_lower : CertBounds.Spec.LowerBound 3 1 17 16 1 := q3_d1_lower 17 16
theorem q3_n17_k17_d_lower : CertBounds.Spec.LowerBound 3 1 17 17 1 := q3_d1_lower 17 17
theorem q3_n18_k17_d_lower : CertBounds.Spec.LowerBound 3 1 18 17 1 := q3_d1_lower 18 17
theorem q3_n18_k18_d_lower : CertBounds.Spec.LowerBound 3 1 18 18 1 := q3_d1_lower 18 18
theorem q3_n19_k18_d_lower : CertBounds.Spec.LowerBound 3 1 19 18 1 := q3_d1_lower 19 18
theorem q3_n19_k19_d_lower : CertBounds.Spec.LowerBound 3 1 19 19 1 := q3_d1_lower 19 19
theorem q3_n20_k19_d_lower : CertBounds.Spec.LowerBound 3 1 20 19 1 := q3_d1_lower 20 19
theorem q3_n20_k20_d_lower : CertBounds.Spec.LowerBound 3 1 20 20 1 := q3_d1_lower 20 20
theorem q3_n21_k20_d_lower : CertBounds.Spec.LowerBound 3 1 21 20 1 := q3_d1_lower 21 20
theorem q3_n21_k21_d_lower : CertBounds.Spec.LowerBound 3 1 21 21 1 := q3_d1_lower 21 21
theorem q3_n22_k21_d_lower : CertBounds.Spec.LowerBound 3 1 22 21 1 := q3_d1_lower 22 21
theorem q3_n22_k22_d_lower : CertBounds.Spec.LowerBound 3 1 22 22 1 := q3_d1_lower 22 22
theorem q3_n23_k22_d_lower : CertBounds.Spec.LowerBound 3 1 23 22 1 := q3_d1_lower 23 22
theorem q3_n23_k23_d_lower : CertBounds.Spec.LowerBound 3 1 23 23 1 := q3_d1_lower 23 23
theorem q3_n24_k23_d_lower : CertBounds.Spec.LowerBound 3 1 24 23 1 := q3_d1_lower 24 23
theorem q3_n24_k24_d_lower : CertBounds.Spec.LowerBound 3 1 24 24 1 := q3_d1_lower 24 24
theorem q3_n25_k24_d_lower : CertBounds.Spec.LowerBound 3 1 25 24 1 := q3_d1_lower 25 24
theorem q3_n25_k25_d_lower : CertBounds.Spec.LowerBound 3 1 25 25 1 := q3_d1_lower 25 25
theorem q3_n26_k25_d_lower : CertBounds.Spec.LowerBound 3 1 26 25 1 := q3_d1_lower 26 25
theorem q3_n26_k26_d_lower : CertBounds.Spec.LowerBound 3 1 26 26 1 := q3_d1_lower 26 26
theorem q3_n27_k26_d_lower : CertBounds.Spec.LowerBound 3 1 27 26 1 := q3_d1_lower 27 26
theorem q3_n27_k27_d_lower : CertBounds.Spec.LowerBound 3 1 27 27 1 := q3_d1_lower 27 27
theorem q3_n28_k27_d_lower : CertBounds.Spec.LowerBound 3 1 28 27 1 := q3_d1_lower 28 27
theorem q3_n28_k28_d_lower : CertBounds.Spec.LowerBound 3 1 28 28 1 := q3_d1_lower 28 28
theorem q3_n29_k28_d_lower : CertBounds.Spec.LowerBound 3 1 29 28 1 := q3_d1_lower 29 28
theorem q3_n29_k29_d_lower : CertBounds.Spec.LowerBound 3 1 29 29 1 := q3_d1_lower 29 29
theorem q3_n30_k29_d_lower : CertBounds.Spec.LowerBound 3 1 30 29 1 := q3_d1_lower 30 29
theorem q3_n30_k30_d_lower : CertBounds.Spec.LowerBound 3 1 30 30 1 := q3_d1_lower 30 30

end CertBounds.Witnesses
