/- SPDX-License-Identifier: MIT -/
import CertBounds.PropagationReplay
import CertBounds.PauliBlock

/-!
Further propagation rules on the same-witness distance/purity predicate
`HasCodeWithPurity`:

* puncturing at every `k`, including `k = 0` (pure distance drops by at most one);
* shortening `[[n,k,d]] → [[n-1,k+1,d-1]]` for a pure parent (`d ≤ purity`);
* the direct sum `[[n₁,k₁,d₁]] ⊕ [[n₂,k₂,d₂]] → [[n₁+n₂,k₁+k₂,min d₁ d₂]]`;
* a seed lift from a degenerate lower bound with `k ≥ 1`.

The core lemmas take an explicit parent code and name the child stabilizer, so the
F₄-linear versions can reuse them and only add the ω-closure argument.
-/

namespace CertBounds.Replay
open Spec Pure Module
variable {p m n k d d' : ℕ} [Fact p.Prime]

lemma normalizer_bot :
    normalizer (⊥ : Submodule (ZMod p) (Pauli p m n)) = ⊤ := by
  ext v
  simp [mem_normalizer, symp]

/-! ### Puncturing at every `k` -/

/-- Symplectic reduction along a chosen local Lagrangian `L`, valid for every `k`.
At `k = 0` the child keeps pure distance `d - 1`: each nonzero child stabilizer vector is
the deletion of a nonzero parent stabilizer vector. -/
lemma puncture_core (C : AdditiveStabilizerCode p m (n+1) k) {t : WithTop ℕ}
    (hd : DistanceOK C.S k d) (hpur : StabilizerPureTo C.S t)
    (hkn : k ≤ n) (hd2 : 2 ≤ d) (hdd : d' ≤ d-1)
    (L : Submodule (ZMod p) (Pauli p m 1))
    (hUL : C.S.comap insert ≤ L) (hLW : L ≤ C.S.map Split.last)
    (hL : L ≤ normalizer L) (hrL : finrank (ZMod p) L = m) (hNL : normalizer L = L) :
    ∃ C' : AdditiveStabilizerCode p m n k, C'.S = reducedSpace C.S L ∧
      DistanceOK C'.S k d' ∧ StabilizerPureTo C'.S (puncturePurity (n+1) k t) := by
  have hdeg := distanceOK_degenerate C hd
  let R := reducedSpace C.S L
  have hR := reduced_isotropic C L hL
  have hr : finrank (ZMod p) R = m*(n-k) := by
    have he := reduction_rank C hdeg hd2 L hUL hLW hrL
    have hsub : n+1-k = n-k+1 := by omega
    rw [C.rank, hsub, Nat.mul_add, Nat.mul_one] at he
    change finrank (ZMod p) R + m = _ at he
    exact Nat.add_right_cancel he
  refine ⟨⟨R, (fun u hu v hv => hR hv u hu), hr⟩, rfl, ?_, ?_⟩
  · by_cases hk0 : k = 0
    · rw [DistanceOK, if_pos hk0]
      rw [DistanceOK, if_pos hk0] at hd
      intro v hv hn
      change v ∈ R at hv
      obtain ⟨w,hw,hdw⟩ := Submodule.mem_map.mp hv
      have hnw : w ≠ 0 := by intro hz; apply hn; rw [← hdw,hz,map_zero]
      have he := hd w hw.1 hnw
      have hwt := Split.weight_split w
      have hlast := Split.weight_last_le_one w
      rw [hdw] at hwt
      omega
    · rw [DistanceOK, if_neg hk0]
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

/-- Puncturing without the `1 ≤ k` restriction. -/
theorem puncturing_gen_succ {t : WithTop ℕ}
    (h : HasCodeWithPurity p m (n+1) k d t)
    (hkn : k ≤ n) (hd2 : 2 ≤ d) (hdd : d' ≤ d-1) :
    HasCodeWithPurity p m n k d' (puncturePurity (n+1) k t) := by
  obtain ⟨C,hd,hpur⟩ := h
  obtain ⟨L,hUL,hLW,hL,hrL,hNL⟩ := reduction_lagrangian C (distanceOK_degenerate C hd) hd2
  obtain ⟨C',-,h1,h2⟩ := puncture_core C hd hpur hkn hd2 hdd L hUL hLW hL hrL hNL
  exact ⟨C',h1,h2⟩

/-- Registry-facing puncturing for every `k ≤ n - 1`, including `k = 0`. -/
theorem puncturing_gen {t : WithTop ℕ} (h : HasCodeWithPurity p m n k d t)
    (hn : 2 ≤ n) (hkn : k ≤ n-1) (hd2 : 2 ≤ d) (hdd : d' ≤ d-1) :
    HasCodeWithPurity p m (n-1) k d' (puncturePurity n k t) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact puncturing_gen_succ h (by omega) hd2 hdd

/-- Puncturing a stabilizer state (`k = 0`): pure distance drops by at most one. -/
theorem puncturing_zero {t : WithTop ℕ} (h : HasCodeWithPurity p m n 0 d t)
    (hn : 2 ≤ n) (hd2 : 2 ≤ d) (hdd : d' ≤ d-1) :
    HasCodeWithPurity p m (n-1) 0 d' (puncturePurity n 0 t) :=
  puncturing_gen h hn (Nat.zero_le _) hd2 hdd

/-! ### Shortening -/

/-- Shortening keeps purity `d - 1`, except that a trivial child stabilizer is `⊤`. -/
def shortenPurity (n k d : ℕ) : WithTop ℕ :=
  if k+1 = n-1 then ⊤ else ((d-1 : ℕ) : WithTop ℕ)

/-- Purity at least the distance makes every nonzero normalizer vector heavy. -/
lemma normalizer_pure (C : AdditiveStabilizerCode p m n k) {t : WithTop ℕ}
    (hd : DistanceOK C.S k d) (hpur : StabilizerPureTo C.S t) (ht : (d : WithTop ℕ) ≤ t) :
    ∀ v ∈ normalizer C.S, v ≠ 0 → d ≤ wt v := by
  intro v hv hn
  by_cases hmem : v ∈ C.S
  · exact WithTop.coe_le_coe.mp (ht.trans (hpur v hmem hn))
  · exact distanceOK_degenerate C hd v hv hmem

/-- Every child normalizer vector lifts to a parent normalizer vector, for any local `L`. -/
lemma normalizer_lift_any (S : Submodule (ZMod p) (Pauli p m (n+1)))
    (L : Submodule (ZMod p) (Pauli p m 1))
    (v : Pauli p m n) (hv : v ∈ normalizer (reducedSpace S L)) :
    ∃ w ∈ normalizer S, Split.drop w = v := by
  have hT : L.comap (Split.last (p := p) (n := n)) = appendSpace ⊤ L := by
    ext w
    simp only [Submodule.mem_comap, mem_append, Submodule.mem_top, true_and]
  have hN : normalizer (reductionDomain S L) = normalizer S ⊔ appendSpace ⊥ (normalizer L) := by
    rw [reductionDomain, normalizer_inf, hT, append_normalizer, normalizer_top]
  have hx : Split.join v 0 ∈ normalizer (reductionDomain S L) := by
    intro w hw
    change symp w (Split.join v 0) = 0
    rw [Split.symp_split, Split.drop_join, Split.last_join]
    have he := hv (Split.drop w) (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)
    change symp (Split.drop w) v = 0 at he
    simpa [symp] using he
  rw [hN] at hx
  obtain ⟨w,hw,a,ha,he⟩ := Submodule.mem_sup.mp hx
  have hd : Split.drop a = 0 := (Submodule.mem_bot _).mp (mem_append.mp ha).1
  refine ⟨w,hw,?_⟩
  have hdw := congrArg Split.drop he
  simpa [hd] using hdw

/-- Shortening: keep the stabilizer vectors trivial on the last qudit and delete it.
The child stabilizer is `reducedSpace C.S ⊥`. -/
lemma shorten_core (C : AdditiveStabilizerCode p m (n+1) k) {t : WithTop ℕ}
    (hd : DistanceOK C.S k d) (hpur : StabilizerPureTo C.S t)
    (hkn : k+1 ≤ n) (hd2 : 2 ≤ d) (ht : (d : WithTop ℕ) ≤ t) (hdd : d' ≤ d-1) :
    ∃ C' : AdditiveStabilizerCode p m n (k+1), C'.S = reducedSpace C.S ⊥ ∧
      DistanceOK C'.S (k+1) d' ∧ StabilizerPureTo C'.S (shortenPurity (n+1) k d) := by
  have hNP := normalizer_pure C hd hpur ht
  -- No nonzero normalizer vector is supported on the last qudit alone.
  have hNU : ∀ a : Pauli p m 1, insert (n := n) a ∈ normalizer C.S → a = 0 := by
    intro a ha
    by_contra hne
    have hne' : insert (n := n) a ≠ 0 := by
      intro hz
      apply hne
      apply insert_injective (p := p) (m := m) (n := n)
      rw [hz, map_zero]
    have he := hNP _ ha hne'
    have hw : wt (insert (n := n) a) ≤ 1 := by
      rw [Split.weight_split, drop_insert, last_insert]
      have hh : wt (0 : Pauli p m n) = 0 := by simp [wt]
      rw [hh, zero_add]
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  -- Hence the local image of the stabilizer is everything.
  have hW : C.S.map Split.last = ⊤ := by
    have hNW : normalizer (C.S.map Split.last) = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      exact (Submodule.mem_bot _).mpr (hNU a ((normalizer_projection C.S a).mp ha))
    have he := normalizer_normalizer (C.S.map Split.last)
    rw [hNW, normalizer_bot] at he
    exact he.symm
  let S0 := reductionDomain C.S (⊥ : Submodule (ZMod p) (Pauli p m 1))
  let R := reducedSpace C.S (⊥ : Submodule (ZMod p) (Pauli p m 1))
  have hS0 : S0 = C.S ⊓ LinearMap.ker Split.last := by
    change C.S ⊓ (⊥ : Submodule (ZMod p) (Pauli p m 1)).comap Split.last = _
    rw [Submodule.comap_bot]
  have hinj : S0 ⊓ LinearMap.ker Split.drop = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨_,hl⟩,hdr⟩
    have hl' : Split.last v = 0 := (Submodule.mem_bot (ZMod p)).mp hl
    have hdr' : Split.drop v = 0 := hdr
    rw [Submodule.mem_bot]
    have he := Split.join_drop_last v
    rw [hdr', hl'] at he
    rw [← he]
    exact map_zero (insert (p := p) (m := m) (n := n))
  have h1 := rank_map_add_kernel Split.last C.S
  have h2 := rank_map_add_kernel Split.drop S0
  rw [hW, finrank_top, finrank_pauli, ← hS0, C.rank] at h1
  rw [hinj, finrank_bot] at h2
  have hr : finrank (ZMod p) R = m*(n-(k+1)) := by
    have hm : m*(n+1-k) = m*(n-(k+1)) + 2*m*1 := by
      rw [show n+1-k = n-(k+1)+2 by omega]
      ring
    change finrank (ZMod p) R + 0 = finrank (ZMod p) S0 at h2
    omega
  have hR := reduced_isotropic C (⊥ : Submodule (ZMod p) (Pauli p m 1)) bot_le
  have hchild : ∀ v ∈ normalizer R, v ≠ 0 → d - 1 ≤ wt v := by
    intro v hv hn
    obtain ⟨w,hw,hdw⟩ := normalizer_lift_any C.S ⊥ v hv
    have hnw : w ≠ 0 := by intro hz; apply hn; rw [← hdw,hz,map_zero]
    have he := hNP w hw hnw
    have hwt := Split.weight_split w
    have hlast := Split.weight_last_le_one w
    rw [hdw] at hwt
    omega
  refine ⟨⟨R, (fun u hu v hv => hR hv u hu), hr⟩, rfl, ?_, ?_⟩
  · rw [DistanceOK, if_neg (Nat.succ_ne_zero k)]
    intro v hv hn
    exact hdd.trans (hchild v hv (fun hz => hn (hz ▸ R.zero_mem)))
  · intro v hv hn
    change v ∈ R at hv
    unfold shortenPurity
    split_ifs with hk
    · have hb : R = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hr, show n-(k+1) = 0 by omega,
        Nat.mul_zero])
      exact False.elim (hn (by simpa [hb] using hv))
    · exact WithTop.coe_le_coe.mpr (hchild v (hR hv) hn)

theorem shortening_succ {t : WithTop ℕ} (h : HasCodeWithPurity p m (n+1) k d t)
    (hkn : k+1 ≤ n) (hd2 : 2 ≤ d) (ht : (d : WithTop ℕ) ≤ t) (hdd : d' ≤ d-1) :
    HasCodeWithPurity p m n (k+1) d' (shortenPurity (n+1) k d) := by
  obtain ⟨C,hd,hpur⟩ := h
  obtain ⟨C',-,h1,h2⟩ := shorten_core C hd hpur hkn hd2 ht hdd
  exact ⟨C',h1,h2⟩

/-- Registry-facing shortening: `[[n,k,d]]` with purity `≥ d` gives `[[n-1,k+1,d-1]]`. -/
theorem shortening {t : WithTop ℕ} (h : HasCodeWithPurity p m n k d t)
    (hn : 2 ≤ n) (hkn : k+1 ≤ n-1) (hd2 : 2 ≤ d) (ht : (d : WithTop ℕ) ≤ t)
    (hdd : d' ≤ d-1) :
    HasCodeWithPurity p m (n-1) (k+1) d' (shortenPurity n k d) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact shortening_succ h (by omega) hd2 ht hdd

/-! ### Direct sum -/

lemma directSum_core {n1 n2 k1 k2 d1 d2 : ℕ} {t1 t2 : WithTop ℕ}
    (C1 : AdditiveStabilizerCode p m n1 k1) (C2 : AdditiveStabilizerCode p m n2 k2)
    (hd1 : DistanceOK C1.S k1 d1) (hp1 : StabilizerPureTo C1.S t1)
    (hd2 : DistanceOK C2.S k2 d2) (hp2 : StabilizerPureTo C2.S t2)
    (hk1 : k1 ≤ n1) (hk2 : k2 ≤ n2) (hdd : d' ≤ min d1 d2) :
    ∃ C : AdditiveStabilizerCode p m (n1+n2) (k1+k2), C.S = Block.blockSpace C1.S C2.S ∧
      DistanceOK C.S (k1+k2) d' ∧ StabilizerPureTo C.S (min t1 t2) := by
  let B := Block.blockSpace C1.S C2.S
  have hiso : B ≤ normalizer B := by
    rw [Block.block_normalizer]
    intro v hv
    exact Block.mem_block.mpr ⟨le_normalizer C1 (Block.mem_block.mp hv).1,
      le_normalizer C2 (Block.mem_block.mp hv).2⟩
  have hr : finrank (ZMod p) B = m*(n1+n2-(k1+k2)) := by
    rw [Block.block_rank, C1.rank, C2.rank, show n1+n2-(k1+k2) = (n1-k1)+(n2-k2) by omega,
      Nat.mul_add]
  refine ⟨⟨B, (fun u hu v hv => hiso hv u hu), hr⟩, rfl, ?_, ?_⟩
  · by_cases hz : k1+k2 = 0
    · rw [DistanceOK, if_pos hz]
      rw [DistanceOK, if_pos (show k1 = 0 by omega)] at hd1
      rw [DistanceOK, if_pos (show k2 = 0 by omega)] at hd2
      intro v hv hn
      change v ∈ B at hv
      have hm := Block.mem_block.mp hv
      have hw := Block.weight_block v
      by_cases hl : Block.left v = 0
      · have hr0 : Block.right v ≠ 0 := fun hr0 => hn (Block.eq_zero_of_parts hl hr0)
        have := hd2 _ hm.2 hr0
        omega
      · have := hd1 _ hm.1 hl
        omega
    · rw [DistanceOK, if_neg hz]
      intro v hv hn
      have hv' : v ∈ normalizer B := hv
      rw [Block.block_normalizer, Block.mem_block] at hv'
      have hw := Block.weight_block v
      by_cases hl : Block.left v ∈ C1.S
      · have hr' : Block.right v ∉ C2.S := fun h => hn (Block.mem_block.mpr ⟨hl,h⟩)
        have := distanceOK_degenerate C2 hd2 _ hv'.2 hr'
        omega
      · have := distanceOK_degenerate C1 hd1 _ hv'.1 hl
        omega
  · intro v hv hn
    change v ∈ B at hv
    have hm := Block.mem_block.mp hv
    have hw := Block.weight_block v
    by_cases hl : Block.left v = 0
    · have hr0 : Block.right v ≠ 0 := fun hr0 => hn (Block.eq_zero_of_parts hl hr0)
      exact (min_le_right _ _).trans ((hp2 _ hm.2 hr0).trans
        (WithTop.coe_le_coe.mpr (show wt (Block.right v) ≤ wt v by omega)))
    · exact (min_le_left _ _).trans ((hp1 _ hm.1 hl).trans
        (WithTop.coe_le_coe.mpr (show wt (Block.left v) ≤ wt v by omega)))

/-- Direct sum of two codes on disjoint qudit blocks. -/
theorem directSum {n1 n2 k1 k2 d1 d2 : ℕ} {t1 t2 : WithTop ℕ}
    (h1 : HasCodeWithPurity p m n1 k1 d1 t1) (h2 : HasCodeWithPurity p m n2 k2 d2 t2)
    (hk1 : k1 ≤ n1) (hk2 : k2 ≤ n2) (hdd : d' ≤ min d1 d2) :
    HasCodeWithPurity p m (n1+n2) (k1+k2) d' (min t1 t2) := by
  obtain ⟨C1,hd1,hp1⟩ := h1
  obtain ⟨C2,hd2,hp2⟩ := h2
  obtain ⟨C,-,h,hp⟩ := directSum_core C1 C2 hd1 hp1 hd2 hp2 hk1 hk2 hdd
  exact ⟨C,h,hp⟩

/-! ### Seed lift -/

/-- A degenerate lower bound with `k ≥ 1` is a same-witness bound with purity one. -/
lemma of_lower (h : LowerBound p m n k d) (hk : 1 ≤ k) : HasCodeWithPurity p m n k d 1 := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, ?_, fun v _ hn => WithTop.coe_le_coe.mpr (weight_pos hn)⟩
  rw [DistanceOK, if_neg (by omega)]
  exact hC

end CertBounds.Replay
