/-
SPDX-License-Identifier: MIT

Kernel-checked enumeration certificates for small qubit (`q = 2`, so `p = 2`,
`m = 1`) stabilizer codes, proving `Spec.LowerBound 2 1 n k d` (degenerate
distance) or `Pure.PureLowerBound 2 1 n k d` (pure distance).

This file does not modify the pinned `CertBounds.Spec` or `CertBounds.Comparator`.

Encoding. A qubit Pauli operator on `n` qubits is a natural number `v`: bit
`i` is the X part on qubit `i` and bit `n + i` the Z part (`Y` sets both).
`decode n v : Pauli 2 1 n` reads these bits; XOR of naturals is addition.

Certificate. `S` lists `n - k` stabilizer generators and `L` lists `2 k`
logical generators. The checker verifies, by exhaustive enumeration of all
binary combinations (at most `2 ^ (n + k)` of them, with kernel-accelerated
natural-number bit operations):
* `S` is pairwise symplectically orthogonal and every `L` vector is orthogonal
  to every `S` vector;
* every nonzero combination of `S` has weight `≥ 1` (or `≥ d` in pure mode);
* every combination `l + s` with `l` a nonzero combination of `L` and `s` any
  combination of `S` has weight `≥ d` (and `1 ≤ d`).

Soundness. `span S` is isotropic of dimension `n - k`; `span S ⊔ span L` lies in
`N(span S)`, and the two spans are independent with dimensions `n - k` and
`2 k`, so `span S ⊔ span L = N(span S)` (dimension `2 n - (n - k)`). An element
of `N(S) \ S` therefore has a nonzero `L` part, and the enumeration bounds its
weight. In pure mode the nonzero elements with zero `L` part are nonzero
stabilizer elements, which the `S` enumeration bounds.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import CertBounds.Pure

namespace CertBounds.QubitWitness

open CertBounds.Spec Module

/-- A Boolean as an element of `ZMod 2`. -/
def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bitZ_xor (a b : Bool) : bitZ (a ^^ b) = bitZ a + bitZ b := by
  cases a <;> cases b <;> decide

/-- Decode a packed qubit Pauli: bit `i` is X on qubit `i`, bit `n + i` is Z on qubit `i`. -/
def decode (n v : ℕ) : Pauli 2 1 n :=
  fun i => (fun _ => bitZ (v.testBit i), fun _ => bitZ (v.testBit (n + i)))

theorem decode_xor (n a b : ℕ) : decode n (a ^^^ b) = decode n a + decode n b := by
  funext i
  refine Prod.ext ?_ ?_ <;> funext j <;>
    simp only [decode, Nat.testBit_xor, bitZ_xor, Pi.add_apply, Prod.fst_add, Prod.snd_add]

theorem decode_zero (n : ℕ) : decode n 0 = 0 := by
  funext i
  refine Prod.ext ?_ ?_ <;> funext j <;> simp [decode, bitZ]

/-- Fast symplectic form on packed words. -/
def wordSymp (n u v : ℕ) : ZMod 2 :=
  (List.ofFn fun i : Fin n =>
    bitZ (u.testBit i) * bitZ (v.testBit (n + i)) -
      bitZ (u.testBit (n + i)) * bitZ (v.testBit i)).foldl (· + ·) 0

theorem wordSymp_eq (n u v : ℕ) : wordSymp n u v = symp (decode n u) (decode n v) := by
  rw [wordSymp, ← List.sum_eq_foldl, List.sum_ofFn]
  simp [symp, decode]

/-- Fast qubit weight on packed words. -/
def wordWt (n v : ℕ) : ℕ :=
  (List.ofFn fun i : Fin n => if (v.testBit i || v.testBit (n + i)) then 1 else 0).foldl
    (· + ·) 0

theorem bitZ_eq_zero (b : Bool) : bitZ b = 0 ↔ b = false := by
  cases b <;> decide

theorem decode_apply_ne_zero (n v : ℕ) (i : Fin n) :
    decode n v i ≠ 0 ↔ (v.testBit i || v.testBit (n + i)) = true := by
  have h : decode n v i = 0 ↔
      (bitZ (v.testBit i) = 0 ∧ bitZ (v.testBit (n + i)) = 0) := by
    constructor
    · intro h
      exact ⟨congrFun (congrArg Prod.fst h) 0, congrFun (congrArg Prod.snd h) 0⟩
    · rintro ⟨h1, h2⟩
      refine Prod.ext ?_ ?_ <;> funext j <;> simpa [decode] using ‹_›
  rw [Ne, h, bitZ_eq_zero, bitZ_eq_zero]
  cases v.testBit i <;> cases v.testBit (n + i) <;> decide

theorem wordWt_eq (n v : ℕ) : wordWt n v = wt (decode n v) := by
  classical
  rw [wordWt, ← List.sum_eq_foldl, List.sum_ofFn, wt, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (v.testBit i || v.testBit (n + i)) = true
  · rw [if_pos h, if_pos ((decode_apply_ne_zero n v i).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((decode_apply_ne_zero n v i).mp h'))]

/-- Weight threshold predicate on packed words. -/
def wtGe (n t v : ℕ) : Bool := decide (t ≤ wordWt n v)

/-- `allCombos P gs acc`: `P` holds at `acc` plus every binary combination of `gs`. -/
def allCombos (P : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], acc => P acc
  | g :: gs, acc => allCombos P gs acc && allCombos P gs (acc ^^^ g)

/-- `allNZ P gs acc`: `P` holds at `acc` plus every nonzero binary combination of `gs`. -/
def allNZ (P : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], _ => true
  | g :: gs, acc => allCombos P gs (acc ^^^ g) && allNZ P gs acc

/-- The decoded generator family of a list. -/
def fam (n : ℕ) (gs : List ℕ) : Fin gs.length → Pauli 2 1 n := fun i => decode n (gs.get i)

/-- Span of the decoded generators. -/
def spanOf (n : ℕ) (gs : List ℕ) : Submodule (ZMod 2) (Pauli 2 1 n) :=
  Submodule.span (ZMod 2) (Set.range (fam n gs))

theorem zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem allCombos_sound (n : ℕ) (P : ℕ → Bool) :
    ∀ (gs : List ℕ) (acc : ℕ), allCombos P gs acc = true →
      ∀ c : Fin gs.length → ZMod 2, ∃ w, P w = true ∧
        decode n w = decode n acc + ∑ i, c i • fam n gs i
  | [], acc, h, c => ⟨acc, h, by simp⟩
  | g :: gs, acc, h, c => by
    simp only [allCombos, Bool.and_eq_true] at h
    have hs : ∑ i, c i • fam n (g :: gs) i =
        c 0 • decode n g + ∑ i : Fin gs.length, c i.succ • fam n gs i :=
      Fin.sum_univ_succ (n := gs.length) _
    rw [hs]
    rcases zmod2_cases (c 0) with h0 | h0
    · obtain ⟨w, hw, he⟩ := allCombos_sound n P gs acc h.1 (fun i => c i.succ)
      exact ⟨w, hw, by rw [he, h0, zero_smul, zero_add]⟩
    · obtain ⟨w, hw, he⟩ := allCombos_sound n P gs (acc ^^^ g) h.2 (fun i => c i.succ)
      exact ⟨w, hw, by rw [he, h0, one_smul, decode_xor, add_assoc]⟩

theorem allNZ_sound (n : ℕ) (P : ℕ → Bool) :
    ∀ (gs : List ℕ) (acc : ℕ), allNZ P gs acc = true →
      ∀ c : Fin gs.length → ZMod 2, c ≠ 0 → ∃ w, P w = true ∧
        decode n w = decode n acc + ∑ i, c i • fam n gs i
  | [], _, _, c, hc => (hc (funext fun i => i.elim0)).elim
  | g :: gs, acc, h, c, hc => by
    simp only [allNZ, Bool.and_eq_true] at h
    have hs : ∑ i, c i • fam n (g :: gs) i =
        c 0 • decode n g + ∑ i : Fin gs.length, c i.succ • fam n gs i :=
      Fin.sum_univ_succ (n := gs.length) _
    rw [hs]
    rcases zmod2_cases (c 0) with h0 | h0
    · have hc' : (fun i : Fin gs.length => c i.succ) ≠ 0 := by
        intro hz
        apply hc
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h0
        · exact congrFun hz j
      obtain ⟨w, hw, he⟩ := allNZ_sound n P gs acc h.2 (fun i => c i.succ) hc'
      exact ⟨w, hw, by rw [he, h0, zero_smul, zero_add]⟩
    · obtain ⟨w, hw, he⟩ :=
        allCombos_sound n P gs (acc ^^^ g) h.1 (fun i => c i.succ)
      exact ⟨w, hw, by rw [he, h0, one_smul, decode_xor, add_assoc]⟩

/-- Every element of `span gs` is a combination of the generators. -/
theorem mem_spanOf {n : ℕ} {gs : List ℕ} {v : Pauli 2 1 n} (hv : v ∈ spanOf n gs) :
    ∃ c : Fin gs.length → ZMod 2, ∑ i, c i • fam n gs i = v :=
  (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hv

/-- The full check. `pure = true` asks for pure distance. -/
def check (n k d : ℕ) (S L : List ℕ) (pure : Bool) : Bool :=
  decide (S.length = n - k ∧ L.length = 2 * k ∧ k ≤ n ∧ 1 ≤ d) &&
  S.all (fun a => S.all fun b => decide (wordSymp n a b = 0)) &&
  S.all (fun a => L.all fun b => decide (wordSymp n a b = 0)) &&
  allNZ (wtGe n (if pure then d else 1)) S 0 &&
  allNZ (fun l => allCombos (wtGe n d) S l) L 0

theorem orth_spans {n : ℕ} {S T : List ℕ}
    (h : ∀ a ∈ S, ∀ b ∈ T, wordSymp n a b = 0) :
    ∀ u ∈ spanOf n S, ∀ v ∈ spanOf n T, symp u v = 0 := by
  intro u hu v hv
  obtain ⟨a, rfl⟩ := mem_spanOf hu
  obtain ⟨b, rfl⟩ := mem_spanOf hv
  change sympBil 2 1 n _ _ = 0
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    sympBil_apply, fam, ← wordSymp_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_eq_zero fun j _ => by rw [h _ (List.get_mem _ _) _ (List.get_mem _ _), mul_zero],
    mul_zero]

theorem two_eq_zero_smul {n : ℕ} (x : Pauli 2 1 n) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- Soundness core: the check identifies the normalizer and bounds weights. -/
theorem sound_core {n k d : ℕ} {S L : List ℕ} {pure : Bool} (h : check n k d S L pure = true) :
    ∃ C : AdditiveStabilizerCode 2 1 n k, C.S = spanOf n S ∧
      (∀ v, (∀ w ∈ C.S, symp w v = 0) → v ∉ C.S → d ≤ wt v) ∧
      (pure = true → ∀ v ∈ C.S, v ≠ 0 → d ≤ wt v) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hSl, hLl, hkn, hd⟩, hSS⟩, hSL⟩, hSnz⟩, hLnz⟩ := h
  set t := if pure then d else 1 with ht
  have ht1 : 1 ≤ t := by rw [ht]; split <;> omega
  -- weights of combinations
  have hScomb : ∀ c : Fin S.length → ZMod 2, c ≠ 0 →
      t ≤ wt (∑ i, c i • fam n S i) := by
    intro c hc
    obtain ⟨w, hw, he⟩ := allNZ_sound n _ S 0 hSnz c hc
    rw [decode_zero, zero_add] at he
    rw [← he, ← wordWt_eq]
    simpa [wtGe] using hw
  have hLcomb : ∀ c : Fin L.length → ZMod 2, c ≠ 0 → ∀ e : Fin S.length → ZMod 2,
      d ≤ wt (∑ i, c i • fam n L i + ∑ i, e i • fam n S i) := by
    intro c hc e
    obtain ⟨w, hw, he⟩ := allNZ_sound n _ L 0 hLnz c hc
    rw [decode_zero, zero_add] at he
    obtain ⟨w', hw', he'⟩ := allCombos_sound n _ S w hw e
    rw [← he, ← he', ← wordWt_eq]
    simpa [wtGe] using hw'
  have wt_zero : wt (0 : Pauli 2 1 n) = 0 := by simp [wt]
  -- independence
  have hSind : LinearIndependent (ZMod 2) (fam n S) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    have hc0 : c ≠ 0 := fun hz => by
      obtain ⟨i, hi⟩ := hne
      exact hi (congrFun hz i)
    have := hScomb c hc0
    rw [hc, wt_zero] at this
    omega
  have hLind : LinearIndependent (ZMod 2) (fam n L) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    have hc0 : c ≠ 0 := fun hz => by
      obtain ⟨i, hi⟩ := hne
      exact hi (congrFun hz i)
    have := hLcomb c hc0 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, hc, wt_zero] at this
    omega
  have hrS : finrank (ZMod 2) (spanOf n S) = n - k := by
    rw [spanOf, finrank_span_eq_card hSind, Fintype.card_fin, hSl]
  have hrL : finrank (ZMod 2) (spanOf n L) = 2 * k := by
    rw [spanOf, finrank_span_eq_card hLind, Fintype.card_fin, hLl]
  have hinf : spanOf n S ⊓ spanOf n L = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxS, hxL⟩
    obtain ⟨e, he⟩ := mem_spanOf hxS
    obtain ⟨c, hc⟩ := mem_spanOf hxL
    by_cases hc0 : c = 0
    · subst hc0
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hc
      rw [← hc]; exact Submodule.zero_mem _
    · have := hLcomb c hc0 e
      rw [hc, he, two_eq_zero_smul, wt_zero] at this
      omega
  have hiso := orth_spans (n := n) (S := S) (T := S) (fun a ha b hb => hSS a ha b hb)
  have horth := orth_spans (n := n) (S := S) (T := L) (fun a ha b hb => hSL a ha b hb)
  let C : AdditiveStabilizerCode 2 1 n k :=
    ⟨spanOf n S, hiso, by rw [hrS, one_mul]⟩
  have hle : spanOf n S ⊔ spanOf n L ≤ normalizer (spanOf n S) :=
    sup_le (le_normalizer C) (fun v hv w hw => horth w hw v hv)
  have hsupr : finrank (ZMod 2) ↥(spanOf n S ⊔ spanOf n L) = n + k := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (spanOf n S) (spanOf n L)
    rw [hinf, finrank_bot, hrS, hrL] at this
    omega
  have heq : spanOf n S ⊔ spanOf n L = normalizer (spanOf n S) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_normalizer, hrS, hsupr]
    omega
  refine ⟨C, rfl, ?_, ?_⟩
  · intro v hv hvS
    have hvN : v ∈ normalizer (spanOf n S) := hv
    rw [← heq] at hvN
    obtain ⟨s, hs, l, hl, rfl⟩ := Submodule.mem_sup.mp hvN
    obtain ⟨e, rfl⟩ := mem_spanOf hs
    obtain ⟨c, rfl⟩ := mem_spanOf hl
    by_cases hc0 : c = 0
    · subst hc0
      exfalso
      apply hvS
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · rw [add_comm]
      exact hLcomb c hc0 e
  · intro hp v hv hv0
    obtain ⟨e, rfl⟩ := mem_spanOf hv
    have he0 : e ≠ 0 := by
      rintro rfl
      apply hv0
      simp
    have := hScomb e he0
    rw [ht, if_pos hp] at this
    exact this

/-- A passing degenerate check proves a degenerate lower bound. -/
theorem sound {n k d : ℕ} {S L : List ℕ} (h : check n k d S L false = true) :
    LowerBound 2 1 n k d := by
  obtain ⟨C, -, hd, -⟩ := sound_core h
  exact ⟨C, hd⟩

/-- A passing pure check proves a pure lower bound. -/
theorem sound_pure {n k d : ℕ} {S L : List ℕ} (h : check n k d S L true = true) :
    Pure.PureLowerBound 2 1 n k d := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, -, hd, hp⟩ := sound_core h
  refine ⟨C, fun v hv hv0 => ?_⟩
  by_cases hvS : v ∈ C.S
  · exact hp rfl v hvS hv0
  · exact hd v hv hvS

end CertBounds.QubitWitness
