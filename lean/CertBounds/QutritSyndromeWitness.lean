/-
SPDX-License-Identifier: MIT

Kernel-checked dual syndrome-minor certificates for qutrit (`q = 3`, so `p = 3`,
`m = 1`) stabilizer codes, proving `CertBounds.Pure.PureLowerBound 3 1 n k d`
and (via `Pure.lowerBound_of_pureLowerBound`) `CertBounds.Spec.LowerBound 3 1 n k d`.

This file does not modify the pinned `CertBounds.Spec` or `CertBounds.Comparator`.

Encoding. A generator row on `n` qudits is a string of `n` digits `'0'..'8'`
encoding `x_i + 3 * z_i` on qudit `i`. Internally each local pair is unpacked to
`x_i + 256 * z_i` (`8` bits per coordinate), so any `F_3`-linear combination of
up to `63` rows (`63 * 4 = 252 < 256`) can be summed over any `(d - 1)`-subset
`Q` of qudits using single natural-number additions without inter-byte carry.

Certificate. Given `r = n - k` stabilizer rows in reduced row echelon form with
pivot coordinates `pivs`, and one packed natural number `certQ` per `(d - 1)`-subset
`Q` (storing `2 * (d - 1)` row-combination vectors at `2` bits per trit), the
checker verifies:
* pairwise symplectic orthogonality of the `r` rows over `ZMod 3`;
* the `r × r` identity submatrix on `pivs` (proving `finrank S = n - k`);
* for every `(d - 1)`-subset `Q` in `(List.finRange n).sublistsLen (d - 1)` and
  every qudit `q ∈ Q`, two stabilizer combinations restricting on `Q` to the
  single-qudit `X` and `Z` unit operators at `q`.

Soundness. Any `v ∈ N(S)` of weight `< d` is supported on some `(d - 1)`-subset
`Q`. Pairing `v` symplectically against the two certified stabilizer elements
for each `q ∈ Q` forces `(v q).2 = 0` and `(v q).1 = 0`, hence `v = 0`.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.List.Sublists
import CertBounds.Pure

namespace CertBounds.QutritSyndromeWitness

open CertBounds.Spec Module

/-- Total zero-default lookup in a list of naturals. -/
def nthZero : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthZero xs i

/-- Local `X` trit (`0..2`) from an ASCII digit `'0'..'8'`. -/
def xDigit (c : Char) : ℕ := (c.toNat - 48) % 3

/-- Local `Z` trit (`0..2`) from an ASCII digit `'0'..'8'`. -/
def zDigit (c : Char) : ℕ := ((c.toNat - 48) / 3) % 3

/-- Unpack a generator string into `x_i + 256 * z_i` words. -/
def unpackRow (s : String) : List ℕ :=
  s.toList.map fun c => xDigit c + 256 * zDigit c

/-- Word invariant: low byte and second byte both lie in `{0, 1, 2}`. -/
def ValidWord (w : ℕ) : Prop := w % 256 ≤ 2 ∧ w / 256 ≤ 2

/-- Row invariant: every packed qudit word satisfies `ValidWord`. -/
def ValidRow (r : List ℕ) : Prop := ∀ w ∈ r, ValidWord w

lemma validRow_unpackRow (s : String) : ValidRow (unpackRow s) := by
  intro w hw
  simp only [unpackRow, List.mem_map] at hw
  obtain ⟨c, _, rfl⟩ := hw
  unfold ValidWord xDigit zDigit
  omega

lemma validRows_map_unpack (gs : List String) :
    ∀ r ∈ gs.map unpackRow, ValidRow r := by
  intro r hr
  simp only [List.mem_map] at hr
  obtain ⟨s, _, rfl⟩ := hr
  exact validRow_unpackRow s

lemma validWord_nthZero : ∀ {r : List ℕ}, ValidRow r → ∀ i : ℕ, ValidWord (nthZero r i)
  | [], _, _ => by simp [nthZero, ValidWord]
  | x :: _, hr, 0 => hr x (by simp)
  | _ :: xs, hr, i + 1 => validWord_nthZero (fun w hw => hr w (by simp [hw])) i

/-- Decode an unpacked row into the pinned `Pauli 3 1 n` space. -/
def decodeFast (n : ℕ) (r : List ℕ) : Pauli 3 1 n :=
  fun i =>
    let w := nthZero r i.val
    (fun _ => ((w % 256 : ℕ) : ZMod 3), fun _ => (((w / 256) % 256 : ℕ) : ZMod 3))

lemma cast_mod3 (a : ℕ) : ((a % 3 : ℕ) : ZMod 3) = (a : ZMod 3) := by
  conv_rhs => rw [← Nat.div_add_mod a 3]
  push_cast
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [h3, zero_mul, zero_add]

/-- Fast symplectic inner product modulo 3 on two unpacked rows. -/
def rowSymp (n : ℕ) (u v : List ℕ) : ℕ :=
  ((List.ofFn fun i : Fin n =>
    let wu := nthZero u i.val
    let wv := nthZero v i.val
    (wu % 256) * ((wv / 256) % 256) + 2 * ((wu / 256) % 256) * (wv % 256)).sum) % 3

lemma rowSymp_eq (n : ℕ) (u v : List ℕ) :
    ((rowSymp n u v : ℕ) : ZMod 3) = symp (decodeFast n u) (decodeFast n v) := by
  unfold rowSymp
  rw [cast_mod3, Nat.cast_list_sum, List.map_ofFn, List.sum_ofFn]
  unfold symp decodeFast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_one]
  simp only [Function.comp_apply]
  have h2 : (2 : ZMod 3) = -1 := by decide
  push_cast
  rw [h2]
  ring

/-- Linear combination map of decoded generator rows. -/
def encode (n : ℕ) (rows : List (List ℕ)) : (Fin rows.length → ZMod 3) →ₗ[ZMod 3] Pauli 3 1 n where
  toFun c := ∑ a : Fin rows.length, c a • decodeFast n (rows.get a)
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' s a := by simp [Finset.smul_sum, smul_smul]

/-- Stabilizer subspace spanned by `rows`. -/
def spanRows (n : ℕ) (rows : List (List ℕ)) : Submodule (ZMod 3) (Pauli 3 1 n) :=
  LinearMap.range (encode n rows)

/-- Pairwise symplectic orthogonality check over `rows`. -/
def checkIsotropy (n : ℕ) (rows : List (List ℕ)) : Bool :=
  rows.all fun u => rows.all fun v => decide (rowSymp n u v = 0)

lemma checkIsotropy_sound {n : ℕ} {rows : List (List ℕ)}
    (h : checkIsotropy n rows = true) :
    ∀ x ∈ spanRows n rows, ∀ y ∈ spanRows n rows, symp x y = 0 := by
  simp only [checkIsotropy, List.all_eq_true, decide_eq_true_eq] at h
  rintro x ⟨cx, rfl⟩ y ⟨cy, rfl⟩
  change sympBil 3 1 n (encode n rows cx) (encode n rows cy) = 0
  simp only [encode, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sympBil_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have horth : ∀ b : Fin rows.length,
      symp (decodeFast n (rows.get b)) (decodeFast n (rows.get a)) = 0 := by
    intro b
    rw [← rowSymp_eq, h _ (List.get_mem rows b) _ (List.get_mem rows a), Nat.cast_zero]
  rw [Finset.sum_eq_zero fun b _ => by rw [horth b, mul_zero], mul_zero]

/-- Linear coordinate functional (`2 * q` reads `X_q`, `2 * q + 1` reads `Z_q`). -/
def coordLin (n col : ℕ) : Pauli 3 1 n →ₗ[ZMod 3] ZMod 3 where
  toFun v :=
    if h : col / 2 < n then
      if col % 2 = 0 then (v ⟨col / 2, h⟩).1 0 else (v ⟨col / 2, h⟩).2 0
    else 0
  map_add' a b := by
    by_cases h1 : col / 2 < n <;> by_cases h2 : col % 2 = 0 <;> simp [h1, h2]
  map_smul' s a := by
    by_cases h1 : col / 2 < n <;> by_cases h2 : col % 2 = 0 <;> simp [h1, h2]

/-- Fast coordinate read on an unpacked row. -/
def rowCoord (n : ℕ) (r : List ℕ) (col : ℕ) : ℕ :=
  if col / 2 < n then
    let w := nthZero r (col / 2)
    if col % 2 = 0 then w % 256 else (w / 256) % 256
  else 0

lemma rowCoord_cast (n : ℕ) (r : List ℕ) (col : ℕ) :
    ((rowCoord n r col : ℕ) : ZMod 3) = coordLin n col (decodeFast n r) := by
  unfold rowCoord coordLin decodeFast
  by_cases h1 : col / 2 < n <;> by_cases h2 : col % 2 = 0 <;> simp [h1, h2]

/-- Identity-submatrix pivot check proving `rows` are linearly independent over `ZMod 3`. -/
def checkPivots (n : ℕ) (rows : List (List ℕ)) (pivs : List ℕ) : Bool :=
  (List.finRange rows.length).all fun b =>
    (List.finRange rows.length).all fun a =>
      decide (rowCoord n (rows.get a) (nthZero pivs b.val) = if a = b then 1 else 0)

lemma checkPivots_injective {n : ℕ} {rows : List (List ℕ)} {pivs : List ℕ}
    (h : checkPivots n rows pivs = true) : Function.Injective (encode n rows) := by
  simp only [checkPivots, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  funext b
  have hb := congrArg (coordLin n (nthZero pivs b.val)) hc
  simp only [encode, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    smul_eq_mul, map_zero, ← rowCoord_cast] at hb
  have hsum : ∑ a : Fin rows.length,
      c a * ((rowCoord n (rows.get a) (nthZero pivs b.val) : ℕ) : ZMod 3) = c b := by
    rw [Finset.sum_eq_single b]
    · rw [h b b, if_pos rfl, Nat.cast_one, mul_one]
    · intro a _ hab
      rw [h b a, if_neg hab, Nat.cast_zero, mul_zero]
    · intro hb'
      exact (hb' (Finset.mem_univ b)).elim
  rw [← hsum, hb]
  rfl

lemma spanRows_finrank {n : ℕ} {rows : List (List ℕ)} {pivs : List ℕ}
    (h : checkPivots n rows pivs = true) :
    Module.finrank (ZMod 3) (spanRows n rows) = rows.length := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [spanRows, LinearMap.finrank_range_of_inj (checkPivots_injective h),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Pack a generator row restricted to `Q` into `16` bits (`2` bytes) per qudit. -/
def packOnQ {n : ℕ} (r : List ℕ) : List (Fin n) → ℕ
  | [] => 0
  | q :: qs => nthZero r q.val + 65536 * packOnQ r qs

/-- Weighted natural-number sum of packed row integers using 2-bit packed trits in `w`. -/
def linCombPacked : List ℕ → ℕ → ℕ
  | [], _ => 0
  | m :: ms, w => ((w % 4) % 3) * m + linCombPacked ms (w / 4)

/-- Unpacked `X`-coordinate combination at qudit `idx` for 2-bit packed trits `w`. -/
def linCombX (idx : ℕ) : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | r :: rs, w => ((w % 4) % 3) * (nthZero r idx % 256) + linCombX idx rs (w / 4)

/-- Unpacked `Z`-coordinate combination at qudit `idx` for 2-bit packed trits `w`. -/
def linCombZ (idx : ℕ) : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | r :: rs, w => ((w % 4) % 3) * (nthZero r idx / 256) + linCombZ idx rs (w / 4)

/-- Corresponding `Pauli 3 1 n` linear combination in `spanRows n rows`. -/
def combPauliPacked (n : ℕ) : List (List ℕ) → ℕ → Pauli 3 1 n
  | [], _ => 0
  | r :: rs, w => ((((w % 4) % 3 : ℕ) : ZMod 3)) • decodeFast n r + combPauliPacked n rs (w / 4)

lemma mem_spanRows_of_mem {n : ℕ} {rows : List (List ℕ)} {r : List ℕ} (hr : r ∈ rows) :
    decodeFast n r ∈ spanRows n rows := by
  classical
  obtain ⟨a, rfl⟩ := List.mem_iff_get.mp hr
  refine ⟨Pi.single a 1, ?_⟩
  simp [encode, Pi.single_apply, ite_smul]

lemma combPauliPacked_mem_of_subset {n : ℕ} {S : Submodule (ZMod 3) (Pauli 3 1 n)} :
    ∀ (rs : List (List ℕ)) (w : ℕ),
      (∀ r ∈ rs, decodeFast n r ∈ S) → combPauliPacked n rs w ∈ S
  | [], _, _ => S.zero_mem
  | r :: rs, w, h =>
    S.add_mem (S.smul_mem _ (h r (by simp)))
      (combPauliPacked_mem_of_subset rs (w / 4) (fun r' hr' => h r' (by simp [hr'])))

lemma combPauliPacked_mem_span (n : ℕ) (rows : List (List ℕ)) (w : ℕ) :
    combPauliPacked n rows w ∈ spanRows n rows :=
  combPauliPacked_mem_of_subset rows w (fun _ hr => mem_spanRows_of_mem hr)

lemma linCombPacked_cons {n : ℕ} (q : Fin n) (qs : List (Fin n)) :
    ∀ (rows : List (List ℕ)) (w : ℕ),
      linCombPacked (rows.map fun r => packOnQ r (q :: qs)) w =
        linCombX q.val rows w + 256 * linCombZ q.val rows w +
          65536 * linCombPacked (rows.map fun r => packOnQ r qs) w
  | [], _ => by simp [linCombPacked, linCombX, linCombZ]
  | r :: rs, w => by
    have hpack : packOnQ r (q :: qs) =
        (nthZero r q.val % 256) + 256 * (nthZero r q.val / 256) + 65536 * packOnQ r qs := by
      rw [packOnQ]
      omega
    have ih := linCombPacked_cons q qs rs (w / 4)
    simp only [List.map_cons, linCombPacked, linCombX, linCombZ]
    rw [ih, hpack]
    ring

lemma linCombX_le (idx : ℕ) :
    ∀ (rows : List (List ℕ)) (w : ℕ),
      (∀ r ∈ rows, ValidRow r) →
      linCombX idx rows w ≤ 4 * rows.length
  | [], _, _ => by simp [linCombX]
  | r :: rs, w, hrows => by
    have hw := (validWord_nthZero (hrows r (by simp)) idx).1
    have hc : (w % 4) % 3 ≤ 2 := by omega
    have hmul : ((w % 4) % 3) * (nthZero r idx % 256) ≤ 4 := Nat.mul_le_mul hc hw
    have ih := linCombX_le idx rs (w / 4) (fun r' hr' => hrows r' (by simp [hr']))
    simp only [linCombX, List.length_cons]
    omega

lemma linCombZ_le (idx : ℕ) :
    ∀ (rows : List (List ℕ)) (w : ℕ),
      (∀ r ∈ rows, ValidRow r) →
      linCombZ idx rows w ≤ 4 * rows.length
  | [], _, _ => by simp [linCombZ]
  | r :: rs, w, hrows => by
    have hw := (validWord_nthZero (hrows r (by simp)) idx).2
    have hc : (w % 4) % 3 ≤ 2 := by omega
    have hmul : ((w % 4) % 3) * (nthZero r idx / 256) ≤ 4 := Nat.mul_le_mul hc hw
    have ih := linCombZ_le idx rs (w / 4) (fun r' hr' => hrows r' (by simp [hr']))
    simp only [linCombZ, List.length_cons]
    omega

lemma linCombX_cast {n : ℕ} (q : Fin n) :
    ∀ (rows : List (List ℕ)) (w : ℕ),
      ((linCombX q.val rows w : ℕ) : ZMod 3) = (combPauliPacked n rows w q).1 0
  | [], _ => by simp [linCombX, combPauliPacked]
  | _ :: rs, w => by
    have ih := linCombX_cast q rs (w / 4)
    simp only [linCombX, combPauliPacked, Pi.add_apply, Prod.fst_add, Pi.smul_apply,
      Prod.smul_fst, smul_eq_mul, decodeFast, Nat.cast_add, Nat.cast_mul, ih]

lemma linCombZ_cast {n : ℕ} (q : Fin n) :
    ∀ (rows : List (List ℕ)) (w : ℕ),
      (∀ r ∈ rows, ValidRow r) →
      ((linCombZ q.val rows w : ℕ) : ZMod 3) = (combPauliPacked n rows w q).2 0
  | [], _, _ => by simp [linCombZ, combPauliPacked]
  | r :: rs, w, hrows => by
    have hw := (validWord_nthZero (hrows r (by simp)) q.val).2
    have hmod : (nthZero r q.val / 256) % 256 = nthZero r q.val / 256 := by omega
    have ih := linCombZ_cast q rs (w / 4) (fun r' hr' => hrows r' (by simp [hr']))
    simp only [linCombZ, combPauliPacked, Pi.add_apply, Prod.snd_add, Pi.smul_apply,
      Prod.smul_snd, smul_eq_mul, decodeFast, hmod, Nat.cast_add, Nat.cast_mul, ih]

/-- Verify that packed combination `acc` restricts on `Q` to the unit `X` (`isZ = false`)
or `Z` (`isZ = true`) operator at `targetQ` and `0` on all other `q ∈ Q`. -/
def checkPackedUnit {n : ℕ} (targetQ : Fin n) (isZ : Bool) : List (Fin n) → ℕ → Bool
  | [], _ => true
  | q :: qs, acc =>
    let xMod := (acc % 256) % 3
    let zMod := ((acc / 256) % 256) % 3
    let wantX : ℕ := if q = targetQ ∧ isZ = false then 1 else 0
    let wantZ : ℕ := if q = targetQ ∧ isZ = true then 1 else 0
    decide (xMod = wantX ∧ zMod = wantZ) &&
      checkPackedUnit targetQ isZ qs (acc / 65536)

lemma checkPackedUnit_sound {n : ℕ} {rows : List (List ℕ)} {w : ℕ}
    {targetQ : Fin n} {isZ : Bool}
    (h63 : rows.length ≤ 63)
    (hrows : ∀ r ∈ rows, ValidRow r) :
    ∀ {Q : List (Fin n)},
      checkPackedUnit targetQ isZ Q (linCombPacked (rows.map fun r => packOnQ r Q) w) = true →
      ∀ q ∈ Q,
        (combPauliPacked n rows w q).1 0 = (if q = targetQ ∧ isZ = false then 1 else 0) ∧
        (combPauliPacked n rows w q).2 0 = (if q = targetQ ∧ isZ = true then 1 else 0)
  | [], _, _, hq => by simp at hq
  | q₀ :: qs, hchk, q, hq => by
    simp only [checkPackedUnit, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hxMod, hzMod⟩, htail⟩ := hchk
    have hdecomp := linCombPacked_cons q₀ qs rows w
    have hXle : linCombX q₀.val rows w ≤ 252 :=
      (linCombX_le q₀.val rows w hrows).trans (by omega)
    have hZle : linCombZ q₀.val rows w ≤ 252 :=
      (linCombZ_le q₀.val rows w hrows).trans (by omega)
    set acc := linCombPacked (rows.map fun r => packOnQ r (q₀ :: qs)) w
    set tail := linCombPacked (rows.map fun r => packOnQ r qs) w
    have hAccX : acc % 256 = linCombX q₀.val rows w := by omega
    have hAccZ : (acc / 256) % 256 = linCombZ q₀.val rows w := by omega
    have hAccTail : acc / 65536 = tail := by omega
    rcases List.mem_cons.mp hq with rfl | hqs
    · constructor
      · rw [← linCombX_cast q rows w, ← cast_mod3, ← hAccX, hxMod]
        by_cases hc : q = targetQ ∧ isZ = false <;> simp [hc]
      · rw [← linCombZ_cast q rows w hrows, ← cast_mod3, ← hAccZ, hzMod]
        by_cases hc : q = targetQ ∧ isZ = true <;> simp [hc]
    · rw [hAccTail] at htail
      exact checkPackedUnit_sound h63 hrows htail q hqs

lemma zero_at_target {n : ℕ} {rows : List (List ℕ)} {Q : List (Fin n)} {targetQ : Fin n}
    {v : Pauli 3 1 n} {wX wZ : ℕ}
    (h63 : rows.length ≤ 63)
    (hrows : ∀ row ∈ rows, ValidRow row)
    (hQ : targetQ ∈ Q)
    (hvOrth : ∀ w ∈ spanRows n rows, symp w v = 0)
    (hvSupp : ∀ i : Fin n, i ∉ Q → v i = 0)
    (hX : checkPackedUnit targetQ false Q (linCombPacked (rows.map fun row => packOnQ row Q) wX) = true)
    (hZ : checkPackedUnit targetQ true Q (linCombPacked (rows.map fun row => packOnQ row Q) wZ) = true) :
    v targetQ = 0 := by
  have huX := checkPackedUnit_sound h63 hrows hX
  have huZ := checkPackedUnit_sound h63 hrows hZ
  have hSympX : symp (combPauliPacked n rows wX) v = 0 :=
    hvOrth _ (combPauliPacked_mem_span n rows wX)
  have hSympZ : symp (combPauliPacked n rows wZ) v = 0 :=
    hvOrth _ (combPauliPacked_mem_span n rows wZ)
  have hv2 : (v targetQ).2 0 = 0 := by
    unfold symp at hSympX
    rw [Finset.sum_eq_single targetQ] at hSympX
    · rw [Fin.sum_univ_one] at hSympX
      have ⟨h1, h2⟩ := huX targetQ hQ
      simp only [and_self, ↓reduceIte, Bool.false_eq_true, and_false] at h1 h2
      simpa [h1, h2] using hSympX
    · intro i _ hne
      rw [Fin.sum_univ_one]
      by_cases hi : i ∈ Q
      · have ⟨h1, h2⟩ := huX i hi
        simp [hne] at h1 h2
        simp [h1, h2]
      · have hvi := hvSupp i hi
        simp [hvi]
    · intro hmem
      exact (hmem (Finset.mem_univ targetQ)).elim
  have hv1 : (v targetQ).1 0 = 0 := by
    unfold symp at hSympZ
    rw [Finset.sum_eq_single targetQ] at hSympZ
    · rw [Fin.sum_univ_one] at hSympZ
      have ⟨h1, h2⟩ := huZ targetQ hQ
      simp only [Bool.true_eq_false, and_false, ↓reduceIte, and_self] at h1 h2
      have hneg : -(v targetQ).1 0 = 0 := by simpa [h1, h2] using hSympZ
      exact neg_eq_zero.mp hneg
    · intro i _ hne
      rw [Fin.sum_univ_one]
      by_cases hi : i ∈ Q
      · have ⟨h1, h2⟩ := huZ i hi
        simp [hne] at h1 h2
        simp [h1, h2]
      · have hvi := hvSupp i hi
        simp [hvi]
    · intro hmem
      exact (hmem (Finset.mem_univ targetQ)).elim
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact hv1
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact hv2

/-- Verify all `2 * targets.length` unit syndrome pairs packed inside `certQ : ℕ` (`shift` literal). -/
def checkTargetsPacked {n : ℕ} (shift : ℕ) (Q : List (Fin n)) (mRows : List ℕ) :
    List (Fin n) → ℕ → Bool
  | [], _ => true
  | targetQ :: restT, w =>
    if checkPackedUnit targetQ false Q (linCombPacked mRows w) then
      let w1 := w / shift
      if checkPackedUnit targetQ true Q (linCombPacked mRows w1) then
        checkTargetsPacked shift Q mRows restT (w1 / shift)
      else false
    else false

lemma checkTargetsPacked_sound {n : ℕ} {rows : List (List ℕ)} {Q : List (Fin n)}
    {v : Pauli 3 1 n} {shift : ℕ}
    (h63 : rows.length ≤ 63)
    (hrows : ∀ row ∈ rows, ValidRow row)
    (hvOrth : ∀ w ∈ spanRows n rows, symp w v = 0)
    (hvSupp : ∀ i : Fin n, i ∉ Q → v i = 0) :
    ∀ (targets : List (Fin n)) (w : ℕ),
      checkTargetsPacked shift Q (rows.map fun row => packOnQ row Q) targets w = true →
      ∀ q ∈ targets, q ∈ Q → v q = 0
  | [], _, _, _, hq, _ => by simp at hq
  | targetQ :: restT, w, hct, q, hq, hqQ => by
    simp only [checkTargetsPacked] at hct
    by_cases hX : checkPackedUnit targetQ false Q
        (linCombPacked (rows.map fun row => packOnQ row Q) w) = true
    · simp only [hX, ↓reduceIte] at hct
      by_cases hZ : checkPackedUnit targetQ true Q
          (linCombPacked (rows.map fun row => packOnQ row Q) (w / shift)) = true
      · simp only [hZ, ↓reduceIte] at hct
        rcases List.mem_cons.mp hq with rfl | hqRest
        · exact zero_at_target h63 hrows hqQ hvOrth hvSupp hX hZ
        · exact checkTargetsPacked_sound h63 hrows hvOrth hvSupp restT
            ((w / shift) / shift) hct q hqRest hqQ
      · simp [hZ] at hct
    · simp [hX] at hct

/-- Tail-recursive check of a list of qudit subsets against packed certificate integers. -/
def checkSubsetList {n : ℕ} (shift : ℕ) (rows : List (List ℕ)) :
    List (List (Fin n)) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | Q :: qs, certQ :: certs =>
    let mRows := rows.map fun row => packOnQ row Q
    if checkTargetsPacked shift Q mRows Q certQ then
      checkSubsetList shift rows qs certs
    else false

/-- Semantic property that no nonzero element of `N(spanRows n rows)` is supported on any `Q ∈ qs`. -/
def AllSubsetsChecked (n : ℕ) (rows : List (List ℕ)) (qs : List (List (Fin n))) : Prop :=
  ∀ Q ∈ qs, ∀ v : Pauli 3 1 n,
    (∀ w ∈ spanRows n rows, symp w v = 0) → (∀ i : Fin n, i ∉ Q → v i = 0) → v = 0

lemma checkSubsetList_sound {n : ℕ} {rows : List (List ℕ)} {shift : ℕ}
    (h63 : rows.length ≤ 63)
    (hrows : ∀ row ∈ rows, ValidRow row) :
    ∀ (qs : List (List (Fin n))) (certs : List ℕ),
      checkSubsetList shift rows qs certs = true →
      AllSubsetsChecked n rows qs
  | [], _, _ => fun _ hQ => by simp at hQ
  | _ :: _, [], hchk => by simp [checkSubsetList] at hchk
  | Q :: qs, certQ :: certs, hchk => by
    simp only [checkSubsetList] at hchk
    by_cases hct : checkTargetsPacked shift Q
        (rows.map fun row => packOnQ row Q) Q certQ = true
    · simp only [hct, ↓reduceIte] at hchk
      intro Q' hQ' v hvOrth hvSupp
      rcases List.mem_cons.mp hQ' with rfl | hQrest
      · have hzeroQ := checkTargetsPacked_sound h63 hrows hvOrth hvSupp Q' certQ hct
        funext i
        by_cases hi : i ∈ Q'
        · exact hzeroQ i hi hi
        · exact hvSupp i hi
      · exact checkSubsetList_sound h63 hrows qs certs hchk Q' hQrest v hvOrth hvSupp
    · simp [hct] at hchk

/-- Check a slice `[off, off + len)` of `(List.finRange n).sublistsLen (d - 1)` using literal `shift`. -/
def checkChunk (n d shift : ℕ) (gs : List String) (off len : ℕ) (certs : List ℕ) : Bool :=
  let rows := gs.map unpackRow
  let qs := (((List.finRange n).sublistsLen (d - 1)).drop off).take len
  decide (rows.length ≤ 63) &&
    checkSubsetList shift rows qs certs

theorem checkChunk_sound {n d shift off len : ℕ} {gs : List String} {certs : List ℕ}
    (h : checkChunk n d shift gs off len certs = true) :
    AllSubsetsChecked n (gs.map unpackRow)
      ((((List.finRange n).sublistsLen (d - 1)).drop off).take len) := by
  simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact checkSubsetList_sound h.1 (validRows_map_unpack gs) _ _ h.2

/-- Check the tail `[off, ∞)` of `(List.finRange n).sublistsLen (d - 1)` using literal `shift`. -/
def checkTailChunk (n d shift : ℕ) (gs : List String) (off : ℕ) (certs : List ℕ) : Bool :=
  let rows := gs.map unpackRow
  let qs := ((List.finRange n).sublistsLen (d - 1)).drop off
  decide (rows.length ≤ 63) &&
    checkSubsetList shift rows qs certs

theorem checkTailChunk_sound {n d shift off : ℕ} {gs : List String} {certs : List ℕ}
    (h : checkTailChunk n d shift gs off certs = true) :
    AllSubsetsChecked n (gs.map unpackRow)
      (((List.finRange n).sublistsLen (d - 1)).drop off) := by
  simp only [checkTailChunk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact checkSubsetList_sound h.1 (validRows_map_unpack gs) _ _ h.2

/-- Combine adjacent slice proofs without re-evaluating `sublistsLen`. -/
theorem allSubsetsChecked_step {n : ℕ} {rows : List (List ℕ)} {qs : List (List (Fin n))}
    {off len : ℕ}
    (hhead : AllSubsetsChecked n rows ((qs.drop off).take len))
    (htail : AllSubsetsChecked n rows (qs.drop (off + len))) :
    AllSubsetsChecked n rows (qs.drop off) := by
  have heq : (qs.drop off).take len ++ qs.drop (off + len) = qs.drop off := by
    have hd : (qs.drop off).drop len = qs.drop (off + len) := by
      simp [List.drop_drop]
    rw [← hd, List.take_append_drop]
  rw [← heq]
  intro Q hQ
  rcases List.mem_append.mp hQ with h1 | h2
  · exact hhead Q h1
  · exact htail Q h2

/-- Base code check (parameters, RREF pivots, and symplectic isotropy). -/
def checkCode (n k d : ℕ) (gs : List String) (pivs : List ℕ) : Bool :=
  let rows := gs.map unpackRow
  decide (rows.length = n - k ∧ k ≤ n ∧ 2 ≤ d ∧ d - 1 ≤ n ∧ rows.length ≤ 63) &&
    checkPivots n rows pivs &&
    checkIsotropy n rows

/-- Single-shot check for a qutrit pure lower-bound witness. -/
def check (n k d shift : ℕ) (gs : List String) (pivs : List ℕ) (certs : List ℕ) : Bool :=
  checkCode n k d gs pivs &&
    checkTailChunk n d shift gs 0 certs

/-- Core soundness from `checkCode` plus `AllSubsetsChecked` on all `(d - 1)`-subsets. -/
theorem sound_of_subsets {n k d : ℕ} {gs : List String} {pivs : List ℕ}
    (hcode : checkCode n k d gs pivs = true)
    (hsub : AllSubsetsChecked n (gs.map unpackRow) ((List.finRange n).sublistsLen (d - 1))) :
    CertBounds.Pure.PureLowerBound 3 1 n k d := by
  classical
  simp only [checkCode, Bool.and_eq_true, decide_eq_true_eq] at hcode
  obtain ⟨⟨⟨hrlen, _, hd2, hdn, _⟩, hpiv⟩, hiso⟩ := hcode
  set rows := gs.map unpackRow
  have hrank : Module.finrank (ZMod 3) (spanRows n rows) = 1 * (n - k) := by
    rw [spanRows_finrank hpiv, hrlen, one_mul]
  let C : AdditiveStabilizerCode 3 1 n k :=
    ⟨spanRows n rows, checkIsotropy_sound hiso, hrank⟩
  refine ⟨C, fun v hv hv0 => ?_⟩
  by_contra hlt
  push Not at hlt
  let Z : Finset (Fin n) := Finset.univ.filter fun i => v i = 0
  have hcount := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => v i = 0)
  have hw : Z.card + wt v = n := by simpa [Z, wt] using hcount
  have hZge : n - (d - 1) ≤ Z.card := by omega
  obtain ⟨U, hUZ, hUcard⟩ := Finset.exists_subset_card_eq hZge
  let B : Finset (Fin n) := Uᶜ
  have hBcard : B.card = d - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hUcard]
    omega
  let Q : List (Fin n) := (List.finRange n).filter fun i => i ∈ B
  have hQset : Q.toFinset = B := by ext i; simp [Q]
  have hQnodup : Q.Nodup := (List.nodup_finRange n).filter _
  have hQlen : Q.length = d - 1 := by
    rw [← List.toFinset_card_of_nodup hQnodup, hQset, hBcard]
  have hQmem : Q ∈ (List.finRange n).sublistsLen (d - 1) :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, hQlen⟩
  have hvSupp : ∀ i : Fin n, i ∉ Q → v i = 0 := by
    intro i hiQ
    have hiB : i ∉ B := by
      intro hB
      exact hiQ (by simp [Q, hB])
    have hiU : i ∈ U := by simpa [B] using hiB
    exact (Finset.mem_filter.mp (hUZ hiU)).2
  exact hv0 (hsub Q hQmem v hv hvSupp)

/-- Single-shot pure lower-bound soundness theorem. -/
theorem sound_pure {n k d shift : ℕ} {gs : List String} {pivs : List ℕ} {certs : List ℕ}
    (h : check n k d shift gs pivs certs = true) :
    CertBounds.Pure.PureLowerBound 3 1 n k d := by
  simp only [check, Bool.and_eq_true] at h
  have hsub := checkTailChunk_sound h.2
  simp only [List.drop_zero] at hsub
  exact sound_of_subsets h.1 hsub

/-- Single-shot degenerate lower-bound soundness corollary. -/
theorem sound_degen {n k d shift : ℕ} {gs : List String} {pivs : List ℕ} {certs : List ℕ}
    (h : check n k d shift gs pivs certs = true) :
    CertBounds.Spec.LowerBound 3 1 n k d :=
  CertBounds.Pure.lowerBound_of_pureLowerBound (sound_pure h)

end CertBounds.QutritSyndromeWitness
