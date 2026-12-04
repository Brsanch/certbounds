/-
SPDX-License-Identifier: MIT

Kernel-checked information-set certificates for additive stabilizer codes on
ququarts (`q = 4`, so `p = 2`, `m = 2`), proving pure lower bounds
`CertBounds.Pure.PureLowerBound 2 2 n k d`.

This file does not modify the pinned `CertBounds.Spec` or `CertBounds.Comparator`.

Encoding. A Pauli operator on `n` ququarts is a word `Fin n → F16`, where the
local symbol `a < 16` stores bits `0, 1` (X part, polynomial-basis bits of
`F_4`) and bits `2, 3` (Z part). `decode` maps it to `Spec.Pauli 2 2 n`.

Certificate data. `stab` is an `F_2`-basis candidate for the stabilizer `S`
(`sS` vectors) and `norm` an `F_2`-basis candidate for a space containing `S`
(`sN` vectors). The checker verifies
* `stab` is isotropic and `norm` is symplectically orthogonal to `stab`,
* a left inverse of `norm` on `sN` binary coordinates (linear independence),
* coefficient rows expressing each `stab` vector in `span norm`,
* information sets: each lists qudits `Q` and binary coordinates `coords`
  inside those qudits, with a left inverse of `norm` restricted to `coords`.

Soundness. If the check passes then `S = span stab` has dimension `sS` and its
symplectic complement is `span norm` of dimension `sN = 4 n - sS`, and every
nonzero vector of `span norm` is nonzero on the qudits of every information
set. If every `t`-subset of qudits is listed and `t + d ≤ n + 1`, every nonzero
normalizer vector has qudit weight at least `d`.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.List.Sublists
import CertBounds.FiniteFields
import CertBounds.Pure
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace CertBounds.AdditiveWitness

open CertBounds.Spec FiniteFields

/-- Binary coefficient rows and words. -/
abbrev Bits (s : ℕ) := Fin s → Bool

/-- Words of local Pauli symbols. -/
abbrev PW (n : ℕ) := Fin n → F16

/-- XOR of two Boolean coefficient rows. -/
def bxor {s : ℕ} (a b : Bits s) : Bits s := fun i => xor (a i) (b i)

/-- Symbol-wise XOR (addition in the `F_2` vector space `F16`). -/
def wxor {n : ℕ} (u v : PW n) : PW n := fun i => elt (Nat.xor (u i).val (v i).val)

/-- Local Pauli operator of a symbol: bits `0, 1` are X, bits `2, 3` are Z. -/
def loc (a : F16) : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) :=
  (fun j => bit a.val j.val, fun j => bit a.val (2 + j.val))

/-- Decode a word to the pinned Pauli space. -/
def decode {n : ℕ} (v : PW n) : Pauli 2 2 n := fun i => loc (v i)

theorem loc_xor : ∀ a b : F16, loc (elt (Nat.xor a.val b.val)) = loc a + loc b := by decide

theorem decode_wxor {n : ℕ} (u v : PW n) : decode (wxor u v) = decode u + decode v := by
  funext i
  exact loc_xor (u i) (v i)

theorem loc_eq_zero : ∀ a : F16, loc a = 0 ↔ a = 0 := by decide

theorem decode_injective {n : ℕ} : Function.Injective (@decode n) := by
  intro u v h
  funext i
  have := congrFun h i
  -- loc injective by decide
  have hinj : ∀ a b : F16, loc a = loc b → a = b := by decide
  exact hinj _ _ this

/-- The `c`-th binary coordinate of a word: qudit `c / 4`, local bit `c % 4`. -/
def coord {n : ℕ} (v : PW n) (c : Nat) : Bool :=
  if h : c / 4 < n then (v ⟨c / 4, h⟩).val / 2 ^ (c % 4) % 2 = 1 else false


set_option maxRecDepth 100000

/-- A binary coordinate functional on one local Pauli. -/
def localBit (j : Fin 4) : Local →ₗ[ZMod 2] ZMod 2 where
  toFun v := if h : j.val < 2 then v.1 ⟨j.val,h⟩ else v.2 ⟨j.val-2, by omega⟩
  map_add' a b := by split <;> rfl
  map_smul' a b := by split <;> rfl

theorem localBit_loc : ∀ (a : F16) (j : Fin 4),
    localBit j (loc a) = bit a.val j.val := by decide

/-- Coordinate restriction is linear in the pinned Pauli space. -/
def binaryCoord {n : ℕ} (c : Fin (4*n)) : Pauli 2 2 n →ₗ[ZMod 2] ZMod 2 :=
  (localBit ⟨c.val % 4, Nat.mod_lt _ (by decide)⟩).comp
    (LinearMap.proj ⟨c.val / 4, by omega⟩)

@[simp] theorem binaryCoord_decode {n : ℕ} (c : Fin (4*n)) (v : PW n) :
    binaryCoord c (decode v) = bit (v ⟨c.val / 4, by omega⟩).val (c.val % 4) :=
  localBit_loc _ _

/-- Direct bit computation of the symplectic form, including the local table check. -/
def wordSymp {n : ℕ} (u v : PW n) : ZMod 2 :=
  (List.ofFn fun i => localForm (loc (u i)) (loc (v i))).foldl (· + ·) 0

theorem local_form_table : ∀ a b : F16,
    localForm (loc a) (loc b) =
      bit a.val 0 * bit b.val 2 + bit a.val 1 * bit b.val 3 +
      bit a.val 2 * bit b.val 0 + bit a.val 3 * bit b.val 1 := by decide

theorem wordSymp_eq {n : ℕ} (u v : PW n) :
    wordSymp u v = symp (decode u) (decode v) := by
  rw [wordSymp, ← List.sum_eq_foldl, List.sum_ofFn]
  rfl

/-- An arbitrary binary left inverse on selected coordinates. -/
structure RankCert (n s : ℕ) where
  coords : Fin s → Fin (4*n)
  inverse : Matrix (Fin s) (Fin s) (ZMod 2)
  packedRows : Fin s → ℕ

/-- An information set also records its qudits, checked against all binary coordinates. -/
structure InfoCert (n s : ℕ) extends RankCert n s where
  qudits : List (Fin n)

structure Data (n sS sN : ℕ) where
  stab : Fin sS → PW n
  norm : Fin sN → PW n
  stabRank : RankCert n sS
  normRank : RankCert n sN
  stabInNorm : Fin sS → Fin sN → ZMod 2
  infoSets : List (InfoCert n sN)

/-- Linear combination of decoded words; no multiplicative F16 structure is used. -/
def encode {n s : ℕ} (G : Fin s → PW n) : (Fin s → ZMod 2) →ₗ[ZMod 2] Pauli 2 2 n where
  toFun a := ∑ j, a j • decode (G j)
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum, smul_smul]

def spanWords {n s : ℕ} (G : Fin s → PW n) := LinearMap.range (encode G)

theorem spanWords_eq_span {n s : ℕ} (G : Fin s → PW n) :
    spanWords G = Submodule.span (ZMod 2) (Set.range fun j => decode (G j)) := by
  classical
  apply le_antisymm
  · rintro v ⟨a,rfl⟩
    change (∑ j, a j • decode (G j)) ∈ _
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · apply Submodule.span_le.mpr
    rintro v ⟨j,rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    simp [encode, Pi.single_apply, ite_smul]

def fastSum {s : ℕ} (f : Fin s → ZMod 2) : ZMod 2 := (List.ofFn f).foldl (· + ·) 0

theorem fastSum_eq {s : ℕ} (f : Fin s → ZMod 2) : fastSum f = ∑ i, f i := by
  rw [fastSum, ← List.sum_eq_foldl, List.sum_ofFn]

def restrictionMatrix {n s : ℕ} (G : Fin s → PW n) (c : RankCert n s) :
    Matrix (Fin s) (Fin s) (ZMod 2) := fun i j => binaryCoord (c.coords i) (decode (G j))

/-- Reading a packed binary row. Natural-number XOR is reduced by the kernel. -/
def packedBit (a j : ℕ) : ZMod 2 := if a.testBit j then 1 else 0

theorem packedBit_xor (a b j : ℕ) :
    packedBit (Nat.xor a b) j = packedBit a j + packedBit b j := by
  unfold packedBit
  have hx : (Nat.xor a b).testBit j = ((a.testBit j) ^^ (b.testBit j)) := Nat.testBit_xor a b j
  rw [hx]
  generalize a.testBit j = x
  generalize b.testBit j = y
  revert x y
  decide

def xorRows (l : List ℕ) : ℕ := l.foldr Nat.xor 0

theorem packedBit_xorRows (l : List ℕ) (j : ℕ) :
    packedBit (xorRows l) j = (l.map (fun a => packedBit a j)).sum := by
  induction l with
  | nil => simp [xorRows, packedBit]
  | cons a l ih => simpa only [xorRows, List.foldr_cons, packedBit_xor,
      List.map_cons, List.sum_cons] using congrArg (packedBit a j + ·) ih

def checkRank {n s : ℕ} (G : Fin s → PW n) (c : RankCert n s) : Bool :=
  ((List.finRange s).all fun a => (List.finRange s).all fun j =>
    decide (packedBit (c.packedRows a) j.val = restrictionMatrix G c a j)) &&
  (List.finRange s).all fun i =>
    decide (xorRows (List.ofFn (fun a => if c.inverse i a = 0 then 0 else c.packedRows a)) = 2^i.val)

theorem checkRank_sound {n s : ℕ} (G : Fin s → PW n) (c : RankCert n s)
    (h : checkRank G c = true) : c.inverse * restrictionMatrix G c = 1 := by
  simp only [checkRank, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, decide_eq_true_eq] at h
  ext i j
  have he := congrArg (fun a => packedBit a j.val) (h.2 i)
  change packedBit (xorRows _) j.val = packedBit (2^i.val) j.val at he
  rw [packedBit_xorRows, List.map_ofFn, List.sum_ofFn] at he
  have hmul : ∀ (x y : ZMod 2), (if x = 0 then 0 else y) = x*y := by decide
  have hb0 : packedBit 0 j.val = 0 := by simp [packedBit]
  have hbif : ∀ (x : ZMod 2) (y : ℕ),
      packedBit (if x=0 then 0 else y) j.val = if x=0 then 0 else packedBit y j.val := by
    intro x y
    by_cases hx : x=0 <;> simp only [hx, if_true, if_false, hb0]
  change (∑ a, packedBit (if c.inverse i a = 0 then 0 else c.packedRows a) j.val) =
    packedBit (2^i.val) j.val at he
  simp only [hbif] at he
  change (∑ a, if c.inverse i a = 0 then 0 else packedBit (c.packedRows a) j.val) =
    packedBit (2^i.val) j.val at he
  simp only [h.1, hmul] at he
  simpa only [Matrix.mul_apply, Matrix.one_apply, packedBit, Nat.testBit_two_pow,
    decide_eq_true_eq, Fin.val_inj] using he

theorem info_zero {n s : ℕ} (G : Fin s → PW n) (c : RankCert n s)
    (h : checkRank G c = true) (a : Fin s → ZMod 2)
    (ha : ∀ i, binaryCoord (c.coords i) (encode G a) = 0) : a = 0 := by
  have hz : (restrictionMatrix G c).mulVec a = 0 := by
    ext i
    simpa [restrictionMatrix, Matrix.mulVec, dotProduct, encode, mul_comm,
      map_sum, map_smul] using ha i
  have hi := congrArg (fun x => c.inverse.mulVec x) hz
  change c.inverse.mulVec ((restrictionMatrix G c).mulVec a) = c.inverse.mulVec 0 at hi
  rw [Matrix.mulVec_mulVec, checkRank_sound G c h] at hi
  simpa using hi

theorem encode_injective {n s : ℕ} (G : Fin s → PW n) (c : RankCert n s)
    (h : checkRank G c = true) : Function.Injective (encode G) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  apply info_zero G c h a
  intro i
  rw [ha, map_zero]

theorem spanWords_rank {n s : ℕ} (G : Fin s → PW n) (c : RankCert n s)
    (h : checkRank G c = true) : Module.finrank (ZMod 2) (spanWords G) = s := by
  rw [spanWords, LinearMap.finrank_range_of_inj (encode_injective G c h)]
  simp

def checkInfoCert {n sS sN : ℕ} (W : Data n sS sN) (c : InfoCert n sN) : Bool :=
  checkRank W.norm c.toRankCert &&
    (List.finRange sN).all fun j => decide (⟨(c.coords j).val / 4, by omega⟩ ∈ c.qudits)

def checkInfo {n sS sN : ℕ} (W : Data n sS sN) : Bool :=
  W.infoSets.all (checkInfoCert W)

def checkCoverage {n sS sN : ℕ} (W : Data n sS sN) (t : ℕ) : Bool :=
  ((List.finRange n).sublistsLen t).all fun Q =>
    W.infoSets.any fun c => decide (c.qudits = Q)

/-- All computations use constructive finite decisions; the existential proof is separate. -/
def check {n sS sN : ℕ} (W : Data n sS sN) (k d t : ℕ) : Bool :=
  decide (sS + sN = 4*n ∧ sS = 2*(n-k) ∧ t+d ≤ n+1 ∧ 1 ≤ d) &&
  checkRank W.stab W.stabRank && checkRank W.norm W.normRank &&
  (List.finRange sS).all (fun i => (List.finRange sS).all fun j =>
    decide (wordSymp (W.stab i) (W.stab j) = 0)) &&
  (List.finRange sS).all (fun i => (List.finRange sN).all fun j =>
    decide (wordSymp (W.stab i) (W.norm j) = 0)) &&
  (List.finRange sS).all (fun i => decide (encode W.norm (W.stabInNorm i) = decode (W.stab i))) &&
  checkInfo W && checkCoverage W t

theorem coverage_sound {n sS sN t : ℕ} (W : Data n sS sN)
    (h : checkCoverage W t = true) (B : Finset (Fin n)) (hB : B.card = t) :
    ∃ c ∈ W.infoSets, c.qudits.toFinset = B := by
  let l := (List.finRange n).filter fun i => i ∈ B
  have hlset : l.toFinset = B := by ext i; simp [l]
  have hlnodup : l.Nodup := (List.nodup_finRange n).filter _
  have hllen : l.length = t := by
    rw [← List.toFinset_card_of_nodup hlnodup, hlset, hB]
  have hlmem : l ∈ (List.finRange n).sublistsLen t :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, hllen⟩
  obtain ⟨c,hc,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h l hlmem)
  exact ⟨c,hc, by rw [of_decide_eq_true he, hlset]⟩

theorem orthogonal_spans {n r s : ℕ} (G : Fin r → PW n) (H : Fin s → PW n)
    (h : ∀ i j, wordSymp (G i) (H j) = 0) : spanWords H ≤ normalizer (spanWords G) := by
  rintro v ⟨a,rfl⟩ w ⟨b,rfl⟩
  change sympBil 2 2 n (encode G b) (encode H a) = 0
  simp only [encode, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp [sympBil_apply, ← wordSymp_eq, h]

theorem normalizer_distance {n sS sN d t : ℕ} (W : Data n sS sN)
    (hspan : normalizer (spanWords W.stab) = spanWords W.norm)
    (hi : checkInfo W = true) (hc : checkCoverage W t = true)
    (ht : t+d ≤ n+1) : Pure.NormalizerPureDistAtLeast (spanWords W.stab) d := by
  classical
  intro v hv hn
  by_contra hd
  have hvn : v ∈ normalizer (spanWords W.stab) := hv
  rw [hspan] at hvn
  obtain ⟨a,ha⟩ : ∃ a, encode W.norm a = v := hvn
  let Z : Finset (Fin n) := Finset.univ.filter fun i => v i = 0
  have hz : t ≤ Z.card := by
    have hcount := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => v i = 0)
    have hw : Z.card + wt v = n := by simpa [Z, wt] using hcount
    omega
  obtain ⟨B,hBZ,hB⟩ := Finset.exists_subset_card_eq hz
  obtain ⟨c,hcm,hcover⟩ := coverage_sound W hc B hB
  have hci := List.all_eq_true.mp hi c hcm
  simp only [checkInfoCert, Bool.and_eq_true] at hci
  have haz : a = 0 := by
    apply info_zero W.norm c.toRankCert hci.1 a
    intro i
    have hm := of_decide_eq_true (List.all_eq_true.mp hci.2 i (List.mem_finRange i))
    have hbin : (⟨(c.coords i).val / 4, by omega⟩ : Fin n) ∈ B := by
      rw [← hcover]
      exact List.mem_toFinset.mpr hm
    have he := (Finset.mem_filter.mp (hBZ hbin)).2
    rw [ha]
    change localBit _ (v _) = 0
    rw [he, map_zero]
  exact hn (by rw [← ha, haz, map_zero])

/-- A successful finite replay proves a pure lower bound in the pinned additive model. -/
theorem sound {n sS sN k d t : ℕ} (W : Data n sS sN)
    (h : check W k d t = true) : Pure.PureLowerBound 2 2 n k d := by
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
  refine ⟨⟨spanWords W.stab, (fun u hu v hv => his hv u hu), hrS.trans hp.2.1⟩, ?_⟩
  exact normalizer_distance W heq hi hc hp.2.2.1

/-- Hex decoding is only an encoding function; raw shape checks are exported separately. -/
def hexDigit (c : Char) : ℕ := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

def wordOfString (n : ℕ) (s : String) : PW n :=
  fun i => elt (hexDigit (s.toList.getD i.val '0'))

def bitsOfString (s : ℕ) (v : String) : Fin s → ZMod 2 :=
  fun i => if v.toList.getD i.val '0' = '1' then 1 else 0

def rankOfLists (n s : ℕ) (hn : 0 < n) (coords : List ℕ) (rows : List String) (packed : List ℕ) : RankCert n s where
  coords i := ⟨coords.getD i.val 0 % (4*n), Nat.mod_lt _ (by omega)⟩
  inverse i := bitsOfString s (rows.getD i.val "")
  packedRows i := packed.getD i.val 0

def infoOfLists (n s : ℕ) (hn : 0 < n) (pair : (List ℕ × List ℕ × List String) × List ℕ) : InfoCert n s where
  toRankCert := rankOfLists n s hn pair.1.2.1 pair.1.2.2 pair.2
  qudits := pair.1.1.map fun i => ⟨i % n, Nat.mod_lt _ hn⟩

/-- Shape checks prevent defaults/wrapping and bind the strings to their intended data. -/
def rawWellFormed (n sS sN t : ℕ) (stab norm : List String)
    (coords : List ℕ) (inv coeff : List String)
    (infos : List (List ℕ × List ℕ × List String)) : Bool :=
  let wordsOK := fun (l : List String) (r : ℕ) => l.length == r &&
    l.all (fun s => s.toList.length == n && s.toList.all (fun c => decide (c ∈ "0123456789abcdef".toList)))
  let bitsOK := fun (l : List String) (r c : ℕ) => l.length == r &&
    l.all (fun s => s.toList.length == c && s.toList.all (fun b => b == '0' || b == '1'))
  let coordsOK := fun (l : List ℕ) => l.length == sN && l.all (fun c => decide (c < 4*n))
  wordsOK stab sS && wordsOK norm sN && coordsOK coords && bitsOK inv sN sN &&
    bitsOK coeff sS sN && infos.all (fun e => e.1.length == t &&
      e.1.all (fun q => decide (q < n)) && decide (e.1.Pairwise (· < ·)) &&
      coordsOK e.2.1 && bitsOK e.2.2 sN sN)

end CertBounds.AdditiveWitness
