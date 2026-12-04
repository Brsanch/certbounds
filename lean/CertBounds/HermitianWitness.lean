/- SPDX-License-Identifier: MIT -/
import CertBounds.FiniteFields
import CertBounds.Singleton
import CertBounds.Pure
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sublists
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace CertBounds.HermitianWitness
open FiniteFields Spec
open scoped BigOperators
set_option maxRecDepth 100000

abbrev Word (n : ℕ) := Fin n → F16

def hermitian {n : ℕ} (u v : Word n) : F16 := ∑ i, u i * conj (v i)

def encode {n r : ℕ} (G : Fin r → Word n) (c : Word r) : Word n :=
  fun i => ∑ a, c a * G a i

def encodeLinear {n r : ℕ} (G : Fin r → Word n) : Word r →ₗ[ZMod 2] Word n where
  toFun := encode G
  map_add' c e := by
    ext i
    simp [encode, add_mul, Finset.sum_add_distrib]
  map_smul' s c := by
    ext i
    simp [encode, Finset.smul_sum]

def psiVec {n : ℕ} (v : Word n) : Pauli 2 2 n := fun i => psi (v i)
def psiVecLinear (n : ℕ) : Word n →ₗ[ZMod 2] Pauli 2 2 n where
  toFun := psiVec
  map_add' a b := by ext i : 1; exact psi_add _ _
  map_smul' s a := by ext i : 1; exact psi_smul _ _

theorem psiVec_bijective (n : ℕ) : Function.Bijective (@psiVec n) :=
by
  constructor
  · intro u v h
    funext i
    exact psi_bijective.injective (congr_fun h i)
  · intro v
    choose u hu using fun i => psi_bijective.surjective (v i)
    exact ⟨u, funext hu⟩

@[simp] theorem psiVec_zero {n : ℕ} : psiVec (0 : Word n) = 0 := by
  ext i : 1
  exact psi_zero

/-- Computable qudit weight. -/
def cwtf {n : ℕ} (v : Pauli 2 2 n) : ℕ := (Finset.univ.filter fun i => v i ≠ 0).card

theorem cwtf_eq_wt {n : ℕ} (v : Pauli 2 2 n) : cwtf v = wt v := by
  unfold cwtf wt
  congr 1

theorem psiVec_weight {n : ℕ} (u : Word n) :
    wt (psiVec u) = (Finset.univ.filter fun i => u i ≠ 0).card := by
  classical
  unfold wt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, psiVec]
  rw [← psi_zero]
  exact not_congr psi_bijective.injective.eq_iff

theorem symp_psi {n : ℕ} (u v : Word n) :
    symp (psiVec u) (psiVec v) = tr (elt 7 * hermitian u v) := by
  change (∑ i, localForm (psi (u i)) (psi (v i))) = _
  simp only [psi_form, hermitian, Finset.mul_sum]
  exact (map_sum traceHom _ _).symm

theorem hermitian_encode_left {n r : ℕ} (G : Fin r → Word n) (c : Word r) (u : Word n) :
    hermitian (encode G c) u = ∑ a, c a * hermitian (G a) u := by
  simp only [hermitian, encode, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem hermitian_encode_right {n r : ℕ} (G : Fin r → Word n) (c : Word r) (u : Word n) :
    hermitian u (encode G c) = ∑ a, conj (c a) * hermitian u (G a) := by
  change (∑ i, u i * conjHom (∑ a, c a * G a i)) = _
  simp only [map_sum, map_mul]
  change (∑ i, u i * ∑ a, conj (c a) * conj (G a i)) = _
  simp only [Finset.mul_sum, hermitian]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] theorem hermitian_add_right {n : ℕ} (w u v : Word n) :
    hermitian w (u+v) = hermitian w u + hermitian w v := by
  simp [hermitian, mul_add, Finset.sum_add_distrib]

/-- A systematic witness uses `r` head coordinates and `t` free coordinates. -/
structure Data (r t : ℕ) where
  G : Fin r → Word (r+t)
  D : Fin t → Word (r+t)

/-- An information set and a left inverse of its coordinate-by-basis matrix. -/
structure InfoCert (n t : ℕ) where
  coord : Fin t → Fin n
  inverse : Matrix (Fin t) (Fin t) F16

def InfoCert.valid {r t : ℕ} (W : Data r t) (c : InfoCert (r+t) t) : Prop :=
  c.inverse * (show Matrix (Fin t) (Fin t) F16 from fun i j => W.D j (c.coord i)) = 1
instance {r t : ℕ} (W : Data r t) (c : InfoCert (r+t) t) : Decidable (c.valid W) :=
  inferInstanceAs (Decidable (_ = _))

/-- List-fold evaluation avoids constructing finset sums during replay. -/
def fastSum {t : ℕ} (f : Fin t → F16) : F16 := (List.ofFn f).foldl (· + ·) 0

theorem fastSum_eq {t : ℕ} (f : Fin t → F16) : fastSum f = ∑ i, f i := by
  rw [fastSum, ← List.sum_eq_foldl, List.sum_ofFn]

def checkOne {r t : ℕ} (W : Data r t) (c : InfoCert (r+t) t) : Bool :=
  (List.finRange t).all fun i => (List.finRange t).all fun j =>
    decide (fastSum (fun a => c.inverse i a * W.D j (c.coord a)) =
      if i=j then 1 else 0)

theorem checkOne_sound {r t : ℕ} (W : Data r t) (c : InfoCert (r+t) t)
    (hc : checkOne W c = true) : c.valid W := by
  apply Matrix.ext
  intro i j
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_finRange i))
    j (List.mem_finRange j)
  have h := of_decide_eq_true h
  simpa only [fastSum_eq, Matrix.mul_apply, Matrix.one_apply] using h

def checkInfo {r t : ℕ} (W : Data r t) (certs : List (InfoCert (r+t) t)) : Bool :=
  certs.all fun c => checkOne W c

def checkCoverage {n t : ℕ} (certs : List (InfoCert n t)) : Bool :=
  ((List.finRange n).sublistsLen t).all fun B =>
    certs.any fun c => decide (List.ofFn c.coord = B)

def Structural {r t : ℕ} (W : Data r t) : Prop :=
  (∀ a b, W.G a (Fin.castAdd t b) = if a=b then 1 else 0) ∧
  (∀ a b, W.D a (Fin.natAdd r b) = if a=b then 1 else 0) ∧
  (∀ a b, hermitian (W.G a) (W.G b) = 0) ∧
  (∀ a b, hermitian (W.G a) (W.D b) = 0)
instance {r t : ℕ} (W : Data r t) : Decidable (Structural W) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def check {r t : ℕ} (W : Data r t) (k : ℕ) (certs : List (InfoCert (r+t) t)) : Bool :=
  decide (Structural W) && decide (4*r = 2*((r+t)-k)) &&
    checkInfo W certs && checkCoverage certs

theorem coverage_sound {n t : ℕ} {certs : List (InfoCert n t)}
    (hc : checkCoverage certs = true) (B : Finset (Fin n)) (hB : B.card = t) :
    ∃ c ∈ certs, Finset.univ.image c.coord = B := by
  let l := (List.finRange n).filter fun i => i ∈ B
  have hlset : l.toFinset = B := by
    ext i
    simp [l]
  have hlnodup : l.Nodup := (List.nodup_finRange n).filter _
  have hllen : l.length = t := by
    rw [← List.toFinset_card_of_nodup hlnodup, hlset, hB]
  have hlmem : l ∈ (List.finRange n).sublistsLen t :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, hllen⟩
  have h := List.all_eq_true.mp hc l hlmem
  obtain ⟨c, hc, heq⟩ := List.any_eq_true.mp h
  have heq := of_decide_eq_true heq
  refine ⟨c, hc, ?_⟩
  rw [← hlset, ← heq]
  ext i
  simp

theorem info_zero {r t : ℕ} (W : Data r t) (c : InfoCert (r+t) t)
    (hc : c.valid W) (a : Word t) (ha : ∀ i, encode W.D a (c.coord i) = 0) : a = 0 := by
  let M : Matrix (Fin t) (Fin t) F16 := fun i j => W.D j (c.coord i)
  have hz : M.mulVec a = 0 := by
    ext i
    simpa [M, Matrix.mulVec, dotProduct, encode, mul_comm] using ha i
  have h := congrArg (fun x => c.inverse.mulVec x) hz
  change c.inverse.mulVec (M.mulVec a) = c.inverse.mulVec 0 at h
  rw [Matrix.mulVec_mulVec] at h
  change (c.inverse * _).mulVec a = _ at h
  rw [hc] at h
  simpa using h

theorem encode_head {r t : ℕ} (W : Data r t)
    (hG : ∀ a b, W.G a (Fin.castAdd t b) = if a=b then 1 else 0)
    (c : Word r) (b : Fin r) : encode W.G c (Fin.castAdd t b) = c b := by
  simp [encode, hG]

theorem encode_tail {r t : ℕ} (W : Data r t)
    (hD : ∀ a b, W.D a (Fin.natAdd r b) = if a=b then 1 else 0)
    (c : Word t) (b : Fin t) : encode W.D c (Fin.natAdd r b) = c b := by
  simp [encode, hD]

/-- The checked systematic dual basis spans the full Hermitian complement. -/
theorem dual_spans {r t : ℕ} (W : Data r t) (hs : Structural W) (u : Word (r+t))
    (hu : ∀ a, hermitian (W.G a) u = 0) : ∃ c, encode W.D c = u := by
  let c : Word t := fun j => u (Fin.natAdd r j)
  let v := u + encode W.D c
  have hv : ∀ a, hermitian (W.G a) v = 0 := by
    intro a
    simp [v, hermitian_encode_right, hu, hs.2.2.2]
  have ht : ∀ j, v (Fin.natAdd r j) = 0 := by
    intro j
    simp [v, encode_tail W hs.2.1, c]
  have hh : ∀ a, v (Fin.castAdd t a) = 0 := by
    intro a
    have h := hv a
    simp only [hermitian, Fin.sum_univ_add, hs.1, ht, conj_zero, mul_zero,
      Finset.sum_const_zero, add_zero] at h
    have he : conj (v (Fin.castAdd t a)) = 0 := by simpa using h
    have := congrArg conj he
    simpa using this
  have hz : v = 0 := by
    funext i
    exact Fin.addCases hh ht i
  refine ⟨c, ?_⟩
  funext i
  have h := congr_fun hz i
  have := congrArg (fun x => u i + x) h
  simpa [v, add_assoc, ← add_assoc] using this

/-- Stabilizer as an F₂-linear image; the systematic rank check supplies injectivity. -/
def stabilizerMap {r t : ℕ} (W : Data r t) : Word r →ₗ[ZMod 2] Pauli 2 2 (r+t) :=
  (psiVecLinear (r+t)).comp (encodeLinear W.G)

def stabilizer {r t : ℕ} (W : Data r t) : Submodule (ZMod 2) (Pauli 2 2 (r+t)) :=
  LinearMap.range (stabilizerMap W)

/-- The 4r binary generator images used by the archived stabilizer. -/
def binaryGenerators {r t : ℕ} (W : Data r t) (j : Fin r × Fin 4) :
    Pauli 2 2 (r+t) := stabilizerMap W (Pi.single j.1 (polynomialBasis j.2))

theorem binaryGenerators_eq {r t : ℕ} (W : Data r t) (a : Fin r) (b : Fin 4) :
    binaryGenerators W (a,b) = psiVec (fun i => polynomialBasis b * W.G a i) := by
  change psiVec (encode W.G (Pi.single a (polynomialBasis b))) = _
  congr 1
  funext i
  simp [encode, Pi.single_apply]

/-- The linear-image construction is exactly the F₂-span of the 4r
polynomial-basis multiples of the Hermitian generators. -/
theorem stabilizer_eq_span {r t : ℕ} (W : Data r t) :
    stabilizer W = Submodule.span (ZMod 2) (Set.range (binaryGenerators W)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    have he : c = ∑ a : Fin r, ∑ b : Fin 4,
        bit (c a).val b.val • Pi.single a (polynomialBasis b) := by
      funext i
      simpa [Finset.sum_apply, Pi.single_apply, smul_ite, Finset.sum_ite_irrel] using
        polynomialExpansion (c i)
    rw [he, map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [map_sum]
    apply Submodule.sum_mem
    intro b _
    rw [map_smul]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨(a,b), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩, rfl⟩
    exact ⟨Pi.single a (polynomialBasis b), rfl⟩

theorem stabilizer_rank {r t : ℕ} (W : Data r t) (hs : Structural W) :
    Module.finrank (ZMod 2) (stabilizer W) = 4*r := by
  have hi : Function.Injective (stabilizerMap W) := by
    intro a b hab
    have h := (psiVec_bijective (r+t)).injective hab
    funext j
    have := congr_fun h (Fin.castAdd t j)
    change encode W.G a (Fin.castAdd t j) = encode W.G b (Fin.castAdd t j) at this
    simpa only [encode_head W hs.1] using this
  rw [stabilizer, LinearMap.finrank_range_of_inj hi]
  change Module.finrank (ZMod 2) (Fin r → F16) = _
  rw [Module.finrank_pi_fintype]
  simp [Nat.mul_comm]

theorem stabilizer_isotropic {r t : ℕ} (W : Data r t) (hs : Structural W) :
    ∀ u ∈ stabilizer W, ∀ v ∈ stabilizer W, symp u v = 0 := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  change symp (psiVec (encode W.G a)) (psiVec (encode W.G b)) = 0
  rw [symp_psi, hermitian_encode_left]
  simp [hermitian_encode_right, hs.2.2.1]

/-- Orthogonality to the F₂ stabilizer detects the full F₁₆ Hermitian syndrome. -/
theorem normalizer_dual {r t : ℕ} (W : Data r t) (u : Word (r+t))
    (hu : ∀ w ∈ stabilizer W, symp w (psiVec u) = 0) :
    ∀ a, hermitian (W.G a) u = 0 := by
  intro a
  apply trace_detect
  intro s
  have h := hu (stabilizerMap W (Pi.single a s)) ⟨Pi.single a s, rfl⟩
  change symp (psiVec (encode W.G (Pi.single a s))) (psiVec u) = 0 at h
  rw [symp_psi, hermitian_encode_left] at h
  simpa [Pi.single_apply] using h

/-- Coordinatewise Psi identifies the full Hermitian and symplectic complements. -/
theorem normalizer_iff {r t : ℕ} (W : Data r t) (u : Word (r+t)) :
    (∀ w ∈ stabilizer W, symp w (psiVec u) = 0) ↔
      (∀ a, hermitian (W.G a) u = 0) := by
  constructor
  · exact normalizer_dual W u
  · intro hu w hw
    obtain ⟨c, rfl⟩ := hw
    change symp (psiVec (encode W.G c)) (psiVec u) = 0
    rw [symp_psi, hermitian_encode_left]
    simp [hu]

/-- Strong pure-normalizer distance statement, retained for future purity replay. -/
theorem normalizer_distance {r t : ℕ} (W : Data r t) (hs : Structural W)
    (certs : List (InfoCert (r+t) t)) (hi : checkInfo W certs = true)
    (hc : checkCoverage certs = true) (v : Pauli 2 2 (r+t))
    (hv : ∀ w ∈ stabilizer W, symp w v = 0) (hne : v ≠ 0) : r+1 ≤ wt v := by
  classical
  obtain ⟨u, rfl⟩ := (psiVec_bijective (r+t)).surjective v
  obtain ⟨a, ha⟩ := dual_spans W hs u (normalizer_dual W u hv)
  by_contra hd
  have hw : (Finset.univ.filter fun i => u i ≠ 0).card ≤ r := by
    rw [psiVec_weight] at hd
    omega
  let Z : Finset (Fin (r+t)) := Finset.univ.filter fun i => u i = 0
  have hz : t ≤ Z.card := by
    have hcount := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (r+t)))) (p := fun i => u i = 0)
    simp only [Fintype.card_fin, Finset.card_univ] at hcount
    have hcount' : Z.card + (Finset.univ.filter fun i => u i ≠ 0).card = r+t := by
      simpa only [Z, ne_eq] using hcount
    omega
  obtain ⟨B, hBZ, hB⟩ := Finset.exists_subset_card_eq hz
  obtain ⟨c, hcmem, hcover⟩ := coverage_sound hc B hB
  have hcvalid : c.valid W := checkOne_sound W c (List.all_eq_true.mp hi c hcmem)
  have haz : a = 0 := info_zero W c hcvalid a (by
    intro i
    rw [ha]
    have hci : c.coord i ∈ B := hcover ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_filter.mp (hBZ hci)).2)
  have hu0 : u = 0 := by
    rw [← ha, haz]
    funext i
    simp [encode]
  exact hne (by rw [hu0, psiVec_zero])

/-- Kernel-checked certificate replay implies the exact pinned lower-bound predicate. -/
theorem sound {r t k : ℕ} (W : Data r t) (certs : List (InfoCert (r+t) t))
    (h : check W k certs = true) : LowerBound 2 2 (r+t) k (r+1) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hrank⟩, hi⟩, hc⟩ := h
  refine ⟨⟨stabilizer W, stabilizer_isotropic W hs, (stabilizer_rank W hs).trans hrank⟩, ?_⟩
  intro v hv hnot
  apply normalizer_distance W hs certs hi hc v hv
  intro hz
  exact hnot (hz ▸ (stabilizer W).zero_mem)

/-- Kernel-checked certificate replay implies the pure lower-bound predicate: every nonzero
normalizer element has weight `≥ r + 1`. -/
theorem sound_pure {r t k : ℕ} (W : Data r t) (certs : List (InfoCert (r+t) t))
    (h : check W k certs = true) : Pure.PureLowerBound 2 2 (r+t) k (r+1) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hrank⟩, hi⟩, hc⟩ := h
  exact ⟨⟨stabilizer W, stabilizer_isotropic W hs, (stabilizer_rank W hs).trans hrank⟩,
    normalizer_distance W hs certs hi hc⟩

end CertBounds.HermitianWitness
