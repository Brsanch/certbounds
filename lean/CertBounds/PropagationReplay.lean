/- SPDX-License-Identifier: MIT -/
import CertBounds.Pure
import CertBounds.Isotropic
import CertBounds.PauliSplit

namespace CertBounds.Replay
open Spec Pure Module
variable {p m n k d d' : ℕ} [Fact p.Prime]

/-- The same stabilizer witness carries distance and purity. Top denotes a
trivial stabilizer, not a large finite sentinel. -/
def StabilizerPureTo (S : Submodule (ZMod p) (Pauli p m n)) (t : WithTop ℕ) : Prop :=
  ∀ v ∈ S, v ≠ 0 → t ≤ (wt v : WithTop ℕ)

/-- The zero-dimensional case uses stabilizer weight, never the vacuous logical distance. -/
def DistanceOK (S : Submodule (ZMod p) (Pauli p m n)) (k d : ℕ) : Prop :=
  if k = 0 then PureDistAtLeast S d else DistAtLeast S d

def HasCodeWithPurity (p m n k d : ℕ) [Fact p.Prime] (t : WithTop ℕ) : Prop :=
  ∃ C : AdditiveStabilizerCode p m n k, DistanceOK C.S k d ∧ StabilizerPureTo C.S t

omit [Fact p.Prime] in
lemma weight_pos {v : Pauli p m n} (hv : v ≠ 0) : 1 ≤ wt v := by
  classical
  rw [wt, Finset.one_le_card]
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by simpa [funext_iff] using hv
  exact ⟨i, by simp [hi]⟩

lemma distanceOK_degenerate (C : AdditiveStabilizerCode p m n k)
    (h : DistanceOK C.S k d) : DistAtLeast C.S d := by
  by_cases hk : k=0
  · subst k
    intro v hv hn
    exact False.elim (hn (normalizer_eq_self_of_k_eq_zero C ▸ hv))
  · simpa [DistanceOK, hk] using h

lemma of_pure (h : PureLowerBound p m n k d) : HasCodeWithPurity p m n k d d := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, ?_, fun v hv hn => WithTop.coe_le_coe.mpr (hC v (le_normalizer C hv) hn)⟩
  by_cases hk : k = 0
  · simp only [DistanceOK, hk, if_pos]
    exact fun v hv hn => hC v (le_normalizer C hv) hn
  · simp only [DistanceOK, hk, if_false]
    exact fun v hv hn => hC v hv (fun hz => hn (hz ▸ C.S.zero_mem))

lemma to_lowerBound {t : WithTop ℕ} (h : HasCodeWithPurity p m n k d t) (hk : 1 ≤ k) :
    LowerBound p m n k d := by
  obtain ⟨C,hd,_⟩ := h
  exact ⟨C, by simpa [DistanceOK, show k ≠ 0 by omega] using hd⟩

lemma to_pureLowerBound_zero {t : WithTop ℕ} (h : HasCodeWithPurity p m n 0 d t) :
    PureLowerBound p m n 0 d := by
  rw [pureLowerBound_k0_iff]
  obtain ⟨C,hd,_⟩ := h
  exact ⟨C, by simpa [DistanceOK] using hd⟩

lemma to_pureLowerBound {t : WithTop ℕ} (h : HasCodeWithPurity p m n k d t)
    (ht : (d : WithTop ℕ) ≤ t) : PureLowerBound p m n k d := by
  obtain ⟨C,hd,hpur⟩ := h
  refine ⟨C, fun v hv hn => ?_⟩
  by_cases hmem : v ∈ C.S
  · exact WithTop.coe_le_coe.mp (ht.trans (hpur v hmem hn))
  · exact distanceOK_degenerate C hd v hv hmem

/-- Puncturing sends infinite purity to infinite purity; rank-zero children
also have infinite purity. All other cases retain the finite registry arithmetic. -/
def puncturePurity (n k : ℕ) (t : WithTop ℕ) : WithTop ℕ :=
  if k = n-1 then ⊤ else t.map (fun r => max 1 (r-1))

/-- Isotropic extension adds `m` prime-field dimensions. It grows the stabilizer. -/
lemma subcode_space (C : AdditiveStabilizerCode p m n k) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ T : Submodule (ZMod p) (Pauli p m n), C.S ≤ T ∧ T ≤ normalizer T ∧
      finrank (ZMod p) T = m * (n - (k-1)) := by
  have hbound : 2 * (finrank (ZMod p) C.S + m) ≤ finrank (ZMod p) (Pauli p m n) := by
    rw [C.rank, finrank_pauli]
    have he : n-(k-1) = n-k+1 := by omega
    have hle : n-k+1 ≤ n := by omega
    nlinarith
  obtain ⟨T,hST,hT,hr⟩ := Symplectic.exists_extension (sympBil p m n)
    symp_alt symp_nondegenerate C.S (le_normalizer C) m hbound
  refine ⟨T,hST,hT,?_⟩
  rw [hr, C.rank]
  have he : n-(k-1) = n-k+1 := by omega
  rw [he]
  ring

/-- Lower subcoding with the `k = 1 → 0` purity guard. The family proved here is additive. -/
theorem subcode {t : WithTop ℕ} (h : HasCodeWithPurity p m n k d t)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hdd : d' ≤ d)
    (hguard : k = 1 → (d' : WithTop ℕ) ≤ t) :
    HasCodeWithPurity p m n (k-1) d' (min t (d : WithTop ℕ)) := by
  obtain ⟨C,hd,hpur⟩ := h
  obtain ⟨T,hST,hT,hr⟩ := subcode_space C hk hkn
  have hNT : normalizer T ≤ normalizer C.S := normalizer_antitone hST
  have hTN : T ≤ normalizer C.S := hT.trans hNT
  have hdist := distanceOK_degenerate C hd
  have hp : StabilizerPureTo T (min t (d : WithTop ℕ)) := by
    intro v hv hn
    by_cases hmem : v ∈ C.S
    · exact (min_le_left _ _).trans (hpur v hmem hn)
    · exact (min_le_right _ _).trans (WithTop.coe_le_coe.mpr (hdist v (hTN hv) hmem))
  refine ⟨⟨T, (fun u hu v hv => hT hv u hu), hr⟩, ?_, hp⟩
  by_cases hz : k-1=0
  · simp only [DistanceOK, hz, if_pos]
    intro v hv hn
    have hgd := hguard (by omega)
    exact WithTop.coe_le_coe.mp ((le_min hgd (WithTop.coe_le_coe.mpr hdd)).trans (hp v hv hn))
  · simp only [DistanceOK, hz, if_false]
    intro v hv hn
    exact hdd.trans (hdist v (hNT hv) (fun hmem => hn (hST hmem)))

/-- Direct sum of stabilizers on the two coordinate blocks. -/
def appendMap (S : Submodule (ZMod p) (Pauli p m n))
    (L : Submodule (ZMod p) (Pauli p m 1)) : S × L →ₗ[ZMod p] Pauli p m (n+1) where
  toFun v := Split.join v.1 v.2
  map_add' a b := by
    ext i : 1
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Split.join]
  map_smul' a b := by
    ext i : 1
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Split.join]

def appendSpace (S : Submodule (ZMod p) (Pauli p m n))
    (L : Submodule (ZMod p) (Pauli p m 1)) := LinearMap.range (appendMap S L)

lemma mem_append {S : Submodule (ZMod p) (Pauli p m n)}
    {L : Submodule (ZMod p) (Pauli p m 1)} {v : Pauli p m (n+1)} :
    v ∈ appendSpace S L ↔ Split.drop v ∈ S ∧ Split.last v ∈ L := by
  constructor
  · rintro ⟨⟨u,a⟩,rfl⟩
    constructor
    · simpa only [appendMap, LinearMap.coe_mk, AddHom.coe_mk, Split.drop_join] using u.2
    · simpa only [appendMap, LinearMap.coe_mk, AddHom.coe_mk, Split.last_join] using a.2
  · rintro ⟨hu,ha⟩
    refine ⟨(⟨Split.drop v,hu⟩,⟨Split.last v,ha⟩), ?_⟩
    change Split.join (Split.drop v) (Split.last v) = v
    exact Split.join_drop_last v

lemma appendMap_injective (S : Submodule (ZMod p) (Pauli p m n))
    (L : Submodule (ZMod p) (Pauli p m 1)) : Function.Injective (appendMap S L) := by
  intro a b h
  have hu := congrArg Split.drop h
  have hv := congrArg Split.last h
  apply Prod.ext <;> apply Subtype.ext
  · simpa [appendMap] using hu
  · simpa [appendMap] using hv

lemma append_rank (S : Submodule (ZMod p) (Pauli p m n))
    (L : Submodule (ZMod p) (Pauli p m 1)) :
    finrank (ZMod p) (appendSpace S L) = finrank (ZMod p) S + finrank (ZMod p) L := by
  rw [appendSpace, LinearMap.finrank_range_of_inj (appendMap_injective S L), Module.finrank_prod]

lemma append_normalizer (S : Submodule (ZMod p) (Pauli p m n))
    (L : Submodule (ZMod p) (Pauli p m 1)) :
    normalizer (appendSpace S L) = appendSpace (normalizer S) (normalizer L) := by
  ext v
  rw [mem_append]
  constructor
  · intro hv
    constructor
    · intro u hu
      have he := hv (Split.join u 0) (mem_append.mpr (by simpa using And.intro hu L.zero_mem))
      change symp (Split.join u 0) v = 0 at he
      change symp u (Split.drop v) = 0
      rw [Split.symp_split, Split.drop_join, Split.last_join] at he
      simpa [symp] using he
    · intro a ha
      have he := hv (Split.join 0 a) (mem_append.mpr (by simpa using And.intro S.zero_mem ha))
      change symp (Split.join 0 a) v = 0 at he
      change symp a (Split.last v) = 0
      rw [Split.symp_split, Split.drop_join, Split.last_join] at he
      simpa [symp] using he
  · rintro ⟨hu,ha⟩ w hw
    change symp w v = 0
    have hs0 : symp (Split.drop w) (Split.drop v) = 0 := hu _ (mem_append.mp hw).1
    have hl0 : symp (Split.last w) (Split.last v) = 0 := ha _ (mem_append.mp hw).2
    rw [Split.symp_split, hs0, hl0, zero_add]

lemma local_lagrangian : ∃ L : Submodule (ZMod p) (Pauli p m 1),
    L ≤ normalizer L ∧ finrank (ZMod p) L = m ∧ normalizer L = L := by
  obtain ⟨L,_,hL,hr⟩ := Symplectic.exists_extension (sympBil p m 1) symp_alt symp_nondegenerate
    ⊥ bot_le m (by simp [finrank_pauli])
  have hr' : finrank (ZMod p) L = m := by simpa using hr
  refine ⟨L,hL,hr', (Submodule.eq_of_le_of_finrank_le hL ?_).symm⟩
  change finrank (ZMod p) (normalizer L) ≤ finrank (ZMod p) L
  rw [finrank_normalizer, hr']
  omega

/-- Append one fixed-state qudit. The ancillary stabilizer resets purity to one.
Parameters are restricted to `k ≤ n`, as in the registry. -/
theorem lengthening {t : WithTop ℕ} (h : HasCodeWithPurity p m n k d t)
    (hk : 0 < k) (hkn : k ≤ n) (hdd : d' ≤ d) :
    HasCodeWithPurity p m (n+1) k d' 1 := by
  obtain ⟨C,hd,_⟩ := h
  obtain ⟨L,hL,hrL,hNL⟩ := local_lagrangian (p := p) (m := m)
  let T := appendSpace C.S L
  have hiso : T ≤ normalizer T := by
    rw [show T = appendSpace C.S L from rfl, append_normalizer]
    intro v hv
    exact mem_append.mpr ⟨le_normalizer C (mem_append.mp hv).1, hL (mem_append.mp hv).2⟩
  have hr : finrank (ZMod p) T = m * (n+1-k) := by
    rw [append_rank, C.rank, hrL]
    have he : n+1-k = n-k+1 := by omega
    rw [he]
    ring
  refine ⟨⟨T, (fun u hu v hv => hiso hv u hu), hr⟩, ?_, ?_⟩
  · simp only [DistanceOK, show k ≠ 0 by omega, if_false]
    intro v hv hn
    have hparts : Split.drop v ∈ normalizer C.S ∧ Split.last v ∈ L := by
      have he := append_normalizer C.S L
      rw [hNL] at he
      exact mem_append.mp (he ▸ hv)
    have hnold : Split.drop v ∉ C.S := fun hm => hn (mem_append.mpr ⟨hm,hparts.2⟩)
    have hb := distanceOK_degenerate C hd (Split.drop v) hparts.1 hnold
    have hw := Split.weight_split v
    omega
  · intro v _ hn
    exact WithTop.coe_le_coe.mpr (weight_pos hn)

/-- Rank-nullity for the restriction of a linear map to a subspace. -/
lemma rank_map_add_kernel {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (S : Submodule K V) :
    finrank K (S.map f) + finrank K (S ⊓ LinearMap.ker f : Submodule K V) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.comp S.subtype)
  have he : LinearMap.range (f.comp S.subtype) = S.map f := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply, Subtype.exists,
      exists_prop, Submodule.coe_subtype]
  rw [he] at h
  have hk : (LinearMap.ker (f.comp S.subtype)).map S.subtype = S ⊓ LinearMap.ker f := by
    change ((LinearMap.ker f).comap S.subtype).map S.subtype = _
    exact Submodule.map_comap_subtype S (LinearMap.ker f)
  rw [← Submodule.finrank_map_subtype_eq S (LinearMap.ker (f.comp S.subtype)), hk] at h
  exact h

/-- Insert an operator supported only on the deleted qudit. -/
def insert : Pauli p m 1 →ₗ[ZMod p] Pauli p m (n+1) where
  toFun a := Split.join 0 a
  map_add' a b := by
    simpa using (Split.equiv (p := p) (m := m) (n := n)).symm.map_add (0,a) (0,b)
  map_smul' c a := by
    change Split.equiv.symm (0,c • a) = c • Split.equiv.symm (0,a)
    simpa using (Split.equiv (p := p) (m := m) (n := n)).symm.map_smul c (0,a)

@[simp] lemma drop_insert (a : Pauli p m 1) : Split.drop (insert (n := n) a) = 0 :=
  Split.drop_join _ _
@[simp] lemma last_insert (a : Pauli p m 1) : Split.last (insert (n := n) a) = a :=
  Split.last_join _ _

lemma insert_injective : Function.Injective (insert (p := p) (m := m) (n := n)) := by
  intro a b h
  have he := congrArg Split.last h
  simpa using he

/-- Projection and insertion are symplectic adjoints. -/
lemma symp_insert (v : Pauli p m (n+1)) (a : Pauli p m 1) :
    symp v (insert a) = symp (Split.last v) a := by
  rw [Split.symp_split, drop_insert, last_insert]
  simp [symp]

lemma normalizer_projection (S : Submodule (ZMod p) (Pauli p m (n+1))) (a : Pauli p m 1) :
    a ∈ normalizer (S.map Split.last) ↔ insert a ∈ normalizer S := by
  constructor
  · intro h v hv
    change symp v (insert a) = 0
    rw [symp_insert]
    exact h _ (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
  · intro h v hv
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
    change symp (Split.last w) a = 0
    rw [← symp_insert]
    exact h w hw

/-- Correctability of weight one identifies the orthogonal local image with
the stabilizer operators supported entirely on that qudit. -/
lemma local_image_orthogonal (C : AdditiveStabilizerCode p m (n+1) k)
    (hd : DistAtLeast C.S d) (hd2 : 2 ≤ d) :
    normalizer (C.S.map Split.last) = C.S.comap insert := by
  ext a
  rw [normalizer_projection]
  constructor
  · intro ha
    by_contra hmem
    have he := hd (insert a) ha hmem
    have hw : wt (insert (n := n) a) ≤ 1 := by
      rw [Split.weight_split, drop_insert, last_insert]
      have hh : wt (0 : Pauli p m n) = 0 := by simp [wt]
      rw [hh, zero_add]
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  · intro ha
    exact le_normalizer C ha

/-- Select a local Lagrangian between the local supported stabilizer and its image. -/
lemma reduction_lagrangian (C : AdditiveStabilizerCode p m (n+1) k)
    (hd : DistAtLeast C.S d) (hd2 : 2 ≤ d) :
    ∃ L : Submodule (ZMod p) (Pauli p m 1),
      C.S.comap insert ≤ L ∧ L ≤ C.S.map Split.last ∧ L ≤ normalizer L ∧
      finrank (ZMod p) L = m ∧ normalizer L = L := by
  let U := C.S.comap (insert (n := n))
  let W := C.S.map Split.last
  have hWU : normalizer W = U := local_image_orthogonal C hd hd2
  have hU : U ≤ normalizer U := by
    intro a ha b hb
    have he := C.isotropic (insert b) hb (insert a) ha
    change symp b a = 0
    simpa only [symp_insert, last_insert] using he
  have hrU : finrank (ZMod p) U ≤ m := by
    have he := Submodule.finrank_mono hU
    rw [finrank_normalizer] at he
    omega
  obtain ⟨L,hUL,hL,hr⟩ := Symplectic.exists_extension (sympBil p m 1)
    symp_alt symp_nondegenerate U hU (m-finrank (ZMod p) U)
    (by rw [finrank_pauli]; omega)
  have hrL : finrank (ZMod p) L = m := by omega
  have hNL : normalizer L = L := by
    apply (Submodule.eq_of_le_of_finrank_le hL ?_).symm
    change finrank (ZMod p) (normalizer L) ≤ finrank (ZMod p) L
    rw [finrank_normalizer, hrL]
    omega
  have hLW : L ≤ W := by
    have he := normalizer_antitone hUL
    rw [hNL, ← hWU, normalizer_normalizer] at he
    exact he
  exact ⟨L,hUL,hLW,hL,hrL,hNL⟩

/-- The stabilizer is intersected with the inverse image of a local Lagrangian
before deletion. An unrestricted projection would not be isotropic. -/
def reductionDomain (S : Submodule (ZMod p) (Pauli p m (n+1)))
    (L : Submodule (ZMod p) (Pauli p m 1)) := S ⊓ L.comap Split.last

def reducedSpace (S : Submodule (ZMod p) (Pauli p m (n+1)))
    (L : Submodule (ZMod p) (Pauli p m 1)) := (reductionDomain S L).map Split.drop

lemma reduced_isotropic (C : AdditiveStabilizerCode p m (n+1) k)
    (L : Submodule (ZMod p) (Pauli p m 1)) (hL : L ≤ normalizer L) :
    reducedSpace C.S L ≤ normalizer (reducedSpace C.S L) := by
  rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩
  have he := C.isotropic v hv.1 u hu.1
  rw [Split.symp_split] at he
  have hz : symp (Split.last v) (Split.last u) = 0 := hL hu.2 _ hv.2
  change symp (Split.drop v) (Split.drop u) = 0
  simpa only [hz, add_zero] using he

/-- Every child normalizer element has a parent normalizer lift whose local
component lies in `L`. Membership outside the child stabilizer implies the
lift is outside the parent stabilizer. -/
lemma normalizer_lift (S : Submodule (ZMod p) (Pauli p m (n+1)))
    (L : Submodule (ZMod p) (Pauli p m 1)) (hNL : normalizer L = L)
    (v : Pauli p m n) (hv : v ∈ normalizer (reducedSpace S L)) :
    ∃ w ∈ normalizer S, Split.drop w = v ∧ Split.last w ∈ L := by
  have hT : L.comap (Split.last (p := p) (n := n)) = appendSpace ⊤ L := by
    ext w
    simp only [Submodule.mem_comap, mem_append, Submodule.mem_top, true_and]
  have hN : normalizer (reductionDomain S L) = normalizer S ⊔ appendSpace ⊥ L := by
    rw [reductionDomain, normalizer_inf, hT, append_normalizer, normalizer_top, hNL]
  have hx : Split.join v 0 ∈ normalizer (reductionDomain S L) := by
    intro w hw
    change symp w (Split.join v 0) = 0
    rw [Split.symp_split, Split.drop_join, Split.last_join]
    have he := hv (Split.drop w) (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)
    change symp (Split.drop w) v = 0 at he
    simpa [symp] using he
  rw [hN] at hx
  obtain ⟨w,hw,a,ha,he⟩ := Submodule.mem_sup.mp hx
  have hpa := mem_append.mp ha
  have hd : Split.drop a = 0 := hpa.1
  refine ⟨w,hw,?_,?_⟩
  · have hdw := congrArg Split.drop he
    simpa [hd] using hdw
  · have hlw := congrArg Split.last he
    have hz : Split.last w = -Split.last a := by
      have he' : Split.last w + Split.last a = 0 := by simpa using hlw
      exact eq_neg_of_add_eq_zero_left he'
    rw [hz]
    exact L.neg_mem hpa.2

lemma reduction_rank (C : AdditiveStabilizerCode p m (n+1) k)
    (hd : DistAtLeast C.S d) (hd2 : 2 ≤ d)
    (L : Submodule (ZMod p) (Pauli p m 1))
    (hUL : C.S.comap insert ≤ L) (hLW : L ≤ C.S.map Split.last)
    (hrL : finrank (ZMod p) L = m) :
    finrank (ZMod p) (reducedSpace C.S L) + m = finrank (ZMod p) C.S := by
  let T := reductionDomain C.S L
  let U := C.S.comap (insert (n := n))
  let W := C.S.map Split.last
  have himage : T.map Split.last = L := by
    apply le_antisymm
    · rintro a ⟨v,hv,rfl⟩
      exact hv.2
    · intro a ha
      obtain ⟨v,hv,hva⟩ := Submodule.mem_map.mp (hLW ha)
      exact ⟨v,⟨hv, by change Split.last v ∈ L; rw [hva]; exact ha⟩,hva⟩
  have hker : T ⊓ LinearMap.ker Split.last = C.S ⊓ LinearMap.ker Split.last := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, T, reductionDomain, Submodule.mem_comap]
    constructor
    · rintro ⟨⟨hs,_⟩,hz⟩; exact ⟨hs,hz⟩
    · rintro ⟨hs,hz⟩; exact ⟨⟨hs,hz ▸ L.zero_mem⟩,hz⟩
  have hdropker : T ⊓ LinearMap.ker Split.drop = U.map insert := by
    ext v
    constructor
    · rintro ⟨hv,hz⟩
      have hz' : Split.drop v = 0 := hz
      have hvjoin : insert (Split.last v) = v := by
        change Split.join 0 (Split.last v) = v
        rw [← hz', Split.join_drop_last]
      exact ⟨Split.last v, by change insert (Split.last v) ∈ C.S; rw [hvjoin]; exact hv.1, hvjoin⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨ha, by change Split.last (insert a) ∈ L; rw [last_insert]; exact hUL ha⟩,
        by change Split.drop (insert a) = 0; exact drop_insert a⟩
  have h1 := rank_map_add_kernel Split.last C.S
  have h2 := rank_map_add_kernel Split.last T
  have h3 := rank_map_add_kernel Split.drop T
  rw [himage, hrL, hker] at h2
  rw [hdropker] at h3
  have hrU : finrank (ZMod p) (U.map (insert (n := n))) = finrank (ZMod p) U := by
    have he : LinearMap.range ((insert (n := n)).comp U.subtype) = U.map insert := by
      ext v
      simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
        Subtype.exists, exists_prop, Submodule.coe_subtype]
    rw [← he, LinearMap.finrank_range_of_inj
      (show Function.Injective ((insert (n := n)).comp U.subtype) from
        fun a b hab => Subtype.ext (insert_injective hab))]
  rw [hrU] at h3
  have hWU : normalizer W = U := local_image_orthogonal C hd hd2
  have h4 := finrank_normalizer W
  rw [hWU] at h4
  have hrW := Submodule.finrank_le W
  rw [finrank_pauli] at hrW
  change finrank (ZMod p) (reducedSpace C.S L) + m = _
  change finrank (ZMod p) (reducedSpace C.S L) + finrank (ZMod p) U = _ at h3
  change finrank (ZMod p) W + _ = _ at h1
  omega

/-- Symplectic reduction drops one coordinate and at most one unit of distance. -/
theorem puncturing_succ {t : WithTop ℕ}
    (h : HasCodeWithPurity p m (n+1) k d t)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hd2 : 2 ≤ d) (hdd : d' ≤ d-1) :
    HasCodeWithPurity p m n k d' (puncturePurity (n+1) k t) := by
  obtain ⟨C,hd,hpur⟩ := h
  have hdeg := distanceOK_degenerate C hd
  obtain ⟨L,hUL,hLW,hL,hrL,hNL⟩ := reduction_lagrangian C hdeg hd2
  let R := reducedSpace C.S L
  have hR := reduced_isotropic C L hL
  have hr : finrank (ZMod p) R = m*(n-k) := by
    have he := reduction_rank C hdeg hd2 L hUL hLW hrL
    have hsub : n+1-k = n-k+1 := by omega
    rw [C.rank, hsub, Nat.mul_add, Nat.mul_one] at he
    change finrank (ZMod p) R + m = _ at he
    exact Nat.add_right_cancel he
  let child : AdditiveStabilizerCode p m n k := ⟨R, (fun u hu v hv => hR hv u hu), hr⟩
  refine ⟨child, ?_, ?_⟩
  · simp only [DistanceOK, show k ≠ 0 by omega, if_false]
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

/-- Registry-facing subtraction form of puncturing. -/
theorem puncturing {t : WithTop ℕ} (h : HasCodeWithPurity p m n k d t)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n-1) (hd2 : 2 ≤ d)
    (hdd : d' ≤ d-1) :
    HasCodeWithPurity p m (n-1) k d' (puncturePurity n k t) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1, by omega⟩
  simpa using puncturing_succ h hk (by omega) hd2 hdd

end CertBounds.Replay
