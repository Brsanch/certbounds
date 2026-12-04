/- SPDX-License-Identifier: MIT -/
import CertBounds.PropagationExtra

namespace CertBounds.Replay
open Spec Pure

/-- Metadata for explicit compositions. The family proved here is additive. -/
structure Meta where
  n : ℕ
  k : ℕ
  d : ℕ
  purity : WithTop ℕ
  pureMode : Bool
  deriving DecidableEq

inductive Rule where
  | lengthening | puncturing | subcode | shortening
  deriving DecidableEq

/-- An absent parent always fails. A caller must supply the parent's proof to
`step_sound`; metadata alone can never manufacture a seed or a premise. -/
def checkStep (r : Rule) (parent : Option Meta) (child : Meta) : Bool :=
  match parent with
  | none => false
  | some a =>
    decide (a.k ≤ a.n ∧ child.k ≤ child.n ∧ 1 ≤ a.d ∧ 1 ≤ child.d ∧
      (a.pureMode = true → (a.d : WithTop ℕ) ≤ a.purity) ∧
      child.pureMode = decide (child.k = 0)) &&
    match r with
    | .lengthening => decide (child.n = a.n+1 ∧ child.k = a.k ∧ 0 < a.k ∧
        child.d ≤ a.d ∧ child.purity = 1)
    | .puncturing => decide (child.n = a.n-1 ∧ child.k = a.k ∧ 2 ≤ a.n ∧
        a.k ≤ a.n-1 ∧ 2 ≤ a.d ∧ child.d ≤ a.d-1 ∧
        child.purity = puncturePurity a.n a.k a.purity)
    | .subcode => decide (child.n = a.n ∧ child.k = a.k-1 ∧ 1 ≤ a.k ∧
        child.d ≤ a.d ∧ (a.k = 1 → (child.d : WithTop ℕ) ≤ a.purity) ∧
        child.purity = min a.purity (a.d : WithTop ℕ))
    | .shortening => decide (child.n = a.n-1 ∧ child.k = a.k+1 ∧ 2 ≤ a.n ∧
        a.k+1 ≤ a.n-1 ∧ 2 ≤ a.d ∧ (a.d : WithTop ℕ) ≤ a.purity ∧ child.d ≤ a.d-1 ∧
        child.purity = shortenPurity a.n a.k a.d)

/-- The same-witness predicate at local dimension `p^m`. -/
def Meta.HoldsAt (p m : ℕ) [Fact p.Prime] (a : Meta) : Prop :=
  HasCodeWithPurity p m a.n a.k a.d a.purity

def Meta.Holds (a : Meta) : Prop := a.HoldsAt 2 2

/-- Each accepted step transports the same-witness distance/purity predicate,
at every prime power. -/
theorem step_sound_at (p m : ℕ) [Fact p.Prime] (r : Rule) (a b : Meta)
    (h : checkStep r (some a) b = true) (ha : a.HoldsAt p m) : b.HoldsAt p m := by
  cases r with
  | lengthening =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp,hn,hk,hpos,hd,ht⟩ := h
    rcases a with ⟨an,ak,ad,apurity,am⟩
    rcases b with ⟨bn,bk,bd,bt,bm⟩
    dsimp at *
    subst bn; subst bk; subst bt
    exact lengthening ha hpos hp.1 hd
  | puncturing =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp,hn,hk,hn2,hkn,hd2,hd,ht⟩ := h
    rcases a with ⟨an,ak,ad,apurity,am⟩
    rcases b with ⟨bn,bk,bd,bt,bm⟩
    dsimp at *
    subst bn; subst bk; subst bt
    exact puncturing_gen ha hn2 hkn hd2 hd
  | subcode =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp,hn,hk,hk1,hd,hguard,ht⟩ := h
    rcases a with ⟨an,ak,ad,apurity,am⟩
    rcases b with ⟨bn,bk,bd,bt,bm⟩
    dsimp at *
    subst bn; subst bk; subst bt
    exact subcode ha hk1 hp.1 hd hguard
  | shortening =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp,hn,hk,hn2,hkn,hd2,hpure,hd,ht⟩ := h
    rcases a with ⟨an,ak,ad,apurity,am⟩
    rcases b with ⟨bn,bk,bd,bt,bm⟩
    dsimp at *
    subst bn; subst bk; subst bt
    exact shortening ha hn2 hkn hd2 hpure hd

/-- Each accepted step transports the same-witness distance/purity predicate. -/
theorem step_sound (r : Rule) (a b : Meta) (h : checkStep r (some a) b = true)
    (ha : a.Holds) : b.Holds :=
  step_sound_at 2 2 r a b h ha

/-- Two-premise direct sum. Both premises must be supplied with proofs to `sum_sound`. -/
def checkSum (a b child : Meta) : Bool :=
  decide (a.k ≤ a.n ∧ b.k ≤ b.n ∧ 1 ≤ a.d ∧ 1 ≤ b.d ∧ 1 ≤ child.d ∧
    (a.pureMode = true → (a.d : WithTop ℕ) ≤ a.purity) ∧
    (b.pureMode = true → (b.d : WithTop ℕ) ≤ b.purity) ∧
    child.pureMode = decide (child.k = 0) ∧
    child.n = a.n + b.n ∧ child.k = a.k + b.k ∧ child.d ≤ min a.d b.d ∧
    child.purity = min a.purity b.purity)

theorem sum_sound_at (p m : ℕ) [Fact p.Prime] (a b c : Meta) (h : checkSum a b c = true)
    (ha : a.HoldsAt p m) (hb : b.HoldsAt p m) : c.HoldsAt p m := by
  simp only [checkSum, decide_eq_true_eq] at h
  obtain ⟨hak,hbk,-,-,-,-,-,-,hn,hk,hd,ht⟩ := h
  rcases a with ⟨an,ak,ad,apurity,am⟩
  rcases b with ⟨bn,bk,bd,bpurity,bm⟩
  rcases c with ⟨cn,ck,cd,cpurity,cm⟩
  dsimp at *
  subst cn; subst ck; subst cpurity
  exact directSum ha hb hak hbk hd

theorem sum_sound (a b c : Meta) (h : checkSum a b c = true)
    (ha : a.Holds) (hb : b.Holds) : c.Holds :=
  sum_sound_at 2 2 a b c h ha hb

/-- Kernel controls for missing premises, overclaimed distance, and poisoned purity. -/
theorem reject_missing_parent :
    checkStep .lengthening none ⟨12,3,5,1,false⟩ = false := by decide

theorem reject_wrong_distance :
    checkStep .puncturing (some ⟨9,1,5,5,true⟩) ⟨8,1,5,4,false⟩ = false := by decide

theorem reject_subcode_purity :
    checkStep .subcode (some ⟨10,1,5,1,false⟩) ⟨10,0,5,1,true⟩ = false := by decide

theorem reject_wrong_mode :
    checkStep .subcode (some ⟨9,1,5,5,true⟩) ⟨9,0,5,5,false⟩ = false := by decide

theorem reject_shortening_impure :
    checkStep .shortening (some ⟨9,1,5,4,false⟩) ⟨8,2,4,4,false⟩ = false := by decide

theorem accept_shortening_pure :
    checkStep .shortening (some ⟨9,1,5,5,true⟩) ⟨8,2,4,4,false⟩ = true := by decide

theorem reject_puncturing_k0_distance :
    checkStep .puncturing (some ⟨6,0,4,4,true⟩) ⟨5,0,4,3,true⟩ = false := by decide

theorem accept_puncturing_k0 :
    checkStep .puncturing (some ⟨6,0,4,4,true⟩) ⟨5,0,3,3,true⟩ = true := by decide

theorem reject_sum_distance :
    checkSum ⟨5,1,3,3,true⟩ ⟨6,0,4,4,true⟩ ⟨11,1,4,3,false⟩ = false := by decide

theorem accept_sum :
    checkSum ⟨5,1,3,3,true⟩ ⟨6,0,4,4,true⟩ ⟨11,1,3,3,false⟩ = true := by decide


end CertBounds.Replay
