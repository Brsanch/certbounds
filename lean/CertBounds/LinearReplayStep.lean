/- SPDX-License-Identifier: MIT -/
import CertBounds.LinearPropagation

namespace CertBounds.LinearReplay
open Spec Pure F4Linear
open Replay (puncturePurity)

/-- Metadata for explicit compositions. Each node retains F₄-linearity. -/
structure Meta where
  n : ℕ
  k : ℕ
  d : ℕ
  purity : WithTop ℕ
  pureMode : Bool
  deriving DecidableEq

inductive Rule where
  | lengthening | puncturing | subcode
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
        1 ≤ a.k ∧ a.k ≤ a.n-1 ∧ 2 ≤ a.d ∧ child.d ≤ a.d-1 ∧
        child.purity = puncturePurity a.n a.k a.purity)
    | .subcode => decide (child.n = a.n ∧ child.k = a.k-1 ∧ 1 ≤ a.k ∧
        child.d ≤ a.d ∧ (a.k = 1 → (child.d : WithTop ℕ) ≤ a.purity) ∧
        child.purity = min a.purity (a.d : WithTop ℕ))

def Meta.Holds (a : Meta) : Prop := LinearHasCodeWithPurity a.n a.k a.d a.purity

/-- Each accepted step transports the same-witness distance/purity predicate. -/
theorem step_sound (r : Rule) (a b : Meta) (h : checkStep r (some a) b = true)
    (ha : a.Holds) : b.Holds := by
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
    obtain ⟨hp,hn,hk,hn2,hk1,hkn,hd2,hd,ht⟩ := h
    rcases a with ⟨an,ak,ad,apurity,am⟩
    rcases b with ⟨bn,bk,bd,bt,bm⟩
    dsimp at *
    subst bn; subst bk; subst bt
    exact puncturing ha hn2 hk1 hkn hd2 hd
  | subcode =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp,hn,hk,hk1,hd,hguard,ht⟩ := h
    rcases a with ⟨an,ak,ad,apurity,am⟩
    rcases b with ⟨bn,bk,bd,bt,bm⟩
    dsimp at *
    subst bn; subst bk; subst bt
    exact subcode ha hk1 hp.1 hd hguard

/-- Kernel controls for missing premises, overclaimed distance, and poisoned purity. -/
theorem reject_missing_parent :
    checkStep .lengthening none ⟨12,3,5,1,false⟩ = false := by decide

theorem reject_wrong_distance :
    checkStep .puncturing (some ⟨9,1,5,5,true⟩) ⟨8,1,5,4,false⟩ = false := by decide

theorem reject_subcode_purity :
    checkStep .subcode (some ⟨10,1,5,1,false⟩) ⟨10,0,5,1,true⟩ = false := by decide

theorem reject_wrong_mode :
    checkStep .subcode (some ⟨9,1,5,5,true⟩) ⟨9,0,5,5,false⟩ = false := by decide


end CertBounds.LinearReplay
