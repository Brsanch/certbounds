/- SPDX-License-Identifier: MIT -/
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace CertBounds.FiniteFields
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Polynomial-basis encoding for F₂[x]/(x⁴+x+1). Numerals below denote
bit encodings, not casts from the prime field. -/
def F16 := Fin 16 deriving DecidableEq, Fintype
def mulTable : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 2, 4, 6, 8, 10, 12, 14, 3, 1, 7, 5, 11, 9, 15, 13], [0, 3, 6, 5, 12, 15, 10, 9, 11, 8, 13, 14, 7, 4, 1, 2], [0, 4, 8, 12, 3, 7, 11, 15, 6, 2, 14, 10, 5, 1, 13, 9], [0, 5, 10, 15, 7, 2, 13, 8, 14, 11, 4, 1, 9, 12, 3, 6], [0, 6, 12, 10, 11, 13, 7, 1, 5, 3, 9, 15, 14, 8, 2, 4], [0, 7, 14, 9, 15, 8, 1, 6, 13, 10, 3, 4, 2, 5, 12, 11], [0, 8, 3, 11, 6, 14, 5, 13, 12, 4, 15, 7, 10, 2, 9, 1], [0, 9, 1, 8, 2, 11, 3, 10, 4, 13, 5, 12, 6, 15, 7, 14], [0, 10, 7, 13, 14, 4, 9, 3, 15, 5, 8, 2, 1, 11, 6, 12], [0, 11, 5, 14, 10, 1, 15, 4, 7, 12, 2, 9, 13, 6, 8, 3], [0, 12, 11, 7, 5, 9, 14, 2, 10, 6, 1, 13, 15, 3, 4, 8], [0, 13, 9, 4, 1, 12, 8, 5, 2, 15, 11, 6, 3, 14, 10, 7], [0, 14, 15, 1, 13, 3, 2, 12, 9, 7, 6, 8, 4, 10, 11, 5], [0, 15, 13, 2, 9, 6, 4, 11, 1, 14, 12, 3, 8, 7, 5, 10]]
def addTable : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14], [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13], [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12], [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11], [5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10], [6, 7, 4, 5, 2, 3, 0, 1, 14, 15, 12, 13, 10, 11, 8, 9], [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8], [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7], [9, 8, 11, 10, 13, 12, 15, 14, 1, 0, 3, 2, 5, 4, 7, 6], [10, 11, 8, 9, 14, 15, 12, 13, 2, 3, 0, 1, 6, 7, 4, 5], [11, 10, 9, 8, 15, 14, 13, 12, 3, 2, 1, 0, 7, 6, 5, 4], [12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3], [13, 12, 15, 14, 9, 8, 11, 10, 5, 4, 7, 6, 1, 0, 3, 2], [14, 15, 12, 13, 10, 11, 8, 9, 6, 7, 4, 5, 2, 3, 0, 1], [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]]
def elt (n : ℕ) : F16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
instance : Zero F16 := ⟨elt 0⟩
instance : One F16 := ⟨elt 1⟩
instance : Add F16 := ⟨fun a b => elt ((addTable.getD a.val []).getD b.val 0)⟩
instance : Mul F16 := ⟨fun a b => elt ((mulTable.getD a.val []).getD b.val 0)⟩
instance : Neg F16 := ⟨id⟩
instance : CommRing F16 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
instance : Nontrivial F16 := ⟨⟨0, 1, by decide⟩⟩
instance : CharP F16 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by decide)
instance : Algebra (ZMod 2) F16 := ZMod.algebra _ _

theorem add_xor : ∀ a b : F16, (a+b).val = Nat.xor a.val b.val := by decide
theorem f16_modulus : elt 2 ^ 4 + elt 2 + 1 = 0 := by decide
@[simp] theorem add_self (a : F16) : a + a = 0 := by revert a; decide
/-- Table multiplication is field multiplication (every nonzero entry is a unit). -/
theorem nonzero_unit : ∀ a : F16, a ≠ 0 → ∃ b : F16, a * b = 1 := by decide

def conj (a : F16) : F16 := elt ([0,1,3,2,5,4,6,7,15,14,12,13,10,11,9,8].getD a.val 0)
@[simp] theorem conj_zero : conj 0 = 0 := by decide
@[simp] theorem conj_one : conj 1 = 1 := by decide
@[simp] theorem conj_add : ∀ a b, conj (a+b) = conj a + conj b := by decide
@[simp] theorem conj_mul : ∀ a b, conj (a*b) = conj a * conj b := by decide
@[simp] theorem conj_conj : ∀ a, conj (conj a) = a := by decide
theorem conj_pow : ∀ a, conj a = a ^ 4 := by decide

def conjHom : F16 →+* F16 where
  toFun := conj
  map_zero' := conj_zero
  map_one' := conj_one
  map_add' := conj_add
  map_mul' := conj_mul

def tr (a : F16) : ZMod 2 := if a.val < 8 then 0 else 1
@[simp] theorem tr_zero : tr 0 = 0 := by decide
@[simp] theorem tr_add : ∀ a b, tr (a+b) = tr a + tr b := by decide
def traceHom : F16 →+ ZMod 2 where
  toFun := tr
  map_zero' := tr_zero
  map_add' := tr_add

theorem trace_formula : ∀ a, algebraMap (ZMod 2) F16 (tr a) = a+a^2+a^4+a^8 := by decide
theorem trace_surjective : Function.Surjective tr := by decide
/-- Nondegeneracy of the trace functional after scalar multiplication. -/
theorem trace_detect : ∀ h : F16, (∀ s : F16, tr (elt 7 * (s*h)) = 0) → h = 0 := by decide

abbrev Local := (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)
def bit (a j : ℕ) : ZMod 2 := if a / 2^j % 2 = 1 then 1 else 0
def symbol (a : ℕ) : Local := (fun j => bit a j.val, fun j => bit a (2+j.val))
def psi (a : F16) : Local := symbol ([0,4,5,1,13,9,8,12,7,3,2,6,10,14,15,11].getD a.val 0)
@[simp] theorem psi_zero : psi 0 = 0 := by decide
@[simp] theorem psi_add : ∀ a b, psi (a+b) = psi a + psi b := by decide
@[simp] theorem psi_smul : ∀ (s : ZMod 2) a, psi (s • a) = s • psi a := by decide
theorem psi_bijective : Function.Bijective psi := by decide

def psiLinear : F16 →ₗ[ZMod 2] Local where
  toFun := psi
  map_add' := psi_add
  map_smul' := psi_smul
noncomputable def psiEquiv : F16 ≃ₗ[ZMod 2] Local :=
  LinearEquiv.ofBijective psiLinear psi_bijective
@[simp] theorem finrank_f16 : Module.finrank (ZMod 2) F16 = 4 := by
  rw [psiEquiv.finrank_eq]
  simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]

def localForm (u v : Local) : ZMod 2 := ∑ j, (u.1 j * v.2 j - u.2 j * v.1 j)
theorem psi_form : ∀ a b, localForm (psi a) (psi b) = tr (elt 7 * (a * conj b)) := by decide

/-- Fixed subring of Frobenius, the embedded F₄. -/
def f4Subring : Subring F16 where
  carrier := {a | conj a = a}
  zero_mem' := conj_zero
  one_mem' := conj_one
  add_mem' := by
    intro a b ha hb
    change conj a = a at ha
    change conj b = b at hb
    change conj (a+b) = a+b
    rw [conj_add, ha, hb]
  mul_mem' := by
    intro a b ha hb
    change conj a = a at ha
    change conj b = b at hb
    change conj (a*b) = a*b
    rw [conj_mul, ha, hb]
  neg_mem' ha := ha

/-- The embedded F₄ is {0,1,6,7}; its polynomial generator is encoded as 6. -/
abbrev F4 := ↥f4Subring
instance : DecidablePred (· ∈ f4Subring) := fun a => inferInstanceAs (Decidable (conj a = a))
instance : Fintype F4 := Subtype.fintype _
theorem f4_card : Fintype.card F4 = 4 := by decide
theorem f4_nonzero_unit : ∀ a : F4, a ≠ 0 → ∃ b : F4, a*b = 1 := by decide
def f4Embed (a : Fin 4) : F16 := elt ([0,1,6,7].getD a.val 0)
theorem f4_fixed : ∀ a, conj (f4Embed a) = f4Embed a := by decide
theorem f4_modulus : f4Embed 2 * f4Embed 2 + f4Embed 2 + 1 = 0 := by decide
theorem f4_coverage : ∀ a : F16, conj a = a ↔ ∃ b : Fin 4, f4Embed b = a := by decide
/-- Polynomial F₂-basis {1,x,x²,x³}. -/
def polynomialBasis (j : Fin 4) : F16 := elt (2^j.val)
theorem polynomialExpansion : ∀ a : F16,
    a = ∑ j : Fin 4, bit a.val j.val • polynomialBasis j := by decide
end CertBounds.FiniteFields
