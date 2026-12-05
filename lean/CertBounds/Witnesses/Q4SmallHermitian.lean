/-
SPDX-License-Identifier: MIT

Small `q = 4` Hermitian stabilizer states `[[4,0,3]]_4` and `[[2,0,2]]_4`,
checked by the generic systematic Hermitian checker `CertBounds.HermitianWitness`
(same `F16` encoding as `CertBounds.Witnesses.Q4N11K3`). The stabilizer is the
`psi`-image of the `F16`-span of the listed Hermitian generator rows; `D` is a
systematic basis of their Hermitian complement, and every `t`-subset of
coordinates carries a left inverse of the restricted `D` matrix.
-/
import CertBounds.HermitianLower

namespace CertBounds.Witnesses.Q4Small
open FiniteFields HermitianWitness

/-- Read a row-major table of `F16` symbols. -/
def tbl (l : List (List ℕ)) (i j : ℕ) : F16 := elt ((l.getD i []).getD j 0)

/-- `[[4,0,3]]_4`: Hermitian generators `[1,0,2,4]`, `[0,1,6,2]`. -/
def n4Gen : List (List ℕ) := [[1, 0, 2, 4], [0, 1, 6, 2]]
def n4Dual : List (List ℕ) := [[3, 6, 1, 0], [5, 3, 0, 1]]
def n4Witness : Data 2 2 where
  G a i := tbl n4Gen a.val i.val
  D a i := tbl n4Dual a.val i.val

/-- Information sets (all 2-subsets of 4 coordinates) with row-major left inverses. -/
def n4InfoTables : List (List ℕ × List (List ℕ)) := [
  ([0, 1], [[2, 6], [4, 2]]),
  ([0, 2], [[0, 1], [11, 14]]),
  ([0, 3], [[14, 3], [0, 1]]),
  ([1, 2], [[0, 1], [14, 2]]),
  ([1, 3], [[7, 9], [0, 1]]),
  ([2, 3], [[1, 0], [0, 1]])]
def n4Info : List (InfoCert 4 2) := n4InfoTables.map fun e =>
  { coord := fun i => ⟨(e.1.getD i.val 0) % 4, Nat.mod_lt _ (by decide)⟩
    inverse := fun i j => tbl e.2 i.val j.val }

theorem n4_check : check n4Witness 0 n4Info = true := by decide +kernel

/-- `[[2,0,2]]_4`: Hermitian generator `[1,1]`. -/
def n2Witness : Data 1 1 where
  G _ _ := 1
  D _ _ := 1

def n2Info : List (InfoCert 2 1) :=
  [{ coord := fun _ => 0, inverse := fun _ _ => 1 },
   { coord := fun _ => 1, inverse := fun _ _ => 1 }]

theorem n2_check : check n2Witness 0 n2Info = true := by decide +kernel

end CertBounds.Witnesses.Q4Small

theorem CertBounds.Witnesses.q4_n4_k0_d_lower : CertBounds.Pure.PureLowerBound 2 2 4 0 3 :=
  CertBounds.HermitianWitness.sound_pure _ _ CertBounds.Witnesses.Q4Small.n4_check

theorem CertBounds.Witnesses.q4_n4_k0_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 4 0 3 :=
  CertBounds.F4Linear.hermitian_sound_linear _ _ CertBounds.Witnesses.Q4Small.n4_check

theorem CertBounds.Witnesses.q4_n4_k0_hermitian :
    CertBounds.F4Linear.HermitianPureLowerBound 4 0 3 :=
  CertBounds.F4Linear.hermitian_sound_hermitian _ _ CertBounds.Witnesses.Q4Small.n4_check

theorem CertBounds.Witnesses.q4_n2_k0_d_lower : CertBounds.Pure.PureLowerBound 2 2 2 0 2 :=
  CertBounds.HermitianWitness.sound_pure _ _ CertBounds.Witnesses.Q4Small.n2_check

theorem CertBounds.Witnesses.q4_n2_k0_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 2 0 2 :=
  CertBounds.F4Linear.hermitian_sound_linear _ _ CertBounds.Witnesses.Q4Small.n2_check

theorem CertBounds.Witnesses.q4_n2_k0_hermitian :
    CertBounds.F4Linear.HermitianPureLowerBound 2 0 2 :=
  CertBounds.F4Linear.hermitian_sound_hermitian _ _ CertBounds.Witnesses.Q4Small.n2_check

#print axioms CertBounds.Witnesses.q4_n4_k0_d_lower
#print axioms CertBounds.Witnesses.q4_n4_k0_f4_linear
#print axioms CertBounds.Witnesses.q4_n4_k0_hermitian
#print axioms CertBounds.Witnesses.q4_n2_k0_d_lower
#print axioms CertBounds.Witnesses.q4_n2_k0_f4_linear
#print axioms CertBounds.Witnesses.q4_n2_k0_hermitian
