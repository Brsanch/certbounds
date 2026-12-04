/-
SPDX-License-Identifier: MIT

Small qubit seed codes, checked by `CertBounds.QubitWitness` (exhaustive
enumeration of at most `2 ^ (n + k) ≤ 2048` binary combinations per code).

Packed encoding: bit `i` is X on qubit `i`, bit `n + i` is Z on qubit `i`
(Pauli string position `i` is qubit `i`; `Y` sets both bits). The first list
holds the `n - k` stabilizer generators; the second holds `2 k` logical
generators (a basis of a complement of the stabilizer in its normalizer).
-/
import CertBounds.QubitWitness

namespace CertBounds.Witnesses

open CertBounds.QubitWitness

/-- `[[2,0,2]]`: stabilizer `XX, ZZ`. -/
theorem q2_n2_k0_check : check 2 0 2 [3, 12] [] true = true := by decide +kernel

/-- `[[4,2,2]]`: stabilizer `XXXX, ZZZZ`; logicals `XXII, XIXI, ZZII, ZIZI`. -/
theorem q2_n4_k2_check : check 4 2 2 [15, 240] [3, 5, 48, 80] true = true := by decide +kernel

/-- `[[5,1,3]]`: stabilizer `XZZXI, IXZZX, XIXZZ, ZXIXZ`; two logical generators. -/
theorem q2_n5_k1_check : check 5 1 3 [201, 402, 773, 554] [31, 44] true = true := by
  decide +kernel

/-- `[[6,0,4]]`: stabilizer `XZZZZZ, ZXIIZZ, ZIXZIZ, ZIZXZI, ZZIZXI, ZZZIIX`. -/
theorem q2_n6_k0_check :
    check 6 0 4 [3969, 3138, 2628, 1352, 720, 480] [] true = true := by decide +kernel

/-- `[[7,1,3]]` (Steane): `IIIXXXX, IXXIIXX, XIXIXIX, IIIZZZZ, IZZIIZZ, ZIZIZIZ`. -/
theorem q2_n7_k1_check :
    check 7 1 3 [120, 102, 85, 15360, 13056, 10880] [7, 896] true = true := by decide +kernel

/-- `[[8,3,3]]`: stabilizer `XXXXXXXX, ZZZZZZZZ, IXIXYZYZ, IXZYIXZY, IYXZXZIY`. -/
theorem q2_n8_k3_check :
    check 8 3 3 [255, 65280, 61530, 52394, 43670] [15, 51, 85, 791, 1283, 4370] true = true := by
  decide +kernel

/-- `[[9,1,3]]` (Shor, degenerate): `XXXXXXIII, IIIXXXXXX, ZZIIIIIII, IZZIIIIII, IIIZZIIII,
IIIIZZIII, IIIIIIZZI, IIIIIIIZZ`. -/
theorem q2_n9_k1_check :
    check 9 1 3 [63, 504, 1536, 3072, 12288, 24576, 98304, 196608] [7, 37376] false = true := by
  decide +kernel

end CertBounds.Witnesses

theorem CertBounds.Witnesses.q2_n2_k0_d_lower : CertBounds.Pure.PureLowerBound 2 1 2 0 2 :=
  CertBounds.QubitWitness.sound_pure CertBounds.Witnesses.q2_n2_k0_check

theorem CertBounds.Witnesses.q2_n4_k2_d_lower : CertBounds.Pure.PureLowerBound 2 1 4 2 2 :=
  CertBounds.QubitWitness.sound_pure CertBounds.Witnesses.q2_n4_k2_check

theorem CertBounds.Witnesses.q2_n5_k1_d_lower : CertBounds.Pure.PureLowerBound 2 1 5 1 3 :=
  CertBounds.QubitWitness.sound_pure CertBounds.Witnesses.q2_n5_k1_check

theorem CertBounds.Witnesses.q2_n6_k0_d_lower : CertBounds.Pure.PureLowerBound 2 1 6 0 4 :=
  CertBounds.QubitWitness.sound_pure CertBounds.Witnesses.q2_n6_k0_check

theorem CertBounds.Witnesses.q2_n7_k1_d_lower : CertBounds.Pure.PureLowerBound 2 1 7 1 3 :=
  CertBounds.QubitWitness.sound_pure CertBounds.Witnesses.q2_n7_k1_check

theorem CertBounds.Witnesses.q2_n8_k3_d_lower : CertBounds.Pure.PureLowerBound 2 1 8 3 3 :=
  CertBounds.QubitWitness.sound_pure CertBounds.Witnesses.q2_n8_k3_check

theorem CertBounds.Witnesses.q2_n9_k1_d_lower : CertBounds.Spec.LowerBound 2 1 9 1 3 :=
  CertBounds.QubitWitness.sound CertBounds.Witnesses.q2_n9_k1_check

#print axioms CertBounds.Witnesses.q2_n2_k0_d_lower
#print axioms CertBounds.Witnesses.q2_n4_k2_d_lower
#print axioms CertBounds.Witnesses.q2_n5_k1_d_lower
#print axioms CertBounds.Witnesses.q2_n6_k0_d_lower
#print axioms CertBounds.Witnesses.q2_n7_k1_d_lower
#print axioms CertBounds.Witnesses.q2_n8_k3_d_lower
#print axioms CertBounds.Witnesses.q2_n9_k1_d_lower
