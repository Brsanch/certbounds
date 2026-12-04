/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.SeedQ4N9K1Packed

namespace CertBounds.Witnesses
open AdditiveWitness
namespace Q4N9K1
open Seed_Q4_N9_K1
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Independent coordinate certificate for the supplied systematic binary stabilizer basis. -/
def witness : Data 9 16 20 where
  stab i := wordOfString 9 (stab.getD i.val "")
  norm i := wordOfString 9 (norm.getD i.val "")
  stabRank := rankOfLists 9 16 (by decide) (List.range 16)
    ((List.range 16).map fun i => String.ofList ((List.range 16).map fun j => if i=j then '1' else '0'))
    ((List.range 16).map fun i => 2^i)
  normRank := rankOfLists 9 20 (by decide) coordBasis coordBasisInv ((List.range 20).map fun i => 2^i)
  stabInNorm i := bitsOfString 20 (stabInNorm.getD i.val "")
  infoSets := (infoSets.zip packedInfoRows).map (infoOfLists 9 20 (by decide))

theorem packed_shapes : packedInfoRows.length = infoSets.length ∧
    ∀ r ∈ packedInfoRows, r.length = 20 := by decide +kernel

theorem tables_well_formed :
    rawWellFormed 9 16 20 5 stab norm coordBasis coordBasisInv stabInNorm infoSets = true := by decide +kernel

theorem check_stab_rank : checkRank witness.stab witness.stabRank = true := by decide +kernel
theorem check_norm_rank : checkRank witness.norm witness.normRank = true := by decide +kernel

theorem check_isotropy : (List.finRange 16).all (fun i => (List.finRange 16).all fun j =>
    decide (wordSymp (witness.stab i) (witness.stab j) = 0)) = true := by decide +kernel

theorem check_orthogonality : (List.finRange 16).all (fun i => (List.finRange 20).all fun j =>
    decide (wordSymp (witness.stab i) (witness.norm j) = 0)) = true := by decide +kernel

theorem check_coefficients : (List.finRange 16).all (fun i =>
    decide (encode witness.norm (witness.stabInNorm i) = decode (witness.stab i))) = true := by decide +kernel

def infoBlock0 := (witness.infoSets.drop 0).take 6
theorem check_info_block0 : infoBlock0.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock1 := (witness.infoSets.drop 6).take 6
theorem check_info_block1 : infoBlock1.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock2 := (witness.infoSets.drop 12).take 6
theorem check_info_block2 : infoBlock2.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock3 := (witness.infoSets.drop 18).take 6
theorem check_info_block3 : infoBlock3.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock4 := (witness.infoSets.drop 24).take 6
theorem check_info_block4 : infoBlock4.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock5 := (witness.infoSets.drop 30).take 6
theorem check_info_block5 : infoBlock5.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock6 := (witness.infoSets.drop 36).take 6
theorem check_info_block6 : infoBlock6.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock7 := (witness.infoSets.drop 42).take 6
theorem check_info_block7 : infoBlock7.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock8 := (witness.infoSets.drop 48).take 6
theorem check_info_block8 : infoBlock8.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock9 := (witness.infoSets.drop 54).take 6
theorem check_info_block9 : infoBlock9.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock10 := (witness.infoSets.drop 60).take 6
theorem check_info_block10 : infoBlock10.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock11 := (witness.infoSets.drop 66).take 6
theorem check_info_block11 : infoBlock11.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock12 := (witness.infoSets.drop 72).take 6
theorem check_info_block12 : infoBlock12.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock13 := (witness.infoSets.drop 78).take 6
theorem check_info_block13 : infoBlock13.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock14 := (witness.infoSets.drop 84).take 6
theorem check_info_block14 : infoBlock14.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock15 := (witness.infoSets.drop 90).take 6
theorem check_info_block15 : infoBlock15.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock16 := (witness.infoSets.drop 96).take 6
theorem check_info_block16 : infoBlock16.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock17 := (witness.infoSets.drop 102).take 6
theorem check_info_block17 : infoBlock17.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock18 := (witness.infoSets.drop 108).take 6
theorem check_info_block18 : infoBlock18.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock19 := (witness.infoSets.drop 114).take 6
theorem check_info_block19 : infoBlock19.all (checkInfoCert witness) = true := by decide +kernel

def infoBlock20 := (witness.infoSets.drop 120).take 6
theorem check_info_block20 : infoBlock20.all (checkInfoCert witness) = true := by decide +kernel

theorem check_information_sets : checkInfo witness = true := by
  have he : witness.infoSets = infoBlock0 ++ infoBlock1 ++ infoBlock2 ++ infoBlock3 ++ infoBlock4 ++ infoBlock5 ++ infoBlock6 ++ infoBlock7 ++ infoBlock8 ++ infoBlock9 ++ infoBlock10 ++ infoBlock11 ++ infoBlock12 ++ infoBlock13 ++ infoBlock14 ++ infoBlock15 ++ infoBlock16 ++ infoBlock17 ++ infoBlock18 ++ infoBlock19 ++ infoBlock20 := by rfl
  unfold checkInfo
  rw [he]
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨check_info_block0, ⟨check_info_block1, ⟨check_info_block2, ⟨check_info_block3, ⟨check_info_block4, ⟨check_info_block5, ⟨check_info_block6, ⟨check_info_block7, ⟨check_info_block8, ⟨check_info_block9, ⟨check_info_block10, ⟨check_info_block11, ⟨check_info_block12, ⟨check_info_block13, ⟨check_info_block14, ⟨check_info_block15, ⟨check_info_block16, ⟨check_info_block17, ⟨check_info_block18, ⟨check_info_block19, check_info_block20⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩


theorem check_coverage : checkCoverage witness 5 = true := by decide +kernel

theorem checked : check witness 1 5 5 = true := by
  simp only [check, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide, check_stab_rank⟩, check_norm_rank⟩, check_isotropy⟩,
    check_orthogonality⟩, check_coefficients⟩, check_information_sets⟩, check_coverage⟩
end Q4N9K1

theorem q4_n9_k1_d_lower : CertBounds.Pure.PureLowerBound 2 2 9 1 5 :=
  sound Q4N9K1.witness Q4N9K1.checked

#print axioms q4_n9_k1_d_lower
end CertBounds.Witnesses
