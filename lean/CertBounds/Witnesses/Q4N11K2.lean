/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.Q4N11K2RawChecks0
import CertBounds.Witnesses.Q4N11K2RawChecks1
import CertBounds.Witnesses.Q4N11K2RawChecks2
import CertBounds.Witnesses.Q4N11K2RawChecks3

namespace CertBounds.Witnesses
open AdditiveWitness
namespace Q4N11K2
open Seed_Q4_N11_K2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem packed_shapes : packedInfoRows.length = infoSets.length ∧
    ∀ r ∈ packedInfoRows, r.length = 26 := by decide +kernel

theorem header_well_formed :
    rawHeaderOK 11 18 26 stab norm coordBasis coordBasisInv stabInNorm = true := by decide +kernel

theorem raw_information_shapes : infoSets.all (rawInfoOK 11 26 7) = true := by
  have he : infoSets = rawInfoBlock0 ++ rawInfoBlock1 ++ rawInfoBlock2 ++ rawInfoBlock3 ++ rawInfoBlock4 ++ rawInfoBlock5 ++ rawInfoBlock6 ++ rawInfoBlock7 ++ rawInfoBlock8 ++ rawInfoBlock9 ++ rawInfoBlock10 ++ rawInfoBlock11 ++ rawInfoBlock12 ++ rawInfoBlock13 ++ rawInfoBlock14 ++ rawInfoBlock15 ++ rawInfoBlock16 ++ rawInfoBlock17 ++ rawInfoBlock18 ++ rawInfoBlock19 ++ rawInfoBlock20 ++ rawInfoBlock21 ++ rawInfoBlock22 ++ rawInfoBlock23 ++ rawInfoBlock24 ++ rawInfoBlock25 ++ rawInfoBlock26 ++ rawInfoBlock27 ++ rawInfoBlock28 ++ rawInfoBlock29 ++ rawInfoBlock30 ++ rawInfoBlock31 ++ rawInfoBlock32 ++ rawInfoBlock33 ++ rawInfoBlock34 ++ rawInfoBlock35 ++ rawInfoBlock36 ++ rawInfoBlock37 ++ rawInfoBlock38 ++ rawInfoBlock39 ++ rawInfoBlock40 ++ rawInfoBlock41 ++ rawInfoBlock42 ++ rawInfoBlock43 ++ rawInfoBlock44 ++ rawInfoBlock45 ++ rawInfoBlock46 ++ rawInfoBlock47 ++ rawInfoBlock48 ++ rawInfoBlock49 ++ rawInfoBlock50 ++ rawInfoBlock51 ++ rawInfoBlock52 ++ rawInfoBlock53 ++ rawInfoBlock54 := by rfl
  rw [he]
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨check_raw_info_block0, ⟨check_raw_info_block1, ⟨check_raw_info_block2, ⟨check_raw_info_block3, ⟨check_raw_info_block4, ⟨check_raw_info_block5, ⟨check_raw_info_block6, ⟨check_raw_info_block7, ⟨check_raw_info_block8, ⟨check_raw_info_block9, ⟨check_raw_info_block10, ⟨check_raw_info_block11, ⟨check_raw_info_block12, ⟨check_raw_info_block13, ⟨check_raw_info_block14, ⟨check_raw_info_block15, ⟨check_raw_info_block16, ⟨check_raw_info_block17, ⟨check_raw_info_block18, ⟨check_raw_info_block19, ⟨check_raw_info_block20, ⟨check_raw_info_block21, ⟨check_raw_info_block22, ⟨check_raw_info_block23, ⟨check_raw_info_block24, ⟨check_raw_info_block25, ⟨check_raw_info_block26, ⟨check_raw_info_block27, ⟨check_raw_info_block28, ⟨check_raw_info_block29, ⟨check_raw_info_block30, ⟨check_raw_info_block31, ⟨check_raw_info_block32, ⟨check_raw_info_block33, ⟨check_raw_info_block34, ⟨check_raw_info_block35, ⟨check_raw_info_block36, ⟨check_raw_info_block37, ⟨check_raw_info_block38, ⟨check_raw_info_block39, ⟨check_raw_info_block40, ⟨check_raw_info_block41, ⟨check_raw_info_block42, ⟨check_raw_info_block43, ⟨check_raw_info_block44, ⟨check_raw_info_block45, ⟨check_raw_info_block46, ⟨check_raw_info_block47, ⟨check_raw_info_block48, ⟨check_raw_info_block49, ⟨check_raw_info_block50, ⟨check_raw_info_block51, ⟨check_raw_info_block52, ⟨check_raw_info_block53, check_raw_info_block54⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem tables_well_formed :
    rawWellFormed 11 18 26 7 stab norm coordBasis coordBasisInv stabInNorm infoSets = true := by
  rw [rawWellFormed_split, header_well_formed, Bool.true_and]
  exact raw_information_shapes

theorem check_stab_rank : checkRank witness.stab witness.stabRank = true := by decide +kernel
theorem check_norm_rank : checkRank witness.norm witness.normRank = true := by decide +kernel

theorem check_isotropy : (List.finRange 18).all (fun i => (List.finRange 18).all fun j =>
    decide (wordSymp (witness.stab i) (witness.stab j) = 0)) = true := by decide +kernel

theorem check_orthogonality : (List.finRange 18).all (fun i => (List.finRange 26).all fun j =>
    decide (wordSymp (witness.stab i) (witness.norm j) = 0)) = true := by decide +kernel

theorem check_coefficients : (List.finRange 18).all (fun i =>
    decide (encode witness.norm (witness.stabInNorm i) = decode (witness.stab i))) = true := by decide +kernel

theorem check_information_sets : checkInfo witness = true := by
  have he : witness.infoSets = infoBlock0 ++ infoBlock1 ++ infoBlock2 ++ infoBlock3 ++ infoBlock4 ++ infoBlock5 ++ infoBlock6 ++ infoBlock7 ++ infoBlock8 ++ infoBlock9 ++ infoBlock10 ++ infoBlock11 ++ infoBlock12 ++ infoBlock13 ++ infoBlock14 ++ infoBlock15 ++ infoBlock16 ++ infoBlock17 ++ infoBlock18 ++ infoBlock19 ++ infoBlock20 ++ infoBlock21 ++ infoBlock22 ++ infoBlock23 ++ infoBlock24 ++ infoBlock25 ++ infoBlock26 ++ infoBlock27 ++ infoBlock28 ++ infoBlock29 ++ infoBlock30 ++ infoBlock31 ++ infoBlock32 ++ infoBlock33 ++ infoBlock34 ++ infoBlock35 ++ infoBlock36 ++ infoBlock37 ++ infoBlock38 ++ infoBlock39 ++ infoBlock40 ++ infoBlock41 ++ infoBlock42 ++ infoBlock43 ++ infoBlock44 ++ infoBlock45 ++ infoBlock46 ++ infoBlock47 ++ infoBlock48 ++ infoBlock49 ++ infoBlock50 ++ infoBlock51 ++ infoBlock52 ++ infoBlock53 ++ infoBlock54 := by rfl
  unfold checkInfo
  rw [he]
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  exact ⟨check_info_block0, ⟨check_info_block1, ⟨check_info_block2, ⟨check_info_block3, ⟨check_info_block4, ⟨check_info_block5, ⟨check_info_block6, ⟨check_info_block7, ⟨check_info_block8, ⟨check_info_block9, ⟨check_info_block10, ⟨check_info_block11, ⟨check_info_block12, ⟨check_info_block13, ⟨check_info_block14, ⟨check_info_block15, ⟨check_info_block16, ⟨check_info_block17, ⟨check_info_block18, ⟨check_info_block19, ⟨check_info_block20, ⟨check_info_block21, ⟨check_info_block22, ⟨check_info_block23, ⟨check_info_block24, ⟨check_info_block25, ⟨check_info_block26, ⟨check_info_block27, ⟨check_info_block28, ⟨check_info_block29, ⟨check_info_block30, ⟨check_info_block31, ⟨check_info_block32, ⟨check_info_block33, ⟨check_info_block34, ⟨check_info_block35, ⟨check_info_block36, ⟨check_info_block37, ⟨check_info_block38, ⟨check_info_block39, ⟨check_info_block40, ⟨check_info_block41, ⟨check_info_block42, ⟨check_info_block43, ⟨check_info_block44, ⟨check_info_block45, ⟨check_info_block46, ⟨check_info_block47, ⟨check_info_block48, ⟨check_info_block49, ⟨check_info_block50, ⟨check_info_block51, ⟨check_info_block52, ⟨check_info_block53, check_info_block54⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩


theorem check_coverage : checkCoverage witness 7 = true := by decide +kernel

theorem checked : check witness 2 5 7 = true := by
  simp only [check, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨by decide, check_stab_rank⟩, check_norm_rank⟩, check_isotropy⟩,
    check_orthogonality⟩, check_coefficients⟩, check_information_sets⟩, check_coverage⟩
end Q4N11K2

theorem q4_n11_k2_d_lower : CertBounds.Pure.PureLowerBound 2 2 11 2 5 :=
  sound (k := 2) (d := 5) (t := 7) Q4N11K2.witness Q4N11K2.checked

#print axioms q4_n11_k2_d_lower
end CertBounds.Witnesses
