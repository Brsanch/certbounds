/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.Q4N11K2Checks1
import CertBounds.Witnesses.SeedQ4N11K2RawSpec
namespace CertBounds.Witnesses.Q4N11K2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rawInfoBlock14 := (Seed_Q4_N11_K2.infoSets.drop 84).take 6
theorem check_raw_info_block14 : rawInfoBlock14.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock15 := (Seed_Q4_N11_K2.infoSets.drop 90).take 6
theorem check_raw_info_block15 : rawInfoBlock15.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock16 := (Seed_Q4_N11_K2.infoSets.drop 96).take 6
theorem check_raw_info_block16 : rawInfoBlock16.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock17 := (Seed_Q4_N11_K2.infoSets.drop 102).take 6
theorem check_raw_info_block17 : rawInfoBlock17.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock18 := (Seed_Q4_N11_K2.infoSets.drop 108).take 6
theorem check_raw_info_block18 : rawInfoBlock18.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock19 := (Seed_Q4_N11_K2.infoSets.drop 114).take 6
theorem check_raw_info_block19 : rawInfoBlock19.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock20 := (Seed_Q4_N11_K2.infoSets.drop 120).take 6
theorem check_raw_info_block20 : rawInfoBlock20.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock21 := (Seed_Q4_N11_K2.infoSets.drop 126).take 6
theorem check_raw_info_block21 : rawInfoBlock21.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock22 := (Seed_Q4_N11_K2.infoSets.drop 132).take 6
theorem check_raw_info_block22 : rawInfoBlock22.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock23 := (Seed_Q4_N11_K2.infoSets.drop 138).take 6
theorem check_raw_info_block23 : rawInfoBlock23.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock24 := (Seed_Q4_N11_K2.infoSets.drop 144).take 6
theorem check_raw_info_block24 : rawInfoBlock24.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock25 := (Seed_Q4_N11_K2.infoSets.drop 150).take 6
theorem check_raw_info_block25 : rawInfoBlock25.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock26 := (Seed_Q4_N11_K2.infoSets.drop 156).take 6
theorem check_raw_info_block26 : rawInfoBlock26.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock27 := (Seed_Q4_N11_K2.infoSets.drop 162).take 6
theorem check_raw_info_block27 : rawInfoBlock27.all (rawInfoOK 11 26 7) = true := by decide +kernel

end CertBounds.Witnesses.Q4N11K2
