/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.Q4N11K2Checks0
import CertBounds.Witnesses.SeedQ4N11K2RawSpec
namespace CertBounds.Witnesses.Q4N11K2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rawInfoBlock0 := (Seed_Q4_N11_K2.infoSets.drop 0).take 6
theorem check_raw_info_block0 : rawInfoBlock0.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock1 := (Seed_Q4_N11_K2.infoSets.drop 6).take 6
theorem check_raw_info_block1 : rawInfoBlock1.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock2 := (Seed_Q4_N11_K2.infoSets.drop 12).take 6
theorem check_raw_info_block2 : rawInfoBlock2.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock3 := (Seed_Q4_N11_K2.infoSets.drop 18).take 6
theorem check_raw_info_block3 : rawInfoBlock3.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock4 := (Seed_Q4_N11_K2.infoSets.drop 24).take 6
theorem check_raw_info_block4 : rawInfoBlock4.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock5 := (Seed_Q4_N11_K2.infoSets.drop 30).take 6
theorem check_raw_info_block5 : rawInfoBlock5.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock6 := (Seed_Q4_N11_K2.infoSets.drop 36).take 6
theorem check_raw_info_block6 : rawInfoBlock6.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock7 := (Seed_Q4_N11_K2.infoSets.drop 42).take 6
theorem check_raw_info_block7 : rawInfoBlock7.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock8 := (Seed_Q4_N11_K2.infoSets.drop 48).take 6
theorem check_raw_info_block8 : rawInfoBlock8.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock9 := (Seed_Q4_N11_K2.infoSets.drop 54).take 6
theorem check_raw_info_block9 : rawInfoBlock9.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock10 := (Seed_Q4_N11_K2.infoSets.drop 60).take 6
theorem check_raw_info_block10 : rawInfoBlock10.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock11 := (Seed_Q4_N11_K2.infoSets.drop 66).take 6
theorem check_raw_info_block11 : rawInfoBlock11.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock12 := (Seed_Q4_N11_K2.infoSets.drop 72).take 6
theorem check_raw_info_block12 : rawInfoBlock12.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock13 := (Seed_Q4_N11_K2.infoSets.drop 78).take 6
theorem check_raw_info_block13 : rawInfoBlock13.all (rawInfoOK 11 26 7) = true := by decide +kernel

end CertBounds.Witnesses.Q4N11K2
