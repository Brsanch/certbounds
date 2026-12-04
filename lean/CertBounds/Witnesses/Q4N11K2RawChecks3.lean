/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.Q4N11K2Checks3
import CertBounds.Witnesses.SeedQ4N11K2RawSpec
namespace CertBounds.Witnesses.Q4N11K2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rawInfoBlock42 := (Seed_Q4_N11_K2.infoSets.drop 252).take 6
theorem check_raw_info_block42 : rawInfoBlock42.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock43 := (Seed_Q4_N11_K2.infoSets.drop 258).take 6
theorem check_raw_info_block43 : rawInfoBlock43.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock44 := (Seed_Q4_N11_K2.infoSets.drop 264).take 6
theorem check_raw_info_block44 : rawInfoBlock44.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock45 := (Seed_Q4_N11_K2.infoSets.drop 270).take 6
theorem check_raw_info_block45 : rawInfoBlock45.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock46 := (Seed_Q4_N11_K2.infoSets.drop 276).take 6
theorem check_raw_info_block46 : rawInfoBlock46.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock47 := (Seed_Q4_N11_K2.infoSets.drop 282).take 6
theorem check_raw_info_block47 : rawInfoBlock47.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock48 := (Seed_Q4_N11_K2.infoSets.drop 288).take 6
theorem check_raw_info_block48 : rawInfoBlock48.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock49 := (Seed_Q4_N11_K2.infoSets.drop 294).take 6
theorem check_raw_info_block49 : rawInfoBlock49.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock50 := (Seed_Q4_N11_K2.infoSets.drop 300).take 6
theorem check_raw_info_block50 : rawInfoBlock50.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock51 := (Seed_Q4_N11_K2.infoSets.drop 306).take 6
theorem check_raw_info_block51 : rawInfoBlock51.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock52 := (Seed_Q4_N11_K2.infoSets.drop 312).take 6
theorem check_raw_info_block52 : rawInfoBlock52.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock53 := (Seed_Q4_N11_K2.infoSets.drop 318).take 6
theorem check_raw_info_block53 : rawInfoBlock53.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock54 := (Seed_Q4_N11_K2.infoSets.drop 324).take 6
theorem check_raw_info_block54 : rawInfoBlock54.all (rawInfoOK 11 26 7) = true := by decide +kernel

end CertBounds.Witnesses.Q4N11K2
