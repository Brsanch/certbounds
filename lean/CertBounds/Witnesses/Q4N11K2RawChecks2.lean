/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.Q4N11K2Checks2
import CertBounds.Witnesses.SeedQ4N11K2RawSpec
namespace CertBounds.Witnesses.Q4N11K2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rawInfoBlock28 := (Seed_Q4_N11_K2.infoSets.drop 168).take 6
theorem check_raw_info_block28 : rawInfoBlock28.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock29 := (Seed_Q4_N11_K2.infoSets.drop 174).take 6
theorem check_raw_info_block29 : rawInfoBlock29.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock30 := (Seed_Q4_N11_K2.infoSets.drop 180).take 6
theorem check_raw_info_block30 : rawInfoBlock30.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock31 := (Seed_Q4_N11_K2.infoSets.drop 186).take 6
theorem check_raw_info_block31 : rawInfoBlock31.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock32 := (Seed_Q4_N11_K2.infoSets.drop 192).take 6
theorem check_raw_info_block32 : rawInfoBlock32.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock33 := (Seed_Q4_N11_K2.infoSets.drop 198).take 6
theorem check_raw_info_block33 : rawInfoBlock33.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock34 := (Seed_Q4_N11_K2.infoSets.drop 204).take 6
theorem check_raw_info_block34 : rawInfoBlock34.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock35 := (Seed_Q4_N11_K2.infoSets.drop 210).take 6
theorem check_raw_info_block35 : rawInfoBlock35.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock36 := (Seed_Q4_N11_K2.infoSets.drop 216).take 6
theorem check_raw_info_block36 : rawInfoBlock36.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock37 := (Seed_Q4_N11_K2.infoSets.drop 222).take 6
theorem check_raw_info_block37 : rawInfoBlock37.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock38 := (Seed_Q4_N11_K2.infoSets.drop 228).take 6
theorem check_raw_info_block38 : rawInfoBlock38.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock39 := (Seed_Q4_N11_K2.infoSets.drop 234).take 6
theorem check_raw_info_block39 : rawInfoBlock39.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock40 := (Seed_Q4_N11_K2.infoSets.drop 240).take 6
theorem check_raw_info_block40 : rawInfoBlock40.all (rawInfoOK 11 26 7) = true := by decide +kernel

def rawInfoBlock41 := (Seed_Q4_N11_K2.infoSets.drop 246).take 6
theorem check_raw_info_block41 : rawInfoBlock41.all (rawInfoOK 11 26 7) = true := by decide +kernel

end CertBounds.Witnesses.Q4N11K2
