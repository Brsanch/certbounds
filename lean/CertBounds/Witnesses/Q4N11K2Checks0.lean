/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.SeedQ4N11K2
namespace CertBounds.Witnesses.Q4N11K2
open AdditiveWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0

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

end CertBounds.Witnesses.Q4N11K2
