/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.SeedQ4N11K2
namespace CertBounds.Witnesses.Q4N11K2
open AdditiveWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def infoBlock42 := (witness.infoSets.drop 252).take 6
theorem check_info_block42 : infoBlock42.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock43 := (witness.infoSets.drop 258).take 6
theorem check_info_block43 : infoBlock43.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock44 := (witness.infoSets.drop 264).take 6
theorem check_info_block44 : infoBlock44.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock45 := (witness.infoSets.drop 270).take 6
theorem check_info_block45 : infoBlock45.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock46 := (witness.infoSets.drop 276).take 6
theorem check_info_block46 : infoBlock46.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock47 := (witness.infoSets.drop 282).take 6
theorem check_info_block47 : infoBlock47.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock48 := (witness.infoSets.drop 288).take 6
theorem check_info_block48 : infoBlock48.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock49 := (witness.infoSets.drop 294).take 6
theorem check_info_block49 : infoBlock49.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock50 := (witness.infoSets.drop 300).take 6
theorem check_info_block50 : infoBlock50.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock51 := (witness.infoSets.drop 306).take 6
theorem check_info_block51 : infoBlock51.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock52 := (witness.infoSets.drop 312).take 6
theorem check_info_block52 : infoBlock52.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock53 := (witness.infoSets.drop 318).take 6
theorem check_info_block53 : infoBlock53.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock54 := (witness.infoSets.drop 324).take 6
theorem check_info_block54 : infoBlock54.all (checkInfoCert witness) = true := by decide +kernel


end CertBounds.Witnesses.Q4N11K2
