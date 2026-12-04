/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.SeedQ4N11K2
namespace CertBounds.Witnesses.Q4N11K2
open AdditiveWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def infoBlock28 := (witness.infoSets.drop 168).take 6
theorem check_info_block28 : infoBlock28.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock29 := (witness.infoSets.drop 174).take 6
theorem check_info_block29 : infoBlock29.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock30 := (witness.infoSets.drop 180).take 6
theorem check_info_block30 : infoBlock30.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock31 := (witness.infoSets.drop 186).take 6
theorem check_info_block31 : infoBlock31.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock32 := (witness.infoSets.drop 192).take 6
theorem check_info_block32 : infoBlock32.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock33 := (witness.infoSets.drop 198).take 6
theorem check_info_block33 : infoBlock33.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock34 := (witness.infoSets.drop 204).take 6
theorem check_info_block34 : infoBlock34.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock35 := (witness.infoSets.drop 210).take 6
theorem check_info_block35 : infoBlock35.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock36 := (witness.infoSets.drop 216).take 6
theorem check_info_block36 : infoBlock36.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock37 := (witness.infoSets.drop 222).take 6
theorem check_info_block37 : infoBlock37.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock38 := (witness.infoSets.drop 228).take 6
theorem check_info_block38 : infoBlock38.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock39 := (witness.infoSets.drop 234).take 6
theorem check_info_block39 : infoBlock39.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock40 := (witness.infoSets.drop 240).take 6
theorem check_info_block40 : infoBlock40.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock41 := (witness.infoSets.drop 246).take 6
theorem check_info_block41 : infoBlock41.all (checkInfoCert witness) = true := by decide +kernel

end CertBounds.Witnesses.Q4N11K2
