/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.SeedQ4N11K2
namespace CertBounds.Witnesses.Q4N11K2
open AdditiveWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0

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
def infoBlock21 := (witness.infoSets.drop 126).take 6
theorem check_info_block21 : infoBlock21.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock22 := (witness.infoSets.drop 132).take 6
theorem check_info_block22 : infoBlock22.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock23 := (witness.infoSets.drop 138).take 6
theorem check_info_block23 : infoBlock23.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock24 := (witness.infoSets.drop 144).take 6
theorem check_info_block24 : infoBlock24.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock25 := (witness.infoSets.drop 150).take 6
theorem check_info_block25 : infoBlock25.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock26 := (witness.infoSets.drop 156).take 6
theorem check_info_block26 : infoBlock26.all (checkInfoCert witness) = true := by decide +kernel
def infoBlock27 := (witness.infoSets.drop 162).take 6
theorem check_info_block27 : infoBlock27.all (checkInfoCert witness) = true := by decide +kernel

end CertBounds.Witnesses.Q4N11K2
