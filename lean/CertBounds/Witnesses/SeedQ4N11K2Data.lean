/- SPDX-License-Identifier: MIT -/
/- Generated certificate data for the archived q4-n11-k2 seed (do not edit by hand).
   Each word is a string of n hex digits, one local Pauli symbol per qudit; bits 0,1 of a
   symbol are the X part and bits 2,3 the Z part (polynomial-basis bits of the F4 components).
   Binary coordinate c means qudit c/4, local bit c%4. Coefficient and inverse rows are
   strings of 0/1 digits. -/
import CertBounds.AdditiveWitness
import CertBounds.Witnesses.SeedQ4N11K2Info0
import CertBounds.Witnesses.SeedQ4N11K2Info1
import CertBounds.Witnesses.SeedQ4N11K2Info2
import CertBounds.Witnesses.SeedQ4N11K2Info3
set_option maxRecDepth 100000
namespace CertBounds.Witnesses.Seed_Q4_N11_K2
set_option maxRecDepth 100000
def stab : List String := [
  "100041f713e",
  "20008259217",
  "40004444444",
  "80008888888",
  "0100440b5e0",
  "0200880da70",
  "040046592d1",
  "08008bae362",
  "00104e32cda",
  "0020871346f",
  "00404596d12",
  "00808aeb623",
  "00014da8f73",
  "000286fc591",
  "0004496512d",
  "00088eba236",
  "000050e602f",
  "0000a07b035"]
def norm : List String := [
  "10000043886",
  "20000081ccb",
  "40000082f89",
  "800000c35ce",
  "010000cde2d",
  "02000046736",
  "040000409a7",
  "08000080ef9",
  "00100045a5e",
  "0020008afa7",
  "004000c886a",
  "0080004ccbf",
  "00010089e4b",
  "000200ce78d",
  "0004008c206",
  "000800c430b",
  "000010ca722",
  "0000204f933",
  "0000400e9de",
  "00008007e67",
  "00000189707",
  "000002ce909",
  "000004c8213",
  "0000084c321",
  "000000119b2",
  "00000022ed3"]
def coordBasis : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
def coordBasisInv : List String := [
  "10000000000000000000000000",
  "01000000000000000000000000",
  "00100000000000000000000000",
  "00010000000000000000000000",
  "00001000000000000000000000",
  "00000100000000000000000000",
  "00000010000000000000000000",
  "00000001000000000000000000",
  "00000000100000000000000000",
  "00000000010000000000000000",
  "00000000001000000000000000",
  "00000000000100000000000000",
  "00000000000010000000000000",
  "00000000000001000000000000",
  "00000000000000100000000000",
  "00000000000000010000000000",
  "00000000000000001000000000",
  "00000000000000000100000000",
  "00000000000000000010000000",
  "00000000000000000001000000",
  "00000000000000000000100000",
  "00000000000000000000010000",
  "00000000000000000000001000",
  "00000000000000000000000100",
  "00000000000000000000000010",
  "00000000000000000000000001"]
def stabInNorm : List String := [
  "10000000000000000010100011",
  "01000000000000000001010010",
  "00100000000000000010001000",
  "00010000000000000001000100",
  "00001000000000000010001000",
  "00000100000000000001000100",
  "00000010000000000010011010",
  "00000001000000000001110101",
  "00000000100000000010011111",
  "00000000010000000001111010",
  "00000000001000000010101010",
  "00000000000100000001010101",
  "00000000000010000010101101",
  "00000000000001000001011011",
  "00000000000000100010100101",
  "00000000000000010001011111",
  "00000000000000001010000001",
  "00000000000000000101000011"]
/-- `(qudits, binary coordinates inside those qudits, left-inverse rows)`. -/
def infoSets : List (List Nat × List Nat × List String) :=
  infoRowBlock0 ++ infoRowBlock1 ++ infoRowBlock2 ++ infoRowBlock3 ++ infoRowBlock4 ++ infoRowBlock5 ++ infoRowBlock6 ++ infoRowBlock7 ++ infoRowBlock8 ++ infoRowBlock9 ++ infoRowBlock10 ++ infoRowBlock11 ++ infoRowBlock12 ++ infoRowBlock13 ++ infoRowBlock14 ++ infoRowBlock15 ++ infoRowBlock16 ++ infoRowBlock17 ++ infoRowBlock18 ++ infoRowBlock19 ++ infoRowBlock20 ++ infoRowBlock21 ++ infoRowBlock22 ++ infoRowBlock23 ++ infoRowBlock24 ++ infoRowBlock25 ++ infoRowBlock26 ++ infoRowBlock27 ++ infoRowBlock28 ++ infoRowBlock29 ++ infoRowBlock30 ++ infoRowBlock31 ++ infoRowBlock32 ++ infoRowBlock33 ++ infoRowBlock34 ++ infoRowBlock35 ++ infoRowBlock36 ++ infoRowBlock37 ++ infoRowBlock38 ++ infoRowBlock39 ++ infoRowBlock40 ++ infoRowBlock41 ++ infoRowBlock42 ++ infoRowBlock43 ++ infoRowBlock44 ++ infoRowBlock45 ++ infoRowBlock46 ++ infoRowBlock47 ++ infoRowBlock48 ++ infoRowBlock49 ++ infoRowBlock50 ++ infoRowBlock51 ++ infoRowBlock52 ++ infoRowBlock53 ++ infoRowBlock54

end CertBounds.Witnesses.Seed_Q4_N11_K2
