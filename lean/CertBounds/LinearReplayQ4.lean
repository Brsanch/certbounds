/- SPDX-License-Identifier: MIT -/
import CertBounds.LinearReplayStep
import CertBounds.LinearSeeds
import CertBounds.Witnesses.Q4N9K1
import CertBounds.Witnesses.Q4N11K2
import CertBounds.Witnesses.Q4N11K3

namespace CertBounds.LinearReplay
open Spec Pure F4Linear

def q4_n11_k3_meta : Meta := ⟨11,3,5,5,true⟩
theorem q4_n11_k3_with_purity : q4_n11_k3_meta.Holds := of_pure Witnesses.q4_n11_k3_f4_linear

def q4_n9_k1_meta : Meta := ⟨9,1,5,5,true⟩
theorem q4_n9_k1_with_purity : q4_n9_k1_meta.Holds := of_pure Witnesses.q4_n9_k1_f4_linear

def q4_n11_k2_meta : Meta := ⟨11,2,5,5,true⟩
theorem q4_n11_k2_with_purity : q4_n11_k2_meta.Holds := of_pure Witnesses.q4_n11_k2_f4_linear

theorem q4_n11_k3_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 11 3 5 :=
  Witnesses.q4_n11_k3_f4_linear

theorem q4_n9_k1_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 9 1 5 :=
  Witnesses.q4_n9_k1_f4_linear

theorem q4_n11_k2_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 11 2 5 :=
  Witnesses.q4_n11_k2_f4_linear

/-- F₄-linear existence replay of `q4-n11-k3` by puncturing. -/
def q4_n10_k3_meta : Meta := ⟨10,3,4,4,false⟩
theorem q4_n10_k3_step : checkStep .puncturing (some q4_n11_k3_meta) q4_n10_k3_meta = true := by decide +kernel
theorem q4_n10_k3_with_purity : q4_n10_k3_meta.Holds :=
  step_sound .puncturing q4_n11_k3_meta q4_n10_k3_meta q4_n10_k3_step q4_n11_k3_with_purity

theorem q4_n10_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 10 3 4 :=
  to_lowerBound q4_n10_k3_with_purity (by decide)
#print axioms q4_n10_k3_f4_linear

/-- F₄-linear existence replay of `q4-n11-k3` by lengthening. -/
def q4_n12_k3_meta : Meta := ⟨12,3,5,1,false⟩
theorem q4_n12_k3_step : checkStep .lengthening (some q4_n11_k3_meta) q4_n12_k3_meta = true := by decide +kernel
theorem q4_n12_k3_with_purity : q4_n12_k3_meta.Holds :=
  step_sound .lengthening q4_n11_k3_meta q4_n12_k3_meta q4_n12_k3_step q4_n11_k3_with_purity

theorem q4_n12_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 12 3 5 :=
  to_lowerBound q4_n12_k3_with_purity (by decide)
#print axioms q4_n12_k3_f4_linear

/-- F₄-linear existence replay of `q4-n12-k3` by lengthening. -/
def q4_n13_k3_meta : Meta := ⟨13,3,5,1,false⟩
theorem q4_n13_k3_step : checkStep .lengthening (some q4_n12_k3_meta) q4_n13_k3_meta = true := by decide +kernel
theorem q4_n13_k3_with_purity : q4_n13_k3_meta.Holds :=
  step_sound .lengthening q4_n12_k3_meta q4_n13_k3_meta q4_n13_k3_step q4_n12_k3_with_purity

theorem q4_n13_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 13 3 5 :=
  to_lowerBound q4_n13_k3_with_purity (by decide)
#print axioms q4_n13_k3_f4_linear

/-- F₄-linear existence replay of `q4-n13-k3` by lengthening. -/
def q4_n14_k3_meta : Meta := ⟨14,3,5,1,false⟩
theorem q4_n14_k3_step : checkStep .lengthening (some q4_n13_k3_meta) q4_n14_k3_meta = true := by decide +kernel
theorem q4_n14_k3_with_purity : q4_n14_k3_meta.Holds :=
  step_sound .lengthening q4_n13_k3_meta q4_n14_k3_meta q4_n14_k3_step q4_n13_k3_with_purity

theorem q4_n14_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 14 3 5 :=
  to_lowerBound q4_n14_k3_with_purity (by decide)
#print axioms q4_n14_k3_f4_linear

/-- F₄-linear existence replay of `q4-n14-k3` by lengthening. -/
def q4_n15_k3_meta : Meta := ⟨15,3,5,1,false⟩
theorem q4_n15_k3_step : checkStep .lengthening (some q4_n14_k3_meta) q4_n15_k3_meta = true := by decide +kernel
theorem q4_n15_k3_with_purity : q4_n15_k3_meta.Holds :=
  step_sound .lengthening q4_n14_k3_meta q4_n15_k3_meta q4_n15_k3_step q4_n14_k3_with_purity

theorem q4_n15_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 15 3 5 :=
  to_lowerBound q4_n15_k3_with_purity (by decide)
#print axioms q4_n15_k3_f4_linear

/-- F₄-linear existence replay of `q4-n15-k3` by lengthening. -/
def q4_n16_k3_meta : Meta := ⟨16,3,5,1,false⟩
theorem q4_n16_k3_step : checkStep .lengthening (some q4_n15_k3_meta) q4_n16_k3_meta = true := by decide +kernel
theorem q4_n16_k3_with_purity : q4_n16_k3_meta.Holds :=
  step_sound .lengthening q4_n15_k3_meta q4_n16_k3_meta q4_n16_k3_step q4_n15_k3_with_purity

theorem q4_n16_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 16 3 5 :=
  to_lowerBound q4_n16_k3_with_purity (by decide)
#print axioms q4_n16_k3_f4_linear

/-- F₄-linear existence replay of `q4-n16-k3` by lengthening. -/
def q4_n17_k3_meta : Meta := ⟨17,3,5,1,false⟩
theorem q4_n17_k3_step : checkStep .lengthening (some q4_n16_k3_meta) q4_n17_k3_meta = true := by decide +kernel
theorem q4_n17_k3_with_purity : q4_n17_k3_meta.Holds :=
  step_sound .lengthening q4_n16_k3_meta q4_n17_k3_meta q4_n17_k3_step q4_n16_k3_with_purity

theorem q4_n17_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 17 3 5 :=
  to_lowerBound q4_n17_k3_with_purity (by decide)
#print axioms q4_n17_k3_f4_linear

/-- F₄-linear existence replay of `q4-n17-k3` by lengthening. -/
def q4_n18_k3_meta : Meta := ⟨18,3,5,1,false⟩
theorem q4_n18_k3_step : checkStep .lengthening (some q4_n17_k3_meta) q4_n18_k3_meta = true := by decide +kernel
theorem q4_n18_k3_with_purity : q4_n18_k3_meta.Holds :=
  step_sound .lengthening q4_n17_k3_meta q4_n18_k3_meta q4_n18_k3_step q4_n17_k3_with_purity

theorem q4_n18_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 18 3 5 :=
  to_lowerBound q4_n18_k3_with_purity (by decide)
#print axioms q4_n18_k3_f4_linear

/-- F₄-linear existence replay of `q4-n18-k3` by lengthening. -/
def q4_n19_k3_meta : Meta := ⟨19,3,5,1,false⟩
theorem q4_n19_k3_step : checkStep .lengthening (some q4_n18_k3_meta) q4_n19_k3_meta = true := by decide +kernel
theorem q4_n19_k3_with_purity : q4_n19_k3_meta.Holds :=
  step_sound .lengthening q4_n18_k3_meta q4_n19_k3_meta q4_n19_k3_step q4_n18_k3_with_purity

theorem q4_n19_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 19 3 5 :=
  to_lowerBound q4_n19_k3_with_purity (by decide)
#print axioms q4_n19_k3_f4_linear

/-- F₄-linear existence replay of `q4-n19-k3` by lengthening. -/
def q4_n20_k3_meta : Meta := ⟨20,3,5,1,false⟩
theorem q4_n20_k3_step : checkStep .lengthening (some q4_n19_k3_meta) q4_n20_k3_meta = true := by decide +kernel
theorem q4_n20_k3_with_purity : q4_n20_k3_meta.Holds :=
  step_sound .lengthening q4_n19_k3_meta q4_n20_k3_meta q4_n20_k3_step q4_n19_k3_with_purity

theorem q4_n20_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 20 3 5 :=
  to_lowerBound q4_n20_k3_with_purity (by decide)
#print axioms q4_n20_k3_f4_linear

/-- F₄-linear existence replay of `q4-n20-k3` by lengthening. -/
def q4_n21_k3_meta : Meta := ⟨21,3,5,1,false⟩
theorem q4_n21_k3_step : checkStep .lengthening (some q4_n20_k3_meta) q4_n21_k3_meta = true := by decide +kernel
theorem q4_n21_k3_with_purity : q4_n21_k3_meta.Holds :=
  step_sound .lengthening q4_n20_k3_meta q4_n21_k3_meta q4_n21_k3_step q4_n20_k3_with_purity

theorem q4_n21_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 21 3 5 :=
  to_lowerBound q4_n21_k3_with_purity (by decide)
#print axioms q4_n21_k3_f4_linear

/-- F₄-linear existence replay of `q4-n21-k3` by lengthening. -/
def q4_n22_k3_meta : Meta := ⟨22,3,5,1,false⟩
theorem q4_n22_k3_step : checkStep .lengthening (some q4_n21_k3_meta) q4_n22_k3_meta = true := by decide +kernel
theorem q4_n22_k3_with_purity : q4_n22_k3_meta.Holds :=
  step_sound .lengthening q4_n21_k3_meta q4_n22_k3_meta q4_n22_k3_step q4_n21_k3_with_purity

theorem q4_n22_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 22 3 5 :=
  to_lowerBound q4_n22_k3_with_purity (by decide)
#print axioms q4_n22_k3_f4_linear

/-- F₄-linear existence replay of `q4-n22-k3` by lengthening. -/
def q4_n23_k3_meta : Meta := ⟨23,3,5,1,false⟩
theorem q4_n23_k3_step : checkStep .lengthening (some q4_n22_k3_meta) q4_n23_k3_meta = true := by decide +kernel
theorem q4_n23_k3_with_purity : q4_n23_k3_meta.Holds :=
  step_sound .lengthening q4_n22_k3_meta q4_n23_k3_meta q4_n23_k3_step q4_n22_k3_with_purity

theorem q4_n23_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 23 3 5 :=
  to_lowerBound q4_n23_k3_with_purity (by decide)
#print axioms q4_n23_k3_f4_linear

/-- F₄-linear existence replay of `q4-n23-k3` by lengthening. -/
def q4_n24_k3_meta : Meta := ⟨24,3,5,1,false⟩
theorem q4_n24_k3_step : checkStep .lengthening (some q4_n23_k3_meta) q4_n24_k3_meta = true := by decide +kernel
theorem q4_n24_k3_with_purity : q4_n24_k3_meta.Holds :=
  step_sound .lengthening q4_n23_k3_meta q4_n24_k3_meta q4_n24_k3_step q4_n23_k3_with_purity

theorem q4_n24_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 24 3 5 :=
  to_lowerBound q4_n24_k3_with_purity (by decide)
#print axioms q4_n24_k3_f4_linear

/-- F₄-linear existence replay of `q4-n24-k3` by lengthening. -/
def q4_n25_k3_meta : Meta := ⟨25,3,5,1,false⟩
theorem q4_n25_k3_step : checkStep .lengthening (some q4_n24_k3_meta) q4_n25_k3_meta = true := by decide +kernel
theorem q4_n25_k3_with_purity : q4_n25_k3_meta.Holds :=
  step_sound .lengthening q4_n24_k3_meta q4_n25_k3_meta q4_n25_k3_step q4_n24_k3_with_purity

theorem q4_n25_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 25 3 5 :=
  to_lowerBound q4_n25_k3_with_purity (by decide)
#print axioms q4_n25_k3_f4_linear

/-- F₄-linear existence replay of `q4-n25-k3` by lengthening. -/
def q4_n26_k3_meta : Meta := ⟨26,3,5,1,false⟩
theorem q4_n26_k3_step : checkStep .lengthening (some q4_n25_k3_meta) q4_n26_k3_meta = true := by decide +kernel
theorem q4_n26_k3_with_purity : q4_n26_k3_meta.Holds :=
  step_sound .lengthening q4_n25_k3_meta q4_n26_k3_meta q4_n26_k3_step q4_n25_k3_with_purity

theorem q4_n26_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 26 3 5 :=
  to_lowerBound q4_n26_k3_with_purity (by decide)
#print axioms q4_n26_k3_f4_linear

/-- F₄-linear existence replay of `q4-n26-k3` by lengthening. -/
def q4_n27_k3_meta : Meta := ⟨27,3,5,1,false⟩
theorem q4_n27_k3_step : checkStep .lengthening (some q4_n26_k3_meta) q4_n27_k3_meta = true := by decide +kernel
theorem q4_n27_k3_with_purity : q4_n27_k3_meta.Holds :=
  step_sound .lengthening q4_n26_k3_meta q4_n27_k3_meta q4_n27_k3_step q4_n26_k3_with_purity

theorem q4_n27_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 27 3 5 :=
  to_lowerBound q4_n27_k3_with_purity (by decide)
#print axioms q4_n27_k3_f4_linear

/-- F₄-linear existence replay of `q4-n27-k3` by lengthening. -/
def q4_n28_k3_meta : Meta := ⟨28,3,5,1,false⟩
theorem q4_n28_k3_step : checkStep .lengthening (some q4_n27_k3_meta) q4_n28_k3_meta = true := by decide +kernel
theorem q4_n28_k3_with_purity : q4_n28_k3_meta.Holds :=
  step_sound .lengthening q4_n27_k3_meta q4_n28_k3_meta q4_n28_k3_step q4_n27_k3_with_purity

theorem q4_n28_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 28 3 5 :=
  to_lowerBound q4_n28_k3_with_purity (by decide)
#print axioms q4_n28_k3_f4_linear

/-- F₄-linear existence replay of `q4-n28-k3` by lengthening. -/
def q4_n29_k3_meta : Meta := ⟨29,3,5,1,false⟩
theorem q4_n29_k3_step : checkStep .lengthening (some q4_n28_k3_meta) q4_n29_k3_meta = true := by decide +kernel
theorem q4_n29_k3_with_purity : q4_n29_k3_meta.Holds :=
  step_sound .lengthening q4_n28_k3_meta q4_n29_k3_meta q4_n29_k3_step q4_n28_k3_with_purity

theorem q4_n29_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 29 3 5 :=
  to_lowerBound q4_n29_k3_with_purity (by decide)
#print axioms q4_n29_k3_f4_linear

/-- F₄-linear existence replay of `q4-n29-k3` by lengthening. -/
def q4_n30_k3_meta : Meta := ⟨30,3,5,1,false⟩
theorem q4_n30_k3_step : checkStep .lengthening (some q4_n29_k3_meta) q4_n30_k3_meta = true := by decide +kernel
theorem q4_n30_k3_with_purity : q4_n30_k3_meta.Holds :=
  step_sound .lengthening q4_n29_k3_meta q4_n30_k3_meta q4_n30_k3_step q4_n29_k3_with_purity

theorem q4_n30_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 30 3 5 :=
  to_lowerBound q4_n30_k3_with_purity (by decide)
#print axioms q4_n30_k3_f4_linear

/-- F₄-linear existence replay of `q4-n9-k1` by puncturing. -/
def q4_n8_k1_meta : Meta := ⟨8,1,4,4,false⟩
theorem q4_n8_k1_step : checkStep .puncturing (some q4_n9_k1_meta) q4_n8_k1_meta = true := by decide +kernel
theorem q4_n8_k1_with_purity : q4_n8_k1_meta.Holds :=
  step_sound .puncturing q4_n9_k1_meta q4_n8_k1_meta q4_n8_k1_step q4_n9_k1_with_purity

theorem q4_n8_k1_f4_linear : CertBounds.F4Linear.LinearLowerBound 8 1 4 :=
  to_lowerBound q4_n8_k1_with_purity (by decide)
#print axioms q4_n8_k1_f4_linear

/-- F₄-linear existence replay of `q4-n8-k1` by puncturing. -/
def q4_n7_k1_meta : Meta := ⟨7,1,3,3,false⟩
theorem q4_n7_k1_step : checkStep .puncturing (some q4_n8_k1_meta) q4_n7_k1_meta = true := by decide +kernel
theorem q4_n7_k1_with_purity : q4_n7_k1_meta.Holds :=
  step_sound .puncturing q4_n8_k1_meta q4_n7_k1_meta q4_n7_k1_step q4_n8_k1_with_purity

theorem q4_n7_k1_f4_linear : CertBounds.F4Linear.LinearLowerBound 7 1 3 :=
  to_lowerBound q4_n7_k1_with_purity (by decide)
#print axioms q4_n7_k1_f4_linear

/-- F₄-linear existence replay of `q4-n7-k1` by puncturing. -/
def q4_n6_k1_meta : Meta := ⟨6,1,2,2,false⟩
theorem q4_n6_k1_step : checkStep .puncturing (some q4_n7_k1_meta) q4_n6_k1_meta = true := by decide +kernel
theorem q4_n6_k1_with_purity : q4_n6_k1_meta.Holds :=
  step_sound .puncturing q4_n7_k1_meta q4_n6_k1_meta q4_n6_k1_step q4_n7_k1_with_purity

theorem q4_n6_k1_f4_linear : CertBounds.F4Linear.LinearLowerBound 6 1 2 :=
  to_lowerBound q4_n6_k1_with_purity (by decide)
#print axioms q4_n6_k1_f4_linear

/-- F₄-linear existence replay of `q4-n6-k1` by subcode. -/
def q4_n6_k0_meta : Meta := ⟨6,0,2,2,true⟩
theorem q4_n6_k0_step : checkStep .subcode (some q4_n6_k1_meta) q4_n6_k0_meta = true := by decide +kernel
theorem q4_n6_k0_with_purity : q4_n6_k0_meta.Holds :=
  step_sound .subcode q4_n6_k1_meta q4_n6_k0_meta q4_n6_k0_step q4_n6_k1_with_purity

theorem q4_n6_k0_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 6 0 2 :=
  to_pureLowerBound_zero q4_n6_k0_with_purity
#print axioms q4_n6_k0_f4_linear

/-- F₄-linear existence replay of `q4-n7-k1` by subcode. -/
def q4_n7_k0_meta : Meta := ⟨7,0,3,3,true⟩
theorem q4_n7_k0_step : checkStep .subcode (some q4_n7_k1_meta) q4_n7_k0_meta = true := by decide +kernel
theorem q4_n7_k0_with_purity : q4_n7_k0_meta.Holds :=
  step_sound .subcode q4_n7_k1_meta q4_n7_k0_meta q4_n7_k0_step q4_n7_k1_with_purity

theorem q4_n7_k0_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 7 0 3 :=
  to_pureLowerBound_zero q4_n7_k0_with_purity
#print axioms q4_n7_k0_f4_linear

/-- F₄-linear existence replay of `q4-n8-k1` by subcode. -/
def q4_n8_k0_meta : Meta := ⟨8,0,4,4,true⟩
theorem q4_n8_k0_step : checkStep .subcode (some q4_n8_k1_meta) q4_n8_k0_meta = true := by decide +kernel
theorem q4_n8_k0_with_purity : q4_n8_k0_meta.Holds :=
  step_sound .subcode q4_n8_k1_meta q4_n8_k0_meta q4_n8_k0_step q4_n8_k1_with_purity

theorem q4_n8_k0_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 8 0 4 :=
  to_pureLowerBound_zero q4_n8_k0_with_purity
#print axioms q4_n8_k0_f4_linear

/-- F₄-linear existence replay of `q4-n9-k1` by subcode. -/
def q4_n9_k0_meta : Meta := ⟨9,0,5,5,true⟩
theorem q4_n9_k0_step : checkStep .subcode (some q4_n9_k1_meta) q4_n9_k0_meta = true := by decide +kernel
theorem q4_n9_k0_with_purity : q4_n9_k0_meta.Holds :=
  step_sound .subcode q4_n9_k1_meta q4_n9_k0_meta q4_n9_k0_step q4_n9_k1_with_purity

theorem q4_n9_k0_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 9 0 5 :=
  to_pureLowerBound_zero q4_n9_k0_with_purity
#print axioms q4_n9_k0_f4_linear

/-- F₄-linear existence replay of `q4-n9-k1` by lengthening. -/
def q4_n10_k1_meta : Meta := ⟨10,1,5,1,false⟩
theorem q4_n10_k1_step : checkStep .lengthening (some q4_n9_k1_meta) q4_n10_k1_meta = true := by decide +kernel
theorem q4_n10_k1_with_purity : q4_n10_k1_meta.Holds :=
  step_sound .lengthening q4_n9_k1_meta q4_n10_k1_meta q4_n10_k1_step q4_n9_k1_with_purity

theorem q4_n10_k1_f4_linear : CertBounds.F4Linear.LinearLowerBound 10 1 5 :=
  to_lowerBound q4_n10_k1_with_purity (by decide)
#print axioms q4_n10_k1_f4_linear

/-- F₄-linear existence replay of `q4-n11-k2` by subcode. -/
def q4_n11_k1_meta : Meta := ⟨11,1,5,5,false⟩
theorem q4_n11_k1_step : checkStep .subcode (some q4_n11_k2_meta) q4_n11_k1_meta = true := by decide +kernel
theorem q4_n11_k1_with_purity : q4_n11_k1_meta.Holds :=
  step_sound .subcode q4_n11_k2_meta q4_n11_k1_meta q4_n11_k1_step q4_n11_k2_with_purity

theorem q4_n11_k1_f4_linear : CertBounds.F4Linear.LinearLowerBound 11 1 5 :=
  to_lowerBound q4_n11_k1_with_purity (by decide)
#print axioms q4_n11_k1_f4_linear

/-- F₄-linear existence replay of `q4-n11-k1` by subcode. -/
def q4_n11_k0_meta : Meta := ⟨11,0,5,5,true⟩
theorem q4_n11_k0_step : checkStep .subcode (some q4_n11_k1_meta) q4_n11_k0_meta = true := by decide +kernel
theorem q4_n11_k0_with_purity : q4_n11_k0_meta.Holds :=
  step_sound .subcode q4_n11_k1_meta q4_n11_k0_meta q4_n11_k0_step q4_n11_k1_with_purity

theorem q4_n11_k0_f4_linear : CertBounds.F4Linear.LinearPureLowerBound 11 0 5 :=
  to_pureLowerBound_zero q4_n11_k0_with_purity
#print axioms q4_n11_k0_f4_linear

/-- F₄-linear existence replay of `q4-n11-k1` by lengthening. -/
def q4_n12_k1_meta : Meta := ⟨12,1,5,1,false⟩
theorem q4_n12_k1_step : checkStep .lengthening (some q4_n11_k1_meta) q4_n12_k1_meta = true := by decide +kernel
theorem q4_n12_k1_with_purity : q4_n12_k1_meta.Holds :=
  step_sound .lengthening q4_n11_k1_meta q4_n12_k1_meta q4_n12_k1_step q4_n11_k1_with_purity

theorem q4_n12_k1_f4_linear : CertBounds.F4Linear.LinearLowerBound 12 1 5 :=
  to_lowerBound q4_n12_k1_with_purity (by decide)
#print axioms q4_n12_k1_f4_linear

/-- F₄-linear existence replay of `q4-n11-k2` by puncturing. -/
def q4_n10_k2_meta : Meta := ⟨10,2,4,4,false⟩
theorem q4_n10_k2_step : checkStep .puncturing (some q4_n11_k2_meta) q4_n10_k2_meta = true := by decide +kernel
theorem q4_n10_k2_with_purity : q4_n10_k2_meta.Holds :=
  step_sound .puncturing q4_n11_k2_meta q4_n10_k2_meta q4_n10_k2_step q4_n11_k2_with_purity

theorem q4_n10_k2_f4_linear : CertBounds.F4Linear.LinearLowerBound 10 2 4 :=
  to_lowerBound q4_n10_k2_with_purity (by decide)
#print axioms q4_n10_k2_f4_linear

/-- F₄-linear existence replay of `q4-n10-k3` by puncturing. -/
def q4_n9_k3_meta : Meta := ⟨9,3,3,3,false⟩
theorem q4_n9_k3_step : checkStep .puncturing (some q4_n10_k3_meta) q4_n9_k3_meta = true := by decide +kernel
theorem q4_n9_k3_with_purity : q4_n9_k3_meta.Holds :=
  step_sound .puncturing q4_n10_k3_meta q4_n9_k3_meta q4_n9_k3_step q4_n10_k3_with_purity

theorem q4_n9_k3_f4_linear : CertBounds.F4Linear.LinearLowerBound 9 3 3 :=
  to_lowerBound q4_n9_k3_with_purity (by decide)
#print axioms q4_n9_k3_f4_linear

end CertBounds.LinearReplay
