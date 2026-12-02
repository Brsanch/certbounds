# Lean 4 sources for CertBounds

Two libraries share this Lake project (`leanprover/lean4:v4.29.0`):

- `CertBounds/` — original CertBounds L3 library on Mathlib `v4.29.0`: the
  trusted spec (`Spec.lean`), the quantum Singleton bound for additive
  stabilizer codes (`Singleton.lean`), generated per-cell corollaries
  (`Cells.lean`), and the L3 declaration comparator (`Comparator.lean`). See
  `../docs/design/lean-l3-ci.md`.
- `QeccFarkas/` — the vendored Farkas-dual development described below.

```bash
lake exe cache get
lake build
python3 ../scripts/lean_l3_comparator.py --check-cells --report ../scratch/l3-report.json --mutants
```

## QeccFarkas: Lean 4 kernel-decide certification of the 29 exact integer Farkas duals

QeccFarkas itself imports no Mathlib modules (pure Lean 4 core), **zero `native_decide`**, and **zero `sorry`**. Vendored read-only from `https://github.com/Brsanch/qutrit-stabilizer-ame` (commit `a780e7c8c15fddf3abe7a888b2174dc6af1314f5`; see `NOTICE`).

## What is proved

- `QeccFarkas/Core.lean` proves `QeccFarkas.farkas_infeasible` (rational LP infeasibility for any `q > 0`, `x : Nat → Int` with `x j ≥ 0`) and `QeccFarkas.farkas_infeasible_int` (`q = 1`).
- `QeccFarkas/Cert00_*.lean` through `QeccFarkas/Cert28_*.lean` state the active integer constraints (cleared by `D_act`) and dual multipliers `(yEq, yUb)` for all 29 subcase LPs used in the analysis of `[[11, 2, 5]]_3`, proving `cert_ok` by pure kernel `decide` and `infeasible` / `infeasible_int` by `farkas_infeasible`.
- `QeccFarkas/Krawtchouk.lean` formalizes the qutrit MacWilliams Krawtchouk and Rains shadow polynomial matrices directly in Lean 4 core and proves `slr_10_2_5_infeasible` and `slr_11_2_5_u_ge7_infeasible` without trusting external LP matrix generation.
- `QeccFarkas/HRx.lean` and `QeccFarkas/HRxSoundU1.lean`..`HRxSoundU4.lean` formalize the cyclotomic `Z[ω_3]` `S_0`-enhanced `H × R_X(u)` systems (`hsys_u1`..`hsys_u4` for `u ∈ {1, 2, 3, 4}`) and prove end-to-end constraint soundness and infeasibility (`hrx_02_...` through `hrx_28_...`) for all 27 `H × R_X(u)` subcases.
- `QeccFarkas/Audit.lean` runs `#print axioms` across all 64 core, certificate, Krawtchouk, `HRx`, and `HRxSoundU1..U4` declarations.

## Build & verify

From this `lean/` directory (standard CI / developer environment):

```bash
lake build
lake env lean QeccFarkas/Audit.lean | python3 ../scripts/check_lean_axioms.py --audit-file QeccFarkas/Audit.lean
```
