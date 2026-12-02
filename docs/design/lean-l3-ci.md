# Lean 4 CI job (QeccFarkas)

A separate GitHub Actions job builds the vendored Lean 4 development
under `lean/` and checks `#print axioms` on every theorem listed in
`QeccFarkas/Audit.lean`.

- Toolchain: the pin in `lean/lean-toolchain` (`leanprover/lean4:v4.29.0`).
- Installed in CI with `elan`. The development has no Mathlib
  dependency, so the job does not run `lake exe cache get`.
- `actions/cache` stores `~/.elan` and `lean/.lake`.
- Allowed axioms are exactly the v1.2 set: `propext`, `Classical.choice`,
  and `Quot.sound`. A theorem that depends on any other axiom fails the job.
- Source: `https://github.com/Brsanch/qutrit-stabilizer-ame` at
  `a780e7c8c15fddf3abe7a888b2174dc6af1314f5`, recorded in `lean/NOTICE`.

## What this does not promote

The 29 kernel-checked Farkas duals prove linear-programming infeasibility
for listed subcases used in the analysis of [[11, 2, 5]]_3. They do not
prove nonexistence of an entire cell, and they do not include a Hilbert
space / MacWilliams / Rains bridge from those duals to `d_upper = 4`.
CertBounds therefore does not mark `q3-n11-k2` (or any other cell) as
L3 on the strength of this job.

`QuantumBounds.singleton_bound` is cited in the v1.2 example records
but is not formalized in this development. No cell is given an L3
closed-form Singleton upper bound.
