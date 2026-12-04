/-
SPDX-License-Identifier: MIT

Pure-distance quantum Singleton bound for additive stabilizer states
(`k = 0`): `2 (d - 1) ≤ n`, i.e. `d ≤ n / 2 + 1`.

This file does not modify the pinned trusted specification
`CertBounds.Spec`. It adds its own pure-distance definitions, which model the
CertBounds `k = 0` convention: the pure distance of a stabilizer state is the
minimum qudit weight of a non-identity stabilizer element.

Proof sketch. Let `d = u + 1`, and let `A` be a set of `u` qudits (if
`u > n` then `S` itself is nonzero with every element of weight `≤ n < d`).
Restriction of `S` to the coordinates in `Aᶜ` has kernel `S ∩ V_A`. Every
element of that kernel is supported on `A`, so it has weight `≤ u < d` and
must be zero by the pure-distance hypothesis. Hence restriction is injective
on `S`, giving `dim S = m n ≤ 2 m |Aᶜ| = 2 m (n - u)`, i.e. `u ≤ n - u`.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import CertBounds.Symplectic

namespace CertBounds.Pure

open Spec Module

/-- Pure distance at least `d`: every non-identity element of `S` has qudit weight `≥ d`. -/
def PureDistAtLeast {p m n : ℕ} (S : Submodule (ZMod p) (Pauli p m n)) (d : ℕ) : Prop :=
  ∀ v ∈ S, v ≠ 0 → d ≤ wt v

/-- Pure upper bound `d ≤ u` for `[[n, 0]]`: no additive stabilizer state on `n` qudits
has pure distance `≥ u + 1`. -/
def PureUpperBound (p m n u : ℕ) : Prop :=
  ∀ C : AdditiveStabilizerCode p m n 0, ¬ PureDistAtLeast C.S (u + 1)

/-- Pure distance at least `d` for `k ≥ 1`: every nonzero element of the symplectic
complement `N(S)` (stabilizer elements included) has qudit weight `≥ d`. This is the
CertBounds `distance_mode: pure` convention for `k ≥ 1`. -/
def NormalizerPureDistAtLeast {p m n : ℕ} (S : Submodule (ZMod p) (Pauli p m n)) (d : ℕ) : Prop :=
  ∀ v : Pauli p m n, (∀ w ∈ S, symp w v = 0) → v ≠ 0 → d ≤ wt v

/-- Lower bound `d ≥ d₀` with pure distance: some additive stabilizer `[[n, k]]_(p^m)` code
has every nonzero normalizer element of weight `≥ d₀`. -/
def PureLowerBound (p m n k d₀ : ℕ) : Prop :=
  ∃ C : AdditiveStabilizerCode p m n k, NormalizerPureDistAtLeast C.S d₀

/-- A pure lower bound is in particular a degenerate lower bound (`Spec.DistAtLeast`). -/
theorem lowerBound_of_pureLowerBound {p m n k d₀ : ℕ} (h : PureLowerBound p m n k d₀) :
    LowerBound p m n k d₀ := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun v hv hnot => hC v hv (fun hz => hnot (hz ▸ C.S.zero_mem))⟩

variable {p m n : ℕ} [Fact p.Prime]

/-- At encoded dimension zero the stabilizer is its own normalizer. -/
theorem normalizer_eq_self_of_k_eq_zero (C : AdditiveStabilizerCode p m n 0) :
    normalizer C.S = C.S := by
  apply (Submodule.eq_of_le_of_finrank_le (le_normalizer C) ?_).symm
  rw [finrank_normalizer, C.rank, Nat.sub_zero]
  have he : 2 * m * n = m*n + m*n := by ring
  rw [he, Nat.add_sub_cancel_left]

/-- The pure zero-dimensional lower bound measures nonzero stabilizer vectors,
rather than the empty set of logical operators. -/
theorem pureLowerBound_k0_iff {d : ℕ} :
    PureLowerBound p m n 0 d ↔
      ∃ C : AdditiveStabilizerCode p m n 0, PureDistAtLeast C.S d := by
  constructor
  · rintro ⟨C, h⟩
    exact ⟨C, fun v hv hn => h v (le_normalizer C hv) hn⟩
  · rintro ⟨C, h⟩
    refine ⟨C, fun v hv hn => h v ?_ hn⟩
    exact normalizer_eq_self_of_k_eq_zero C ▸ hv

/-- Restriction of operators to the qudits in `X`. -/
def restrict (X : Finset (Fin n)) :
    Pauli p m n →ₗ[ZMod p] (X → (Fin m → ZMod p) × (Fin m → ZMod p)) where
  toFun v i := v i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finrank_restrict_codomain (X : Finset (Fin n)) :
    finrank (ZMod p) (X → (Fin m → ZMod p) × (Fin m → ZMod p)) = 2 * m * X.card := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
  ring

/-- **Pure-distance quantum Singleton bound** for additive stabilizer states on `n ≥ 1` qudits. -/
theorem pure_quantum_singleton {d : ℕ} (hm : 0 < m) (hn : 0 < n)
    (C : AdditiveStabilizerCode p m n 0) (hd : PureDistAtLeast C.S d) : 2 * (d - 1) ≤ n := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨u, rfl⟩ : ∃ u, d = u + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hcon ⊢
  set S := C.S
  have hrank : finrank (ZMod p) S = m * (n - 0) := C.rank
  have hun : u ≤ n := by
    by_contra h
    push Not at h
    -- `u > n`: `S` is nonzero (dimension `m n ≥ 1`) but every element has weight `≤ n < d`.
    have hpos : 0 < finrank (ZMod p) S := by
      rw [hrank, Nat.sub_zero]; exact Nat.mul_pos hm hn
    have hne : S ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hpos; exact lt_irrefl _ hpos
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h1 := hd v hv hv0
    have h2 : wt v ≤ n := by
      unfold wt
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  -- Restrict to a set `A` of `u` qudits; its complement has `n - u < u < d` qudits.
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := u) (by simp; omega)
  -- Restrict to the complement `Aᶜ` (`n - u` qudits).
  let ρ : S →ₗ[ZMod p] ({i // i ∈ Aᶜ} → (Fin m → ZMod p) × (Fin m → ZMod p)) :=
    (restrict (p := p) (m := m) Aᶜ).comp S.subtype
  have hker : LinearMap.ker ρ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ hρ
    have hsupp : v ∈ loc p m A := by
      intro i hi
      have hi' : i ∈ Aᶜ := Finset.mem_compl.mpr hi
      have := congr_fun hρ ⟨i, hi'⟩
      simpa [ρ, restrict] using this
    have hwt : wt v ≤ A.card := wt_le_card hsupp
    by_cases hz : v = 0
    · exact Subtype.ext hz
    · have := hd v hv hz
      omega
  have hinj : Function.Injective ρ := LinearMap.ker_eq_bot.mp hker
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_restrict_codomain] at h1
  change finrank (ZMod p) S ≤ _ at h1
  rw [hrank, Nat.sub_zero, Finset.card_compl, Fintype.card_fin, hA] at h1
  have h2 : m * n ≤ m * (2 * (n - u)) := by
    calc m * n ≤ 2 * m * (n - u) := h1
      _ = m * (2 * (n - u)) := by ring
  have h3 : n ≤ 2 * (n - u) := Nat.le_of_mul_le_mul_left h2 hm
  omega

/-- Cell-level corollary: for `n ≥ 1` the pure Singleton ceiling `n / 2 + 1` is a `PureUpperBound`. -/
theorem pure_singleton_upperBound (hm : 0 < m) (hn : 0 < n) :
    PureUpperBound p m n (n / 2 + 1) := by
  intro C hd
  have h := pure_quantum_singleton hm hn C hd
  omega

end CertBounds.Pure
