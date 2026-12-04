/- SPDX-License-Identifier: MIT -/
import CertBounds.Symplectic
import CertBounds.Pure
import CertBounds.HermitianWitness

namespace CertBounds.F4Linear
open Spec

def mulOmega2 (a : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 :=
  fun j => if j = 0 then a 1 else a 0 + a 1

def localOmega (u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) :=
  (mulOmega2 u.1, mulOmega2 u.2)

def omegaScale {n : ℕ} (v : Pauli 2 2 n) : Pauli 2 2 n := fun i => localOmega (v i)

def OmegaClosed {n : ℕ} (S : Submodule (ZMod 2) (Pauli 2 2 n)) : Prop :=
  ∀ v ∈ S, omegaScale v ∈ S

theorem localOmega_add : ∀ u v : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
    localOmega (u + v) = localOmega u + localOmega v := by decide

theorem localOmega_sq_add : ∀ u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
    localOmega (localOmega u) + localOmega u + u = 0 := by decide

theorem localOmega_adjoint : ∀ u v : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
    (∑ j, ((localOmega u).1 j * v.2 j - (localOmega u).2 j * v.1 j)) =
    (∑ j, (u.1 j * (localOmega v).2 j - u.2 j * (localOmega v).1 j)) := by decide

theorem local_symp_omega : ∀ u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
    (∑ j, (u.1 j * (localOmega u).2 j - u.2 j * (localOmega u).1 j)) = 0 := by decide

theorem localOmega_smul : ∀ (a : ZMod 2) (u : FiniteFields.Local),
    localOmega (a • u) = a • localOmega u := by decide

theorem localOmega_sq : ∀ u : FiniteFields.Local,
    localOmega (localOmega u) = localOmega u + u := by decide

theorem localOmega_fixed : ∀ u : FiniteFields.Local, localOmega u = u ↔ u = 0 := by decide

theorem local_add_self : ∀ u : FiniteFields.Local, u + u = 0 := by decide

/-- Multiplication by the polynomial generator of F₄, on both Pauli parts. -/
def omegaLinear {n : ℕ} : Pauli 2 2 n →ₗ[ZMod 2] Pauli 2 2 n where
  toFun := omegaScale
  map_add' u v := funext fun i => localOmega_add (u i) (v i)
  map_smul' a u := funext fun i => localOmega_smul a (u i)

@[simp] theorem omegaLinear_apply {n : ℕ} (v : Pauli 2 2 n) : omegaLinear v = omegaScale v := rfl

@[simp] theorem omega_zero {n : ℕ} : omegaScale (0 : Pauli 2 2 n) = 0 :=
  omegaLinear.map_zero

theorem omega_add {n : ℕ} (u v : Pauli 2 2 n) :
    omegaScale (u + v) = omegaScale u + omegaScale v := omegaLinear.map_add u v

theorem omega_smul {n : ℕ} (a : ZMod 2) (v : Pauli 2 2 n) :
    omegaScale (a • v) = a • omegaScale v := omegaLinear.map_smul a v

theorem omega_sq_add {n : ℕ} (v : Pauli 2 2 n) :
    omegaScale (omegaScale v) + omegaScale v + v = 0 :=
  funext fun i => localOmega_sq_add (v i)

theorem omega_sq {n : ℕ} (v : Pauli 2 2 n) :
    omegaScale (omegaScale v) = omegaScale v + v :=
  funext fun i => localOmega_sq (v i)

theorem vector_add_self {n : ℕ} (v : Pauli 2 2 n) : v + v = 0 :=
  funext fun i => local_add_self (v i)

theorem omega_adjoint {n : ℕ} (u v : Pauli 2 2 n) :
    symp (omegaScale u) v = symp u (omegaScale v) := by
  exact Finset.sum_congr rfl fun i _ => localOmega_adjoint (u i) (v i)

theorem symp_omega {n : ℕ} (v : Pauli 2 2 n) : symp v (omegaScale v) = 0 := by
  unfold symp
  simp only [omegaScale, local_symp_omega, Finset.sum_const_zero]

theorem omega_fixed_iff {n : ℕ} (v : Pauli 2 2 n) : omegaScale v = v ↔ v = 0 := by
  constructor
  · intro h
    exact funext fun i => (localOmega_fixed (v i)).mp (congrFun h i)
  · rintro rfl
    exact omega_zero

theorem omegaClosed_normalizer {n : ℕ} {S : Submodule (ZMod 2) (Pauli 2 2 n)}
    (hS : OmegaClosed S) : OmegaClosed (normalizer S) := by
  intro v hv w hw
  change symp w (omegaScale v) = 0
  rw [← omega_adjoint]
  exact hv _ (hS w hw)

theorem omegaClosed_span {n : ℕ} (s : Set (Pauli 2 2 n))
    (h : ∀ v ∈ s, omegaScale v ∈ Submodule.span (ZMod 2) s) :
    OmegaClosed (Submodule.span (ZMod 2) s) := by
  change Submodule.span (ZMod 2) s ≤ (Submodule.span (ZMod 2) s).comap omegaLinear
  exact Submodule.span_le.mpr h

/-- F₄-linear existence, with the pinned additive distance convention. -/
def LinearLowerBound (n k d : ℕ) : Prop :=
  ∃ C : AdditiveStabilizerCode 2 2 n k, OmegaClosed C.S ∧ DistAtLeast C.S d

/-- F₄-linear existence with distance on every nonzero normalizer vector. -/
def LinearPureLowerBound (n k d : ℕ) : Prop :=
  ∃ C : AdditiveStabilizerCode 2 2 n k,
    OmegaClosed C.S ∧ Pure.NormalizerPureDistAtLeast C.S d

theorem LinearLowerBound.to_additive {n k d : ℕ} (h : LinearLowerBound n k d) :
    LowerBound 2 2 n k d := by
  obtain ⟨C,_,hd⟩ := h
  exact ⟨C,hd⟩

theorem LinearPureLowerBound.to_additive {n k d : ℕ} (h : LinearPureLowerBound n k d) :
    Pure.PureLowerBound 2 2 n k d := by
  obtain ⟨C,_,hd⟩ := h
  exact ⟨C,hd⟩

open FiniteFields HermitianWitness

/-- A stabilizer obtained from a Hermitian self-orthogonal F₁₆-linear space. -/
def HermitianFamily {n : ℕ} (S : Submodule (ZMod 2) (Pauli 2 2 n)) : Prop :=
  ∃ C : Submodule F16 (Fin n → F16),
    (∀ u ∈ C, ∀ v ∈ C, hermitian u v = 0) ∧
    (S : Set (Pauli 2 2 n)) = psiVecLinear n '' (C : Set (Fin n → F16))

theorem psi_omega : ∀ a : F16, psi (f4Embed 2 * a) = localOmega (psi a) := by decide

theorem psiVec_omega {n : ℕ} (v : Fin n → F16) :
    psiVec (f4Embed 2 • v) = omegaScale (psiVec v) :=
  funext fun i => psi_omega (v i)

theorem HermitianFamily.omegaClosed {n : ℕ} {S : Submodule (ZMod 2) (Pauli 2 2 n)}
    (h : HermitianFamily S) : OmegaClosed S := by
  obtain ⟨C,_,he⟩ := h
  intro v hv
  change v ∈ (S : Set _) at hv
  change omegaScale v ∈ (S : Set _)
  rw [he] at hv ⊢
  obtain ⟨u,hu,rfl⟩ := hv
  exact ⟨f4Embed 2 • u, C.smul_mem _ hu, psiVec_omega u⟩

end CertBounds.F4Linear
