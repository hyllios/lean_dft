/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicEnergy

/-!
# Removing one electron in the fermionic quadratic form

## Main results

* `form_ge_split_fermionic` uses the ground energy in the residual antisymmetric sector.
  The localizing function may distinguish the escaping electron.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger.Kato
open SpaceDHilbertSpace MeasureTheory SchwartzMap

namespace QM.Schrodinger.HVZ

variable {N n K : ℕ}

/-- On the Schwartz core, exchange symmetry in Hilbert space holds pointwise. -/
theorem schwartzIncl_mem_fermionic_iff (f : 𝓢(Space (N * 3), ℂ)) :
    schwartzIncl volume f ∈ fermionicSector N ↔
      ∀ (p : Equiv.Perm (Fin N)) x, f (electronPerm p x) = ((p.sign : ℤ) : ℂ) • f x := by
  have hinj : Function.Injective (schwartzIncl (d := N * 3) volume) := injective_toLp 2 volume
  constructor
  · intro h p x
    have he := h p
    rw [exchange_schwartzIncl, ← map_smul] at he
    exact congrArg (fun g : 𝓢(Space (N * 3), ℂ) ↦ g x) (hinj he)
  · intro h p
    rw [exchange_schwartzIncl, ← map_smul]
    exact congrArg (schwartzIncl volume) (SchwartzMap.ext (h p))

/-- Extend a permutation of residual electrons by fixing the distinguished label. -/
noncomputable def residualPerm (i : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :=
  p.viaFintypeEmbedding i.succAboveEmb

@[simp] theorem residualPerm_sign (i : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    (residualPerm i p).sign = p.sign := by
  exact Equiv.Perm.viaFintypeEmbedding_sign _ _

@[simp] theorem residualPerm_self (i : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    residualPerm i p i = i := p.viaFintypeEmbedding_apply_notMem_range _ (by
      rintro ⟨j, hj⟩
      exact (i.succAbove_ne j) hj)

@[simp] theorem residualPerm_succAbove (i : Fin (n + 1)) (p : Equiv.Perm (Fin n)) (j : Fin n) :
    residualPerm i p (i.succAbove j) = i.succAbove (p j) := p.viaFintypeEmbedding_apply_image _ _

theorem electronPerm_splitPos (i : Fin (n + 1)) (p : Equiv.Perm (Fin n)) (r : R3)
    (z : Space (n * 3)) :
    electronPerm (residualPerm i p) (splitPos i r z) = splitPos i r (electronPerm p z) := by
  apply pos_injective
  exact i.succAboveCases (by simp) fun j ↦ by simp

/-- The residual fermionic energy bounds each fibre when all other electrons are antisymmetric. -/
theorem form_ge_split_fermionic (R : Fin K → R3) (Z : Fin K → ℝ)
    (i : Fin (n + 1)) (f : 𝓢(Space ((n + 1) * 3), ℂ))
    (hf : ∀ (p : Equiv.Perm (Fin n)) x,
      f (electronPerm (residualPerm i p) x) = ((p.sign : ℤ) : ℂ) • f x) :
    fermionicEnergy R Z n * (∫ x, ‖f x‖ ^ 2) + ∫ x, nucOf R Z i x * ‖f x‖ ^ 2 ≤
      kinForm f + potForm (molecule (n + 1) R Z).potential f := by
  apply form_ge_split_of_fib R Z i f
  intro r
  apply form_ge_fermionicEnergy R Z
  apply (schwartzIncl_mem_fermionic_iff _).mpr
  intro p z
  simpa only [electronPerm_splitPos, fib_apply] using hf p (splitPos i r z)

end QM.Schrodinger.HVZ
