/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.CanonicalState
import DFT.Continuum.Torus.Thermal.SpectralComparison

/-!
# Canonical free-energy minimum

## Main results

* `RingSpectrum.helmholtz_minimum` proves that the physical Gibbs state attains the
  global Helmholtz minimum over arbitrary orthonormal finite-kinetic ensembles.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal.RingSpectrum

open Set Real ForMathlib DFT.Continuum.Torus.GroundState
open scoped InnerProductSpace

variable {n : ℕ} {W : RingInteraction n} {v : RingDual} (s : RingSpectrum W v)

private theorem orthonormal_formVector {ι : Type*} (u : ι → UnitFermion n)
    (hu : Orthonormal ℂ (physicalState ∘ u)) : Orthonormal ℂ (formVector ∘ u) := by
  classical
  exact orthonormal_iff_ite.mpr (fun i j => orthonormal_iff_ite.mp hu i j)

theorem peierls_sum {β : ℝ} (hβ : 0 < β) (m : ℕ) (u : Fin m → UnitFermion n)
    (hu : Orthonormal ℂ (physicalState ∘ u)) :
    ∑ i, exp (-β * (internalEnergy W (u i) + v (stateDensity (u i)))) ≤ s.partition β := by
  apply (Finset.sum_le_sum (fun i _ => s.peierls hβ (u i))).trans
  let g j := exp (-β * s.E j)
  let f (i : Fin m) (j : s.Index) := g j * ‖inner ℂ (formVector (u i)) (s.basis j)‖^2
  have H i : HasSum (f i) (inner ℂ (formVector (u i)) (s.heatOperator β (formVector (u i)))).re :=
    s.basis.traceSeries_diagonal (s.heat_sum hβ) _
  apply hasSum_le _ (hasSum_sum (s := Finset.univ) (fun i _ => H i)) (s.heat_sum hβ).hasSum
  intro j
  change ∑ i, (g j * _) ≤ g j
  rw [← Finset.mul_sum]
  apply mul_le_of_le_one_right (exp_nonneg _)
  have he := (orthonormal_formVector u hu).sum_inner_products_le (x := s.basis j) (s := Finset.univ)
  simpa only [s.basis.orthonormal.1, one_pow, Function.comp_apply] using he

theorem variationalFreeEnergy_eq {β : ℝ} (hβ : 0 < β) :
    variationalFreeEnergy W β v = -log (s.partition β) / β := by
  apply le_antisymm
  · rw [← s.gibbs_helmholtz hβ]
    exact ciInf_le (ensemble_free_energy_bdd W v hβ) _
  · have H : exp (-β * variationalFreeEnergy W β v) ≤ s.partition β :=
      (variational_partition_isLUB W v hβ).2 (by
      rintro _ ⟨m,u,hu,rfl⟩
      exact s.peierls_sum hβ m u hu)
    have h := (le_log_iff_exp_le (s.partition_pos hβ)).mpr H
    exact (div_le_iff₀ hβ).mpr (by linarith)

theorem helmholtz_minimum {β : ℝ} (hβ : 0 < β) :
    IsLeast (range fun Γ : FormEnsemble n => ensembleFreeEnergy W β Γ + v Γ.density)
      (-log (s.partition β) / β) := by
  refine ⟨⟨s.gibbs_ensemble hβ, s.gibbs_helmholtz hβ⟩, ?_⟩
  rintro _ ⟨Γ,rfl⟩
  rw [← s.variationalFreeEnergy_eq hβ]
  exact ciInf_le (ensemble_free_energy_bdd W v hβ) Γ

end DFT.Continuum.Torus.Thermal.RingSpectrum
