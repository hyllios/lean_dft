/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.GibbsTrace

/-!
# Canonical Gibbs state of interacting ring fermions

## Main results

* `RingSpectrum.gibbs_trace` gives unit trace in every Hilbert basis.
* `RingSpectrum.gibbs_injective` gives faithfulness.
* `RingSpectrum.gibbs_ensemble` supplies spectral data with finite mean kinetic energy.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal.RingSpectrum

open Real DFT.Continuum.Torus.GroundState

variable {n : ℕ} {W : RingInteraction n} {v : RingDual} (s : RingSpectrum W v)

def probability (β : ℝ) (i : s.Index) := exp (-β * s.E i) / s.partition β

theorem probability_pos {β : ℝ} (hβ : 0 < β) (i) : 0 < s.probability β i :=
  div_pos (exp_pos _) (s.partition_pos hβ)

theorem probability_sum {β : ℝ} (hβ : 0 < β) : HasSum (s.probability β) 1 := by
  have H := (s.heat_sum hβ).hasSum.div_const (s.partition β)
  change HasSum (s.probability β) (s.partition β / s.partition β) at H
  rwa [div_self (s.partition_pos hβ).ne'] at H

/-- The normalized spectral exponential of the physical Hamiltonian. -/
def gibbs (β : ℝ) := s.basis.traceSeries (s.probability β)

theorem gibbs_positive {β : ℝ} (hβ : 0 < β) : (s.gibbs β).IsPositive :=
  s.basis.traceSeries_positive (fun _ => (s.probability_pos hβ _).le) (s.probability_sum hβ).summable

theorem gibbs_injective {β : ℝ} (hβ : 0 < β) : Function.Injective (s.gibbs β) :=
  s.basis.traceSeries_injective (s.probability_pos hβ) (s.probability_sum hβ).summable

theorem gibbs_trace {β : ℝ} (hβ : 0 < β) {κ : Type*} (b : HilbertBasis κ ℂ (fermionSpace n)) :
    HasSum (fun j => (inner ℂ (b j) (s.gibbs β (b j))).re) 1 := by
  simpa only [gibbs, (s.probability_sum hβ).tsum_eq] using s.basis.traceSeries_trace
    (fun _ => (s.probability_pos hβ _).le) (s.probability_sum hβ).summable b

theorem gibbs_kinetic {β : ℝ} (hβ : 0 < β) :
    Summable (fun i => s.probability β i * stateKinetic (s.u i)) := by
  obtain ⟨C, hC, bound⟩ := many_particle_form_bound v (ε := 1/2) (by norm_num)
  let d := C * (n + 1 : ℕ)
  have low i : stateKinetic (s.u i) ≤ 2 * (s.E i + d) := by
    have H := (abs_le.mp (bound n _ (s.u i).val.val (s.u i).val.prop.1)).1
    rw [(s.u i).prop, mul_one] at H
    change -(1/2 * stateKinetic (s.u i) + d) ≤ v (stateDensity (s.u i)) at H
    rw [← s.energy]
    unfold internalEnergy
    linarith [W.nonnegative (s.u i).val]
  have estimate (e : ℝ) : exp (-β*e) * e ≤ (2/β) * exp (-(β/2)*e) := by
    have H := mul_le_mul_of_nonneg_left (le_trans (by linarith : β/2*e ≤ β/2*e+1)
      (Real.add_one_le_exp (β/2*e))) (exp_nonneg (-β*e))
    rw [← exp_add, show -β*e+β/2*e = -(β/2)*e by ring] at H
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    linarith
  have hs : Summable (fun i => exp (-β * s.E i) * stateKinetic (s.u i)) := by
    apply (((s.heat_sum (half_pos hβ)).mul_left (4/β)).add
      ((s.heat_sum hβ).mul_left (2*d))).of_nonneg_of_le
    · intro i
      unfold stateKinetic spinorKinetic
      positivity
    · intro i
      change _ ≤ 4/β * exp (-(β/2) * s.E i) + 2*d * exp (-β * s.E i)
      have H := mul_le_mul_of_nonneg_left (low i) (exp_nonneg (-β * s.E i))
      have eq : 4/β = 2*(2/β) := by ring
      rw [eq]
      nlinarith [estimate (s.E i)]
  convert hs.div_const (s.partition β) using 1
  funext i
  unfold probability
  ring

def gibbs_ensemble {β : ℝ} (hβ : 0 < β) : FormEnsemble n where
  Index := s.Index
  u := s.u
  orthogonal := s.orthonormal
  p := s.probability β
  nonneg := fun _ => (s.probability_pos hβ _).le
  mass := s.probability_sum hβ
  kinetic := s.gibbs_kinetic hβ

theorem gibbs_helmholtz {β : ℝ} (hβ : 0 < β) :
    ensembleFreeEnergy W β (s.gibbs_ensemble hβ) + v (s.gibbs_ensemble hβ).density =
      -log (s.partition β) / β := by
  let Γ := s.gibbs_ensemble hβ
  have he := (Γ.entropy_bound W v hβ).2.2.mpr (by
    intro i
    change s.Index at i
    change s.probability β i = exp (-β * (internalEnergy W (s.u i) + v (stateDensity (s.u i)))) /
      ∑' j, exp (-β * (internalEnergy W (s.u j) + v (stateDensity (s.u j))))
    simp only [s.energy]; rfl)
  change Γ.entropy = β * (Γ.internal W + v Γ.density) +
    log (∑' i, exp (-β * (internalEnergy W (s.u i) + v (stateDensity (s.u i))))) at he
  simp only [s.energy] at he
  change Γ.entropy = β * (Γ.internal W + v Γ.density) + log (s.partition β) at he
  change Γ.internal W - Γ.entropy / β + v Γ.density = _
  field_simp [hβ.ne']
  linarith

end DFT.Continuum.Torus.Thermal.RingSpectrum
