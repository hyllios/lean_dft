/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.PartitionResponse
import DFT.Continuum.Torus.Thermal.Derivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Canonical density–potential correspondence on the ring

## Main results

* `thermal_density_potential` represents every strictly positive mass-N periodic H¹
  density by the Gibbs state of a unique gauge-fixed potential.
* `RingSpectrum.gibbs_density_eq_iff` identifies the full additive gauge.
* `thermal_constrained_search` identifies the constrained minimum with the thermal
  Lieb functional throughout the strictly positive fixed-mass domain.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Set Real Filter Topology ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open QM.ManyBody.Torus.Ring DFT.Continuum.Torus.GroundState

variable {n : ℕ} {W : RingInteraction n} {v w : RingDual} {β : ℝ}

private lemma tangent_at_max (a b C : ℝ)
    (bound : ∀ t : ℝ, 0 ≤ 1 - C*t^2 → (1-C*t^2)*(1-b*t) ≤ 1-a*t+C*t^2) : a = b := by
  let f (t : ℝ) := (a-b)*t - (2*C)*t^2 + (C*b)*t^3
  have max : IsLocalMax f 0 := by
    have hc : Continuous (fun t : ℝ => C*t^2) := by fun_prop
    have small : ∀ᶠ t : ℝ in 𝓝 0, C*t^2 < 1 :=
      hc.continuousAt.eventually_lt continuousAt_const (by norm_num)
    filter_upwards [small] with t ht
    have h := bound t (by linarith)
    dsimp [f]
    linarith
  have h := hasDerivAt_id (0 : ℝ)
  have diff : HasDerivAt f (a-b) 0 := by
    have D := (((h.const_mul (a-b)).sub ((h.pow 2).const_mul (2*C))).add
      ((h.pow 3).const_mul (C*b)))
    simp [Pi.add_def, Pi.sub_def] at D
    exact D
  exact sub_eq_zero.mp (max.hasDerivAt_eq_zero diff)

namespace RingSpectrum

variable (s : RingSpectrum W v)

theorem density_of_maximum (hβ : 0 < β) (ρ : periodicSpace) (hv : ThermalMaximizes W β ρ v) :
    (s.gibbs_ensemble hβ).density = ρ := by
  apply densityEmbedding_injective
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro L
  let k := localPotential L
  let Γ := s.gibbs_ensemble hβ
  let C := β^2*(localBound n L)^2
  have equal : β*k Γ.density = β*k ρ := by
    apply tangent_at_max _ _ C
    intro t ht
    let u := ringSpectrum W (v + t • k)
    let Z := s.partition β
    let Y := u.partition β
    have hz : 0 < Z := s.partition_pos hβ
    have hy : 0 < Y := u.partition_pos hβ
    have upper := s.partition_perturbation u hβ L t rfl
    have he : (-β*t)^2*(localBound n L)^2 = C*t^2 := by dsimp [C]; ring
    rw [he] at upper
    change Y ≤ Z + Z * (-β*t*k Γ.density) + C*t^2*(Z+Y) at upper
    have h := hv.2 (mem_range_self (v + t • k))
    change variationalFreeEnergy W β (v + t • k) - (v + t • k) ρ ≤
      variationalFreeEnergy W β v - v ρ at h
    rw [u.variationalFreeEnergy_eq hβ,s.variationalFreeEnergy_eq hβ] at h
    change -log Y / β - (v ρ + t * k ρ) ≤ -log Z / β - v ρ at h
    field_simp [hβ.ne'] at h
    have lower : Z * (1 - β*k ρ*t) ≤ Y := by
      have hh : -β * k ρ*t ≤ log (Y/Z) := by rw [log_div hy.ne' hz.ne']; linarith
      have eb := exp_le_exp.mpr hh
      rw [exp_log (div_pos hy hz)] at eb
      have H := (le_div_iff₀ hz).mp ((add_one_le_exp _).trans eb)
      linarith
    have lo := mul_le_mul_of_nonneg_left lower ht
    apply (le_of_mul_le_mul_left (a := Z) _ hz)
    linarith
  have eq := mul_left_cancel₀ hβ.ne' equal
  exact (L.map_sub _ _).trans (sub_eq_zero.mpr eq)

theorem maximum_of_gibbs_density (hβ : 0 < β) :
    ThermalMaximizes W β (s.gibbs_ensemble hβ).density v := by
  let Γ := s.gibbs_ensemble hβ
  have eq := (s.gibbs_helmholtz hβ).trans (s.variationalFreeEnergy_eq hβ).symm
  refine ⟨mem_range_self v,?_⟩
  rintro _ ⟨w,rfl⟩
  have H := ciInf_le (ensemble_free_energy_bdd W w hβ) Γ
  change variationalFreeEnergy W β w ≤ ensembleFreeEnergy W β Γ + w Γ.density at H
  linarith

theorem gibbs_density_eq_iff (u : RingSpectrum W w) (hβ : 0 < β) :
    (s.gibbs_ensemble hβ).density = (u.gibbs_ensemble hβ).density ↔
      ∃ c : ℝ, w - v = c • ringIntegral := by
  refine ⟨s.gauge_of_same_density u hβ,?_⟩
  rintro ⟨c,hc⟩
  have shift (Γ : FormEnsemble n) : w Γ.density = v Γ.density + c * (n + 1 : ℕ) := by
    have H := congrArg (fun z : RingDual => z Γ.density) hc
    change w Γ.density - v Γ.density = c * ringIntegral Γ.density at H
    rw [Γ.density_mass] at H
    linarith
  let Γ := s.gibbs_ensemble hβ
  let Δ := u.gibbs_ensemble hβ
  have minv := (s.helmholtz_minimum hβ).2 (mem_range_self Δ)
  have eqw := u.gibbs_helmholtz hβ
  have eqv := s.gibbs_helmholtz hβ
  have maxv := s.maximum_of_gibbs_density hβ
  apply (u.density_of_maximum hβ Γ.density _).symm
  refine ⟨mem_range_self w,?_⟩
  rintro _ ⟨p,rfl⟩
  apply (maxv.2 (mem_range_self p)).trans
  change variationalFreeEnergy W β v - v Γ.density ≤ variationalFreeEnergy W β w - w Γ.density
  rw [s.variationalFreeEnergy_eq hβ,u.variationalFreeEnergy_eq hβ,← eqw,shift,shift]
  linarith

/-- On the fixed-mass affine space the derivative is the negative of the potential
of the representing Gibbs state. -/
theorem derivative_at_gibbs_density (hβ : 0 < β) (h0 : v ringOne = 0)
    (h : periodicSpace) (hh : ringIntegral h = 0) :
    let ρ := (s.gibbs_ensemble hβ).density
    (∀ᶠ t : ℝ in 𝓝 0, ∃ a : ℝ, thermalLieb W β (ρ + t • h) = (a : EReal)) ∧
      HasDerivAt (fun t : ℝ => (thermalLieb W β (ρ + t • h)).toReal) (-v h) 0 := by
  obtain ⟨c,hc,lb⟩ := s.gibbs_density_positive hβ
  exact thermal_lieb_derivative W hβ _ (fun t ht => hc.trans_le (lb t ht))
    (s.gibbs_ensemble hβ).density_mass v h0 (s.maximum_of_gibbs_density hβ) h hh

end RingSpectrum

theorem thermal_density_potential (W : RingInteraction n) (hβ : 0 < β) (ρ : periodicSpace)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n+1 : ℕ)) :
    ∃! v : RingDual, v ringOne = 0 ∧ ((ringSpectrum W v).gibbs_ensemble hβ).density = ρ := by
  obtain ⟨v,h0,hv⟩ := thermal_dual_attainment W hβ ρ hp hm
  refine ⟨v,⟨h0,(ringSpectrum W v).density_of_maximum hβ ρ hv⟩,?_⟩
  rintro w ⟨hw,hd⟩
  have H := (ringSpectrum W w).maximum_of_gibbs_density hβ
  rw [hd] at H
  exact thermal_maximum_unique W hβ ρ H hv hw h0

theorem thermal_constrained_search (W : RingInteraction n) (hβ : 0 < β) (ρ : periodicSpace)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n+1 : ℕ)) :
    ∃ v : RingDual, v ringOne = 0 ∧
      let Γ := (ringSpectrum W v).gibbs_ensemble hβ
      Γ.density = ρ ∧ thermalLieb W β ρ = ((ensembleFreeEnergy W β Γ : ℝ) : EReal) ∧
        IsLeast {q | ∃ Δ : FormEnsemble n, Δ.density = ρ ∧ ensembleFreeEnergy W β Δ = q}
          (ensembleFreeEnergy W β Γ) := by
  obtain ⟨v,⟨h0,rfl⟩,_⟩ := thermal_density_potential W hβ ρ hp hm
  exact ⟨v,h0,rfl,(ringSpectrum W v).gibbs_density_duality hβ⟩

end DFT.Continuum.Torus.Thermal
