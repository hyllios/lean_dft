/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.Gauge
import DFT.Continuum.Torus.Thermal.DensityDuality
import DFT.Continuum.Torus.GroundState.PositiveDensity

/-!
# Positivity of the interacting thermal density

## Main results

* `RingSpectrum.gibbs_density_positive` proves a uniform positive lower bound on the cell.
* `thermalLieb_of_negative` evaluates the thermal Lieb functional at a density with a
  negative point value.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Set Real ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState

variable {n : ℕ} {W : RingInteraction n} {v : RingDual}

theorem FormEnsemble.point_nonneg (Γ : FormEnsemble n) (x : Icc (0 : ℝ) 1) :
    0 ≤ pointPotential x Γ.density := by
  have H := Γ.density_series.hasSum.mapL (pointPotential x)
  change 0 ≤ pointPotential x (∑' i, Γ.p i • stateDensity (Γ.u i))
  rw [← H.tsum_eq]
  apply tsum_nonneg
  intro i
  simp only [map_smul, smul_eq_mul]
  apply mul_nonneg (Γ.nonneg i)
  change 0 ≤ pointPotential x (stateDensity (Γ.u i))
  rw [point_apply]
  unfold stateDensity totalDensityRep
  rw [orbitalDensity_eval _ x.prop]
  exact sq_nonneg _

theorem RingSpectrum.gibbs_density_positive (s : RingSpectrum W v) {β : ℝ} (hβ : 0 < β) :
    ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, c ≤ fnE (s.gibbs_ensemble hβ).density.val t := by
  let Γ := s.gibbs_ensemble hβ
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuousOn_fnE Γ.density.val)
  refine ⟨_, ?_, fun _ hy => hmin hy⟩
  change 0 < fnE Γ.density.val x
  rw [← point_apply ⟨x,hx⟩]
  let L := pointPotential ⟨x,hx⟩
  apply lt_of_le_of_ne (Γ.point_nonneg _)
  intro hz
  let t := ringSpectrum W (L + v)
  let Δ := t.gibbs_ensemble hβ
  have hv := (s.helmholtz_minimum hβ).2 (mem_range_self Δ)
  have hw := (t.helmholtz_minimum hβ).2 (mem_range_self Γ)
  have eqv := s.gibbs_helmholtz hβ
  have eqw := t.gibbs_helmholtz hβ
  change ensembleFreeEnergy W β Γ + v Γ.density = _ at eqv
  change ensembleFreeEnergy W β Δ + (L Δ.density + v Δ.density) = _ at eqw
  change _ ≤ ensembleFreeEnergy W β Γ + (L Γ.density + v Γ.density) at hw
  change 0 = L Γ.density at hz
  have eq : s.gibbs β = t.gibbs β := by
    rw [← s.gibbs_operator hβ]
    apply t.gibbs_unique hβ
    change ensembleFreeEnergy W β Γ + (L Γ.density + v Γ.density) = _
    have nonneg : 0 ≤ L Δ.density := Δ.point_nonneg _
    linarith
  obtain ⟨c,hc⟩ := s.gauge_of_same_gibbs t hβ eq
  exact point_ne_constant ⟨x,hx⟩ c (by simpa only [add_sub_cancel_right] using hc)

theorem thermalLieb_of_negative (W : RingInteraction n) {β : ℝ} (hβ : 0 < β)
    (ρ : periodicSpace) {x : Icc (0 : ℝ) 1} (hx : fnE ρ.val x < 0) :
    thermalLieb W β ρ = ⊤ := by
  letI : Nonempty (FormEnsemble n) := ⟨(ringSpectrum W 0).gibbs_ensemble hβ⟩
  let L := pointPotential x
  have hL : L ρ < 0 := (point_apply x ρ).trans_lt hx
  apply (EReal.eq_top_iff_forall_lt _).mpr
  intro a
  let A := variationalFreeEnergy W β 0
  let k := (|a - A| + 1) / (-L ρ)
  have hk : 0 ≤ k := div_nonneg (by positivity) (by linarith)
  have bound : A ≤ variationalFreeEnergy W β (k • L) := by
    apply le_ciInf
    intro Γ
    have H := ciInf_le (ensemble_free_energy_bdd W 0 hβ) Γ
    change A ≤ ensembleFreeEnergy W β Γ + 0 at H
    change A ≤ ensembleFreeEnergy W β Γ + k * L Γ.density
    linarith [mul_nonneg hk (Γ.point_nonneg x)]
  have he : k * (-L ρ) = |a - A| + 1 := div_mul_cancel₀ _ (by linarith)
  have lt : a < variationalFreeEnergy W β (k • L) - (k • L) ρ := by
    change a < _ - k * L ρ
    linarith [le_abs_self (a - A)]
  exact (EReal.coe_lt_coe_iff.mpr lt).trans_le (le_iSup
    (fun w : RingDual => ((variationalFreeEnergy W β w - w ρ : ℝ) : EReal)) (k • L))

end DFT.Continuum.Torus.Thermal
