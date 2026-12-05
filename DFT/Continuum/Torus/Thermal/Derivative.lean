/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.DualUniqueness
import DFT.Continuum.Torus.Thermal.PositiveDensity
import DFT.Continuum.Torus.GroundState.DualDerivative

/-!
# Fixed-mass derivative of the thermal Lieb functional

## Main results

* `thermal_lieb_derivative` identifies the derivative at every strictly positive density.
* `thermal_differentiable_iff` characterizes its full two-sided differentiability domain
  on the fixed-mass affine space.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Set Filter Topology ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState

variable {n : ℕ} (W : RingInteraction n) {β : ℝ} (hβ : 0 < β)

include hβ in
theorem thermal_lieb_derivative (ρ : periodicSpace)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n + 1 : ℕ))
    (v : RingDual) (hv0 : v ringOne = 0) (hv : ThermalMaximizes W β ρ v)
    (h : periodicSpace) (hh : ringIntegral h = 0) :
    (∀ᶠ s : ℝ in 𝓝 0, ∃ T : ℝ, thermalLieb W β (ρ + s • h) = (T : EReal)) ∧
      HasDerivAt (fun s : ℝ => (thermalLieb W β (ρ + s • h)).toReal) (-v h) 0 := by
  let : Nonempty (FormEnsemble n) := ⟨(ringSpectrum W v).gibbs_ensemble hβ⟩
  exact ring_lieb_derivative (variationalFreeEnergy W β) (ensembleFreeEnergy W β)
    FormEnsemble.density (fun w Γ => ciInf_le (ensemble_free_energy_bdd W w hβ) Γ)
    (fun _ _ hc => le_ciInf hc) ρ hp (thermal_local_trials W β ρ hp hm)
    (fun q hq m => thermal_dual_attainment W hβ q hq (m.trans hm)) v hv0 hv
    (fun _ hw hw0 => thermal_maximum_unique W hβ ρ hw hv hw0 hv0) h hh

private lemma negative_direction (x : Icc (0 : ℝ) 1) :
    ∃ h : periodicSpace, ringIntegral h = 0 ∧ pointPotential x h < 0 := by
  by_contra! h
  apply point_ne_constant x (pointPotential x ringOne)
  ext z
  let k := z - ringIntegral z • ringOne
  have hk : ringIntegral k = 0 := by simp [k, ringIntegral_one]
  have lo := h k hk
  have hi := h (-k) (by simp [hk])
  rw [map_neg] at hi
  change pointPotential x z = pointPotential x ringOne * ringIntegral z
  dsimp only [k] at lo hi
  simp only [map_sub,map_smul,smul_eq_mul] at lo hi
  linarith [mul_comm (ringIntegral z) (pointPotential x ringOne)]

include hβ in
theorem thermal_differentiable_iff (ρ : periodicSpace) (hm : ringIntegral ρ = (n + 1 : ℕ)) :
    (∃ L : RingDual, ∀ h : periodicSpace, ringIntegral h = 0 →
      (∀ᶠ s : ℝ in 𝓝 0, ∃ T : ℝ, thermalLieb W β (ρ + s • h) = (T : EReal)) ∧
        HasDerivAt (fun s : ℝ => (thermalLieb W β (ρ + s • h)).toReal) (L h) 0) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t := by
  constructor
  · rintro ⟨L,hL⟩ x hx
    by_contra! hn
    obtain ⟨h,hh,neg⟩ := negative_direction ⟨x,hx⟩
    obtain ⟨r,hr,inBall⟩ := Metric.mem_nhds_iff.mp (hL h hh).1
    have mem : r/2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
      linarith
    obtain ⟨T,eq⟩ := inBall mem
    have point : fnE (ρ + (r/2) • h).val x < 0 := by
      rw [← point_apply ⟨x,hx⟩, map_add, map_smul, smul_eq_mul, point_apply _ ρ]
      linarith [mul_neg_of_pos_of_neg (half_pos hr) neg]
    rw [thermalLieb_of_negative W hβ _ (x := ⟨x,hx⟩) point] at eq
    exact EReal.coe_ne_top T eq.symm
  · intro hp
    obtain ⟨v,h0,hv⟩ := thermal_dual_attainment W hβ ρ hp hm
    exact ⟨-v,thermal_lieb_derivative W hβ ρ hp hm v h0 hv⟩

end DFT.Continuum.Torus.Thermal
