/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.HydrogenLocalization
import QM.Dispersion.CoulombShell

/-!
# Molecular energy of the localized hydrogen product

## Main results

* `hydrogenProduct_energy` evaluates the shifted molecular quadratic form of
  the localized, uncorrelated 1s product, with all four interatomic potentials.
* `tendsto_hydrogenProduct_quotient` gives the normalized energy shift on the
  London scale.
-/

namespace QM.Dispersion

open MeasureTheory Set Real Filter
open scoped Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Radial cutoff 1s orbital without its constant normalization factor. -/
noncomputable def localizedSlater (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  exp (-‖x‖) * hydrogenCutoff R ‖x‖

/-- Product orbital; coordinates are relative to the respective nuclei. -/
noncomputable def hydrogenProduct (R : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  localizedSlater R x * localizedSlater R y / π

/-- Density of the full two-electron Coulomb form shifted by the energy of
two separated atoms. The nuclear separation vector is z. -/
noncomputable def hydrogenProductEnergyDensity (z : EuclideanSpace ℝ (Fin 3)) (p : E × E) : ℝ :=
  let u := hydrogenProduct ‖z‖
  (‖gradient (fun x => u x p.2) p.1‖ ^ 2 + ‖gradient (fun y => u p.1 y) p.2‖ ^ 2) / 2 +
    (1 - ‖p.1‖⁻¹ - ‖p.2‖⁻¹ + ‖z‖⁻¹ + ‖z - p.1 + p.2‖⁻¹ - ‖z - p.1‖⁻¹ - ‖z + p.2‖⁻¹)
       * u p.1 p.2 ^ 2

private theorem gradient_scaled_sq (c : ℝ) (f : E → ℝ) (x : E) :
    ‖gradient (fun y => c * f y) x‖ ^ 2 = c ^ 2 * ‖gradient f x‖ ^ 2 := by
  change ‖gradient (c • f) x‖ ^ 2 = _
  rw [gradient, fderiv_const_smul_field]
  change ‖(InnerProductSpace.toDual ℝ E).symm (c • fderiv ℝ f x)‖ ^ 2 = _
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rfl

/-- Squared norm of the six-dimensional product trial. -/
theorem hydrogenProduct_mass (R : ℝ) :
    (∫ p : E × E, hydrogenProduct R p.1 p.2 ^ 2 ∂volume.prod volume) = hydrogenCutoffMass R ^ 2 := by
  let f := fun x : E => localizedSlater R x ^ 2 / π
  have he (x y : E) : hydrogenProduct R x y ^ 2 = f x * f y := by
    dsimp [f, hydrogenProduct]; ring
  simp_rw [he]
  rw [integral_prod_mul, ← sq, ← spatial_hydrogen_cutoff_mass]
  rfl

/-- The absolutely integrable shifted molecular energy reduces exactly to
twice the one-atom cutoff cost times the one-atom squared norm. -/
theorem hydrogenProduct_energy (z : E) (hz : z ≠ 0) :
    Integrable (hydrogenProductEnergyDensity z) (volume.prod volume) ∧
    (∫ p, hydrogenProductEnergyDensity z p ∂volume.prod volume) =
      2 * hydrogenCutoffMass ‖z‖ * ∫ r in Ioi 0,
        shiftedHydrogenForm (fun t => exp (-t) * hydrogenCutoff ‖z‖ t) r := by
  let R := ‖z‖
  have hR : 0 < R := norm_pos_iff.mpr hz
  let u := localizedSlater R
  let m := fun x : E => u x ^ 2 / π
  let e := fun x : E => (‖gradient u x‖ ^ 2 / 2 + (1 / 2 - ‖x‖⁻¹) * u x ^ 2) / π
  let V := fun p : E × E => ‖z‖⁻¹ + ‖z - p.1 + p.2‖⁻¹ - ‖z - p.1‖⁻¹ - ‖z + p.2‖⁻¹
  let W := fun p : E × E => m p.1 * m p.2 * V p
  have hc := (contDiff_hydrogenCutoff R).continuous
  have hu : Continuous u := by
    change Continuous (fun x : E => exp (-‖x‖) * hydrogenCutoff R ‖x‖)
    fun_prop
  have hsq : Integrable (fun x : E => u x ^ 2) := by
    apply (hu.pow 2).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (R / 4))
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    apply le_of_not_gt
    intro ht
    apply hx
    simp [u, localizedSlater, hydrogenCutoff_zero hR ht.le]
  have hm : Integrable m := hsq.div_const _
  obtain ⟨hk, hv⟩ := integrable_hydrogen_cutoff_terms hR
  have hi : Integrable e := by
    have h := ((hk.div_const 2).add ((hsq.const_mul (1 / 2)).sub hv)).div_const π
    apply h.congr
    filter_upwards with x
    change (‖gradient u x‖ ^ 2 / 2 + (1 / 2 * u x ^ 2 - ‖x‖⁻¹ * u x ^ 2)) / π = _
    dsimp [e]; ring
  have eqw (x : E) : hydrogenCutoff R ‖x‖ ^ 2 * exp (-2 * ‖x‖) / π = m x := by
    have hh : exp (-2 * ‖x‖) = exp (-‖x‖) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    dsimp [m, u, localizedSlater]; rw [hh]; ring
  have hW : Integrable W (volume.prod volume) ∧ (∫ p, W p ∂volume.prod volume) = 0 := by
    have h := hydrogen_direct_energy_zero (by simp : Module.finrank ℝ E = 3) z hz
      (hydrogenCutoff R) hc (fun t ht => hydrogenCutoff_zero hR ht.le)
    dsimp only at h
    simpa only [eqw] using h
  have split : hydrogenProductEnergyDensity z = fun p =>
      (e p.1 * m p.2 + m p.1 * e p.2) + W p := by
    funext p
    have hx : (fun x => hydrogenProduct R x p.2) = fun x => (u p.2 / π) * u x :=
      funext fun _ => by unfold hydrogenProduct; dsimp [u]; ring
    have hy : (fun y => hydrogenProduct R p.1 y) = fun y => (u p.1 / π) * u y :=
      funext fun _ => by unfold hydrogenProduct; dsimp [u]; ring
    change (‖gradient (fun x => hydrogenProduct R x p.2) p.1‖ ^ 2 +
      ‖gradient (fun y => hydrogenProduct R p.1 y) p.2‖ ^ 2) / 2 + _ = _
    rw [hx, hy, gradient_scaled_sq, gradient_scaled_sq]
    dsimp [e, m, W, V, hydrogenProduct, u, R]; ring
  rw [split]
  have hleft := hi.mul_prod hm
  have hright := hm.mul_prod hi
  refine ⟨(hleft.add hright).add hW.1, ?_⟩
  rw [integral_add (show Integrable (fun p : E × E => e p.1 * m p.2 + m p.1 * e p.2)
      (volume.prod volume) from hleft.add hright) hW.1, integral_add hleft hright,
    integral_prod_mul, integral_prod_mul, hW.2, add_zero]
  have he := spatial_hydrogen_form (fun t => exp (-t) * hydrogenCutoff R t)
    (by have := (contDiff_hydrogenCutoff R).differentiable (by simp); fun_prop)
  change (∫ x, e x) = _ at he
  have hmass := spatial_hydrogen_cutoff_mass R
  change (∫ x, m x) = _ at hmass
  rw [he, hmass]
  dsimp [R]; ring

/-- The localized uncorrelated molecular product has zero normalized shifted
energy in the large-distance limit after multiplication by R^6. -/
theorem tendsto_hydrogenProduct_quotient (n : E) (hn : ‖n‖ = 1) :
    Tendsto (fun R : ℝ => R ^ 6 * (∫ p, hydrogenProductEnergyDensity (R • n) p ∂volume.prod volume) /
      (∫ p : E × E, hydrogenProduct R p.1 p.2 ^ 2 ∂volume.prod volume)) atTop (𝓝 0) := by
  have h := tendsto_scaled_hydrogen_cutoff_quotient.const_mul 2
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_hydrogenCutoffMass.eventually_ne
    (by norm_num : (1:ℝ) ≠ 0)] with R hR hm
  have hnorm : ‖R • n‖ = R := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hn]
  have hz : R • n ≠ 0 := norm_pos_iff.mp (hnorm.trans_gt hR)
  rw [(hydrogenProduct_energy _ hz).2, hnorm, hydrogenProduct_mass]
  field_simp

end QM.Dispersion
