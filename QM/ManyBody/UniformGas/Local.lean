/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Packing

/-! # Classical local-density upper bound in physical coordinates -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

/-- Density profile on a length scale N to the power 1/3. -/
def slow (ρ : X → ℝ) (N : ℕ) (x : X) := ρ ((radius N)⁻¹ • x)

variable {ρ : X → ℝ} {N : ℕ}

/-- The Jacobian of the expansion cancels the multiplicative change in density. -/
lemma slow_measure (h : Profile ρ) (hN : 0 < N) :
    (dense ρ N).map (move (radius N)⁻¹ 0) = measure (slow ρ N) := by
  let f := move (radius N)⁻¹ 0
  have hm : Measurable f := move_measurable _ _
  have hr := radius_pos hN
  have hv : volume.map f = (N : ℝ≥0∞)⁻¹ • volume := by
    unfold f
    rw [move_volume 0 (inv_pos.mpr hr), inv_pow, radius_cube,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have hg : Measurable (fun x ↦ ENNReal.ofReal (slow ρ N x)) :=
    (h.measurable.comp (measurable_const_smul _)).ennreal_ofReal
  have hc (x : X) : slow ρ N (f x) = ρ x := by
    simp [slow, f, move, inv_smul_smul₀ hr.ne']
  ext s hs
  have he := setLIntegral_map (μ := volume) hs hg hm
  simp only [hv, Measure.restrict_smul, lintegral_smul_measure, hc] at he
  rw [Measure.map_apply hm hs, dense, smul_apply, measure, measure,
    withDensity_apply _ (hm hs), withDensity_apply _ hs, ← he, smul_smul,
    ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_smul]

theorem slow_energy (h : Profile ρ) (hN : 0 < N) :
    search (measure (slow ρ N)) / N = search (dense ρ N) / (N : ℝ) ^ (4 / 3 : ℝ) := by
  have hr := radius_pos hN
  rw [← slow_measure h hN, similarity 0 (h.available N) (inv_pos.mpr hr), ← radius_four,
    pow_succ (radius N) 3, radius_cube, inv_mul_eq_div]
  ring

/-- The upper half of the classical local-density limit. -/
theorem local_density (h : Profile ρ) {b : ℝ}
    (hb : bulk * (∫ x, ρ x ^ (4 / 3 : ℝ)) < b) :
    ∀ᶠ n : ℕ in atTop, search (measure (slow ρ n)) / n < b := by
  filter_upwards [eventually_gt_atTop 0, high_density h hb] with n hn he
  rwa [slow_energy h hn]

end QM.ManyBody.UniformGas
end
