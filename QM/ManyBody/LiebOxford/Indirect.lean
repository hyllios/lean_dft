/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.LiebOxford.Decomposition

/-!
# The Lieb–Oxford inequality in three dimensions
-/

open Filter Set MeasureTheory Finset
open scoped Real ENNReal

namespace QM.ManyBody.LiebOxford
noncomputable section

variable {N : ℕ} {ρ : X → ℝ} {t : ℝ} {P : Measure (Fin N → X)} [IsProbabilityMeasure P]

/-- Gaussian test form of the one-body marginal identity. -/
def HasDensity (P : Measure (Fin N → X)) (ρ : X → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ z, ∫ a, count (t, z) a ∂P = mean ρ (t, z)

private theorem ordered (hc : ∀ᵐ a ∂P, Function.Injective a) (hd : HasDensity P ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ) (hm : Measurable ρ)
    (hr : Integrable fun x => ρ x ^ (4 / 3 : ℝ)) :
    direct ρ ≤ repulsion P + ENNReal.ofReal (9 * ∫ x, ρ x ^ (4 / 3 : ℝ)) := by
  have hp : Measurable fun u : Param => ∫ a, pairs u a ∂P :=
    (StronglyMeasurable.integral_prod_right'
      (f := fun p : Param × (Fin N → X) => pairs p.1 p.2)
      (by unfold pairs g; fun_prop)).measurable
  rw [direct_decomposition hn hi hm, repulsion_decomposition hc, ← loss_decomposition hn hi hm hr,
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [positive_scale] with u hu
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (single_probe hu hn hi hm u.2 (hd _ hu _)) (by positivity : 0 ≤ 4 * u.1 ^ 3))) ?_
  rw [mul_add]
  exact ENNReal.ofReal_add_le

/-- The nonnegative integral comparison, allowing infinite expected interaction. -/
theorem lieb_oxford (hc : ∀ᵐ a ∂P, Function.Injective a) (hd : HasDensity P ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ) (hm : Measurable ρ)
    (hr : Integrable fun x => ρ x ^ (4 / 3 : ℝ)) :
    direct ρ / 2 ≤ repulsion P / 2 + ENNReal.ofReal (9 / 2 * ∫ x, ρ x ^ (4 / 3 : ℝ)) := by
  have h := ENNReal.div_le_div_right (ordered hc hd hn hi hm hr) 2
  rw [ENNReal.add_div] at h
  rwa [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- The indirect energy is bounded below for finite expected repulsion. -/
theorem indirect (hc : ∀ᵐ a ∂P, Function.Injective a) (hd : HasDensity P ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ) (hm : Measurable ρ)
    (hr : Integrable fun x => ρ x ^ (4 / 3 : ℝ)) (hw : repulsion P ≠ ∞) :
    direct ρ ≠ ∞ ∧
    -(9 / 2) * (∫ x, ρ x ^ (4 / 3 : ℝ)) ≤ (repulsion P).toReal / 2 - (direct ρ).toReal / 2 := by
  have h := ordered hc hd hn hi hm hr
  have hf : repulsion P + ENNReal.ofReal (9 * ∫ x, ρ x ^ (4 / 3 : ℝ)) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hw, ENNReal.ofReal_ne_top⟩
  refine ⟨ne_top_of_le_ne_top hf h, ?_⟩
  have hh := ENNReal.toReal_mono hf h
  rw [ENNReal.toReal_add hw ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal
    (mul_nonneg (by norm_num) (integral_nonneg fun x => Real.rpow_nonneg (hn _) _))] at hh
  linarith

end
end QM.ManyBody.LiebOxford
