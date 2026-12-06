/-
Copyright (c) 2026 Mihály A. Csirik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mihály A. Csirik, lean_dft contributors
-/
import QM.ManyBody.Localization.Geometry
import QM.ManyBody.Sampling
import ForMathlib.Analysis.SphereIntegral
import Mathlib.MeasureTheory.Group.Integral

/-!
# The truncated inverse-square localization kernel in three dimensions

The kernel defining the pair penalty has mass 32π³. Its translates have the same
integral. Half the ordered pair sum agrees with the kinetic localization penalty.

## Main results

* `kernel_integral` evaluates the mass and `pairPenalty_eq_pairSum` identifies the configuration energy.
-/

open Set Metric MeasureTheory
open scoped BigOperators

namespace QM.ManyBody.Localization

local notation "Space" => EuclideanSpace ℝ (Fin 3)

noncomputable def kernel (x : Space) : ℝ := 8 * Real.pi ^ 2 * radialProfile ‖x‖

theorem radial_weight (r : ℝ) (hr : 0 < r) :
    r ^ 2 * radialProfile r = (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) r := by
  by_cases h : r ≤ 1
  · simp only [radialProfile, ite_eq_left h, Set.indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr, h⟩)]
    field_simp
  · simp [radialProfile, h]

theorem radial_integrable : Integrable (fun x : Space => radialProfile ‖x‖) := by
  rw [integrable_fun_norm_addHaar volume]
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hi : Integrable ((Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) :=
    hconst.integrable_indicator measurableSet_Ioc
  apply hi.integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  simpa only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul]
    using (radial_weight r hr).symm

theorem radial_integral : (∫ x : Space, radialProfile ‖x‖) = 4 * Real.pi := by
  rw [ForMathlib.integral_radial_fin_three]
  suffices (∫ r in Ioi (0 : ℝ), r ^ 2 * radialProfile r) = 1 by rw [this, mul_one]
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact radial_weight r hr
    _ = ∫ r in Ioc (0 : ℝ) 1, (1 : ℝ) := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      rw [Set.inter_eq_left.mpr (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ hx => hx.1)]
    _ = 1 := by simp [Real.volume_real_Ioc]

theorem kernel_nonneg (x : Space) : 0 ≤ kernel x := by
  unfold kernel radialProfile
  split <;> positivity

theorem kernel_integrable : Integrable kernel := radial_integrable.const_mul _

theorem kernel_integral : (∫ x : Space, kernel x) = 32 * Real.pi ^ 3 := by
  unfold kernel
  rw [integral_const_mul, radial_integral]
  ring

theorem kernel_l1 : (∫ x : Space, ‖kernel x‖) = 32 * Real.pi ^ 3 := by
  simp_rw [Real.norm_of_nonneg (kernel_nonneg _)]
  exact kernel_integral

theorem measurable_kernel : Measurable kernel := by
  unfold kernel radialProfile
  apply Measurable.const_mul
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (measurable_norm.inv.pow_const 2) measurable_const

noncomputable def w (x y : Space) : ℝ := kernel (x - y)

theorem w_nonneg (x y : Space) : 0 ≤ w x y := kernel_nonneg _

theorem w_eq_shortPair {P : ℕ} (c : Fin P → Space) (i j : Fin P) :
    w (c i) (c j) = 8 * Real.pi ^ 2 * shortPair c i j := by
  simp only [w, kernel, radialProfile, shortPair, dist_eq_norm]

theorem pairPenalty_eq_pairSum {P : ℕ} (c : Fin P → Space) :
    pairPenalty c = Sampling.pairSum w c := by
  classical
  unfold Sampling.pairSum pairPenalty
  simp_rw [w_eq_shortPair, ← Finset.mul_sum]
  ring

theorem measurable_uncurry_w : Measurable (Function.uncurry w) :=
  measurable_kernel.comp (measurable_fst.sub measurable_snd)

theorem integrable_w (x : Space) : Integrable (w x) := kernel_integrable.comp_sub_left x

theorem integral_w (x : Space) : (∫ y, w x y) = 32 * Real.pi ^ 3 := by
  unfold w
  rw [integral_sub_left_eq_self kernel volume x, kernel_integral]

end QM.ManyBody.Localization
