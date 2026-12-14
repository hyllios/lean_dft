/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniform consistency and quadrature for the unit ring

## Main results

* `uniform_second_difference` controls the centered stencil on the whole unit interval.
* `grid_mean_tendsto` gives convergence of the mesh average.
-/

public section

open Filter Topology MeasureTheory Set

namespace QM.ManyBody.Torus.Ring

variable {u : ℝ → ℝ}

private theorem central_difference (hu : ContDiff ℝ 2 u) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ t, |t - x| ≤ h ∧ deriv (deriv u) t = (u (x + h) - 2 * u x + u (x - h)) / h ^ 2 := by
  have hd := hu.differentiable (by decide)
  have hc : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have H (y : ℝ) : HasDerivAt (fun z => u (z + h) - u z)
      (deriv u (y + h) - deriv u y) y :=
    by
      have hd' := (hd (y + h)).hasDerivAt.comp y ((hasDerivAt_id' y).add_const h)
      simpa [Function.comp_def, Pi.sub_def] using hd'.sub (hd y).hasDerivAt
  have hcont := hu.continuous
  obtain ⟨y, ⟨hy, hy'⟩, h1⟩ := exists_hasDerivAt_eq_slope _ _
    (show x - h < x by linarith) (by fun_prop) (fun y _ => H y)
  obtain ⟨t, ⟨ht, ht'⟩, h2⟩ := exists_deriv_eq_slope (deriv u) (show y < y + h by linarith)
    hc.continuous.continuousOn (hc.differentiable (by decide)).differentiableOn
  refine ⟨t, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  rw [h2, h1, sub_add_cancel, add_sub_cancel_left, sub_sub_cancel]
  field_simp
  ring

/-- The scaled centered difference approximates the second derivative uniformly. -/
theorem uniform_second_difference (hu : ContDiff ℝ 2 u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      |(m : ℝ) ^ 2 * (u (x + 1 / m) - 2 * u x + u (x - 1 / m)) - deriv (deriv u) x| ≤ ε := by
  have hd : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hd.continuous_deriv_one.continuousOn (s := Icc (-1 : ℝ) 2))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually
      (gt_mem_nhds (lt_min hδ zero_lt_one))] with m hm h x hx
  obtain ⟨h1, h2⟩ := lt_min_iff.mp h
  obtain ⟨t, ht, he⟩ := central_difference hu x (show (0 : ℝ) < 1 / m by positivity)
  have eq : (m : ℝ) ^ 2 * (u (x + 1 / m) - 2 * u x + u (x - 1 / m)) = deriv (deriv u) t := by
    rw [he]
    field_simp
  rw [eq, ← Real.dist_eq]
  obtain ⟨hl, hr⟩ := abs_le.mp ht
  exact (hδ' t (show t ∈ Icc (-1 : ℝ) 2 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    x (show x ∈ Icc (-1 : ℝ) 2 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (by rw [Real.dist_eq]; exact ht.trans_lt h1)).le

/-- The average of the left endpoint samples converges to the unit interval integral. -/
theorem grid_mean_tendsto {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun m : ℕ => (∑ j : Fin m, g ((j.val : ℝ) / m)) / m) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hg.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hδ)] with m hm h
  let p (k : ℕ) : ℝ := k / (m : ℝ)
  have hm' : 0 < (m : ℝ) := by positivity
  have he := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := m)
    (fun k _ => hg.intervalIntegrable (p k) (p (k + 1)) (μ := volume))
  rw [show p 0 = 0 by simp [p], show p m = 1 by exact div_self hm'.ne'] at he
  rw [Real.dist_eq, ← he]
  change |(∑ j : Fin m, (fun k => g (p k)) j.val) / (m : ℝ) - _| < _
  rw [Fin.sum_univ_eq_sum_range (fun k => g (p k)) m, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range m, ε / 2 * (1 / (m : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hk
      have h0 : 0 ≤ p k := by unfold p; positivity
      have h1 : p (k + 1) ≤ 1 := by
        unfold p
        push_cast
        exact (div_le_one hm').mpr hk'
      have hs : p (k + 1) - p k = 1 / m := by unfold p; push_cast; ring
      have hp : p k ≤ p (k + 1) := by linarith [show (0 : ℝ) < 1 / m by positivity]
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := p k) (b := p (k + 1)) (C := ε / 2) (f := fun x => g (p k) - g x) (by
          rw [uIoc_of_le hp]
          intro x hx
          rw [← dist_eq_norm]
          apply le_of_lt
          apply hd _ ⟨h0, hp.trans h1⟩ _ ⟨h0.trans hx.1.le, hx.2.trans h1⟩
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1.le)]
          linarith [hx.2])
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, hs,
        abs_of_pos (by positivity : 0 < 1 / (m : ℝ)),
        Real.norm_eq_abs, show 1 / (m : ℝ) * g (p k) = g (p k) / m by ring] at hi
      exact hi
    _ < ε := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      linarith

end QM.ManyBody.Torus.Ring
