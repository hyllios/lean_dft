/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCloud
import QM.ManyBody.BoseMode
import ForMathlib.MeasureTheory.Integral.IntervalIntegral.UniformMesh
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Condensation in an ideal Bose gas with quadratic radial shells

Volume is N³, with N = n + 1. The energy of shell j is (j/N)² and its
multiplicity is j², for 1 ≤ j ≤ N. The source acts on the separate
zero mode. The ultraviolet cutoff is fixed.

## Main results

* `box` gives the finite-volume thermal density.
* `thermodynamic_limit` identifies its limit at every positive gap.
* `critical_bounds` bounds the saturation density.
* `order_of_limits` determines the coherent amplitude in both orders.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Shells

open QM.ManyBody.BoseMode Filter Topology Set MeasureTheory
noncomputable section

/-- Occupation weighted by radial degeneracy. -/
def radial (β e x : ℝ) := x ^ 2 * depletion β (e + x ^ 2)

/-- Density contributed by all thermal particles, including the lowest mode. -/
def density (β : ℝ) (n : ℕ) (e : ℝ) :=
  depletion β e / ((↑(n + 1) : ℝ) ^ 3) +
    (1 / (↑(n + 1) : ℝ)) * ∑ k ∈ Finset.range (n + 1),
      radial β e ((↑(k + 1) : ℝ) / ↑(n + 1))

/-- The limiting density as a function of gap. -/
def cloud (β e : ℝ) := ∫ x in Ioc (0 : ℝ) 1, radial β e x

variable {β x e a b : ℝ} (hb : 0 < β)
include hb

private lemma positive (he : 0 < e) : 0 < depletion β e :=
  inv_pos.mpr (depletion_den_pos hb he)

private lemma deplete_cont (he : 0 < e) : ContinuousAt (depletion β) e := by
  unfold depletion
  fun_prop (disch := exact (depletion_den_pos hb he).ne')

private lemma nonneg (he : 0 < e) (x : ℝ) : 0 ≤ radial β e x :=
  mul_nonneg (sq_nonneg _) (positive hb (add_pos_of_pos_of_nonneg he (sq_nonneg x))).le

private lemma radial_anti (ha : 0 < a) (hab : a < b) (x : ℝ) :
    radial β b x ≤ radial β a x :=
  mul_le_mul_of_nonneg_left (depletion_lt hb (add_pos_of_pos_of_nonneg ha (sq_nonneg x))
    (add_lt_add_left hab _)).le (sq_nonneg _)

private lemma cont_left (he : 0 < e) (x : ℝ) :
    ContinuousAt (fun y => radial β y x) e := by
  unfold radial depletion
  have hn := (depletion_den_pos hb (add_pos_of_pos_of_nonneg he (sq_nonneg x))).ne'
  fun_prop (disch := exact hn)

private lemma cont_right (he : 0 < e) : Continuous (radial β e) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold radial depletion
  have hn := (depletion_den_pos hb (add_pos_of_pos_of_nonneg he (sq_nonneg x))).ne'
  fun_prop (disch := exact hn)

private lemma radial_decay (x : ℝ) : Tendsto (fun e => radial β e x) atTop (𝓝 0) := by
  have ht := (depletion_decay hb).comp (tendsto_atTop_add_const_right atTop (x ^ 2) tendsto_id)
  simpa [Function.comp_def, radial] using ht.const_mul (x ^ 2)

private lemma strict (n : ℕ) : StrictAntiOn (density β n) (Ioi 0) := by
  intro a ha b _ hab
  exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right (depletion_lt hb ha hab) (by positivity))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => radial_anti hb ha hab _)
      (by positivity))

private lemma sum_nonneg (n : ℕ) (he : 0 < e) :
    depletion β e / ((↑(n + 1) : ℝ) ^ 3) ≤ density β n e :=
  le_add_of_nonneg_right (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => nonneg hb he _))

private lemma density_decay (n : ℕ) : Tendsto (density β n) atTop (𝓝 0) := by
  have hs := tendsto_finsetSum (a := fun _ => (0 : ℝ)) (Finset.range (n + 1))
    (fun k _ => radial_decay hb ((↑(k + 1) : ℝ) / ↑(n + 1)))
  unfold density
  simpa using ((depletion_decay hb).div_const ((↑(n + 1) : ℝ) ^ 3)).add
    (hs.const_mul (1 / (↑(n + 1) : ℝ)))

/-- The finite gas satisfies the hypotheses for the finite-volume number equation. -/
def box (hb : 0 < β) (n : ℕ) : FiniteProfile where
  D := density β n
  nonneg := fun e he => (div_nonneg (positive hb he).le (by positivity)).trans (sum_nonneg hb n he)
  anti := (strict hb n).antitoneOn
  strict := strict hb n
  decay := density_decay hb n
  cont := by
    intro e he
    apply ContinuousAt.continuousWithinAt
    have hc (x : ℝ) := cont_left hb he x
    have hd := deplete_cont hb he
    unfold density
    fun_prop
  pole := by
    apply tendsto_atTop_mono' _ _ ((depletion_pole hb).atTop_div_const (by positivity :
      0 < (↑(n + 1) : ℝ) ^ 3))
    filter_upwards [self_mem_nhdsWithin] with e he
    exact sum_nonneg hb n he

theorem thermodynamic_limit (he : 0 < e) :
    Tendsto (fun n => (box hb n).D e) atTop (𝓝 (cloud β e)) := by
  have ht := (intervalIntegral.tendsto_rightEndpoint (cont_right hb he).continuousOn).comp
    (tendsto_add_atTop_nat 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at ht
  have hm := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hz := hm.const_div_atTop (depletion β e)
  rw [← zero_add (cloud β e)]
  exact hz.add ht

private lemma point_pos (he : 0 ≤ e) (hx : 0 < x) : 0 < radial β e x :=
  mul_pos (sq_pos_of_pos hx) (positive hb (add_pos_of_nonneg_of_pos he (sq_pos_of_pos hx)))

private lemma bound (he : 0 ≤ e) (hx : 0 < x) : ‖radial β e x‖ ≤ 1 / β := by
  rw [Real.norm_of_nonneg (point_pos hb he hx).le, radial, depletion, ← div_eq_mul_inv]
  have hp := depletion_den_pos hb (add_pos_of_nonneg_of_pos he (sq_pos_of_pos hx))
  rw [div_le_div_iff₀ hp hb]
  nlinarith [Real.add_one_le_exp (β * (e + x ^ 2)), mul_nonneg hb.le he]

omit hb in
private lemma measurable (β e : ℝ) : Measurable (radial β e) := by
  unfold radial depletion
  fun_prop

private lemma integ (he : 0 ≤ e) : IntegrableOn (radial β e) (Ioc 0 1) := by
  have hi : IntegrableOn (fun _ : ℝ => 1 / β) (Ioc 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  exact hi.mono' (measurable β e).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => bound hb he hx.1)

theorem critical_bounds : 0 < cloud β 0 ∧ cloud β 0 ≤ 1 / β := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] radial β 0 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => (point_pos hb le_rfl hx.1).le
  constructor
  · apply (integral_pos_iff_support_of_nonneg_ae hn (integ hb le_rfl)).mpr
    have hs : Ioc 0 1 ⊆ Function.support (radial β 0) :=
      fun x hx => (point_pos hb le_rfl hx.1).ne'
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [Measure.restrict_apply_self, Real.volume_Ioc]
    norm_num
  have hi : IntegrableOn (fun _ : ℝ => 1 / β) (Ioc 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hu := integral_mono_ae (integ hb (le_refl 0)) hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
      (le_abs_self _).trans (bound hb le_rfl hx.1))
  rw [setIntegral_const, Real.volume_real_Ioc] at hu
  simpa [cloud] using hu

private lemma pass {l : Filter ℝ} [l.IsCountablyGenerated] (hl : ∀ᶠ e in l, 0 < e)
    {f : ℝ → ℝ} (hf : ∀ x, 0 < x → Tendsto (fun e => radial β e x) l (𝓝 (f x))) :
    Tendsto (cloud β) l (𝓝 (∫ x in Ioc (0 : ℝ) 1, f x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1 / β)
  · exact Eventually.of_forall fun e => (measurable β e).aestronglyMeasurable
  · exact hl.mono fun e he =>
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => bound hb he.le hx.1
  · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hf x hx.1

theorem saturation : Tendsto (cloud β) (𝓝[>] 0) (𝓝 (cloud β 0)) := by
  apply pass hb self_mem_nhdsWithin
  intro x hx
  have hc : ContinuousAt (fun e => radial β e x) 0 := by
    have hn := (depletion_den_pos hb (add_pos_of_nonneg_of_pos (le_refl 0)
      (sq_pos_of_pos hx))).ne'
    unfold radial depletion
    fun_prop (disch := exact hn)
  exact hc.continuousWithinAt


/-- Continuum of excited radial modes at fixed cutoff. -/
def bulk (hb : 0 < β) : Profile where
  D := cloud β
  nonneg := fun e he => ge_of_tendsto (thermodynamic_limit hb he)
    (Eventually.of_forall fun n => (box hb n).nonneg e he)
  anti := by
    intro x hx y hy hxy
    exact le_of_tendsto_of_tendsto' (thermodynamic_limit hb hy) (thermodynamic_limit hb hx)
      fun n => (box hb n).anti hx hy hxy
  cont := by
    intro e he
    exact pass hb self_mem_nhdsWithin (f := radial β e)
      (fun x _ => (cont_left hb he x).continuousWithinAt)
  decay := by
    have ht := pass hb (eventually_gt_atTop 0) (f := fun _ => 0)
      (fun x _ => radial_decay hb x)
    simpa using ht

/-- The order parameter is the square root of the excess over the thermal capacity
when volume goes first. It vanishes when source removal goes first. -/
theorem order_of_limits {ρ : ℝ} (hr : 0 < ρ) :
    (∀ n, Tendsto (amplitude (box hb n).toProfile ρ) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ h : ℝ, 0 < h → Tendsto (fun n => amplitude (box hb n).toProfile ρ h)
      atTop (𝓝 (amplitude (bulk hb) ρ h))) ∧
    Tendsto (amplitude (bulk hb) ρ) (𝓝[>] 0) (𝓝 (Real.sqrt (max (ρ - cloud β 0) 0))) :=
  ⟨fun n => source_first (box hb n) hr,
    fun _ hh => amplitude_limit (bulk hb) (F := box hb)
      (fun _ he => thermodynamic_limit hb he) hr hh,
    finite_critical (bulk hb) hr (saturation hb)⟩

end
end DFT.Lattice.Bridge.BoseCloud.Shells
