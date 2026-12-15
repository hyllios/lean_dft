/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Variation

/-!
# Supporting field of the Thomas–Fermi functional
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c N : ℝ} {V ρ σ : X → ℝ}
variable {τ : X → ℝ} {t : ℝ}

/-- Derivative of the kinetic power. -/
def slope (a : ℝ) := 5 / 3 * a ^ (2 / 3 : ℝ)

/-- First variation of the full electronic energy. -/
def gradient (c : ℝ) (V ρ : X → ℝ) (x : X) :=
  c * slope (ρ x) - V x + field ρ x

/-- Pair the first variation with a test density. -/
def action (c : ℝ) (V ρ σ : X → ℝ) := ∫ x, gradient c V ρ x * σ x

theorem slope_int (h : Trial ρ) (k : Trial σ) : Integrable fun x => slope (ρ x) * σ x := by
  have hm := h.meas
  have hm' := k.meas
  refine (k.kin.add (h.kin.const_mul (2 / 3))).mono_nonneg
    (by unfold slope; fun_prop) (.of_forall fun x => ?_) (.of_forall fun x => ?_)
  · have := h.nn x
    have := k.nn x
    unfold slope
    positivity
  · have he : ρ x ^ (2 / 3 : ℝ) * ρ x = power (ρ x) := by
      unfold power
      rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num,
        Real.rpow_add_of_nonneg (h.nn x) (by norm_num) (by norm_num), Real.rpow_one]
    simp only [slope, Pi.add_apply]
    linarith only [kinetic_tangent (k.nn x) (h.nn x), he, sq_nonneg (root (σ x) - root (ρ x))]

theorem action_int (hv : Controlled V) (h : Trial ρ) (k : Trial σ) (c : ℝ) :
    Integrable fun x => gradient c V ρ x * σ x := by
  simp only [gradient, add_mul, sub_mul, mul_assoc]
  exact (((slope_int h k).const_mul c).sub (hv.attraction k)).add (field_int h k)

theorem action_eq (hv : Controlled V) (h : Trial ρ) (k : Trial σ) (c : ℝ) :
    action c V ρ σ =
      c * (∫ x, slope (ρ x) * σ x) - (∫ x, V x * σ x) + coul ρ σ := by
  simp only [action, gradient, add_mul, sub_mul, mul_assoc]
  rw [integral_add (f := fun x => c * (slope (ρ x) * σ x) - V x * σ x)
    (((slope_int h k).const_mul c).sub (hv.attraction k)) (field_int h k),
    integral_sub ((slope_int h k).const_mul c) (hv.attraction k), integral_const_mul,
    coul_field h k]

theorem support (hc : 0 < c) (hv : Controlled V) (h : Trial ρ) (k : Trial σ) :
    energy c V ρ + action c V ρ σ ≤ energy c V σ + action c V ρ ρ := by
  let L := fun x => site c V ρ x + gradient c V ρ x * σ x + field ρ x * ρ x
  let R := fun x => site c V σ x + gradient c V ρ x * ρ x + field ρ x * σ x
  have hl := (h.site_int hv c).add (action_int hv h k c)
  have hr := (k.site_int hv c).add (action_int hv h h c)
  have he : (∫ x, L x) ≤ ∫ x, R x := by
    refine integral_mono (hl.add (field_int h h)) (hr.add (field_int h k)) fun x => ?_
    simp only [L, R, site, gradient, slope]
    linarith only [mul_le_mul_of_nonneg_left (kinetic_tangent (k.nn x) (h.nn x)) hc.le,
      mul_nonneg hc.le (sq_nonneg (root (σ x) - root (ρ x)))]
  unfold L R at he
  rw [integral_add (f := fun x => site c V ρ x + gradient c V ρ x * σ x) hl (field_int h h),
    integral_add (f := fun x => site c V σ x + gradient c V ρ x * ρ x) hr (field_int h k),
    integral_add (h.site_int hv c) (action_int hv h k c),
    integral_add (k.site_int hv c) (action_int hv h h c),
    ← coul_field h h, ← coul_field h k] at he
  unfold energy action
  linarith only [he, coul_cross h k]

theorem action_mix (hv : Controlled V) (l : Trial τ) (h : Trial ρ) (k : Trial σ) (c t : ℝ) :
    action c V τ (mix t ρ σ) =
      (1 - t) * action c V τ ρ + t * action c V τ σ := by
  have he (x : X) : gradient c V τ x * mix t ρ σ x =
      (1 - t) * (gradient c V τ x * ρ x) + t * (gradient c V τ x * σ x) := by
    unfold mix
    ring
  unfold action
  simp_rw [he]
  rw [integral_add ((action_int hv l h c).const_mul _) ((action_int hv l k c).const_mul _),
    integral_const_mul, integral_const_mul]

theorem small_t : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Icc (0 : ℝ) 1 :=
  (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).mono fun _ ht => Ioc_subset_Icc_self ht

private theorem slope_limit (h : Trial ρ) (k : Trial σ) (l : Trial τ) :
    Tendsto (fun t => ∫ x, slope (mix t ρ σ x) * τ x) (𝓝[>] 0)
      (𝓝 (∫ x, slope (ρ x) * τ x)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => slope (ρ x + σ x) * τ x)
    (small_t.mono fun t ht => (slope_int (h.segment k ht) l).aestronglyMeasurable)
    (small_t.mono fun t ht => .of_forall fun x => ?_) (slope_int (h.add k) l)
    (.of_forall fun x => ?_)
  · have hm := (h.segment k ht).nn x
    have hl := l.nn x
    have he : mix t ρ σ x ≤ ρ x + σ x := by
      unfold mix
      linarith only [mul_nonneg ht.1 (h.nn x), mul_le_of_le_one_left (k.nn x) ht.2]
    unfold slope
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hm he (by norm_num)) (by norm_num)) hl
  · have hm : Tendsto (fun t : ℝ => mix t ρ σ x) (𝓝[>] 0) (𝓝 (ρ x)) := by
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [sub_zero, one_mul, zero_mul, add_zero, mix] using
        ((ht.const_sub 1).mul_const (ρ x)).add (ht.mul_const (σ x))
    exact ((hm.rpow_const (Or.inr (by norm_num))).const_mul _).mul_const _

theorem action_limit (hv : Controlled V) (h : Trial ρ) (k : Trial σ) (l : Trial τ) (c : ℝ) :
    Tendsto (fun t => action c V (mix t ρ σ) τ) (𝓝[>] 0) (𝓝 (action c V ρ τ)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := ((ht.const_sub 1).mul_const (coul ρ τ)).add (ht.mul_const (coul σ τ))
  rw [sub_zero, one_mul, zero_mul, add_zero] at he
  rw [action_eq hv h l]
  refine ((((slope_limit h k l).const_mul c).sub_const _).add he).congr' ?_
  filter_upwards [small_t] with t ht
  rw [action_eq hv (h.segment k ht) l, coul_symm (mix t ρ σ) τ, coul_mix h k l ht,
    coul_symm τ ρ, coul_symm τ σ]

/-- Variational inequality against every competing density. -/
theorem Minimizer.variation (h : Minimizer c V N ρ) (hc : 0 < c) (hv : Controlled V)
    (k : Admissible N σ) : action c V ρ ρ ≤ action c V ρ σ := by
  refine le_of_tendsto_of_tendsto (action_limit hv h.toTrial k.toTrial h.toTrial c)
    (action_limit hv h.toTrial k.toTrial k.toTrial c) ?_
  filter_upwards [small_t, eventually_mem_nhdsWithin] with t ht ht'
  have hl := (h.toAdmissible.segment k ht).lower hc hv
  have hu := support hc hv (h.toTrial.segment k.toTrial ht) h.toTrial
  rw [action_mix hv (h.toTrial.segment k.toTrial ht) h.toTrial k.toTrial] at hu
  apply le_of_mul_le_mul_left _ (show 0 < t from ht')
  linarith only [hl, hu, h.attains]

end
end DFT.Continuum.ThomasFermi
