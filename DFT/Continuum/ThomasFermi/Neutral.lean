/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Comparison

/-!
# Neutrality and the chemical potential

A negative chemical potential leaves room to increase the electronic
charge slightly while keeping it below the nuclear field. Testing on
large balls then forces the original charge to be strictly subneutral.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c N : ℝ} {V ρ σ : X → ℝ}
variable {R : ℝ} {K : ℕ} {Z : Fin K → ℝ} {Y : Fin K → X}

private theorem cloud_asymptotic (x : X) :
    Tendsto (fun R : ℝ => field (cloud R) x / R ^ 2) atTop (𝓝 J) := by
  have ht : Tendsto (fun R : ℝ => J * (1 - 2 * ‖x‖ * R⁻¹)) atTop (𝓝 J) := by
    simpa using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 * ‖x‖)).const_sub 1).const_mul J
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (ball_lower hR x)
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact (div_le_iff₀ (by positivity)).mpr (ball_upper hR x)

theorem coul_asymptotic (h : Trial ρ) :
    Tendsto (fun R : ℝ => coul ρ (cloud R) / R ^ 2) atTop (𝓝 (J * ∫ x, ρ x)) := by
  have he (R : ℝ) : coul ρ (cloud R) / R ^ 2 =
      ∫ x, field (cloud R) x / R ^ 2 * ρ x := by
    rw [coul_symm, coul_field (cloud_trial R) h]
    simp_rw [div_mul_eq_mul_div, integral_div]
  simp_rw [he]
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => J * ρ x) ?_ ?_
    (h.mass.const_mul _) (.of_forall fun x => (cloud_asymptotic x).mul_const _)
  · exact .of_forall fun R =>
      (((cloud_trial R).field_meas.div_const _).mul h.meas).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with R hR
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg ((cloud_trial R).field_nn x)
      (sq_nonneg _)) (h.nn x))]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (ball_upper hR x)) (h.nn _)

theorem charge_le (hZ : ∀ i, 0 < Z i) (h : Trial ρ)
    (hu : ∀ᵐ x ∂volume, field ρ x ≤ nuclear Z Y x) : (∫ x, ρ x) ≤ ∑ i, Z i := by
  apply le_of_mul_le_mul_left _ J_pos
  refine le_of_tendsto (coul_asymptotic h) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [div_le_iff₀ (by positivity), coul_field h (cloud_trial R)]
  have hv := molecule (fun i => (hZ i).le) Y
  refine (integral_mono_ae (field_int h (cloud_trial R)) (hv.attraction (cloud_trial R))
    (hu.mono fun x hx => mul_le_mul_of_nonneg_right hx ((cloud_trial R).nn _))).trans ?_
  simp only [nuclear, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ =>
    ((unit_charge (Y i)).attraction (cloud_trial R)).const_mul (Z i))]
  simp only [integral_const_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    have hh := mul_le_mul_of_nonneg_left (ball_upper hR (Y i)) (hZ i).le
    unfold field at hh
    linarith only [hh]

theorem field_scale (ρ : X → ℝ) (b : ℝ) (x : X) :
    field (fun y => b * ρ y) x = b * field ρ x := by
  unfold field
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by ring)

theorem ae_away (Y : Fin K → X) : ∀ᵐ x ∂volume, ∀ i, x ≠ Y i :=
  ae_all_iff.mpr fun i => Measure.ae_ne _ (Y i)

theorem Minimizer.negative_charge (h : Minimizer c (nuclear Z Y) N ρ) (hc : 0 < c)
    (hZ : ∀ i, 0 < Z i) (hN : 0 < N) (hm : chemical c (nuclear Z Y) N ρ < 0) :
    N < ∑ i, Z i := by
  let μ := chemical c (nuclear Z Y) N ρ
  have hv := molecule (fun i => (hZ i).le) Y
  obtain ⟨C, hC⟩ := h.toTrial.field_bdd
  have ht : Tendsto (fun b : ℝ => b) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hl : (1 - 1) * C < -μ := by simpa [μ] using hm
  obtain ⟨b, hb, hb'⟩ := (eventually_mem_nhdsWithin.and
    (((ht.sub_const 1).mul_const C).eventually (gt_mem_nhds hl))).exists
  have hpos : 1 < b := hb
  have hb₀ : 0 < b := one_pos.trans hpos
  have hb₁ : (b - 1) * C < -μ := hb'
  have k := h.toTrial.scale hb₀.le
  have hu : ∀ᵐ y ∂volume, (∀ i, y ≠ Y i) →
      nuclear Z Y y + field (fun _ => 0) y < field (fun x => b * ρ x) y → b * ρ y ≤ 0 := by
    filter_upwards [h.euler hc hv hN] with y hy
    intro _ hy'
    rw [field_scale, show field (fun _ => 0) y = 0 by simp [field]] at hy'
    have hneg : nuclear Z Y y - field ρ y + μ ≤ 0 := by
      linarith only [hy', hb₁, mul_le_mul_of_nonneg_left (hC y) (sub_nonneg.mpr hpos.le)]
    rw [hy, filling, max_eq_right hneg, mul_zero,
      Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero]
  have hle : ∀ᵐ x ∂volume, field (fun y => b * ρ y) x ≤ nuclear Z Y x := by
    filter_upwards [ae_away Y] with x hx
    simpa only [show field (fun _ => 0) x = 0 by simp [field], add_zero] using
      comparison hZ k Trial.zero hu hx
  have he := charge_le hZ k hle
  have hs : (∫ x, ρ x) = N :=
    sub_eq_zero.mp ((mul_eq_zero.mp (h.slack hc hv hN)).resolve_left hm.ne)
  rw [integral_const_mul, hs] at he
  exact (lt_mul_of_one_lt_left hN hpos).trans_le he

/-- The neutral molecule is precisely the endpoint with zero chemical potential. -/
theorem Minimizer.neutral (h : Minimizer c (nuclear Z Y) N ρ) (hc : 0 < c)
    (hZ : ∀ i, 0 < Z i) (hN : 0 < N) (hu : N ≤ ∑ i, Z i) :
    chemical c (nuclear Z Y) N ρ = 0 ↔ N = ∑ i, Z i := by
  have hz := fun i => (hZ i).le
  constructor
  · intro hm
    exact hu.eq_or_lt.resolve_right fun hl =>
      (h.ion hc hz hN (h.bound.trans_lt hl)).ne hm
  · intro he
    exact (h.nonpos hc (molecule hz Y) hN).eq_or_lt.resolve_right fun hm =>
      (h.negative_charge hc hZ hN hm).ne he

end
end DFT.Continuum.ThomasFermi
