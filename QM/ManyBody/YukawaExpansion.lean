/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
module

public import QM.ManyBody.YukawaFock
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Long-wavelength expansion of the screened response

## Main results

* `yukawaShell_eq_average` removes the vertex singularity at zero displacement.
* `yukawaFockSlope_sq_eq` gives the closed form of the Fock slope at positive energy.
* `fermiOccupationMass_expansion` controls the free-bubble normalization through fourth order.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Metric Filter
open scoped ENNReal Topology

namespace QM.ManyBody

private theorem radius_bounds {q t : ℝ} (ht : t ∈ Icc 0 1) (hq : q ^ 2 ≤ 1) :
    1 - t*(1-t)*q^2/2 - q^4/32 ≤ fermiShellRadius q t ∧
    fermiShellRadius q t ≤ 1 - t*(1-t)*q^2/2 := by
  let x := t*(1-t)*q^2
  have ht' : 0 ≤ t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hx : 0 ≤ x := mul_nonneg ht' (sq_nonneg _)
  have hx' : x ≤ q^2/4 := by
    dsimp [x]
    nlinarith [mul_nonneg (sq_nonneg (t-1/2)) (sq_nonneg q)]
  let R := fermiShellRadius q t
  have hR : 0 ≤ R := sqrt_nonneg _
  have hs : R^2 = 1-x := Real.sq_sqrt (by linarith)
  have hu : R ≤ 1 := by nlinarith
  have hd : 1-R ≤ x := by nlinarith [mul_nonneg hR (sub_nonneg.mpr hu)]
  have he : (1-R)^2 ≤ (q^2/4)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hu) (hd.trans hx') 2
  change 1-x/2-q^4/32 ≤ R ∧ R ≤ 1-x/2
  constructor <;> nlinarith [sq_nonneg (1-R)]

/-- On the unit momentum scale the error in the bare occupation mass after its
quadratic correction is at most `π q⁴/16`. -/
theorem fermiOccupationMass_expansion {Q : Space 3} (hQ : Q ≠ 0) (hq : ‖Q‖ ≤ 1) :
    |(∫ k, fermiOccupationQuotient Q k) - 2*π*(1-‖Q‖^2/12)| ≤ π*‖Q‖^4/16 := by
  let q := ‖Q‖
  let P (t : ℝ) := 1-t*(1-t)*q^2/2
  let R := fermiShellRadius q
  have hp : Continuous P := by dsimp [P]; fun_prop
  have hr : Continuous R := by change Continuous (fun t : ℝ => sqrt (1-t*(1-t)*q^2)); fun_prop
  have H (t : ℝ) (ht : t ∈ Icc 0 1) := radius_bounds (q := q) ht
    (by dsimp [q]; nlinarith [norm_nonneg Q, sq_nonneg (1-‖Q‖),
      mul_nonneg (sub_nonneg.mpr hq) (by positivity : 0 ≤ 1+‖Q‖)])
  have hP : (∫ t in (0:ℝ)..1, P t) = 1-q^2/12 := by
    have d (t : ℝ) : HasDerivAt (fun s : ℝ => s-(s^2/2-s^3/3)*q^2/2) (P t) t := by
      convert (hasDerivAt_id t).sub (((((hasDerivAt_pow 2 t).div_const 2).sub
        ((hasDerivAt_pow 3 t).div_const 3)).mul_const (q^2)).div_const 2) using 1 <;>
        first | rfl | (dsimp [P]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (hp.intervalIntegrable _ _)]
    ring
  have hu : (∫ t in (0:ℝ)..1, R t) ≤ ∫ t in (0:ℝ)..1, P t :=
    intervalIntegral.integral_mono_on zero_le_one (hr.intervalIntegrable 0 1)
    (hp.intervalIntegrable 0 1) (fun t ht => (H t ht).2)
  have hl : (∫ t in (0:ℝ)..1, P t - q^4/32) ≤ ∫ t in (0:ℝ)..1, R t :=
    intervalIntegral.integral_mono_on zero_le_one
    ((hp.sub continuous_const).intervalIntegrable 0 1) (hr.intervalIntegrable 0 1)
    (fun t ht => (H t ht).1)
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, hP] at hl
  rw [hP] at hu
  rw [integral_fermiOccupationQuotient_eq hQ (by linarith)]
  change |2*π*(∫ t in (0:ℝ)..1, R t) - 2*π*(1-q^2/12)| ≤ π*q^4/16
  simp only [sub_zero, smul_eq_mul, one_mul] at hl
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hu pi_pos.le,
    mul_le_mul_of_nonneg_left hl pi_pos.le]

/-- Averaging translated logarithms on a fixed interval removes the apparent
singularity of the vertex at concentric shells. -/
theorem yukawaShell_eq_average {a R S : ℝ} (ha : 0 < a) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (h : ℝ) :
    yukawaShell a R S h = π^2/2 * ∫ w in (-1:ℝ)..1,
      (log (a^2+(h*w+(R+S))^2) - log (a^2+(h*w+(R-S))^2)) := by
  let F (r : ℝ) := log (a^2+r^2)
  have hc : Continuous F := by
    unfold F
    exact Continuous.log (by fun_prop) (fun r => (by positivity : 0 < a^2+r^2).ne')
  let b := R+S
  let l := |R-S|
  have hle : l ≤ b := abs_le.mpr ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have he (r : ℝ) : F (-r) = F r := by simp [F]
  have hc' (v : ℝ) : Continuous (fun w : ℝ => F (h*w+v)) := hc.comp (by fun_prop)
  have habs : (∫ w in (-1:ℝ)..1, F (h*w+l)) = ∫ w in (-1:ℝ)..1, F (h*w+(R-S)) := by
    by_cases hz : 0 ≤ R-S
    · simp [l, abs_of_nonneg hz]
    · have hneg : l = -(R-S) := abs_of_neg (lt_of_not_ge hz)
      rw [hneg]
      have hflip := intervalIntegral.integral_comp_mul_left
        (a := (-1:ℝ)) (b := 1) (fun w : ℝ => F (h*w+(R-S))) (c := -1) (by norm_num)
      norm_num [intervalIntegral.integral_symm (1:ℝ) (-1)] at hflip
      rw [intervalIntegral.integral_symm (1:ℝ) (-1), intervalIntegral.integral_symm (1:ℝ) (-1)
        (f := fun w => F (h*w+(R-S))), ← hflip]
      congr 1
      apply intervalIntegral.integral_congr
      intro w _
      change F (h*w+ -(R-S)) = F (-(h*w)+(R-S))
      rw [← he (h*w+ -(R-S))]
      congr 1
      ring
  change yukawaShell a R S h = π^2/2 * ∫ w in (-1:ℝ)..1, (F (h*w+b)-F (h*w+(R-S)))
  rw [intervalIntegral.integral_sub ((hc' _).intervalIntegrable _ _)
    ((hc' _).intervalIntegrable _ _), ← habs]
  unfold yukawaShell
  split_ifs with hh
  · subst h
    simp only [zero_mul, zero_add, intervalIntegral.integral_const, smul_eq_mul]
    rw [Real.log_div (by positivity) (by positivity)]
    dsimp [F,b,l]
    ring
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
    have eq (r : ℝ) : log ((a^2+(r+h)^2)/(a^2+(r-h)^2)) = F (r+h)-F (r+(-h)) := by
      rw [Real.log_div (by positivity) (by positivity)]
      simp [F,sub_eq_add_neg]
    simp_rw [eq]
    have hcadd (v : ℝ) : Continuous (fun w : ℝ => F (w+v)) := hc.comp (by fun_prop)
    rw [intervalIntegral.integral_sub ((hcadd h).intervalIntegrable _ _)
      ((hcadd (-h)).intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_interval_sub_interval_comm' (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_comp_mul_add F hh, intervalIntegral.integral_comp_mul_add F hh]
    simp only [mul_neg_one, mul_one, smul_eq_mul, add_comm (-h), add_comm h]
    dsimp [b,l]
    field_simp

/-- At positive momentum the radial Fock slope has a closed form in logarithms. -/
theorem yukawaFockSlope_sq_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    yukawaFockSlope a (r^2) = π * (-1/r^2 + (1+a^2+r^2)/(4*r^3) *
      log ((a^2+(r+1)^2)/(a^2+(r-1)^2))) := by
  let b := 1+a^2+r^2
  let c := 2*r
  have hc : 0 < c := by dsimp [c]; positivity
  have hbc : c < b := by dsimp [b,c]; nlinarith [sq_pos_of_pos ha, sq_nonneg (r-1)]
  have hp (v : ℝ) (hv : v ∈ Icc 0 1) : 0 < b+c*v ∧ 0 < b-c*v :=
    ⟨by linarith [mul_nonneg hc.le hv.1], by linarith [mul_nonneg hc.le (sub_nonneg.mpr hv.2)]⟩
  let f (v : ℝ) := v^2/((b+c*v)*(b-c*v))
  let P (v : ℝ) := -v/c^2 + b/(2*c^3)*(log (b+c*v)-log (b-c*v))
  have hd (v : ℝ) (hv : v ∈ Icc 0 1) : HasDerivAt P (f v) v := by
    have d := (hasDerivAt_id v).const_mul c
    have dp := (d.const_add b).log (hp v hv).1.ne'
    have dm := (d.const_sub b).log (hp v hv).2.ne'
    convert (((hasDerivAt_id v).neg.div_const (c^2)).add
      ((dp.sub dm).const_mul (b/(2*c^3)))) using 1
    · rfl
    change v^2/((b+c*v)*(b-c*v)) = -1/c^2 + b/(2*c^3)*(c*1/(b+c*v)- -(c*1)/(b-c*v))
    obtain ⟨hplus,hminus⟩ := hp v hv
    generalize hX : b+c*v = X at hplus ⊢
    generalize hY : b-c*v = Y at hminus ⊢
    field_simp [hc.ne', hplus.ne', hminus.ne']
    rw [← hX, ← hY]
    ring
  have hf : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun v hv => mul_ne_zero (hp v hv).1.ne' (hp v hv).2.ne'
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le zero_le_one] using hd)
    (hf.intervalIntegrable_of_Icc zero_le_one)
  have he (v : ℝ) : (1+a^2+r^2)^2-4*r^2*v^2 = (b+c*v)*(b-c*v) := by dsimp [b,c]; ring
  unfold yukawaFockSlope
  simp_rw [he]
  change 4*π*(∫ v in (0:ℝ)..1, f v) = _
  rw [hi]
  simp only [P,mul_zero,add_zero,sub_zero,sub_self,mul_one,neg_zero,zero_div,mul_zero]
  rw [← log_div (by simpa using (hp 1 ⟨zero_le_one,le_rfl⟩).1.ne')
      (by have := (hp 1 ⟨zero_le_one,le_rfl⟩).2.ne'; simpa using this),
    show b+c = a^2+(r+1)^2 by dsimp [b,c]; ring,
    show b-c = a^2+(r-1)^2 by dsimp [b,c]; ring]
  dsimp [b,c]
  ring

end QM.ManyBody
