/-
Copyright (c) 2026 Mihály A. Csirik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mihály A. Csirik, lean_dft contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Static three-dimensional Lindhard function

The inverse multiplier has fourth-order polynomial part and sixth-order coefficient
104/945. The global remainder is bounded by 256 times the smaller of z⁶ and z⁴.

## Main results

* `lindhard_sixth_coefficient` controls the local error and `lindhard_multiplier_bound` gives a global bound.
-/

noncomputable section

open Set

namespace DFT.Continuum.HEG.LinearResponse

def lindhard (z : ℝ) : ℝ :=
  if z = 0 then 1 else if z = 1 then 1 / 2
  else 1 / 2 + (1 - z ^ 2) / (4 * z) * Real.log |(1 + z) / (1 - z)|

def gradientMultiplier (z : ℝ) : ℝ := 1 + z ^ 2 / 3 + 8 * z ^ 4 / 45

def defect (z : ℝ) : ℝ := (lindhard z)⁻¹ - gradientMultiplier z

theorem defect_one : defect 1 = 22 / 45 := by norm_num [defect, lindhard, gradientMultiplier]

theorem lindhard_complement_series {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    HasSum (fun n : ℕ => x ^ (2 * n + 2) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) (1 - lindhard x) := by
  let f := fun n : ℕ => x ^ (2 * n) / (2 * (n : ℝ) + 1)
  let A := (2 * x)⁻¹ * (Real.log (1 + x) - Real.log (1 - x))
  have hlog := Real.hasSum_log_sub_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_pos hx])
  have h : HasSum f A := by
    convert hlog.mul_left ((2 * x)⁻¹) using 1
    funext n
    change x ^ (2 * n) / (2 * (n : ℝ) + 1) = (2 * x)⁻¹ * (2 * (1 / (2 * (n : ℝ) + 1)) * x ^ (2 * n + 1))
    rw [pow_succ]
    field_simp [hx.ne']
  have htail : HasSum (fun n => f (n + 1)) (A - 1) := by
    simpa [f] using (hasSum_nat_add_iff' (f := f) 1).2 h
  have H := (h.mul_left (x ^ 2 / 2)).sub (htail.mul_left (1 / 2 : ℝ))
  convert H using 1
  · funext n
    change _ = (x ^ 2 / 2) * f n - (1 / 2) * f (n + 1)
    dsimp [f]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    push_cast
    have ho₁ : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have ho₃ : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    rw [show 2 * ((n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 3 by ring]
    field_simp
    ring
  · have hm : 0 < 1 - x := sub_pos.mpr h1
    have hp : 0 < 1 + x := by linarith
    rw [lindhard, ite_eq_right hx.ne', ite_eq_right h1.ne, abs_of_pos (div_pos hp hm), Real.log_div hp.ne' hm.ne']
    dsimp [A]
    field_simp [hx.ne']
    ring

theorem lindhard_half_le {z : ℝ} (hz : 0 < z) (hu : z < 1) : 1 / 2 ≤ lindhard z := by
  have hm : 0 < 1 - z := by linarith
  have hq : 1 ≤ (1 + z) / (1 - z) := (le_div_iff₀ hm).mpr (by linarith)
  rw [lindhard, ite_eq_right hz.ne', ite_eq_right hu.ne, abs_of_pos (zero_lt_one.trans_le hq)]
  apply le_add_of_nonneg_right
  exact mul_nonneg (div_nonneg (by nlinarith [mul_pos hz hm]) (by positivity)) (Real.log_nonneg hq)

/-- The first three logarithmic coefficients give an eighth-order error bound. -/
private theorem inverse_sixth_remainder {z : ℝ} (hz : 0 < z) (hs : z ≤ 1 / 2) :
    |defect z - (104 / 945) * z ^ 6| ≤ 10 * z ^ 8 := by
  have series := lindhard_complement_series hz (by linarith)
  let w := fun n : ℕ => z ^ (2 * n + 2) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))
  let T := ∑' n : ℕ, w (n + 3)
  let P := gradientMultiplier z + (104 / 945) * z ^ 6
  let R := (823 / 14175 : ℝ) + (176 / 14175) * z ^ 2 + (104 / 33075) * z ^ 4
  have terms (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hT : 0 ≤ T := tsum_nonneg fun n => terms (n + 3)
  have hhalf : z ^ 2 ≤ 1 / 2 := by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hs)]
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)).mul_left (z ^ 8)
  have hsumm : Summable w := series.summable
  have hsplit := (hsumm.sum_add_tsum_nat_add 3).trans series.tsum_eq
  have first : ∑ i ∈ Finset.range 3, w i = z ^ 2 / 3 + z ^ 4 / 15 + z ^ 6 / 35 := by
    norm_num [Finset.sum_range_succ, w]
  rw [first] at hsplit
  have eqD : lindhard z = 1 - z ^ 2 / 3 - z ^ 4 / 15 - z ^ 6 / 35 - T := by dsimp only [T]; linarith only [hsplit]
  have major (n : ℕ) : w (n + 3) ≤ z ^ 8 * (1 / 2 : ℝ) ^ n := by
    have d : 1 ≤ (2 * ((n + 3 : ℕ) : ℝ) + 1) * (2 * ((n + 3 : ℕ) : ℝ) + 3) := by
      push_cast; nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    apply (div_le_self (by positivity : 0 ≤ z ^ (2 * (n + 3) + 2)) d).trans
    rw [show 2 * (n + 3) + 2 = 8 + 2 * n by omega, pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg z) hhalf n) (by positivity)
  have upper : T ≤ 2 * z ^ 8 := by
    have U := ((summable_nat_add_iff 3).mpr hsumm).tsum_le_tsum major geom.summable
    exact U.trans_eq (geom.tsum_eq.trans (by ring))
  have D := lindhard_half_le hz (by linarith)
  have z₁ : z ≤ 1 := by linarith
  have P₀ : 0 ≤ P := by dsimp [P, gradientMultiplier]; positivity
  have P₂ : P ≤ 2 := by
    dsimp [P, gradientMultiplier]
    linarith [pow_le_one₀ hz.le z₁ (n := 2), pow_le_one₀ hz.le z₁ (n := 4),
      pow_le_one₀ hz.le z₁ (n := 6)]
  have R₀ : 0 ≤ R := by dsimp [R]; positivity
  have R₁ : R ≤ 1 := by
    dsimp [R]; linarith [pow_le_one₀ hz.le z₁ (n := 2), pow_le_one₀ hz.le z₁ (n := 4)]
  have poly : 1 - lindhard z * P = z ^ 8 * R + T * P := by
    rw [eqD]; dsimp [P, R, gradientMultiplier]; ring
  have nonneg : 0 ≤ 1 - lindhard z * P := by rw [poly]; positivity
  have total : 1 - lindhard z * P ≤ 5 * z ^ 8 := by
    rw [poly]
    linarith [mul_le_mul upper P₂ P₀ (by positivity : 0 ≤ 2 * z ^ 8),
      mul_le_mul_of_nonneg_left R₁ (pow_nonneg hz.le 8)]
  have hD : 0 < lindhard z := by linarith
  have E : defect z - (104 / 945) * z ^ 6 = (1 - lindhard z * P) / lindhard z := by
    dsimp [defect, P]; field_simp [hD.ne']; ring
  rw [E, abs_of_nonneg (div_nonneg nonneg hD.le)]
  exact (div_le_iff₀ hD).mpr (total.trans (by
    nlinarith [mul_le_mul_of_nonneg_left D (by positivity : 0 ≤ 10 * z ^ 8)]))

private theorem inverse_remainder {z : ℝ} (hz : 0 < z) (hs : z ≤ 1 / 2) :
    |defect z| ≤ 10 * z ^ 6 := by
  have H := inverse_sixth_remainder hz hs
  have z₂ : z ^ 2 ≤ 1 / 2 := by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hs)]
  have z₈ : z ^ 8 ≤ z ^ 6 * (1 / 2) := by
    rw [show (8 : ℕ) = 6 + 2 by decide, pow_add]
    exact mul_le_mul_of_nonneg_left z₂ (pow_nonneg hz.le 6)
  have tri := abs_sub_le (defect z) ((104 / 945) * z ^ 6) 0
  simp only [sub_zero, abs_of_nonneg (show 0 ≤ (104 / 945 : ℝ) * z ^ 6 by positivity)] at tri
  linarith [pow_nonneg hz.le 6]

private def logRatio (x : ℝ) := Real.log (1 + x) - Real.log (1 - x)

private theorem ratio_deriv {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    HasDerivAt logRatio (2 / (1 - x ^ 2)) x := by
  have p : 0 < 1 + x := by linarith [hx.1]
  have m : 0 < 1 - x := sub_pos.mpr hx.2
  have H := (((hasDerivAt_id x).const_add 1).log p.ne').sub
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log m.ne')
  have nz : 1 - x ^ 2 ≠ 0 := by nlinarith [mul_pos p m]
  convert H using 1
  · rfl
  · simp only [id_eq, Pi.sub_apply, zero_sub]
    field_simp [nz, p.ne', m.ne']
    ring

private theorem from_zero {f d : ℝ → ℝ}
    (hd : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt f (d t) t)
    (hp : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ d t) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    f 0 ≤ f x := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (0 : ℝ) 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hp t (interior_subset ht))
  exact hm (by norm_num) hx hx.1

private theorem log_lower {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 2 * x ≤ logRatio x := by
  let f := fun t => logRatio t - 2 * t
  have der (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : HasDerivAt f (2 / (1 - t ^ 2) - 2) t := by
    simpa [f, Pi.sub_def] using (ratio_deriv ht).sub ((hasDerivAt_id t).const_mul 2)
  have nonneg (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ 2 / (1 - t ^ 2) - 2 := by
    have H : 0 < 1 - t ^ 2 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1 + t by linarith [ht.1])]
    apply sub_nonneg.mpr
    rw [le_div_iff₀ H]
    nlinarith [sq_nonneg t]
  have H := from_zero der nonneg hx
  simpa [f, logRatio] using H

private theorem cubic_remainder {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    0 ≤ 2 * x - (1 - x ^ 2) * logRatio x - 4 * x ^ 3 / 3 := by
  let f := fun t => 2 * t - (1 - t ^ 2) * logRatio t - 4 * t ^ 3 / 3
  have der (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : HasDerivAt f (2 * t * (logRatio t - 2 * t)) t := by
    have H := (((hasDerivAt_id t).const_mul 2).sub
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).mul (ratio_deriv ht))).sub
      ((((hasDerivAt_id t).pow 3).const_mul 4).div_const 3)
    have nz : 1 - t ^ 2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1 + t by linarith [ht.1])]
    convert H using 1
    · rfl
    · dsimp
      field_simp [nz]
      ring
  have H := from_zero der (fun t ht => mul_nonneg (mul_nonneg (by norm_num) ht.1)
    (sub_nonneg.mpr (log_lower ht))) hx
  simpa [f, logRatio] using H

/-- Beyond the Kohn anomaly the Lindhard function is bounded below by
the first term of its large-momentum expansion. -/
theorem lindhard_large {z : ℝ} (hz : 1 < z) : 1 / (3 * z ^ 2) ≤ lindhard z := by
  let x := z⁻¹
  have zp : 0 < z := by linarith
  have xp : 0 < x := inv_pos.mpr zp
  have xl : x < 1 := (inv_lt_one₀ zp).mpr hz
  have R := cubic_remainder (x := x) ⟨xp.le, xl⟩
  have hlog : Real.log |(1 + z) / (1 - z)| = logRatio x := by
    have hn : (1 + z) / (1 - z) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    rw [abs_of_neg hn, logRatio,← Real.log_div (by linarith : 1 + x ≠ 0) (sub_ne_zero.mpr xl.ne')]
    congr 1
    dsimp [x]
    field_simp [zp.ne', sub_ne_zero.mpr hz.ne]
    ring
  have weight : (1 - z ^ 2) / (4 * z) = -(1 - x ^ 2) / (4 * x) := by
    dsimp [x]
    field_simp
    ring
  have leading : 1 / (3 * z ^ 2) = x ^ 2 / 3 := by dsimp [x]; ring
  rw [leading, lindhard, ite_eq_right zp.ne', ite_eq_right hz.ne', hlog, weight]
  apply (mul_le_mul_iff_of_pos_right (show 0 < 4 * x by positivity)).mp
  field_simp [xp.ne'] at ⊢
  linarith only [R]

/-- Fourth-power control of the inverse-multiplier defect at large frequency. -/
theorem lindhard_defect_large {z : ℝ} (hz : 1 < z) : |defect z| ≤ 3 * z ^ 4 := by
  have bound := lindhard_large hz
  have zpos : 0 < z := by linarith
  have dpos : 0 < lindhard z := lt_of_lt_of_le (by positivity) bound
  have hi : (lindhard z)⁻¹ ≤ 3 * z ^ 2 := by
    have H := inv_anti₀ (show 0 < 1 / (3 * z ^ 2) by positivity) bound
    simpa using H
  have z₂ : 1 ≤ z ^ 2 := by nlinarith [sq_nonneg (z - 1)]
  have z₄ : z ^ 2 ≤ z ^ 4 := by nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr z₂)]
  unfold defect gradientMultiplier
  apply abs_le.mpr
  constructor <;> linarith [inv_pos.mpr dpos]

/-- The sixth-order inverse Lindhard coefficient with an explicit error on [0,1/2]. -/
theorem lindhard_sixth_coefficient {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ 1 / 2) :
    |defect z - (104 / 945) * z ^ 6| ≤ 10 * z ^ 8 := by
  rcases eq_or_lt_of_le hz with rfl | hz
  · norm_num [defect, lindhard, gradientMultiplier]
  · exact inverse_sixth_remainder hz hs

/-- Two terms of the logarithmic series fix the coefficients at zero. Beyond
the Fermi threshold the lower bound on D controls its reciprocal. -/
theorem lindhard_multiplier_bound {z : ℝ} (hz : 0 ≤ z) :
    |defect z| ≤ 256 * min (z ^ 6) (z ^ 4) := by
  rcases eq_or_lt_of_le hz with rfl | hz
  · norm_num [defect, lindhard, gradientMultiplier]
  by_cases hu : z < 1
  · have hsmall : z ^ 6 ≤ z ^ 4 := by
      rw [show (6 : ℕ) = 4 + 2 by decide, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz.le hu.le)
    rw [min_eq_left hsmall]
    by_cases hhalf : z ≤ 1 / 2
    · exact (inverse_remainder hz hhalf).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hz.le 6))
    · have hD := lindhard_half_le hz hu
      have hI : (lindhard z)⁻¹ ≤ 2 := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hD
      have G : gradientMultiplier z ≤ 2 := by
        unfold gradientMultiplier
        linarith [pow_le_one₀ hz.le hu.le (n := 2), pow_le_one₀ hz.le hu.le (n := 4)]
      have hg : 0 ≤ gradientMultiplier z := by unfold gradientMultiplier; positivity
      have hd : 0 ≤ (lindhard z)⁻¹ := inv_nonneg.mpr (by linarith)
      have bound : |defect z| ≤ 2 := abs_le.mpr ⟨by unfold defect; linarith, by unfold defect; linarith⟩
      have power := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_of_not_ge hhalf) 6
      norm_num at power
      linarith
  · have h1 : 1 ≤ z := le_of_not_gt hu
    rcases eq_or_lt_of_le h1 with rfl | h1
    · norm_num [defect_one]
    have h6 : z ^ 4 ≤ z ^ 6 := by
      rw [show (6 : ℕ) = 4 + 2 by decide, pow_add]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1.le)
    rw [min_eq_right h6]
    exact (lindhard_defect_large h1).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end DFT.Continuum.HEG.LinearResponse
