/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The dipole term of the neutral Coulomb interaction

## Main results

* `neutralCoulomb_dipole_error` controls the combined repulsions and attractions
  when both electrons stay within half the internuclear separation in total.
-/

namespace QM.Dispersion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def quadraticCoulomb (n z : E) : ℝ :=
  1 - inner ℝ n z + (3 * (inner ℝ n z) ^ 2 - ‖z‖ ^ 2) / 2

private theorem invDist_quadratic {n : E} (hn : ‖n‖ = 1) (z : E) (hz : ‖z‖ ≤ 1 / 2) :
    |1 / ‖n + z‖ - quadraticCoulomb n z| ≤ 4 * ‖z‖ ^ 3 := by
  let d := ‖n + z‖ - 1
  let a := inner ℝ n z
  let t := ‖z‖
  have ht : 0 ≤ t := norm_nonneg _
  have hd : |d| ≤ t := by simpa [d, hn, t] using abs_norm_sub_norm_le (n + z) n
  have ha : |a| ≤ t := by simpa [a,t,hn] using abs_real_inner_le_norm n z
  have hdt := abs_le.mp hd
  have hdpos : 0 < 1 + d := by dsimp [t] at hdt; linarith
  have eqn : (1 + d)^2 = 1 + 2*a + t^2 := by
    simpa [d,a,t,hn] using norm_add_sq_real n z
  have hsq : d ^ 2 ≤ t ^ 2 := by nlinarith only [sq_abs d, mul_self_le_mul_self (abs_nonneg d) hd]
  have hdiff : |d - a| ≤ t ^ 2 / 2 := by
    rw [abs_of_nonneg (by nlinarith only [eqn, hsq] : 0 ≤ d - a)]
    nlinarith only [eqn, sq_nonneg d]
  have hsum : |d + a| ≤ 2*t := (abs_add_le ..).trans (by linarith)
  have he : 1 / (1 + d) - (1 - a + (3*a^2 - t^2)/2) =
      3/2 * ((d-a)*(d+a)) - d^3 / (1+d) := by
    field_simp
    linear_combination -(1+d) * eqn
  change |1 / ‖n + z‖ - (1 - a + (3*a^2 - t^2)/2)| ≤ 4*t^3
  rw [show ‖n + z‖ = 1 + d by dsimp [d]; ring, he]
  apply (abs_sub ..).trans
  simp only [abs_mul, abs_div, abs_pow, abs_of_pos hdpos, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hp := mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
  have hc : |d|^3 / (1+d) ≤ 2*t^3 := by
    apply (div_le_iff₀ hdpos).2
    have hh : 1/2 ≤ 1+d := by change t ≤ 1/2 at hz; linarith
    nlinarith only [pow_le_pow_left₀ (abs_nonneg d) hd 3,
      mul_le_mul_of_nonneg_right hh (show 0 ≤ t^3 by positivity)]
  nlinarith only [hp, hc, show 0 ≤ t^3 by positivity]

private theorem neutral_unit {n : E} (hn : ‖n‖ = 1) (x y : E) (hl : ‖x‖ + ‖y‖ ≤ 1/2) :
    |1 + 1/‖n + (y-x)‖ - 1/‖n + -x‖ - 1/‖n+y‖ -
      (inner ℝ x y - 3 * inner ℝ n x * inner ℝ n y)| ≤ 8*(‖x‖+‖y‖)^3 := by
  have hsub : ‖y-x‖ ≤ ‖x‖+‖y‖ := (norm_sub_le ..).trans_eq (add_comm ..)
  have hq : 1 + quadraticCoulomb n (y-x) - quadraticCoulomb n (-x) - quadraticCoulomb n y =
      inner ℝ x y - 3 * inner ℝ n x * inner ℝ n y := by
    simp [quadraticCoulomb, inner_sub_right, norm_sub_sq_real, real_inner_comm y x]
    ring
  rw [← hq]
  set e := fun z : E => 1/‖n+z‖ - quadraticCoulomb n z
  have he : 1 + 1/‖n+(y-x)‖ - 1/‖n + -x‖ - 1/‖n+y‖ -
      (1 + quadraticCoulomb n (y-x) - quadraticCoulomb n (-x) - quadraticCoulomb n y) =
      e (y-x) - e (-x) - e y := by dsimp [e]; ring
  rw [he]
  have hy := invDist_quadratic hn y (by linarith [norm_nonneg x])
  have hx := invDist_quadratic hn (-x) (by rw [norm_neg]; linarith [norm_nonneg y])
  rw [norm_neg] at hx
  have hz := invDist_quadratic hn (y-x) (hsub.trans hl)
  have hb := pow_le_pow_left₀ (norm_nonneg _) hsub 3
  calc |e (y-x) - e (-x) - e y| ≤ (|e (y-x)| + |e (-x)|) + |e y| :=
        (abs_sub ..).trans (add_le_add_left (abs_sub ..) _)
       _ ≤ _ := by dsimp [e]; nlinarith only [hx,hy,hz,hb,
                    mul_nonneg (sq_nonneg ‖x‖) (norm_nonneg y),
                    mul_nonneg (sq_nonneg ‖y‖) (norm_nonneg x)]

/-- Explicit dipole approximation to the full interatomic interaction at separation
`R`, in electron coordinates relative to their respective nuclei. -/
theorem neutralCoulomb_dipole_error {R : ℝ} (hR : 0 < R) {n : E} (hn : ‖n‖ = 1)
    (x y : E) (hl : 2*(‖x‖+‖y‖) ≤ R) :
    |1/R + 1/‖R • n + (y-x)‖ - 1/‖R • n - x‖ - 1/‖R • n + y‖ -
      (inner ℝ x y - 3 * inner ℝ n x * inner ℝ n y)/R^3| ≤ 8*(‖x‖+‖y‖)^3/R^4 := by
  have hnorm (z : E) : ‖R⁻¹ • z‖ = ‖z‖ / R := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hR, div_eq_inv_mul]
  have hnz (z : E) : ‖n + R⁻¹ • z‖ = ‖R • n + z‖ / R := by
    rw [← hnorm, smul_add, inv_smul_smul₀ hR.ne']
  have h := neutral_unit hn (R⁻¹ • x) (R⁻¹ • y) (by
    simp only [hnorm, ← add_div]; apply (div_le_iff₀ hR).2; linarith)
  rw [← smul_sub, ← smul_neg, hnz, hnz, hnz, ← sub_eq_add_neg, hnorm, hnorm] at h
  simp only [real_inner_smul_left, real_inner_smul_right] at h
  apply (mul_le_mul_iff_right₀ hR).mp
  rw [show ∀ z : ℝ, R * |z| = |R*z| from fun z => by rw [abs_mul, abs_of_pos hR]]
  convert h using 1
  · congr 1
    simp only [div_div_eq_mul_div, one_div]
    field_simp
  · field_simp

end QM.Dispersion
