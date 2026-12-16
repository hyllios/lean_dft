/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Functional

/-!
# Phase errors within a grid cell

A coordinate contributes at most its frequency times the cell
width. Cauchy--Schwarz then gives a squared error controlled by
the kinetic symbol, with a constant depending on particle number.

## Main results

* `phase` gives the pointwise estimate.
* `mode_error` converts it to the error of one sampled mode.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open Finset
open scoped ENNReal Real ComplexConjugate InnerProductSpace

variable {N n spin b : ℕ}

lemma offset_bounds (b : ℕ) (x : UnitAddCircle) :
    0 ≤ offset b x ∧ offset b x ≤ 1 / (sites b : ℝ) :=
  ⟨div_nonneg (AddCircle.measurableEquivIco 1 0 (sites b • x)).property.1 (sites_pos b).le,
    div_le_div_of_nonneg_right
      (by simpa using (AddCircle.measurableEquivIco 1 0 (sites b • x)).property.2.le)
      (sites_pos b).le⟩

private lemma product (f : Fin N → ℂ) (hf : ∀ i, ‖f i‖ = 1) (s : Finset (Fin N)) :
    ‖∏ i ∈ s, f i - 1‖ ≤ ∑ i ∈ s, ‖f i - 1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha,
      show f a * ∏ i ∈ s, f i - 1 = (f a - 1) + f a * (∏ i ∈ s, f i - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hf, one_mul]
    exact add_le_add le_rfl ih

private lemma one_phase (b : ℕ) (x : UnitAddCircle) (k : ℤ) :
    (sites b : ℝ) * ‖fourier k (offset b x : UnitAddCircle) - 1‖ ≤ |2 * π * k| := by
  rw [fourier_coe_apply]
  have he : 2 * (π : ℂ) * Complex.I * (k : ℂ) * ↑(offset b x) / (↑(1 : ℝ) : ℂ) =
      Complex.I * ↑(2 * π * k * offset b x) := by
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos
    (by norm_num : (0 : ℝ) < 2)]
  have hs := sites_pos b
  have ho := offset_bounds b x
  calc
    _ ≤ (sites b : ℝ) * (2 * |2 * π * k * offset b x / 2|) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)) hs.le
    _ = |2 * π * k| * (offset b x * sites b) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg ho.1]
      ring
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) ((le_div_iff₀ hs).mp ho.2)

lemma phase (b : ℕ) (x : UnitAddTorus (Fin N)) (k : Fin N → ℤ) :
    (sites b : ℝ) ^ 2 * ‖mFourier k (snap b x) - mFourier k x‖ ^ 2 ≤ N * kSq k := by
  let y : UnitAddTorus (Fin N) := fun i => (offset b (x i) : UnitAddCircle)
  have he : snap b x + y = x := by ext i; exact sub_add_cancel _ _
  have hid : mFourier k (snap b x) - mFourier k x =
      mFourier k (snap b x) * (1 - mFourier k y) := by
    rw [mul_sub, mul_one, ← character_add, he]
  rw [hid, norm_mul, character_norm, one_mul, norm_sub_rev, ← mul_pow]
  have hp := product (fun i => fourier (k i) (y i)) (by simp [fourier_apply]) univ
  have hh : (sites b : ℝ) * ‖mFourier k y - 1‖ ≤ ∑ i, |2 * π * k i| := by
    refine (mul_le_mul_of_nonneg_left hp (sites_pos b).le).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ => one_phase b (x i) (k i)
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
  simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs, mul_pow, kSq, mul_sum] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N => (1 : ℝ)) (fun i => |2 * π * k i|)

lemma mode_error (b : ℕ) (k : Fin N → ℤ) :
    (sites b : ℝ) ^ 2 * ‖mode b k - torusBasis k‖ ^ 2 ≤ N * kSq k := by
  rw [torusBasis_apply, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  have he : (∫ _ : UnitAddTorus (Fin N), (N : ℝ) * kSq k ∂torusMeasure _) = N * kSq k :=
    by simp
  conv_rhs => rw [← he]
  apply integral_mono_ae
  · exact (L2.integrable_inner _ _).const_mul _
  · exact integrable_const _
  filter_upwards [Lp.coeFn_sub (mode b k) ((mFourier k).toLp 2 (torusMeasure _) ℂ),
    mode_ae b k, (mFourier k).coeFn_toLp (p := 2) (𝕜 := ℂ) (torusMeasure _)]
    with x hs hc hx
  rw [real_inner_self_eq_norm_sq, hs, Pi.sub_apply, hc, hx]
  exact phase b x k

end

end DFT.Continuum.Torus.Grid.Singular
