/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import ForMathlib.MeasureTheory.Integral.IntervalIntegral.UniformMesh

/-!
# Resolvents in two transverse metallic bands

## Main results

* `uniform` gives a bound independent of frequency and momentum mesh.
* `band_limit` computes the continuum momentum integral.
* `factorization` evaluates the two propagators at arbitrary momentum shifts.
-/

namespace QM.Green.Migdal
open Filter Topology MeasureTheory Set
open scoped Real
noncomputable section

def lorentz (a x : ℝ) := a / (a ^ 2 + x ^ 2)

def band (N : ℕ) (a : ℝ) :=
  (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, lorentz a (((j + 1 : ℕ) : ℝ) / N)

def bulk (a : ℝ) := Real.arctan (1 / a)

variable {a b : ℝ} {N : ℕ}

private lemma regular (ha : a ≠ 0) : Continuous (lorentz a) := by
  unfold lorentz
  fun_prop (disch := intro x; positivity)

private lemma primitive (ha : a ≠ 0) (u v : ℝ) :
    ∫ x in u..v, lorentz a x = Real.arctan (v / a) - Real.arctan (u / a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.arctan (x / a))
    _ ((regular ha).intervalIntegrable _ _)
  intro x _
  convert (Real.hasDerivAt_arctan (x / a)).comp x ((hasDerivAt_id' x).div_const a) using 1
  · rfl
  unfold lorentz
  have he : 0 < 1 + (x / a) ^ 2 := by positivity
  have hh : 0 < a ^ 2 + x ^ 2 := by positivity
  field_simp

theorem band_limit (ha : a ≠ 0) : Tendsto (fun N => band N a) atTop (𝓝 (bulk a)) := by
  have he := intervalIntegral.tendsto_rightEndpoint ((regular ha).continuousOn)
  rw [primitive ha, zero_div, Real.arctan_zero, sub_zero] at he
  exact he

private lemma positive_bound (ha : 0 < a) (hn : 0 < N) : band N a ≤ π / 2 := by
  let x (j : ℕ) := (j : ℝ) / N
  let f (j : ℕ) := Real.arctan (x j / a)
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have step (j : ℕ) : x (j + 1) - x j = 1 / (N : ℝ) := by simp [x, add_div]
  unfold band
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range N, (f (j + 1) - f j) := by
      apply Finset.sum_le_sum
      intro j _
      have hj : x j ≤ x (j + 1) := sub_nonneg.mp ((step j).symm ▸ (one_div_pos.mpr hn').le)
      have he := intervalIntegral.integral_mono_on (μ := volume) hj
        (intervalIntegrable_const (c := lorentz a (x (j + 1))))
        ((regular ha.ne').intervalIntegrable _ _) (by
          intro y hy
          have hy' := (show 0 ≤ x j by unfold x; positivity).trans hy.1
          exact div_le_div_of_nonneg_left ha.le (by positivity)
            (add_le_add le_rfl (pow_le_pow_left₀ hy' hy.2 2)))
      rw [intervalIntegral.integral_const, step, smul_eq_mul, primitive ha.ne'] at he
      exact he
    _ ≤ _ := by
      rw [Finset.sum_range_sub]
      simpa [f, x] using (Real.arctan_lt_pi_div_two (x N / a)).le

theorem uniform (N : ℕ) (a : ℝ) : |band N a| ≤ π / 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · simpa [band] using (half_pos Real.pi_pos).le
  rcases eq_or_ne a 0 with rfl | ha
  · simpa [band, lorentz] using (half_pos Real.pi_pos).le
  refine le_trans ?_ (positive_bound (abs_pos.mpr ha) hn)
  unfold band
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  simp [lorentz, abs_div, abs_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg (((j : ℝ) + 1) / N)))]

abbrev Axis (N : ℕ) := Fin N ⊕ Fin N

def energy (N : ℕ) : Axis N → ℝ :=
  Sum.elim (fun j => (((j.val + 1 : ℕ) : ℝ) / N)) (fun j => -(((j.val + 1 : ℕ) : ℝ) / N))

def line (a e : ℝ) : ℂ := (Complex.I * (a : ℂ) - e)⁻¹

private lemma pair (a x : ℝ) :
    line a x + line a (-x) = -2 * Complex.I * (lorentz a x : ℂ) := by
  have hi : (line a x).im = -a / (x * x + a * a) := by
    simp [line, Complex.inv_im, Complex.normSq_apply]
  apply Complex.ext
  · simp [line, Complex.inv_re, Complex.normSq_apply]
    ring
  · rw [Complex.add_im, hi,
      show (line a (-x)).im = -a / (x * x + a * a) by
        simp [line, Complex.inv_im, Complex.normSq_apply]]
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat,
      Complex.I_re, mul_zero, Complex.im_ofNat, Complex.I_im, mul_one, sub_self, Complex.ofReal_im,
      add_zero, Complex.ofReal_re, zero_add, lorentz]
    ring

lemma one_line (P : Equiv.Perm (Axis N)) (a : ℝ) :
    (1 / (2 * N : ℂ)) * ∑ i, line a (energy N (P i)) =
      -Complex.I * (band N a : ℂ) := by
  rw [Equiv.sum_comp P (fun i => line a (energy N i)), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  simp only [energy, Sum.elim_inl, Sum.elim_inr, pair, ← Finset.mul_sum]
  rw [← Complex.ofReal_sum, Fin.sum_univ_eq_sum_range
    (fun j => lorentz a (((j + 1 : ℕ) : ℝ) / N))]
  unfold band
  push_cast
  ring

/-- Independent momentum coordinates of the two bands. The two
permutations include arbitrary translations in the Brillouin mesh. -/
def triangle (P S : Equiv.Perm (Axis N)) (a b : ℝ) : ℂ :=
  (1 / (2 * N : ℂ)) ^ 2 *
    ∑ i, ∑ j, line a (energy N (P i)) * line b (energy N (S j))

theorem factorization (P S : Equiv.Perm (Axis N)) (a b : ℝ) :
    triangle P S a b = -(band N a * band N b : ℝ) := by
  rw [triangle, ← Finset.sum_mul_sum, sq, mul_mul_mul_comm, one_line, one_line]
  push_cast
  linear_combination (band N a : ℂ) * (band N b : ℂ) * Complex.I_sq

end
end QM.Green.Migdal
