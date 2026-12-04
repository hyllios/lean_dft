/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.PSeries

/-!
# Even moments of the zero-dimensional quartic model

For the weight proportional to `exp (-a * x²/2 - g * x⁴/4)`, integration by parts relates
the moments `u k` of `x^(2 * k)`. Normalization and the recurrence leave `u 1` free.

## Main results

* `quarticMoments_unique`: nonnegativity at all orders determines this free parameter
  when both coefficients are positive.
* `quarticMoments_iff_eq_integral`: the unique solution consists of the normalized
  real-line moments.
-/

public section

namespace QM.Green

private abbrev QuarticRecurrence (a g : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, g * u (k + 2) + a * u (k + 1) = (2 * (k : ℝ) + 1) * u k

/-- Two nonnegative solutions starting at one cannot have strictly ordered second moments. -/
private lemma quarticMoments_not_lt {a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    {u v : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hu₀ : u 0 = 1) (hv₀ : v 0 = 1)
    (hrec : QuarticRecurrence a g u) (hrec' : QuarticRecurrence a g v) :
    ¬ v 1 < u 1 := by
  intro hlt
  let δ := u 1 - v 1
  have hδ : 0 < δ := sub_pos.mpr hlt
  let P : ℕ → ℝ := Nat.rec 1 fun j p => (4 * (j : ℝ) + 1) * p / g
  have hP (j : ℕ) : P (j + 1) = (4 * (j : ℝ) + 1) * P j / g := rfl
  have hpos (j : ℕ) : 0 < P j := by
    induction j with
    | zero => exact zero_lt_one
    | succ j ih => rw [hP]; positivity
  -- Subtraction reverses the order on alternate steps of the recurrence.
  have gaps (j : ℕ) : u (2 * j) ≤ v (2 * j) ∧
      δ * P j ≤ u (2 * j + 1) - v (2 * j + 1) := by
    induction j with
    | zero => simp [P, δ, hu₀, hv₀]
    | succ j ih =>
      have he := hrec (2 * j)
      have he' := hrec' (2 * j)
      have ho := hrec (2 * j + 1)
      have ho' := hrec' (2 * j + 1)
      push_cast at he he' ho ho'
      have hgap := (mul_pos hδ (hpos j)).le.trans ih.2
      have even : u (2 * j + 2) ≤ v (2 * j + 2) := by
        apply le_of_mul_le_mul_left (a := g) _ hg
        nlinarith [mul_nonneg ha.le hgap,
          mul_nonneg (show 0 ≤ 2 * (2 * (j : ℝ)) + 1 by positivity) (sub_nonneg.mpr ih.1)]
      rw [Nat.mul_succ, hP]
      refine ⟨even, ?_⟩
      rw [← mul_div_assoc, div_le_iff₀ hg]
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr even),
        mul_nonneg (show 0 ≤ 4 * (j : ℝ) + 3 by positivity) (sub_nonneg.mpr ih.2),
        mul_pos hδ (hpos j)]
  -- Each pair of steps costs at least a harmonic increment in u(2j)/P(j).
  have step (j : ℕ) : u (2 * (j + 1)) / P (j + 1) + a * δ / (4 * (j : ℝ) + 1) ≤
      u (2 * j) / P j := by
    have he := hrec (2 * j)
    push_cast at he
    have hodd : δ * P j ≤ u (2 * j + 1) := by linarith [(gaps j).2, hv (2 * j + 1)]
    rw [Nat.mul_succ, hP]
    have hK : 0 < 4 * (j : ℝ) + 1 := by positivity
    field_simp [hK.ne', (hpos j).ne', hg.ne']
    apply div_le_div_of_nonneg_right _ (hpos j).le
    nlinarith only [he, mul_nonneg ha.le (sub_nonneg.mpr hodd)]
  let c := a * δ / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have budget (n : ℕ) :
      u (2 * n) / P n + c * ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1)) ≤ 1 := by
    induction n with
    | zero => simp [P, hu₀]
    | succ n ih =>
      have hcost : c * (1 / ((n : ℝ) + 1)) ≤ a * δ / (4 * n + 1) := by
        dsimp [c]
        rw [show a * δ / 4 * (1 / ((n : ℝ) + 1)) = a * δ / (4 * n + 4) by
          rw [div_mul_div_comm, mul_one, mul_add, mul_one]]
        exact div_le_div_of_nonneg_left (mul_pos ha hδ).le (by positivity) (by linarith)
      rw [Finset.sum_range_succ, mul_add c]
      linarith [step n]
  obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop (1 / c))).exists
  have large := (div_lt_iff₀ hc).mp hn
  nlinarith [budget n, div_nonneg (hu (2 * n)) (hpos n).le]

/-- At positive quadratic and quartic coupling, the normalized even moment recurrence
has at most one solution nonnegative at every order. -/
theorem quarticMoments_unique {a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    {u v : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hu₀ : u 0 = 1) (hv₀ : v 0 = 1)
    (hrec : ∀ k : ℕ, g * u (k + 2) + a * u (k + 1) = (2 * (k : ℝ) + 1) * u k)
    (hrec' : ∀ k : ℕ, g * v (k + 2) + a * v (k + 1) = (2 * (k : ℝ) + 1) * v k) :
    u = v := by
  have h₁ := le_antisymm (not_lt.mp (quarticMoments_not_lt ha hg hu hv hu₀ hv₀ hrec hrec'))
    (not_lt.mp (quarticMoments_not_lt ha hg hv hu hv₀ hu₀ hrec' hrec))
  funext k
  induction k using Nat.twoStepInduction with
  | zero => exact hu₀.trans hv₀.symm
  | one => exact h₁
  | more k ih ih' =>
    have h := hrec k
    rw [ih, ih'] at h
    exact mul_left_cancel₀ hg.ne' (add_right_cancel (h.trans (hrec' k).symm))

open MeasureTheory

private noncomputable abbrev quarticWeight (a g x : ℝ) :=
  Real.exp (-a * x ^ 2 / 2 - g * x ^ 4 / 4)

private lemma integrable_quarticMoment {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * quarticWeight a g x) := by
  have gaussian : Integrable (fun x : ℝ => x ^ n * Real.exp (-(a / 2) * x ^ 2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (show 0 < a / 2 by positivity)
        (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  apply gaussian.mono (by unfold quarticWeight; fun_prop)
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), quarticWeight]
  gcongr
  nlinarith [mul_nonneg hg.le (show 0 ≤ x ^ 4 by positivity)]

/-- Nonnegative normalized solutions of the recurrence are precisely the even moments
of the positive real-line quartic weight. -/
theorem quarticMoments_iff_eq_integral {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (u : ℕ → ℝ) :
    ((∀ k, 0 ≤ u k) ∧ u 0 = 1 ∧
        ∀ k : ℕ, g * u (k + 2) + a * u (k + 1) = (2 * (k : ℝ) + 1) * u k) ↔
      u = fun k => (∫ x : ℝ, x ^ (2 * k) * Real.exp (-a * x ^ 2 / 2 - g * x ^ 4 / 4)) /
        ∫ x : ℝ, Real.exp (-a * x ^ 2 / 2 - g * x ^ 4 / 4) := by
  let Z := ∫ x : ℝ, quarticWeight a g x
  have hiZ : Integrable (quarticWeight a g) := by
    simpa only [pow_zero, one_mul] using integrable_quarticMoment ha hg 0
  have hZ : 0 < Z := integral_exp_pos (f := fun x : ℝ => -a * x ^ 2 / 2 - g * x ^ 4 / 4) hiZ
  let m := fun k : ℕ => (∫ x : ℝ, x ^ (2 * k) * quarticWeight a g x) / Z
  have h₀ : m 0 = 1 := by simpa only [m, Nat.mul_zero, pow_zero, one_mul] using div_self hZ.ne'
  have hpos (k : ℕ) : 0 ≤ m k := by
    apply div_nonneg (integral_nonneg fun x => ?_) hZ.le
    rw [pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (Real.exp_pos _).le
  have hrec (k : ℕ) : g * m (k + 2) + a * m (k + 1) = (2 * (k : ℝ) + 1) * m k := by
    let f := fun (n : ℕ) (x : ℝ) => x ^ n * quarticWeight a g x
    have dweight (x : ℝ) : HasDerivAt (quarticWeight a g)
        (quarticWeight a g x * (-a * x - g * x ^ 3)) x := by
      unfold quarticWeight
      convert! ((((hasDerivAt_pow 2 x).const_mul (-a)).div_const 2).sub
        (((hasDerivAt_pow 4 x).const_mul g).div_const 4)).exp using 1
      norm_num
      ring
    have deriv (x : ℝ) : HasDerivAt (f (2 * k + 1))
        ((2 * (k : ℝ) + 1) * f (2 * k) x - a * f (2 * (k + 1)) x - g * f (2 * (k + 2)) x) x := by
      convert! (hasDerivAt_pow (2 * k + 1) x).mul (dweight x) using 1
      simp only [f, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, Nat.mul_add, pow_add]
      ring
    have hi (n) : Integrable (f n) := integrable_quarticMoment ha hg n
    have hi₀ := (hi (2 * k)).const_mul (2 * (k : ℝ) + 1)
    have hi₁ := (hi (2 * (k + 1))).const_mul a
    have hi₂ := (hi (2 * (k + 2))).const_mul g
    have hi₀₁ : Integrable (fun x => (2 * (k : ℝ) + 1) * f (2 * k) x - a * f (2 * (k + 1)) x) :=
      hi₀.sub hi₁
    have h := integral_eq_zero_of_hasDerivAt_of_integrable deriv (hi₀₁.sub hi₂)
      (hi (2 * k + 1))
    rw [integral_sub hi₀₁ hi₂, integral_sub hi₀ hi₁] at h
    simp only [integral_const_mul] at h
    change g * ((∫ x, f (2 * (k + 2)) x) / Z) + a * ((∫ x, f (2 * (k + 1)) x) / Z) =
      (2 * (k : ℝ) + 1) * ((∫ x, f (2 * k) x) / Z)
    linear_combination -h / Z
  change _ ↔ u = m
  constructor
  · rintro ⟨hu, hu₀, huRec⟩
    exact quarticMoments_unique ha hg hu hpos hu₀ h₀ huRec hrec
  · rintro rfl
    exact ⟨hpos, h₀, hrec⟩

end QM.Green
