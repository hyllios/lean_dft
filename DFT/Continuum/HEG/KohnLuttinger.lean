/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.HEG.Lindhard
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Kohn–Luttinger p-wave attraction for a spherical Fermi sea

Units set the Fermi radius to one. The coupling is a repulsive contact interaction
between opposite spins; the single-spin density of states multiplies the normalized
static bubble. The transfer in the crossed diagram is the sum of the external momenta.

## Main results

* `bubble_eq_lindhard` evaluates the particle–hole integral from transverse disk areas.
* `pWave_second_order` computes the first Legendre projection of the bare plus
  second-order vertex.
-/

noncomputable section

namespace DFT.Continuum.HEG.KohnLuttinger

open Set MeasureTheory Real
open DFT.Continuum.HEG.LinearResponse (lindhard lindhard_half_le lindhard_complement_series)

/-- Transverse area of a slice of the unit Fermi ball, divided by π. -/
def sliceArea (s : ℝ) : ℝ := max (1 - s ^ 2) 0

/-- After integration in the transverse plane and reflection to positive longitudinal
momentum, the occupation difference is divided by the particle–hole energy difference. -/
def sliceResponse (x s : ℝ) : ℝ :=
  (sliceArea (s - x) - sliceArea (s + x)) / (4 * x * s)

/-- Normalized static bubble at momentum transfer 2x, split at the end of the overlap
of the displaced Fermi spheres. The zero-transfer value is the density-of-states limit. -/
def bubble (x : ℝ) : ℝ :=
  if x = 0 then 1 else
    (∫ s in (0 : ℝ)..(1 - x), sliceResponse x s) +
    ∫ s in (1 - x)..(1 + x), sliceResponse x s

private lemma cap_eq {x s : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioo (1 - x) (1 + x)) :
    sliceResponse x s = (1 - (s - x) ^ 2) / (4 * x * s) := by
  have h₁ : 0 ≤ 1 - (s - x) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - (s - x) by linarith [hs.2])
      (show 0 ≤ 1 + (s - x) by linarith [hs.1, hx.2])]
  have h₂ : 1 - (s + x) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (s + x - 1), hs.1]
  simp [sliceResponse, sliceArea, max_eq_left h₁, max_eq_right h₂]

/-- The static occupation-difference integral equals the closed Lindhard formula
throughout the transfer range of the spherical Cooper problem. -/
theorem bubble_eq_lindhard {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : bubble x = lindhard x := by
  rcases hx.1.eq_or_lt with h | hp
  · subst x; simp [bubble, lindhard]
  have first : (∫ s in (0 : ℝ)..(1 - x), sliceResponse x s) = 1 - x := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 1) (by linarith [hx.2]) ?_]
    · simp
    intro s hs
    have a : 0 ≤ 1 - (s - x) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - (s - x) by linarith [hs.2])
        (show 0 ≤ 1 + (s - x) by linarith [hs.1, hx.2])]
    have b : 0 ≤ 1 - (s + x) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - (s + x) by linarith [hs.2])
        (show 0 ≤ 1 + (s + x) by linarith [hs.1])]
    simp only [sliceResponse, sliceArea, max_eq_left a, max_eq_left b]
    field_simp [hp.ne', hs.1.ne']; ring
  simp only [bubble, hp.ne', ↓reduceIte, first]
  by_cases h : x = 1
  · subst x
    norm_num [lindhard]
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun s : ℝ => (2 - s) / 4) (by norm_num) ?_]
    · rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        (f := fun _ : ℝ => (2 : ℝ)) (g := fun x : ℝ => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]; norm_num
    intro s hs
    rw [cap_eq (by constructor <;> norm_num) (by norm_num at *; exact hs)]
    field_simp [hs.1.ne']; ring
  have hm : 0 < 1 - x := by linarith [lt_of_le_of_ne hx.2 h]
  let F := fun s : ℝ => ((1 - x ^ 2) * log s - s ^ 2 / 2 + 2 * x * s) / (4 * x)
  have der (s : ℝ) (hs : 0 < s) : HasDerivAt F ((1 - (s - x) ^ 2) / (4 * x * s)) s := by
    have d := ((((Real.hasDerivAt_log hs.ne').const_mul (1 - x ^ 2)).sub
      ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_id' s).const_mul (2 * x))).div_const
        (4 * x)
    apply d.congr_deriv
    field_simp; ring
  have hab : 1 - x ≤ 1 + x := by linarith
  rw [intervalIntegral.integral_congr_Ioo_of_le hab (fun s hs => cap_eq ⟨hp, hx.2⟩ hs)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)]
  · simp only [lindhard, hp.ne', h, ↓reduceIte]
    rw [abs_of_pos (by positivity), Real.log_div (by positivity) hm.ne']
    dsimp [F]; field_simp; ring
  · intro s hs; rw [uIcc_of_le hab] at hs; exact der s (hm.trans_le hs.1)
  · apply ContinuousOn.intervalIntegrable
    exact ((show Continuous (fun s : ℝ => 1 - (s - x) ^ 2) by fun_prop).continuousOn.div
      (show Continuous (fun s : ℝ => 4 * x * s) by fun_prop).continuousOn (by
    intro s hs; rw [uIcc_of_le hab] at hs
    exact mul_ne_zero (by positivity) (hm.trans_le hs.1).ne'))

/-- For two unit Fermi momenta with angle cosine t, the crossed transfer is
twice this fraction of the Fermi radius. -/
def transfer (t : ℝ) : ℝ := sqrt ((1 + t) / 2)

/-- The opposite-spin contact Cooper vertex truncated after the crossed bubble.
The sign convention assigns a positive coefficient to repulsion. -/
def vertex (g ν t : ℝ) : ℝ := g + g ^ 2 * ν * bubble (transfer t)

/-- First Legendre projection with normalized spherical angular measure dt/2. -/
def pWave (Γ : ℝ → ℝ) : ℝ := ∫ t in (-1 : ℝ)..1, t / 2 * Γ t

private def logWeight (x : ℝ) := -x ^ 5 / 5 + x ^ 3 / 2 - x / 2 + 1 / 5
private def primitive (x : ℝ) :=
  2 * x ^ 4 / 5 - x ^ 2 / 5 - 2 / 5 * log (1 + x) + logWeight x * (log (1 + x) - log (1 - x))

private lemma primitive_cont : ContinuousOn primitive (Icc 0 1) := by
  let B := fun x : ℝ => (1 - x) * (-2 * x ^ 3 - 4 * x ^ 2 - x + 2) / 10
  have fac (x : ℝ) : logWeight x = B x * (1 - x) := by dsimp [logWeight, B]; ring
  have eq (x : ℝ) : primitive x =
      2 * x ^ 4 / 5 - x ^ 2 / 5 - 2 / 5 * log (1 + x) + logWeight x * log (1 + x) -
        B x * ((1 - x) * log (1 - x)) := by rw [primitive, fac]; ring
  simp_rw [funext eq]
  have ca : ContinuousOn (fun x : ℝ => log (1 + x)) (Icc 0 1) :=
    (continuous_const.add continuous_id).continuousOn.log (fun x hx => by
      change 1 + x ≠ 0
      linarith [hx.1])
  have cb : Continuous (fun x : ℝ => (1 - x) * log (1 - x)) :=
    continuous_mul_log.comp (continuous_const.sub continuous_id)
  unfold logWeight B
  fun_prop

private lemma primitive_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt primitive (2 * x * (2 * x ^ 2 - 1) * lindhard x) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := sub_pos.mpr hx.2
  have plus := ((hasDerivAt_id' x).const_add 1).log hp.ne'
  have minus := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).log hm.ne'
  have w := (((((hasDerivAt_pow 5 x).neg.div_const 5).add ((hasDerivAt_pow 3 x).div_const 2)).sub
    ((hasDerivAt_id' x).div_const 2)).add_const (1 / 5 : ℝ))
  have p := (((((hasDerivAt_pow 4 x).const_mul 2).div_const 5).sub
    ((hasDerivAt_pow 2 x).div_const 5)).sub (plus.const_mul (2 / 5 : ℝ))).add
      (w.mul (plus.sub minus))
  apply p.congr_deriv
  simp [lindhard, hx.1.ne', hx.2.ne, abs_of_pos (div_pos hp hm), Real.log_div hp.ne' hm.ne',
    Pi.add_apply, Pi.sub_apply]
  field_simp [hx.1.ne', hp.ne', hm.ne']
  ring

private lemma transfer_mem {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    transfer t ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < (1 + t) / 2 := by linarith [ht.1]
  refine ⟨Real.sqrt_pos.mpr h, ?_⟩
  unfold transfer
  nlinarith [Real.sq_sqrt h.le, ht.2, Real.sqrt_nonneg ((1 + t) / 2)]

private lemma moment_integrable : IntervalIntegrable
    (fun t => t / 2 * lindhard (transfer t)) volume (-1 : ℝ) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
  apply IntegrableOn.of_bound measure_Ioo_lt_top (C := 1)
  · apply Measurable.aestronglyMeasurable
    have mt : Measurable transfer := by unfold transfer; fun_prop
    refine (show Measurable (fun t : ℝ => t / 2) by fun_prop).mul ?_
    unfold lindhard
    apply Measurable.ite (measurableSet_eq_fun mt measurable_const) measurable_const
    apply Measurable.ite (measurableSet_eq_fun mt measurable_const) measurable_const
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hx := transfer_mem ht
    have lower := lindhard_half_le hx.1 hx.2
    have pos := hx.1
    have upper : 0 ≤ 1 - lindhard (transfer t) :=
      (lindhard_complement_series hx.1 hx.2).nonneg (fun n => by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ lindhard (transfer t))]
    exact (mul_le_of_le_one_left (by linarith)
      (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).trans (by linarith)

private lemma moment :
    (∫ t in (-1 : ℝ)..1, t / 2 * lindhard (transfer t)) = (1 - 2 * log 2) / 5 := by
  have maps : MapsTo transfer (Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    have h : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
    refine ⟨sqrt_nonneg _, ?_⟩
    unfold transfer
    nlinarith [sq_sqrt h, ht.2, sqrt_nonneg ((1 + t) / 2)]
  have ct : Continuous transfer := by unfold transfer; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := primitive ∘ transfer)
    (by norm_num) (primitive_cont.comp ct.continuousOn maps) _ moment_integrable]
  · norm_num [Function.comp_def, transfer, primitive, logWeight]
    ring
  · intro t ht
    have hx := transfer_mem ht
    have h : 0 < (1 + t) / 2 := by linarith [ht.1]
    have ds := (((hasDerivAt_id' t).const_add 1).div_const 2).sqrt h.ne'
    apply ((primitive_deriv hx).comp t ds).congr_deriv
    change 2 * transfer t * (2 * (transfer t) ^ 2 - 1) * lindhard (transfer t) *
      ((1 / 2) / (2 * transfer t)) = _
    have sq : (transfer t) ^ 2 = (1 + t) / 2 := sq_sqrt h.le
    rw [sq]; field_simp [hx.1.ne']; ring

/-- Exact p-wave coefficient of the bare contact interaction plus its order-g²
particle–hole correction, and certified strict attraction for repulsive input. -/
theorem pWave_second_order {g ν : ℝ} (hg : 0 < g) (hν : 0 < ν) :
    pWave (vertex g ν) = -(g ^ 2 * ν) * (2 * log 2 - 1) / 5 ∧ pWave (vertex g ν) < 0 := by
  have eq : pWave (vertex g ν) = -(g ^ 2 * ν) * (2 * log 2 - 1) / 5 := by
    unfold pWave
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun t =>
      (g / 2) * t + (g ^ 2 * ν) * (t / 2 * lindhard (transfer t))) (by norm_num) ?_]
    · rw [intervalIntegral.integral_add (f := fun t : ℝ => (g / 2) * t)
        (g := fun t : ℝ => (g ^ 2 * ν) * (t / 2 * lindhard (transfer t)))
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        (moment_integrable.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, moment,
        integral_id]
      ring
    · intro t ht
      change t / 2 * vertex g ν t = _
      rw [vertex, bubble_eq_lindhard (Ioo_subset_Icc_self (transfer_mem ht))]
      ring
  refine ⟨eq, ?_⟩
  rw [eq]
  have : 0 < 2 * log 2 - 1 := by linarith [Real.log_two_gt_d9]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) this)
    (by norm_num)

end DFT.Continuum.HEG.KohnLuttinger
