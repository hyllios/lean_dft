/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Fourier.TorusSobolevBounds
import QM.ManyBody.BoseMode

/-!
# Uniform thermal depletion on a fixed periodic box

## Main results

* `uniform_inverse` gives a unique positive constant potential for each
  positive constant depletion in dimensions up to three.
* `energy_sum` controls the first energy moment of the Bose occupations.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Set

/-- Kinetic prefactor c = 1/(2m) and constant part g including the chemical potential. -/
def energy (c g : ℝ) (p : Mom D) := g + c * kSq p

lemma energy_ge (hc : 0 < c) (g : ℝ) (p : Mom D) : g ≤ energy c g p :=
  le_add_of_nonneg_right (mul_nonneg hc.le (kSq_nonneg _))

lemma energy_pos (hc : 0 < c) (hg : 0 < g) (p : Mom D) : 0 < energy c g p :=
  hg.trans_le (energy_ge hc g p)

@[simp] lemma energy_zero (c g : ℝ) : energy c g (0 : Mom D) = g := by
  simp [energy, kSq]

lemma occupation_pos (hb : 0 < β) {x : ℝ} (hx : 0 < x) : 0 < depletion β x :=
  inv_pos.mpr (depletion_den_pos hb hx)

lemma occupation_le (hb : 0 < β) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    depletion β y ≤ depletion β x := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (depletion_lt hb hx h).le

private lemma gaussian (hD : D ≤ 3) {a : ℝ} (ha : 0 < a) :
    Summable fun p : Mom D ↦ exp (-(a * kSq p)) := by
  let C := 1 + 2 / a
  have hc : 0 < C := by unfold C; positivity
  refine ((du_summable_bracket_inv_sq hD).mul_left (C ^ 2)).of_nonneg_of_le
    (fun p ↦ (exp_pos _).le) fun p ↦ ?_
  have hp := kSq_nonneg p
  have h : 1 + kSq p ≤ C * exp (a * kSq p / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hc.le)
    unfold C
    field_simp
    nlinarith [mul_nonneg (sq_nonneg a) hp]
  have H := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq (exp _), ← exp_add, add_halves] at H
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (exp_pos _)]
  simpa only [mul_comm (C ^ 2)] using H

lemma decay (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (p : Mom D) :
    depletion β (energy c g p) ≤ depletion β g * exp (-(β * c * kSq p)) := by
  have hp := depletion_den_pos hb hg
  have he := depletion_den_pos hb (energy_pos hc hg p)
  rw [depletion, depletion, exp_neg, ← mul_inv]
  apply inv_anti₀ (mul_pos hp (exp_pos _))
  rw [energy, mul_add, ← mul_assoc, exp_add]
  linarith [one_le_exp_iff.mpr (mul_nonneg (mul_pos hb hc).le (kSq_nonneg p))]

lemma occupation_sum (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) :
    Summable fun p : Mom D ↦ depletion β (energy c g p) :=
  ((gaussian hD (mul_pos hb hc)).mul_left (depletion β g)).of_nonneg_of_le
    (fun p ↦ (occupation_pos hb (energy_pos hc hg p)).le) (decay hb hc hg)

theorem energy_sum (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) :
    Summable fun p : Mom D ↦ energy c g p * depletion β (energy c g p) := by
  refine ((occupation_sum hD (half_pos hb) hc hg).mul_left (2 / β)).of_nonneg_of_le
    (fun p ↦ mul_nonneg (energy_pos hc hg p).le (occupation_pos hb (energy_pos hc hg p)).le)
    fun p ↦ ?_
  have hx := energy_pos hc hg p
  generalize energy c g p = x at *
  have h := depletion_den_pos (half_pos hb) hx
  have H := depletion_den_pos hb hx
  have eq : exp (β * x) - 1 = (exp (β / 2 * x) + 1) * (exp (β / 2 * x) - 1) := by
    rw [← sq_sub_sq, sq (exp _), ← exp_add, ← add_mul, add_halves, one_pow]
  unfold depletion
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ H h, eq, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith [add_one_le_exp (β / 2 * x)]

/-- Number of depleted particles on the unit-volume torus. -/
def uniformDensity (D : ℕ) (β c g : ℝ) := ∑' p : Mom D, depletion β (energy c g p)

theorem uniform_strict (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) :
    StrictAntiOn (uniformDensity D β c) (Ioi 0) := by
  intro x hx y hy hxy
  have h (p : Mom D) : depletion β (energy c y p) < depletion β (energy c x p) :=
    depletion_lt hb (energy_pos hc hx p) (add_lt_add_left hxy _)
  exact (occupation_sum hD hb hc hy).tsum_lt_tsum (fun p ↦ (h p).le)
    (h 0) (occupation_sum hD hb hc hx)

theorem uniform_inverse (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    ∃! g : ℝ, 0 < g ∧ uniformDensity D β c g = d := by
  obtain ⟨x, hx, h₁⟩ := ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and
    ((depletion_pole hb).eventually (eventually_ge_atTop d))).exists
  have low : d ≤ uniformDensity D β c x := by
    have H := (occupation_sum hD hb hc hx).le_tsum (0 : Mom D)
      (fun p _ ↦ (occupation_pos hb (energy_pos hc hx p)).le)
    rw [energy_zero] at H
    exact h₁.trans H
  let Z := ∑' p : Mom D, exp (-(β * c * kSq p))
  have H := (depletion_decay hb).mul_const Z
  rw [zero_mul] at H
  obtain ⟨y, hy, h₂⟩ := ((eventually_ge_atTop x).and (H.eventually (gt_mem_nhds hd))).exists
  have high : uniformDensity D β c y ≤ d := by
    have h := (occupation_sum hD hb hc (lt_of_lt_of_le hx hy)).tsum_le_tsum
      (decay hb hc (lt_of_lt_of_le hx hy)) ((gaussian hD (mul_pos hb hc)).mul_left _)
    rw [tsum_mul_left] at h
    exact h.trans h₂.le
  have cont : ContinuousOn (uniformDensity D β c) (Icc x y) := by
    refine continuousOn_tsum (f := fun p : Mom D ↦ fun z ↦ depletion β (energy c z p))
      (fun p z hz ↦ ?_) (occupation_sum hD hb hc hx) (fun p z hz ↦ ?_)
    · exact (show ContinuousAt (fun z ↦ exp (β * energy c z p) - 1) z by
        unfold energy; fun_prop).inv₀ (depletion_den_pos hb
          (energy_pos hc (lt_of_lt_of_le hx hz.1) p)).ne' |>.continuousWithinAt
    · rw [Real.norm_eq_abs, abs_of_pos (occupation_pos hb
        (energy_pos hc (lt_of_lt_of_le hx hz.1) p))]
      exact occupation_le hb (energy_pos hc hx p) (add_le_add_left hz.1 _)
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hy cont ⟨high, low⟩
  have hp := lt_of_lt_of_le hx hz.1
  exact ⟨z, ⟨hp, he⟩, fun w hw ↦ (uniform_strict hD hb hc).injOn hw.1 hp
    (hw.2.trans he.symm)⟩

end DFT.Continuum.Torus.Bose.Box
