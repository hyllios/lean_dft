/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Slopes

/-!
# Site charges and allowed free potentials at separation

Fix one electron per spin on average. In the neutral regime a
balanced density requires equal free levels. In the ionic regime
a whole ray of free splittings gives the same density.

## Main results

* `neutral` and `ionic` fix the minimizing site charge.
* `free_balanced` and `free_ionic` classify free reference biases.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real

variable {t U θ ν : ℝ}

variable {x y z a b Δ : ℝ}

lemma one : Valid 1 1 := by norm_num [Valid]
lemma cap_one : capacity 1 1 = 2 := by norm_num [capacity]

lemma cost_half (U Δ z : ℝ) :
    curve U Δ (1+1) z = 2 * Δ * (1-z) + U * |z-1| := by
  rw [curve,least,least]
  rcases le_total z 1 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (by linarith : 0 ≤ 1+1-z-1),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (by linarith : 1+1-z-1 ≤ 0),
    abs_of_nonneg (sub_nonneg.mpr h)]
  ring

def GroundCharge (U Δ z : ℝ) :=
  ∃ P : Joint, Fits P 1 1 ∧ size (low P) = z ∧ IsLeast (energies U Δ 1 1) (cost U Δ P)

lemma charge_iff (hu : 0 ≤ U) (Δ z : ℝ) :
    GroundCharge U Δ z ↔ z ∈ Set.Icc (0 : ℝ) 2 ∧
      ∀ w ∈ Set.Icc (0 : ℝ) 2,
        2 * Δ * (1-z) + U * |z-1| ≤ 2 * Δ * (1-w) + U * |w-1| := by
  constructor
  · rintro ⟨P,hp,rfl,he⟩
    have hh := available hp
    rw [cap_one] at hh
    refine ⟨⟨by linarith [hh.1],hh.2⟩,fun w hw => ?_⟩
    obtain ⟨Q,hq,_,hc⟩ := joint_min one (z := w) (by rw [cap_one]; linarith [hw.1])
      (by rw [cap_one]; exact hw.2) U Δ
    rw [← cost_half,← cost_half]
    exact (lower_curve hp hu Δ).trans (he.2 ⟨Q,hq,hc⟩)
  rintro ⟨hz,he⟩
  obtain ⟨P,hp,hs,hc⟩ := joint_min one (z := z) (by rw [cap_one]; linarith [hz.1])
    (by rw [cap_one]; exact hz.2) U Δ
  refine ⟨P,hp,hs,⟨P,hp,rfl⟩,?_⟩
  rintro _ ⟨Q,hq,rfl⟩
  have hh := available hq
  rw [cap_one] at hh
  rw [hc,cost_half]
  apply le_trans (he (size (low Q)) ⟨by linarith [hh.1],hh.2⟩)
  rw [← cost_half]
  exact lower_curve hq hu Δ

theorem neutral (hd : 0 ≤ Δ) (hc : 2 * Δ < U) :
    GroundCharge U Δ z ↔ z = 1 := by
  have hu : 0 ≤ U := by linarith
  have hh (w : ℝ) : (U - 2 * Δ) * |w-1| ≤ 2 * Δ * (1-w) + U * |w-1| := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (w-1)) hd]
  rw [charge_iff hu]
  constructor
  · rintro ⟨_,he⟩
    have hf := (hh z).trans (he 1 (by norm_num))
    by_contra hn
    have hp := mul_pos (sub_pos.mpr hc) (abs_pos.mpr (sub_ne_zero.mpr hn))
    norm_num at hf
    exact hp.not_ge hf
  rintro rfl
  refine ⟨by norm_num,fun w _ => ?_⟩
  simp only [sub_self,mul_zero,abs_zero,add_zero]
  exact (mul_nonneg (sub_nonneg.mpr hc.le) (abs_nonneg _)).trans (hh w)

theorem ionic (hu : 0 ≤ U) (hc : U < 2 * Δ) :
    GroundCharge U Δ z ↔ z = 2 := by
  have hh (w : ℝ) : (2 * Δ - U) * (2-w) + (U - 2 * Δ) ≤
      2 * Δ * (1-w) + U * |w-1| := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (w-1)) hu]
  rw [charge_iff hu]
  constructor
  · rintro ⟨hz,he⟩
    have hf := (hh z).trans (he 2 (by norm_num))
    norm_num at hf
    by_contra hn
    linarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr (lt_of_le_of_ne hz.2 hn))]
  rintro rfl
  refine ⟨by norm_num,fun w hw => ?_⟩
  norm_num
  linarith [hh w,mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hw.2)]

theorem free_balanced (Δ : ℝ) : GroundCharge 0 Δ 1 ↔ Δ = 0 := by
  rw [charge_iff le_rfl]
  constructor
  · rintro ⟨_,he⟩
    have hl := he 0 (by norm_num)
    have hr := he 2 (by norm_num)
    norm_num at hl hr
    linarith
  rintro rfl
  norm_num

theorem free_ionic (Δ : ℝ) : GroundCharge 0 Δ 2 ↔ 0 ≤ Δ := by
  rw [charge_iff le_rfl]
  constructor
  · rintro ⟨_,he⟩
    have hl := he 1 (by norm_num)
    norm_num at hl
    linarith
  intro hd
  refine ⟨by norm_num,fun w hw => ?_⟩
  norm_num
  linarith [mul_le_mul_of_nonneg_left hw.2 hd]

end

end DFT.Lattice.Bridge.Fractional
