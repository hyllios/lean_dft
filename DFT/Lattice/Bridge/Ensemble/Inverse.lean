/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Reference

/-!
# Exact inverse for a weighted singlet dimer

The attainable interval shrinks linearly with the spread between the
largest and smallest weights. The two endpoints require infinite bias
until all weights coincide.

## Main results

* `Dimer.inverse_iff` and `Dimer.represents_iff` solve the inverse problem.
* `Dimer.endpoint_limits` and `Dimer.flat` treat the degenerations.
* `Dimer.kinetic_minimum` evaluates the fixed-density search.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response Filter Topology

variable {c x p q v : ℝ}

def field (c x : ℝ) := -√2 * x / √(c^2 - x^2)
def kinetic (c x : ℝ) := -√2 * √(c^2 - x^2)

theorem radicand (h : |x| < c) : 0 < c^2 - x^2 := by
  nlinarith [sq_abs x, abs_nonneg x]

theorem gap_at_field (h : |x| < c) : gap (field c x) = √2 * c / √(c^2 - x^2) := by
  have hc := (abs_nonneg x).trans_lt h
  have hr := radicand h
  have he : gap (field c x) ^ 2 = (√2 * c / √(c^2 - x^2))^2 := by
    rw [gap_sq, field, div_pow, div_pow, mul_pow, mul_pow, neg_sq, sq_sqrt (by norm_num),
      sq_sqrt hr.le]
    field_simp
    ring
  exact (sq_eq_sq₀ (gap_pos _).le (by positivity)).mp he

theorem inverse_iff (hc : 0 < c) : imbalance c v = x ↔ |x| < c ∧ v = field c x := by
  have hg := gap_pos v
  constructor
  · intro he
    have hx : |x| < c := by
      have hh := abs_lt_of_sq_lt_sq (show v^2 < gap v ^ 2 by rw [gap_sq]; linarith) hg.le
      rw [← he, imbalance, abs_mul, abs_neg, abs_of_pos hc, abs_div, abs_of_pos hg]
      exact mul_lt_of_lt_one_right hc ((div_lt_one hg).mpr hh)
    refine ⟨hx, ?_⟩
    have hv := gap_at_field hx
    have hi : imbalance c (field c x) = x := by
      rw [imbalance, hv, field]
      have := radicand hx
      field_simp
    rw [← hi, imbalance, imbalance] at he
    have eq := (div_eq_div_iff hg.ne' (gap_pos _).ne').mp
      (mul_left_cancel₀ (neg_ne_zero.mpr hc.ne') he)
    have hs := congrArg (fun y : ℝ => y^2) eq
    simp only [mul_pow, gap_sq] at hs
    have hsq : v^2 = (field c x)^2 := by linarith
    have g : gap v = gap (field c x) := by unfold gap; rw [hsq]
    rw [← g] at eq
    exact mul_right_cancel₀ hg.ne' eq
  · rintro ⟨hx,rfl⟩
    rw [imbalance, gap_at_field hx, field]
    have := radicand hx
    field_simp

def Represents (h : Allowed p q) (x v : ℝ) :=
  ∃ φ : Frame, energy (ref v) (weights h) φ = -capacity p q * gap v ∧
    energy bias (weights h) φ = x

theorem represents_iff (h : Allowed p q) : Represents h x v ↔ imbalance (capacity p q) v = x := by
  constructor
  · rintro ⟨φ,hm,hx⟩; rw [← hx, ref_density h hm]
  · intro hx
    obtain ⟨φ,hφ⟩ := (ref_minimum h v).1
    exact ⟨φ,hφ,(ref_density h hφ).trans hx⟩

theorem flat (h : Allowed p q) :
    0 ≤ capacity p q ∧ (capacity p q = 0 ↔ p = 1 / 3 ∧ q = 1 / 3) ∧
    (capacity p q = 0 → ∀ x v, Represents h x v ↔ x = 0) := by
  have ha := h.1
  have hb := h.2.1
  refine ⟨by unfold capacity; linarith, ?_, ?_⟩
  · unfold capacity
    constructor
    · intro; constructor <;> linarith
    · rintro ⟨rfl,rfl⟩; ring
  · intro hc x v
    rw [represents_iff, imbalance, hc, neg_zero, zero_mul, eq_comm]

theorem endpoint_limits (c : ℝ) :
    Tendsto (imbalance c) atTop (𝓝 (-c)) ∧ Tendsto (imbalance c) atBot (𝓝 c) := by
  have ht : Tendsto (fun v : ℝ => 2 / v^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hr : Tendsto (fun v : ℝ => √(1 + 2 / v^2)) atTop (𝓝 1) := by
    simpa using (ht.const_add 1).sqrt
  have hh : Tendsto (imbalance c) atTop (𝓝 (-c)) := by
    have he := (tendsto_const_nhds (x := -c)).div hr one_ne_zero
    rw [div_one] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    have eq : √(1 + 2 / v^2) = gap v / v := by
      rw [show 1 + 2 / v^2 = (v^2 + 2) / v^2 by field_simp, sqrt_div (by positivity),
        sqrt_sq hv.le, gap]
    simp only [Pi.div_apply]
    rw [eq, imbalance, div_div_eq_mul_div, mul_div_assoc]
  refine ⟨hh, ?_⟩
  have hn := (hh.comp tendsto_neg_atBot_atTop).neg
  rw [neg_neg] at hn
  apply hn.congr'
  filter_upwards with v
  simp [imbalance, gap, neg_div]

theorem kinetic_minimum (h : Allowed p q) (hx : |x| < capacity p q) :
    IsLeast (energy hopping (weights h) '' {φ | energy bias (weights h) φ = x})
      (kinetic (capacity p q) x) := by
  let c := capacity p q
  change |x| < c at hx
  let v := field c x
  have hc : 0 < c := (abs_nonneg x).trans_lt hx
  have he : kinetic c x + v*x = -c * gap v := by
    unfold v
    rw [gap_at_field hx, field, kinetic]
    have hh := radicand hx
    field_simp
    rw [sq_sqrt hh.le]
    ring
  obtain ⟨φ,hm,hd⟩ := (represents_iff h).mpr ((inverse_iff hc).mpr ⟨hx,rfl⟩)
  constructor
  · refine ⟨φ,hd,?_⟩
    rw [trial, hd] at hm
    exact add_right_cancel (hm.trans he.symm)
  · rintro _ ⟨ψ,hψ,rfl⟩
    have hl := (ref_minimum h v).2 ⟨ψ,rfl⟩
    change energy bias (weights h) ψ = x at hψ
    rw [trial, hψ] at hl
    exact le_of_add_le_add_right (he.le.trans hl)

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
