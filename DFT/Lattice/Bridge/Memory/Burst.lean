/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Memory.Causal

/-!
# A finite pulse that separates charge from its history

The two sine coefficients can be selected independently. Over the common
period the sine moments are diagonal, and all cosine moments vanish.

## Main results

* `after_drive` computes the free motion of both modes after switch-off.
* `after_burst` chooses the relative strength to cancel the charge at switch-off.
* `switch_off` and `echo` detect the stored information locally and at a later time.
-/

namespace DFT.Lattice.Bridge.Memory

noncomputable section
open Real MeasureTheory
open scoped Interval

def duration : ℝ := 4 * π

private lemma duration_pos : 0 < duration := by unfold duration; positivity

private def cycle (p : ℝ) : Prop := sin (p * duration) = 0 ∧ cos (p * duration) = 1

private lemma cycles : cycle 2 ∧ cycle (7/2) := by
  have aux (p : ℝ) (n : ℕ) (h : p * duration = n * (2 * π)) : cycle p := by
    unfold cycle
    rw [h, cos_nat_mul_two_pi, show (n : ℝ) * (2 * π) = ↑(n * 2) * π by push_cast; ring,
      sin_nat_mul_pi]
    exact ⟨rfl, rfl⟩
  exact ⟨aux 2 4 (by norm_num [duration]; ring), aux (7/2) 7 (by norm_num [duration]; ring)⟩

private lemma pair {p q : ℝ} (hp : cycle p) (hq : cycle q) :
    cycle (p - q) ∧ cycle (p + q) := by
  simp [cycle, sub_mul, add_mul, sin_sub, sin_add, cos_sub, cos_add, hp.1, hp.2, hq.1, hq.2]

private lemma cos_int {p : ℝ} (hp : cycle p) :
    (∫ t in (0:ℝ)..duration, cos (p*t)) = if p = 0 then duration else 0 := by
  split
  · next h => simp [h]
  · next h =>
      rw [intervalIntegral.integral_comp_mul_left cos h, integral_cos]
      simp [hp.1]

private lemma sin_int {p : ℝ} (hp : cycle p) :
    (∫ t in (0:ℝ)..duration, sin (p*t)) = 0 := by
  by_cases h : p = 0
  · simp [h]
  rw [intervalIntegral.integral_comp_mul_left sin h, integral_sin]
  simp [hp.2]

private lemma sin_sin {p q : ℝ} (hp : cycle p) (hq : cycle q) (hs : 0 < p + q) :
    (∫ t in (0:ℝ)..duration, sin (p*t) * sin (q*t)) =
      if p = q then duration / 2 else 0 := by
  have h (t : ℝ) : 2 * (sin (p*t) * sin (q*t)) = cos ((p-q)*t) - cos ((p+q)*t) := by
    rw [← mul_assoc, two_mul_sin_mul_sin, sub_mul, add_mul]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_sub
    ((show Continuous fun t => cos ((p-q)*t) by fun_prop).intervalIntegrable _ _)
    ((show Continuous fun t => cos ((p+q)*t) by fun_prop).intervalIntegrable _ _),
    cos_int (pair hp hq).1, cos_int (pair hp hq).2, ite_eq_right hs.ne', sub_zero]
  simp only [sub_eq_zero]
  split <;> ring

private lemma cos_sin {p q : ℝ} (hp : cycle p) (hq : cycle q) :
    (∫ t in (0:ℝ)..duration, cos (p*t) * sin (q*t)) = 0 := by
  have h (t : ℝ) : 2 * (cos (p*t) * sin (q*t)) = sin ((q-p)*t) + sin ((q+p)*t) := by
    rw [mul_comm (cos _), ← mul_assoc, two_mul_sin_mul_cos, sub_mul, add_mul]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_add
    ((show Continuous fun t => sin ((q-p)*t) by fun_prop).intervalIntegrable _ _)
    ((show Continuous fun t => sin ((q+p)*t) by fun_prop).intervalIntegrable _ _),
    sin_int (pair hq hp).1, sin_int (pair hq hp).2, add_zero, mul_zero]

/-- A drive supported in the first common period. -/
def drive (a b : ℝ) : Signal := fun t =>
  if 0 ≤ t then
    if t ≤ duration then a * sin (2*t) + b * sin (7/2*t) else 0
  else 0

theorem drive_continuous (a b : ℝ) : Continuous (drive a b) := by
  unfold drive
  refine Continuous.if_le ?_ continuous_const continuous_const continuous_id ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    intro x hx
    change x = duration at hx
    simp [hx, cycles.1.1, cycles.2.1]
  · intro x hx
    change 0 = x at hx
    simp [← hx]

private lemma moments (a b : ℝ) {s : ℝ} (hs : 0 ≤ s) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0:ℝ)..duration + s, g t * drive a b t) =
      a * (∫ t in (0:ℝ)..duration, g t * sin (2*t)) +
      b * (∫ t in (0:ℝ)..duration, g t * sin (7/2*t)) := by
  have hc : Continuous (fun t => g t * drive a b t) := hg.mul (drive_continuous a b)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 duration) (hc.intervalIntegrable duration (duration+s))]
  have hz : (∫ t in duration..duration+s, g t * drive a b t) = 0 := by
    rw [← intervalIntegral.integral_zero (E := ℝ) (μ := volume) (a := duration) (b := duration+s)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hs)]
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · simp [drive, ← h, cycles.1.1, cycles.2.1]
    simp [drive, not_le.mpr h]
  rw [hz, add_zero, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((show Continuous fun t => a * (g t * sin (2*t)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous fun t => b * (g t * sin (7/2*t)) by fun_prop).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le duration_pos.le]
  intro t ht
  simp only [drive, ite_eq_left ht.1, ite_eq_left ht.2]
  ring

theorem after_drive (a b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    wave 2 (drive a b) (duration+s) = -a * π * cos (2*s) ∧
    wave (7/2) (drive a b) (duration+s) = -(4/7) * b * π * cos (7/2*s) ∧
    rate 2 (drive a b) (duration+s) = 2 * a * π * sin (2*s) ∧
    rate (7/2) (drive a b) (duration+s) = 2 * b * π * sin (7/2*s) := by
  obtain ⟨hl, hh⟩ := cycles
  have hc {p : ℝ} (hp : cycle p) : cosinePart p (drive a b) (duration+s) = 0 := by
    unfold cosinePart
    rw [moments a b hs (g := fun t => cos (p*t)) (by fun_prop), cos_sin hp hl, cos_sin hp hh]
    ring
  have hl' : sinePart 2 (drive a b) (duration+s) = 2 * a * π := by
    unfold sinePart
    rw [moments a b hs (g := fun t => sin (2*t)) (by fun_prop),
      sin_sin hl hl (by norm_num), sin_sin hl hh (by norm_num)]
    norm_num [duration]
    ring
  have hh' : sinePart (7/2) (drive a b) (duration+s) = 2 * b * π := by
    unfold sinePart
    rw [moments a b hs (g := fun t => sin (7/2*t)) (by fun_prop),
      sin_sin hh hl (by norm_num), sin_sin hh hh (by norm_num)]
    norm_num [duration]
    ring
  simp only [wave, rate, hc hl, hc hh, hl', hh', mul_add, cos_add, sin_add,
    hl.1, hl.2, hh.1, hh.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The low-frequency component exactly cancels the high one at switch-off. -/
def burst (ε : ℝ) := drive (-(8/175)*ε) ε

theorem after_burst (ε : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    density (burst ε) (duration+s) = 32 * π * ε / 147 * (cos (7/2*s) - cos (2*s)) := by
  obtain ⟨hl,hh,_⟩ := after_drive (-(8/175)*ε) ε hs
  rw [density, charge, combine, burst, hl, hh]
  ring

theorem switch_off (ε : ℝ) :
    burst ε duration = 0 ∧ density (burst ε) duration = 0 ∧ current (burst ε) duration = 0 ∧
    HasDerivAt (current (burst ε)) (-(88/49)*π*ε) duration ∧
    K * wave (√C) (density (burst ε)) duration = -(88/49)*π*ε := by
  have hf : burst ε duration = 0 := by
    simp [burst, drive, duration_pos.le, cycles.1.1, cycles.2.1]
  have hx : density (burst ε) duration = 0 := by simpa using after_burst ε (s := 0) le_rfl
  have h := solution (f := burst ε) (drive_continuous _ _)
  have he := after_drive (-(8/175)*ε) ε (s := 0) le_rfl
  simp only [add_zero, mul_zero, sin_zero, cos_zero, mul_one] at he
  have hy : K * hidden (burst ε) duration = -(88/49)*π*ε := by
    rw [hidden, memory, combine, burst, he.1, he.2.1]
    unfold K C
    ring
  refine ⟨hf, hx, ?_, ?_, by rw [← (causal h).1, hy]⟩
  · rw [current, charge, combine, burst, he.2.2.1, he.2.2.2, mul_zero, mul_zero, add_zero]
  simpa only [combine, hf, hx, mul_zero, zero_add, sub_zero, hy] using h.1.force duration

theorem echo (ε : ℝ) :
    density (burst ε) (duration + 2*π) = -(64/147)*π*ε := by
  rw [after_burst ε (by positivity), show (7:ℝ)/2*(2*π) = ↑(3:ℕ)*(2*π)+π by push_cast; ring,
    cos_nat_mul_two_pi_add_pi, show (2:ℝ)*(2*π) = ↑(2:ℕ)*(2*π) by norm_num,
    cos_nat_mul_two_pi]
  ring

end
end DFT.Lattice.Bridge.Memory
