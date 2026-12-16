/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-!
# An odd damped density update

The undamped output opposes the sign of the trial density.
Its magnitude grows with the input but its ratio to the input falls.

## Main results

* `invariant` keeps the updated density physical.
* `derivative` identifies the multiplier at the unique fixed point.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology

variable {q : ℝ → ℝ} {a r x y : ℝ}

abbrev interval := Set.Icc (0 : ℝ) 1

structure Law (q : ℝ → ℝ) : Prop where
  cont : ContinuousOn q interval
  pos : ∀ y ∈ interval, 0 < q y
  anti : StrictAntiOn q interval
  small : q 1 < 1
  mono : MonotoneOn (fun y => y * q y) interval

def step (q : ℝ → ℝ) (a x : ℝ) := (1 - a * (1 + q |x|)) * x

def reverse (q : ℝ → ℝ) (a y : ℝ) := (a * (1 + q y) - 1) * y

lemma zero_mem : (0 : ℝ) ∈ interval := ⟨le_rfl,zero_le_one⟩
lemma one_mem : (1 : ℝ) ∈ interval := ⟨zero_le_one,le_rfl⟩

lemma abs_step (q : ℝ → ℝ) (a x : ℝ) : |step q a x| = |reverse q a (|x|)| := by
  rw [step,reverse,abs_mul,abs_mul,abs_abs,abs_sub_comm]

lemma step_odd (q : ℝ → ℝ) (a x : ℝ) : step q a (-x) = -step q a x := by
  simp [step]

lemma reverse_eq (q : ℝ → ℝ) (a y : ℝ) :
    reverse q a y = a * (y * q y) - (1 - a) * y := by
  unfold reverse
  ring

theorem invariant (hq : Law q) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hx : |x| ≤ 1) :
    |step q a x| ≤ 1 := by
  have hh : |x| ∈ interval := ⟨abs_nonneg _,hx⟩
  have hp := mul_nonneg (abs_nonneg x) (hq.pos _ hh).le
  have hb : |x| * q |x| ≤ 1 := (hq.mono hh one_mem hx).trans (by simpa using hq.small.le)
  rw [abs_step,reverse_eq,abs_le]
  have hw := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha.2)
  exact ⟨by nlinarith [ha.1,mul_nonneg ha.1.le hp],by
    nlinarith [ha.2,mul_le_mul_of_nonneg_left hb ha.1.le,
      mul_nonneg (sub_nonneg.mpr ha.2) (abs_nonneg x)]⟩

theorem fixed (hq : Law q) (ha : 0 < a) (hx : |x| ≤ 1) : step q a x = x ↔ x = 0 := by
  have hp := hq.pos _ ⟨abs_nonneg x,hx⟩
  rw [step,sub_mul,one_mul,sub_eq_self,mul_eq_zero,
    or_iff_right (by positivity : a * (1 + q |x|) ≠ 0)]

lemma at_zero (hq : Law q) : Tendsto (fun x : ℝ => q |x|) (𝓝 0) (𝓝 (q 0)) := by
  have hh : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ))
  exact (hq.cont 0 zero_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hh,(hh.eventually (gt_mem_nhds zero_lt_one)).mono fun x h => ⟨abs_nonneg _,h.le⟩⟩)

theorem derivative (hq : Law q) (a : ℝ) :
    HasDerivAt (step q a) (1 - a * (1 + q 0)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hh := ((at_zero hq).const_add 1).const_mul a
  apply ((hh.const_sub 1).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  rw [slope_def_field, step, step,mul_zero,sub_zero,sub_zero,mul_div_cancel_right₀ _ hx]

end

end DFT.Lattice.Bridge.Mixing
