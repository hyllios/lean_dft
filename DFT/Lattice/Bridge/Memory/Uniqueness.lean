/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Memory.Oscillator

/-!
# Uniqueness and causality of a driven oscillator

## Main results

* `Rest.unique` uses conservation of the difference energy.
* `past_only` allows arbitrary changes of the drive after observation.
-/

namespace DFT.Lattice.Bridge.Memory

noncomputable section
open Real MeasureTheory
open scoped Interval

variable {d : ℝ} {f x v y u : ℝ → ℝ}

theorem Rest.unique (h : Rest d f x v) (hd : 0 < d) (k : Rest d f y u) :
    x = y ∧ v = u := by
  let energy (t : ℝ) := d*(x t-y t)^2+(v t-u t)^2
  have he (t : ℝ) : HasDerivAt energy 0 t := by
    have ha := ((h.speed t).sub (k.speed t)).pow 2
    have hb := ((h.force t).sub (k.force t)).pow 2
    convert (ha.const_mul d).add hb using 1
    simp only [Pi.sub_apply,Nat.cast_ofNat]
    ring
  have hz (t : ℝ) : x t = y t ∧ v t = u t := by
    have hh := is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt)
      (fun s => (he s).deriv) t 0
    simp only [energy,h.start,k.start,h.still,k.still] at hh
    have hx : (x t-y t)^2 = 0 := by
      by_contra hn
      have hp := mul_pos hd (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn))
      linarith [sq_nonneg (v t-u t)]
    rw [hx] at hh
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hx),sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith : (v t-u t)^2 = 0))⟩
  exact ⟨funext fun t => (hz t).1,funext fun t => (hz t).2⟩

theorem past_only (ω : ℝ) {t : ℝ} (ht : 0 ≤ t) (h : Set.EqOn f x (Set.Icc 0 t)) :
    wave ω f t = wave ω x t ∧ rate ω f t = rate ω x t := by
  have hc : cosinePart ω f t = cosinePart ω x t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht]
    exact fun s hs => congrArg (_ * ·) (h hs)
  have hs : sinePart ω f t = sinePart ω x t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht]
    exact fun s hs => congrArg (_ * ·) (h hs)
  simp only [wave,rate,hc,hs,and_self]

end
end DFT.Lattice.Bridge.Memory
