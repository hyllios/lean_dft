/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Retarded oscillator response to a continuous drive

## Main results

* `history` expresses the displacement as a causal convolution.
* `solve` proves both equations and the rest initial conditions.
-/

namespace DFT.Lattice.Bridge.Memory

noncomputable section
open Real MeasureTheory
open scoped Interval

abbrev Signal := ℝ → ℝ

def cosinePart (ω : ℝ) (f : Signal) (t : ℝ) := ∫ u in (0:ℝ)..t, cos (ω*u)*f u
def sinePart (ω : ℝ) (f : Signal) (t : ℝ) := ∫ u in (0:ℝ)..t, sin (ω*u)*f u

def wave (ω : ℝ) (f : Signal) (t : ℝ) :=
  (sin (ω*t)*cosinePart ω f t - cos (ω*t)*sinePart ω f t)/ω

def rate (ω : ℝ) (f : Signal) (t : ℝ) :=
  cos (ω*t)*cosinePart ω f t + sin (ω*t)*sinePart ω f t

structure Rest (d : ℝ) (f x v : Signal) : Prop where
  start : x 0 = 0
  still : v 0 = 0
  speed : ∀ t, HasDerivAt x (v t) t
  force : ∀ t, HasDerivAt v (f t - d*x t) t

variable {f : ℝ → ℝ} {ω : ℝ}

theorem history (ω : ℝ) (hf : Continuous f) (t : ℝ) :
    wave ω f t = ∫ u in (0:ℝ)..t, sin (ω*(t-u))/ω*f u := by
  have ha : Continuous (fun u => sin (ω*t)*(cos (ω*u)*f u)) := by fun_prop
  have hb : Continuous (fun u => cos (ω*t)*(sin (ω*u)*f u)) := by fun_prop
  rw [wave,cosinePart,sinePart,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp
  rw [mul_sub ω,Real.sin_sub]
  ring

lemma primitive (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun y => ∫ u in (0:ℝ)..y, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

lemma angle (ω t : ℝ) :
    HasDerivAt (fun u => sin (ω*u)) (cos (ω*t)*ω) t ∧
    HasDerivAt (fun u => cos (ω*u)) (-sin (ω*t)*ω) t := by
  have h : HasDerivAt (fun u => ω*u) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  exact ⟨h.sin,h.cos⟩

theorem solve (hw : 0 < ω) (hf : Continuous f) :
    Rest (ω^2) f (wave ω f) (rate ω f) := by
  have hc (t : ℝ) : HasDerivAt (cosinePart ω f) (cos (ω*t)*f t) t :=
    primitive (f := fun u => cos (ω*u)*f u) (by fun_prop) t
  have hs (t : ℝ) : HasDerivAt (sinePart ω f) (sin (ω*t)*f t) t :=
    primitive (f := fun u => sin (ω*u)*f u) (by fun_prop) t
  refine ⟨by simp [wave,sinePart],by simp [rate,cosinePart],fun t => ?_,fun t => ?_⟩
  · obtain ⟨ha,hb⟩ := angle ω t
    convert (((ha.mul (hc t)).sub (hb.mul (hs t))).div_const ω) using 1
    · rfl
    unfold rate
    field_simp
    ring
  obtain ⟨ha,hb⟩ := angle ω t
  convert ((hb.mul (hc t)).add (ha.mul (hs t))) using 1
  · rfl
  unfold wave
  field_simp
  linear_combination -f t * sin_sq_add_cos_sq (ω*t)

end
end DFT.Lattice.Bridge.Memory
