/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Existence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The angular part of the geometric singlet dimer equation

In normalized transverse coordinates the two fixed meridians are retained
by an everywhere regular rational parametrization on the unit circle.
The integrating factor is needed only inside an open interval.

## Main results

* `solution` propagates an arbitrary initial unit direction.
* `classify` identifies every differentiable solution with that formula.
-/

namespace DFT.Lattice.TDDFT.Geometric

namespace Circle

open Set Filter Topology MeasureTheory

noncomputable section

def denom (f v : ℝ) := (1 + v) * f ^ 2 + (1 - v)
def first (f u v : ℝ) := 2 * u * f / denom f v
def second (f v : ℝ) := ((1 + v) * f ^ 2 - (1 - v)) / denom f v

lemma denom_pos {f u v : ℝ} (hf : 0 < f) (h : u ^ 2 + v ^ 2 = 1) : 0 < denom f v := by
  have ha : 0 ≤ 1 + v := by nlinarith [sq_nonneg (v + 1)]
  have hb : 0 ≤ 1 - v := by nlinarith [sq_nonneg (v - 1)]
  unfold denom
  rcases ha.eq_or_lt with he | he
  · rw [← he, zero_mul]
    linarith
  exact add_pos_of_pos_of_nonneg (by positivity) hb

lemma unit {f u v : ℝ} (hf : 0 < f) (h : u ^ 2 + v ^ 2 = 1) :
    first f u v ^ 2 + second f v ^ 2 = 1 := by
  have hd := denom_pos hf h
  unfold first second
  field_simp
  unfold denom
  linear_combination 4 * f ^ 2 * h

lemma compose {f g u v : ℝ} (hf : 0 < f) (hg : 0 < g) (h : u ^ 2 + v ^ 2 = 1) :
    first g (first f u v) (second f v) = first (g * f) u v ∧
    second g (second f v) = second (g * f) v := by
  have hd := denom_pos hf h
  have hdf := denom_pos (mul_pos hg hf) h
  have hid : denom g (second f v) = 2 * denom (g * f) v / denom f v := by
    unfold second
    rw [denom]
    field_simp
    unfold denom
    ring
  constructor
  · unfold first
    rw [hid]
    field_simp
  · rw [second, hid]
    unfold second
    field_simp
    unfold denom
    ring

@[simp] lemma first_one (u v : ℝ) : first 1 u v = u := by
  have h : denom 1 v = 2 := by unfold denom; ring
  rw [first, h]
  ring

@[simp] lemma second_one (v : ℝ) : second 1 v = v := by
  have h : denom 1 v = 2 := by unfold denom; ring
  rw [second, h]
  ring

/-- Adding the logarithmic derivative of the transfer factor changes the
angular coefficient by precisely that amount. -/
theorem transfer {t k l : ℝ} {f u v : ℝ → ℝ}
    (hu : HasDerivAt u (-k * u t * v t) t)
    (hv : HasDerivAt v (k * (1 - v t ^ 2)) t)
    (hf : HasDerivAt f (l * f t) t)
    (hp : 0 < f t) (h : u t ^ 2 + v t ^ 2 = 1) :
    HasDerivAt (fun s => first (f s) (u s) (v s))
      (-(k + l) * first (f t) (u t) (v t) * second (f t) (v t)) t ∧
    HasDerivAt (fun s => second (f s) (v s))
      ((k + l) * (1 - second (f t) (v t) ^ 2)) t := by
  have ha := (hv.const_add 1).mul (hf.pow 2)
  have hb := hv.const_sub 1
  have hd := denom_pos hp h
  constructor
  · refine ((((hu.const_mul 2).mul hf).div (ha.add hb) hd.ne').congr_deriv ?_)
    unfold first second denom
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
    unfold denom at hd
    field_simp [hd.ne']
    ring
  · refine (((ha.sub hb).div (ha.add hb) hd.ne').congr_deriv ?_)
    rw [second, div_pow, one_sub_div (pow_ne_zero 2 hd.ne'), ← mul_div_assoc]
    unfold denom
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.sub_apply]
    unfold denom at hd
    field_simp [hd.ne']
    ring

/-- Integrating factor based at an interior time. -/
def factor (k : ℝ → ℝ) (s t : ℝ) := Real.exp (∫ z in s..t, k z)

lemma factor_pos (k : ℝ → ℝ) (s t : ℝ) : 0 < factor k s t := Real.exp_pos _

@[simp] lemma factor_self (k : ℝ → ℝ) (s : ℝ) : factor k s s = 1 := by
  simp [factor]

variable {I : Set ℝ} {k : ℝ → ℝ} {s t : ℝ}

lemma factor_deriv (ho : IsOpen I) (hc : IsPreconnected I)
    (hk : ContinuousOn k I) (hs : s ∈ I) (ht : t ∈ I) :
    HasDerivAt (factor k s) (k t * factor k s t) t := by
  have hi : IntervalIntegrable k volume s t :=
    (hk.mono (hc.ordConnected.uIcc_subset hs ht)).intervalIntegrable
  have hm : StronglyMeasurableAtFilter k (𝓝 t) :=
    ⟨I, ho.mem_nhds ht, hk.aestronglyMeasurable ho.measurableSet⟩
  have h := intervalIntegral.integral_hasDerivAt_right hi hm (hk.continuousAt (ho.mem_nhds ht))
  exact h.exp.congr_deriv (mul_comm _ _)

/-- The normalized horizontal equations on an interval of positive occupations. -/
def Solves (I : Set ℝ) (k u v : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, u t ^ 2 + v t ^ 2 = 1 ∧ HasDerivAt u (-k t * u t * v t) t ∧
    HasDerivAt v (k t * (1 - v t ^ 2)) t

theorem solution (ho : IsOpen I) (hc : IsPreconnected I)
    (hk : ContinuousOn k I) (hs : s ∈ I) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    Solves I k (fun t => first (factor k s t) a b) (fun t => second (factor k s t) b) := by
  intro t ht
  refine ⟨unit (factor_pos ..) hab, ?_⟩
  have ha : HasDerivAt (fun _ : ℝ => a) (-(0 : ℝ) * a * b) t := by
    simpa using hasDerivAt_const t a
  have hb : HasDerivAt (fun _ : ℝ => b) ((0 : ℝ) * (1 - b ^ 2)) t := by
    simpa using hasDerivAt_const t b
  simpa only [zero_add] using transfer (k := 0) ha hb
    (factor_deriv ho hc hk hs ht) (factor_pos ..) hab

/-- Apply the inverse propagator to a solution. Its derivative vanishes. -/
theorem classify (ho : IsOpen I) (hc : IsPreconnected I)
    (hk : ContinuousOn k I) (hs : s ∈ I) {u v : ℝ → ℝ}
    (h : Solves I k u v) (ht : t ∈ I) :
    u t = first (factor k s t) (u s) (v s) ∧ v t = second (factor k s t) (v s) := by
  let f := factor k s
  let U z := first (f z)⁻¹ (u z) (v z)
  let V z := second (f z)⁻¹ (v z)
  have he (z : ℝ) (hz : z ∈ I) : HasDerivAt U 0 z ∧ HasDerivAt V 0 z := by
    have hf : 0 < f z := factor_pos ..
    have hi : HasDerivAt (fun t => (f t)⁻¹) (-k z * (f z)⁻¹) z := by
      refine ((factor_deriv ho hc hk hs hz).inv hf.ne').congr_deriv ?_
      change -(k z * f z) / f z ^ 2 = _
      field_simp
    obtain ⟨hp, hu, hv⟩ := h z hz
    simpa only [add_neg_cancel, neg_zero, zero_mul] using
      transfer hu hv hi (inv_pos.mpr hf) hp
  have constant (g : ℝ → ℝ) (hg : ∀ z ∈ I, HasDerivAt g 0 z) : g t = g s :=
    ho.is_const_of_deriv_eq_zero hc
      (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hg z hz).deriv) ht hs
  have hu : U t = u s := (constant U (fun z hz => (he z hz).1)).trans (by simp [U, f])
  have hv : V t = v s := (constant V (fun z hz => (he z hz).2)).trans (by simp [V, f])
  have hp : 0 < f t := factor_pos ..
  have H := compose (inv_pos.mpr hp) hp (h t ht).1
  rw [mul_inv_cancel₀ hp.ne', first_one, second_one] at H
  rw [← hu, ← hv]
  exact ⟨H.1.symm, H.2.symm⟩

end

end Circle

end DFT.Lattice.TDDFT.Geometric
