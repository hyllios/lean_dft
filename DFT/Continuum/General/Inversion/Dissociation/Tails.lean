/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Dissociation.Fragments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Exponential tails between two separated fragments

The left amplitude is exp(l - αx), the right amplitude exp(r + βx).
The log-amplitudes l and r absorb the locations of the two centers.

## Main results

* `crossing` locates the density crossover.
* `inversion` evaluates the Cartesian Kohn–Sham inversion on the tails.
* `plateaus` gives the two limits of the continued interfragment profile.
-/

namespace DFT.Continuum.General.Inversion.Dissociation

open Filter Topology QM.Schrodinger.Basis Real
noncomputable section

abbrev Line := EuclideanSpace ℝ (Fin 1)

def tail (l k : ℝ) (x : Line) := Real.exp (l + k * x 0)

def center (l r α β : ℝ) := (l - r) / (α + β)

def fraction (s c x : ℝ) := (1 + Real.exp (2 * s * (x - c)))⁻¹

def wall (s c x : ℝ) := s ^ 2 / (8 * Real.cosh (s * (x - c)) ^ 2)

def ion (k : ℝ) := k ^ 2 / 2

def profile (α β c x : ℝ) :=
  fraction (α+β) c x * ion α + (1 - fraction (α+β) c x) * ion β + wall (α+β) c x

variable {α β s : ℝ}

lemma smooth_tail (l k : ℝ) : ContDiff ℝ 2 (tail l k) := by
  let L : Line →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact (contDiff_const.add (contDiff_const.mul L.contDiff)).exp

lemma D_tail (l k : ℝ) : D 0 (tail l k) = fun x => k * tail l k x := by
  let L : Line →L[ℝ] ℝ := EuclideanSpace.proj 0
  funext x
  have H := (((L.hasFDerivAt (x := x)).const_mul k).const_add l).exp
  unfold D
  rw [show fderiv ℝ (tail l k) x = _ from H.fderiv]
  simp [tail, L, mul_comm]

lemma drift_tail (l k : ℝ) (x : Line) : drift (tail l k) 0 x = k := by
  rw [drift, Pi.div_apply, D_tail]
  exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'

lemma potential_tail (l k : ℝ) (x : Line) : potential (tail l k) x = ion k := by
  have hd : D 0 (fun y => k * tail l k y) x = k * D 0 (tail l k) x := by
    have H := ((smooth_tail l k).differentiable (by decide) x).hasFDerivAt.const_mul k
    unfold D
    rw [H.fderiv]
    simp
  rw [potential, Fin.sum_univ_one, curvature, Pi.div_apply, D_tail, hd, D_tail, ion,
    ← mul_assoc, mul_div_cancel_right₀ _ (show tail l k x ≠ 0 from (Real.exp_pos _).ne'), sq]

theorem crossing (ha : 0 < α) (hb : 0 < β) (l r : ℝ) (x : Line) :
    tail l (-α) x ^ 2 = tail r β x ^ 2 ↔ x 0 = center l r α β := by
  rw [sq_eq_sq_iff_abs_eq_abs, tail, tail, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), Real.exp_injective.eq_iff, center,
    eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

lemma share_tail (ha : 0 < α) (hb : 0 < β) (l r : ℝ) (x : Line) :
    share (tail l (-α)) (tail r β) x = fraction (α+β) (center l r α β) (x 0) := by
  have he : 2 * (α+β) * (x 0 - center l r α β) =
      (r + β * x 0) + (r + β * x 0) - ((l + -α * x 0) + (l + -α * x 0)) := by
    unfold center
    field_simp
    ring
  rw [share, tail, tail, fraction, he, Real.exp_sub,
    Real.exp_add (r + β * x 0) _, Real.exp_add (l + -α * x 0) _]
  field_simp

lemma wall_eq (s c x : ℝ) :
    wall s c x = fraction s c x * (1 - fraction s c x) / 2 * s ^ 2 := by
  rw [wall, fraction, Real.cosh_eq, Real.exp_neg, mul_assoc 2 s,
    two_mul, Real.exp_add]
  field_simp
  ring

theorem inversion (ha : 0 < α) (hb : 0 < β) (l r : ℝ) (x : Line) :
    potential (combined (tail l (-α)) (tail r β)) x =
      profile α β (center l r α β) (x 0) := by
  have h := fragments (smooth_tail l (-α) |>.contDiffAt (x := x))
    (smooth_tail r β |>.contDiffAt) (Real.exp_pos _) (Real.exp_pos _)
    (EA := 0) (EB := 0) (VA := ion (-α)) (VB := ion β) 0
    (by rw [potential_tail, sub_zero]) (by rw [potential_tail, sub_zero])
  rw [zero_add, barrier, Fin.sum_univ_one, drift_tail, drift_tail, share_tail ha hb] at h
  rw [h, profile, wall_eq, ion, neg_sq]
  unfold ion
  ring

lemma fraction_left (hs : 0 < s) (c : ℝ) :
    Tendsto (fraction s c) atBot (𝓝 1) := by
  have hx : Tendsto (fun x : ℝ => 2 * s * (x - c)) atBot atBot := by
    apply (tendsto_const_mul_atBot_of_pos (by positivity : 0 < 2 * s)).2
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right atBot (-c) tendsto_id
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp hx)
  unfold fraction
  simpa only [add_zero, inv_one, Function.comp_def] using h.inv₀ (by norm_num)

lemma fraction_right (hs : 0 < s) (c : ℝ) :
    Tendsto (fraction s c) atTop (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => 2 * s * (x - c)) atTop atTop := by
    apply (tendsto_const_mul_atTop_of_pos (by positivity : 0 < 2 * s)).2
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-c) tendsto_id
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp hx))

theorem plateaus (ha : 0 < α) (hb : 0 < β) (c : ℝ) :
    Tendsto (profile α β c) atBot (𝓝 (ion α)) ∧ Tendsto (profile α β c) atTop (𝓝 (ion β)) := by
  let f := fun p : ℝ => p * ion α + (1 - p) * ion β + p * (1 - p) / 2 * (α+β)^2
  have hf : Continuous f := by unfold f; fun_prop
  have e : profile α β c = f ∘ fraction (α+β) c := by
    funext x
    rw [profile, wall_eq]
    rfl
  rw [e]
  have hs := add_pos ha hb
  exact ⟨by simpa [f] using (hf.tendsto 1).comp (fraction_left hs c),
    by simpa [f] using (hf.tendsto 0).comp (fraction_right hs c)⟩

end

end DFT.Continuum.General.Inversion.Dissociation
