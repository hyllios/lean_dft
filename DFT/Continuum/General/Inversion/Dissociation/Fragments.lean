/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Kohn–Sham potential for a sum of fragment densities

The result is pointwise. Only local smoothness and positivity are needed,
so the statement also applies away from nuclear singularities.

## Main results

* `fragments` separates potential, energy offset and gradient contributions.
* `barrier_zero` characterizes absence of the nonnegative barrier.
-/

namespace DFT.Continuum.General.Inversion.Dissociation

open Filter Topology QM.Schrodinger.Basis
noncomputable section

variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def combined (u v : X → ℝ) (x : X) := √((u x ^ 2 + v x ^ 2) / 2)

def share (u v : X → ℝ) (x : X) := u x ^ 2 / (u x ^ 2 + v x ^ 2)

def barrier (u v : X → ℝ) (x : X) :=
  share u v x * (1 - share u v x) / 2 * ∑ i, (drift u i x - drift v i x) ^ 2

variable {u v w : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}

lemma combined_density (u v : X → ℝ) (x : X) :
    density (combined u v) x = u x ^ 2 + v x ^ 2 := by
  rw [density, combined, Real.sq_sqrt (by positivity)]
  ring

lemma share_bounds (hu : 0 < u x) (hv : 0 < v x) :
    0 < share u v x ∧ share u v x < 1 := by
  unfold share
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith)⟩

lemma barrier_nonneg (hu : 0 < u x) (hv : 0 < v x) : 0 ≤ barrier u v x := by
  have hp := share_bounds hu hv
  unfold barrier
  exact mul_nonneg (by have := hp.1; have := sub_pos.mpr hp.2; positivity)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem barrier_zero (hu : 0 < u x) (hv : 0 < v x) :
    barrier u v x = 0 ↔ ∀ i, drift u i x = drift v i x := by
  have hp := share_bounds hu hv
  have hb : 0 < share u v x * (1 - share u v x) / 2 :=
    half_pos (mul_pos hp.1 (sub_pos.mpr hp.2))
  rw [barrier, mul_eq_zero, or_iff_right hb.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

private lemma c2 (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (h : 0 < u x) :
    ContDiffAt ℝ 2 (combined u v) x :=
  (((hu.pow 2).add (hv.pow 2)).div_const (2 : ℝ)).sqrt
    (show (u x ^ 2 + v x ^ 2) / 2 ≠ 0 by positivity)

lemma product (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (i : Fin d) : D i (u * v) x = u x * D i v x + v x * D i u x := by
  simp only [D, fderiv_mul hu hv, add_apply,
    smul_apply, smul_eq_mul]

private lemma plus (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (i : Fin d) : D i (u + v) x = D i u x + D i v x := by
  simp only [D, fderiv_add hu hv, add_apply]

private lemma first (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) (he : w * w + w * w = u * u + v * v) (i : Fin d) :
    (w * D i w + w * D i w) x = (u * D i u + v * D i v) x := by
  have hd := congrArg (fun f => D i f x) he
  rw [plus (hw.mul hw) (hw.mul hw), plus (hu.mul hu) (hv.mul hv),
    product hw hw, product hu hu, product hv hv] at hd
  simp only [Pi.add_apply, Pi.mul_apply]
  linarith

private lemma second (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hw : ContDiffAt ℝ 2 w x) (he : w * w + w * w = u * u + v * v) (i : Fin d) :
    2 * (w x * D i (D i w) x + D i w x ^ 2) =
      u x * D i (D i u) x + D i u x ^ 2 + (v x * D i (D i v) x + D i v x ^ 2) := by
  have hd : (w * D i w + w * D i w) =ᶠ[𝓝 x] (u * D i u + v * D i v) := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp),
      hw.eventually (by simp)] with y hy hz ht
    exact first (hy.differentiableAt (by decide)) (hz.differentiableAt (by decide))
      (ht.differentiableAt (by decide)) he i
  have e : D i (w * D i w + w * D i w) x = D i (u * D i u + v * D i v) x := by
    rw [D, D, hd.fderiv_eq]
  have dd {f : X → ℝ} (h : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (D i f) x :=
    ((h.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have du := hu.differentiableAt (by decide)
  have dv := hv.differentiableAt (by decide)
  have dw := hw.differentiableAt (by decide)
  rw [plus (dw.mul (dd hw)) (dw.mul (dd hw)), plus (du.mul (dd hu)) (dv.mul (dd hv)),
    product dw (dd hw), product du (dd hu), product dv (dd hv)] at e
  linarith

lemma curvature_sum (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hu' : 0 < u x) (hv' : 0 < v x) (i : Fin d) :
    curvature (combined u v) i x =
      share u v x * curvature u i x + (1 - share u v x) * curvature v i x +
      share u v x * (1 - share u v x) * (drift u i x - drift v i x) ^ 2 := by
  let w := combined u v
  have hw := c2 hu hv hu'
  have hw' : 0 < w x := Real.sqrt_pos.mpr (by positivity)
  have he : w * w + w * w = u * u + v * v := by
    funext y
    have h : 2 * w y ^ 2 = u y ^ 2 + v y ^ 2 := combined_density u v y
    simp only [Pi.mul_apply, Pi.add_apply]
    linarith
  have h0 : 2 * w x ^ 2 = u x ^ 2 + v x ^ 2 := combined_density u v x
  have h1 := first (hu.differentiableAt (by decide)) (hv.differentiableAt (by decide))
    (hw.differentiableAt (by decide)) he i
  simp only [Pi.mul_apply, Pi.add_apply] at h1
  have h2 := second hu hv hw he i
  have e1 : D i w x / w x = (u x * D i u x + v x * D i v x) / (u x ^ 2 + v x ^ 2) := by
    rw [← h0]
    field_simp
    linarith
  have e2 : D i (D i w) x / w x + (D i w x / w x) ^ 2 =
      (u x * D i (D i u) x + D i u x ^ 2 + (v x * D i (D i v) x + D i v x ^ 2)) /
        (u x ^ 2 + v x ^ 2) := by
    rw [← h0]
    field_simp
    linarith
  rw [e1] at e2
  simp only [curvature, drift, Pi.div_apply, share]
  rw [eq_sub_of_add_eq e2]
  field_simp
  ring

theorem fragments (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hu' : 0 < u x) (hv' : 0 < v x) {VA VB EA EB : ℝ} (E : ℝ)
    (ha : potential u x = VA - EA) (hb : potential v x = VB - EB) :
    E + potential (combined u v) x =
      share u v x * VA + (1 - share u v x) * VB +
      (share u v x * (E - EA) + (1 - share u v x) * (E - EB)) + barrier u v x := by
  rw [show VA = potential u x + EA by linarith, show VB = potential v x + EB by linarith]
  simp only [potential, curvature_sum hu hv hu' hv', barrier, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

end

end DFT.Continuum.General.Inversion.Dissociation
