/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Dissociation.Stability
import DFT.Continuum.General.InversionCusp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hydrogenic reference density at the bond midpoint

## Main results

* `midpoint` evaluates the reference inverse in three dimensions.
* `midpoint_error` isolates the missing curvature information for a
  reflection-symmetric density at the center.
-/

namespace DFT.Continuum.General.Inversion.Dissociation

open QM.Schrodinger.Kato QM.Schrodinger.Basis Cusp
noncomputable section

def atom (z y : R3) := orbital 1 (y - z)
def reference (z : R3) := combined (orbital 1) (atom z)

variable {x : R3}

lemma atom_positive (x : R3) : 0 < orbital 1 x := by
  unfold orbital hydrogen
  positivity

lemma smooth_atom (hx : x ≠ 0) : ContDiffAt ℝ 2 (orbital 1) x :=
  contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_norm ℝ hx)).neg.exp)

lemma translate (f : R3 → ℝ) (z : R3) (i : Fin 3) :
    D i (fun y => f (y-z)) = fun y => D i f (y-z) := by
  funext y
  simp only [D, sub_eq_add_neg, fderiv_comp_add_right]

lemma potential_atom (z y : R3) : potential (atom z) y = potential (orbital 1) (y-z) := by
  change potential (fun x => orbital 1 (x-z)) y = _
  simp only [potential, curvature, Pi.div_apply, translate]

lemma drift_atom (hx : x ≠ 0) (i : Fin 3) : drift (orbital 1) i x = -radial i x := by
  rw [drift, Pi.div_apply, D_orbital _ _ hx, neg_one_mul, neg_div,
    mul_div_cancel_right₀ _ (atom_positive x).ne']

lemma left_right (x : R3) : x - (x+x) = -x := by abel

lemma mirror (x : R3) : atom (x+x) x = orbital 1 x := by
  rw [atom, left_right]
  simp [orbital, hydrogen]

lemma translated_smooth (hx : x ≠ 0) : ContDiffAt ℝ 2 (atom (x+x)) x := by
  exact (smooth_atom (show x - (x+x) ≠ 0 by rw [left_right]; exact neg_ne_zero.mpr hx)).comp x
    (contDiffAt_id.sub contDiffAt_const)

lemma smooth_reference (hx : x ≠ 0) : ContDiffAt ℝ 2 (reference (x+x)) x :=
  ((((smooth_atom hx).pow 2).add ((translated_smooth hx).pow 2)).div_const (2 : ℝ)).sqrt
    (show (orbital 1 x ^ 2 + atom (x+x) x ^ 2)/2 ≠ 0 by
      have := atom_positive x
      positivity)

lemma midpoint_barrier (hx : x ≠ 0) : barrier (orbital 1) (atom (x+x)) x = 1/2 := by
  have p : share (orbital 1) (atom (x+x)) x = 1/2 := by
    rw [share, mirror]
    have := atom_positive x
    field_simp
    ring
  have hd (i : Fin 3) : drift (atom (x+x)) i x = radial i x := by
    change D i (fun y => orbital 1 (y-(x+x))) x / orbital 1 (x-(x+x)) = _
    simp only [translate, left_right x]
    change drift (orbital 1) i (-x) = _
    rw [drift_atom (neg_ne_zero.mpr hx)]
    simp [radial, neg_div]
  have h (i : Fin 3) :
      (drift (orbital 1) i x - drift (atom (x+x)) i x)^2 = 4 * radial i x ^ 2 := by
    rw [drift_atom hx, hd]
    ring
  simp only [barrier, p, h, ← Finset.mul_sum, radial_sum hx]
  norm_num

theorem midpoint (hx : x ≠ 0) :
    potential (reference (x+x)) x = 1 - 2 / (2 * ‖x‖) := by
  have hq : potential (atom (x+x)) x = attraction 1 x + 1 ^ 2 / 2 := by
    rw [potential_atom, left_right, inverse_off_nucleus one_pos (neg_ne_zero.mpr hx)]
    simp [attraction]
  have h := fragments (smooth_atom hx) (translated_smooth hx) (atom_positive x)
    (by rw [mirror]; exact atom_positive x) (EA := -(1^2/2)) (EB := -(1^2/2))
    (VA := attraction 1 x) (VB := attraction 1 x) 0
    (by rw [sub_neg_eq_add, inverse_off_nucleus one_pos hx]) (by rw [sub_neg_eq_add, hq])
  rw [zero_add, midpoint_barrier hx] at h
  rw [reference, h, attraction]
  ring

lemma symmetric_derivative {r : R3 → ℝ} (hr : DifferentiableAt ℝ r x)
    (he : ∀ y, r (x + x - y) = r y) (i : Fin 3) : D i r x = 0 := by
  have h := (show HasFDerivAt r (fderiv ℝ r x) (x+x-x) by
    rw [add_sub_cancel_right]; exact hr.hasFDerivAt).comp x
      ((hasFDerivAt_id x).const_sub (x+x))
  rw [show r ∘ HSub.hSub (x+x) = r by funext y; exact he y] at h
  have e := congrArg (fun L : R3 →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 3) ℝ i)) h.fderiv
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg] at e
  unfold D
  linarith

lemma reference_symm (x y : R3) : reference (x+x) (x+x-y) = reference (x+x) y := by
  have h : orbital 1 (x+x-y) = orbital 1 (y-(x+x)) := by simp [orbital, hydrogen, norm_sub_rev]
  rw [reference, combined, combined, atom, atom, sub_right_comm, sub_self, zero_sub, h]
  simp [orbital, hydrogen, add_comm]

theorem midpoint_ratio (hx : x ≠ 0) {r : R3 → ℝ} (hr : ContDiffAt ℝ 2 r x)
    (hp : 0 < r x) :
    potential (correctedOrbital (reference (x+x)) r) x =
      1 - 2 / (2 * ‖x‖) + (∑ i, D i (D i r) x) / (4 * r x) -
        (∑ i, D i r x ^ 2) / (8 * r x ^ 2) := by
  have hu : 0 < reference (x+x) x := by
    have := atom_positive x
    unfold reference combined
    positivity
  have hd := symmetric_derivative ((smooth_reference hx).differentiableAt (by decide))
    (reference_symm x)
  have he := relative_identity (smooth_reference hx) hr hu hp
  rw [midpoint hx] at he
  simp only [changeTerm, drift, Pi.div_apply, hd, zero_div, zero_mul, add_zero,
    Finset.sum_sub_distrib, ← Finset.sum_div] at he
  linarith

theorem midpoint_error (hx : x ≠ 0) {r : R3 → ℝ} (hr : ContDiffAt ℝ 2 r x)
    (hp : 0 < r x) (he : ∀ y, r (x + x - y) = r y) :
    potential (correctedOrbital (reference (x+x)) r) x =
      1 - 2 / (2 * ‖x‖) + (∑ i, D i (D i r) x) / (4 * r x) := by
  have hu : 0 < reference (x+x) x := by
    have := atom_positive x
    unfold reference combined
    positivity
  have h := relative_identity (smooth_reference hx) hr hu hp
  rw [midpoint hx] at h
  simp only [changeTerm, symmetric_derivative (hr.differentiableAt (by decide)) he,
    mul_zero, zero_div, add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
    ← Finset.sum_div] at h
  linarith

end

end DFT.Continuum.General.Inversion.Dissociation
