/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.SquareSpectrum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Inverting the square ensemble imbalance

Differentiate the minimum by testing against one fixed minimizing frame.
This covers every possible choice of basis in the central doublet.

## Main results

* `SquareGOK.imbalance_eq` gives the measured imbalance for every minimizer.
* `SquareGOK.field_unique` and `SquareGOK.tied` identify the weight threshold.
* `SquareGOK.two_state` applies the result to the ground and first excited states.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace SquareGOK

noncomputable section
open Matrix QM.Finite QM.Finite.Ensemble DFT.Lattice.Bridge.Square.Spectroscopy
open DFT.Lattice.HK DFT.Lattice.TDDFT DFT.Scope Filter Topology

def density (w : Weights 6) (φ : Frame) (i : Fin 4) :=
  energy (site i) w φ

def imbalance (n : Fin 4 → ℝ) := n 0 + n 1 - n 2 - n 3

private lemma affine (a : ℝ) :
    shifted a = shifted 0 + a • (site 0 + site 1 + (-1 : ℝ) • (site 2 + site 3)) := by
  ext i j
  by_cases h : i = j
  · subst j
    fin_cases i <;>
      norm_num [shifted, hamN, H0sq, occ4, vsq0, wsq, site, dotProduct, Fin.sum_univ_succ,
        Matrix.one_apply, Complex.real_smul] <;> ring
  · simp [shifted, hamN, site, h]

theorem trial (w : Weights 6) (φ : Frame) (a : ℝ) :
    energy (shifted a) w φ = energy (shifted 0) w φ + a * imbalance (density w φ) := by
  change trv (shifted a) (QM.Finite.Ensemble.state w φ) = _
  rw [affine, trv_add, trv_smul, trv_add, trv_add, trv_smul, trv_add]
  change energy (shifted 0) w φ + a * ((density w φ 0 + density w φ 1) +
    -1 * (density w φ 2 + density w φ 3)) = _
  unfold imbalance
  ring

def Minimizes (w : Weights 6) (a : ℝ) (φ : Frame) := energy (shifted a) w φ = value w a

lemma radius_deriv (a : ℝ) : HasDerivAt radius (a / radius a) a := by
  have hd := (((hasDerivAt_id' a).pow 2).const_add (1 : ℝ)).sqrt
    (by simp only [Pi.pow_apply]; positivity)
  apply hd.congr_deriv
  simp only [radius, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

lemma value_deriv (w : Weights 6) (a : ℝ) :
    HasDerivAt (value w) (-(2 * (w.w 1 - w.w 4)) * (a / radius a)) a := by
  apply (((radius_deriv a).const_mul (2 * (w.w 1 - w.w 4))).const_sub
    ((5/2) * (w.w 1 + w.w 2 + w.w 3 + w.w 4) + 5*w.w 5)).congr_deriv
  ring

variable {a b : ℝ} {w : Weights 6} {φ ψ : Frame}

theorem imbalance_eq (ha : |a| < 3 / 4) (hφ : Minimizes w a φ) :
    imbalance (density w φ) = -(2 * (w.w 1 - w.w 4)) * (a / radius a) := by
  let f := fun t => energy (shifted 0) w φ + t * imbalance (density w φ)
  have h : IsLocalMin (fun t => f t - value w t) a := by
    have ho := (continuous_abs.continuousAt (x := a)).eventually (gt_mem_nhds ha)
    filter_upwards [ho] with x hx
    dsimp only [f]
    rw [← trial, ← trial, hφ, sub_self]
    exact sub_nonneg.mpr ((minimum hx w).2 ⟨φ, rfl⟩)
  have hd : HasDerivAt f (imbalance (density w φ)) a := by
    exact (((hasDerivAt_id' a).mul_const (imbalance (density w φ))).const_add
      (energy (shifted 0) w φ)).congr_deriv (one_mul _)
  exact sub_eq_zero.mp (h.hasDerivAt_eq_zero (hd.sub (value_deriv w a)))

private lemma ratio_inj (h : a / radius a = b / radius b) : a = b := by
  have ha := radius_pos a
  have hb := radius_pos b
  have he := (div_eq_div_iff ha.ne' hb.ne').mp h
  have hs := congrArg (fun x : ℝ => x^2) he
  simp only [mul_pow, radius_sq] at hs
  have heq : a^2 = b^2 := by linarith
  have hr : radius a = radius b := by unfold radius; rw [heq]
  rw [hr] at he
  exact mul_right_cancel₀ hb.ne' he

theorem field_unique (ha : |a| < 3 / 4) (hb : |b| < 3 / 4)
    (hw : w.w 4 < w.w 1) (hφ : Minimizes w a φ) (hψ : Minimizes w b ψ)
    (hd : density w φ = density w ψ) : a = b := by
  have h := congrArg imbalance hd
  rw [imbalance_eq ha hφ, imbalance_eq hb hψ] at h
  exact ratio_inj (mul_left_cancel₀ (neg_ne_zero.mpr (by positivity)) h)

theorem tied (ha : |a| < 3 / 4) (hw : w.w 1 = w.w 4) (hφ : Minimizes w a φ)
    (b : ℝ) : Minimizes w b φ := by
  have hd := imbalance_eq ha hφ
  simp only [hw, sub_self, mul_zero, neg_zero, zero_mul] at hd
  unfold Minimizes at hφ ⊢
  rw [trial, hd] at hφ ⊢
  simpa [value, hw] using hφ

theorem two_state {p : ℝ} (hp : 0 < p) (hu : p ≤ 1 / 2)
    (ha : |a| < 3 / 4) (hb : |b| < 3 / 4)
    (hφ : Minimizes (twoWeights 4 p hp.le hu) a φ)
    (hψ : Minimizes (twoWeights 4 p hp.le hu) b ψ)
    (hd : density (twoWeights 4 p hp.le hu) φ = density (twoWeights 4 p hp.le hu) ψ) :
    a = b := field_unique ha hb (by exact hp) hφ hψ hd

end
end SquareGOK

end DFT.Lattice.Bridge.Ensemble
