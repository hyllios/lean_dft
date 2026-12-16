/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Singular.Separation
import DFT.Continuum.Torus.Grid.Singular.Phase

/-!
# Comparing sampled and continuum inverse separations

The relative coordinate changes by at most one mesh spacing.
A remaining positive softening length allows comparison with
a bounded continuum truncation on the same state.

## Main results

* `dominates` compares the two regularized interactions.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open Finset
open scoped ENNReal Real ComplexConjugate InnerProductSpace

variable {N n spin b : ℕ}

lemma node_dist (b : ℕ) (x y : UnitAddCircle) :
    dist x y ≤ dist (node b x) (node b y) + 1 / (sites b : ℝ) := by
  have he : x - y = node b x - node b y +
      ((offset b x - offset b y : ℝ) : UnitAddCircle) := by
    rw [node, node, AddCircle.coe_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have h : ‖((offset b x - offset b y : ℝ) : UnitAddCircle)‖ ≤ ‖offset b x - offset b y‖ :=
    QuotientAddGroup.norm_mk_le_norm
  rw [Real.norm_eq_abs] at h
  exact h.trans (abs_le.mpr (by constructor <;> linarith [offset_bounds b x, offset_bounds b y]))

lemma gap {k : ℕ} (hk : k + 1 < sites b) :
    1 / (sites b : ℝ) + 1 / ((sites b : ℝ) ^ 2 + 1) ≤ 1 / ((k : ℝ) + 1) := by
  have h : (k : ℝ) + 1 + 1 ≤ sites b := by exact_mod_cast hk
  have hm := sites_pos b
  have h₁ : 1 / ((sites b : ℝ) ^ 2 + 1) ≤ 1 / ((sites b : ℝ) * (k + 1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  refine (add_le_add le_rfl h₁).trans ?_
  field_simp
  linarith

variable (i l : Fin (n + 1))

lemma dominates {k : ℕ} (hk : k + 1 < sites b) (x : UnitAddTorus (Fin (n + 1))) :
    (soft i l k).value (snap b x) ≤ (soft i l (sites b ^ 2)).value x := by
  rw [soft_value, soft_value, Nat.cast_pow]
  apply one_div_le_one_div_of_le (by positivity)
  change _ ≤ dist (node b (x i)) (node b (x l)) + _
  linarith [node_dist b (x i) (x l), gap hk]

lemma cap {k : ℕ} (hk : k + 1 < sites b) (x : UnitAddTorus (Fin (n + 1))) :
    (soft i l k).value x ≤ 2 * ((b : ℝ) + 1) := by
  rw [soft_value]
  refine (one_div_le_one_div_of_le (by positivity : 0 < 1 / ((k : ℝ) + 1))
    (le_add_of_nonneg_left dist_nonneg)).trans ?_
  rw [one_div_one_div]
  have h : (k : ℝ) + 1 < sites b := by exact_mod_cast hk
  unfold sites at h
  push_cast at h
  linarith

end

end DFT.Continuum.Torus.Grid.Singular
