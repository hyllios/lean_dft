/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshKinetic

/-!
# Piecewise affine lifts on the periodic ring

## Main results

* `sample_meshLift` recovers the grid vector at every node.
* `lift_form` identifies the exact weak action on all periodic H¹ tests.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

private def edge (i : Fin M) := Ioo (site i) ((i.val + 1 : ℝ) / M)

private lemma edge_right (i : Fin M) : (i.val + 1 : ℝ) / M ≤ 1 :=
  (div_le_one (by exact_mod_cast NeZero.pos M : 0 < (M : ℝ))).mpr (by exact_mod_cast i.isLt)

private lemma edge_sub (i : Fin M) : edge i ⊆ Ioo (0 : ℝ) 1 :=
  Ioo_subset_Ioo (site_mem i).1 (edge_right i)

private def stepVector (i : Fin M) : L2I :=
  indicatorConstLp 2 (show MeasurableSet (edge i) from measurableSet_Ioo)
    (measure_ne_top vol01 _) 1

private lemma step_inner (i : Fin M) (g : H1E) :
    inner ℝ (stepVector i) g.snd = fnE g ((i.val + 1 : ℝ) / M) - fnE g (site i) := by
  have ha := site_mem i
  have h : site i ≤ (i.val + 1 : ℝ) / M := by
    unfold site
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hb : (i.val + 1 : ℝ) / M ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans h, edge_right i⟩
  have hi := integrable_L2I g.snd
  rw [stepVector, L2.inner_indicatorConstLp_one, fnE, fnE, add_sub_add_left_eq_sub, prim, prim,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_of_mu1 hi hb)
      (intervalIntegrable_of_mu1 hi ha), intervalIntegral.integral_of_le h,
    integral_Ioc_eq_integral_Ioo]
  exact congrArg (fun μ ↦ ∫ x, g.snd x ∂μ)
    (Measure.restrict_restrict_of_subset (μ := volume) (edge_sub i))

private lemma step_diag (i j : Fin M) :
    inner ℝ (stepVector i) (stepVector j) = if i = j then 1 / (M : ℝ) else 0 := by
  rw [stepVector, stepVector, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
  split
  · subst j
    rw [inter_self, Measure.real, vol01,
      Measure.restrict_apply (show MeasurableSet (edge i) from measurableSet_Ioo),
      inter_eq_self_of_subset_left (edge_sub i), edge, Real.volume_Ioo, site,
      show (i.val + 1 : ℝ) / M - i.val / M = 1 / M by ring,
      ENNReal.toReal_ofReal (by positivity)]
  · rename_i h
    have sep (a b : Fin M) (hlt : a < b) : Disjoint (edge a) (edge b) := by
      apply Ioo_disjoint_Ioo.mpr
      refine (min_le_left _ _).trans (le_trans ?_ (le_max_right _ _))
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlt : (a.val : ℝ) + 1 ≤ b.val)
        (Nat.cast_nonneg _)
    have dis : Disjoint (edge i) (edge j) := (lt_or_gt_of_ne h).elim
      (sep i j) (fun h ↦ (sep j i h).symm)
    rw [dis.inter_eq]
    simp

private def affineData (z : Fin M → ℝ) : H1E :=
  WithLp.toLp 2 (z 0, ∑ i, ((M : ℝ) * (z (i + 1) - z i)) • stepVector i)

private lemma affine_step (z : Fin M → ℝ) (i : Fin M) :
    fnE (affineData z) ((i.val + 1 : ℝ) / M) - fnE (affineData z) (site i) =
      z (i + 1) - z i := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  rw [← step_inner]
  change inner ℝ (stepVector i) (∑ j, ((M : ℝ) * (z (j + 1) - z j)) • stepVector j) = _
  simp only [inner_sum, real_inner_smul_right, step_diag, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp

private lemma affine_node (z : Fin M → ℝ) (n : ℕ) (hn : n ≤ M) :
    fnE (affineData z) ((n : ℝ) / M) = z (Fin.ofNat M n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_div, fnE, prim_zero, add_zero]
    rfl
  | succ n ih =>
    let i : Fin M := ⟨n, hn⟩
    have h : Fin.ofNat M n = i := Fin.ext (Nat.mod_eq_of_lt hn)
    have h' : Fin.ofNat M (n + 1) = i + 1 := by
      rw [show (1 : Fin M) = Fin.ofNat M 1 from rfl, Fin.add_ofNat]
    have prev : fnE (affineData z) (site i) = z i := (ih (by omega)).trans (congrArg z h)
    rw [h', Nat.cast_succ]
    have step := affine_step z i
    rw [prev] at step
    exact sub_left_inj.mp step

/-- Periodic piecewise affine interpolation in continuum units. -/
def meshLift (z : Fin M → ℝ) : periodicSpace := by
  refine ⟨affineData z, (periodic_iff _).mpr ?_⟩
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have h := affine_node z M le_rfl
  rw [div_self hm.ne', show Fin.ofNat M M = 0 from Fin.ext (Nat.mod_self _)] at h
  simpa only [Nat.cast_zero, zero_div] using h.trans (affine_node z 0 (Nat.zero_le M)).symm

lemma sample_meshLift (z : Fin M → ℝ) : sample M (meshLift z) = z := by
  funext i
  exact (affine_node z i.val i.isLt.le).trans (congrArg z (Fin.ofNat_val_eq_self i))

lemma lift_gradient (z : Fin M → ℝ) (g : periodicSpace) :
    inner ℝ (meshLift z).val.snd g.val.snd = meshKinetic M (meshLift z) g := by
  change inner ℝ (∑ i, ((M : ℝ) * (z (i + 1) - z i)) • stepVector i) g.val.snd = _
  rw [meshKinetic_apply, sample_meshLift, Finset.mul_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, step_inner, next_sample, mul_assoc]
  rfl

lemma lift_variation (z : Fin M → ℝ) : ‖(meshLift z).val.snd‖ ^ 2 = variation z := by
  rw [← real_inner_self_eq_norm_sq, lift_gradient, meshKinetic_apply, sample_meshLift]
  simp only [variation, sq]

theorem lift_form (v z : Fin M → ℝ) (g : periodicSpace) :
    orbitalForm (atomic v) (meshLift z) g = atomic (action v (meshLift z)) g := by
  rw [orbitalForm_apply, lift_gradient, split_action]

end DFT.Continuum.Torus.Bose
