/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshIndex
import DFT.Continuum.Torus.Bose.MeshModes
import DFT.Continuum.Torus.Bose.MeshReal
import ForMathlib.Analysis.Matrix.JointEigenbasis

/-!
# Counting grid levels by a form on periodic H¹

## Main results

* `grid_index` identifies the negative index of the atomic form shifted
  by the grid measure with the number of grid levels below the shift.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Matrix Matrix.Spectral

/-- Uniform probability measure supported on the grid. -/
def gridMeasure (M : ℕ) [NeZero M] := atomic (fun _ : Fin M ↦ 1)

private def samples (M : ℕ) [NeZero M] :
    periodicSpace →ₗ[ℝ] EuclideanSpace ℝ (Fin M) where
  toFun g := WithLp.toLp 2 (sample M g)
  map_add' f g := by ext i; exact fnE_add _ _ (site_mem i)
  map_smul' c f := by ext i; exact fnE_smul' c _ (site_mem i)

private lemma grid_inner (v : Fin M → ℝ) (g : periodicSpace) :
    (M : ℝ) * atomic (action v g) g =
      ∑ i, gridLevel v i * ‖inner ℝ (gridBasis v i) (samples M g)‖ ^ 2 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have he (k : Fin M) : realGrid v *ᵥ (gridBasis v k).ofLp =
      (gridLevel v k : ℝ) • (gridBasis v k).ofLp :=
    (realGrid_hermitian v).mulVec_eigenvectorBasis k
  have H := re_star_dotProduct_mulVec_eq_sum (lam := gridLevel v) (gridBasis v) he (samples M g)
  rw [← H, atomic_apply, pairing, mul_div_cancel₀ _ hm.ne']
  change _ = star (sample M g) ⬝ᵥ (realGrid v *ᵥ sample M g)
  have h (i : Fin M) : (realGrid v *ᵥ sample M g) i = action v g i := by
    have e := congrArg Complex.re (grid_action v (fun j ↦ (sample M g j : ℂ)) i)
    simpa [realGrid, Matrix.mulVec, dotProduct, Complex.re_sum, pow_two, action] using e
  simp only [dotProduct, Pi.star_apply, star_trivial, h, mul_comm]

private lemma grid_form_comparison (v : Fin M → ℝ) (L : ℝ) (g : periodicSpace) :
    (∑ i, (gridLevel v i - L) * ‖inner ℝ (gridBasis v i) (samples M g)‖ ^ 2) ≤
      (M : ℝ) * orbitalForm (atomic v - L • gridMeasure M) g g := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have mass : (M : ℝ) * gridMeasure M (periodicProduct g g) = ‖samples M g‖ ^ 2 := by
    have h (i : Fin M) : sample M (periodicProduct g g) i = sample M g i ^ 2 :=
      (fnE_dE2 _ _ (site_mem i)).trans (sq _).symm
    rw [gridMeasure, atomic_apply, pairing, mul_div_cancel₀ _ hm.ne', EuclideanSpace.norm_sq_eq]
    simp only [h, one_mul, Real.norm_eq_abs, sq_abs]
    rfl
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    OrthonormalBasis.sum_sq_norm_inner_right, ← grid_inner, ← mass]
  have hk : meshKinetic M g g = variation (sample M g) := by
    simp only [meshKinetic_apply, variation, sq]
  rw [split_action, hk, orbitalForm_apply, real_inner_self_eq_norm_sq, sub_apply, smul_apply,
    smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (sample_variation_gradient M g) hm.le]

private lemma grid_diagonal (v : Fin M → ℝ) (L : ℝ) (k l : Fin M) :
    orbitalForm (atomic v - L • gridMeasure M)
      (meshLift (gridBasis v k).ofLp) (meshLift (gridBasis v l).ofLp) =
      if k = l then (gridLevel v k - L) / M else 0 := by
  let f (i) := meshLift (gridBasis v i).ofLp
  have mass : gridMeasure M (periodicProduct (f k) (f l)) =
      (if k = l then 1 else 0 : ℝ) / M := by
    have H (i : Fin M) : sample M (periodicProduct (f k) (f l)) i =
        sample M (f k) i * sample M (f l) i := fnE_dE2 _ _ (site_mem i)
    simp only [gridMeasure, atomic_apply, pairing, H, f, sample_meshLift, one_mul, grid_orthogonal]
  have eq : orbitalForm (atomic v) (f k) (f l) =
      gridLevel v k * gridMeasure M (periodicProduct (f k) (f l)) :=
    lift_mode (grid_basis_eigen v k) _
  change orbitalForm _ (f k) (f l) = _
  rw [orbitalForm_apply, sub_apply, smul_apply, smul_eq_mul, ← add_sub_assoc,
    ← orbitalForm_apply, eq, mass]
  split <;> ring

theorem grid_index (v : Fin M → ℝ) (L : ℝ) :
    FormIndex (atomic v - L • gridMeasure M) {i : Fin M // gridLevel v i < L} := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  constructor
  · refine ⟨fun i ↦ meshLift (gridBasis v i.val).ofLp, fun i ↦ (gridLevel v i.val - L) / M,
      fun i ↦ div_neg_of_neg_of_pos (sub_neg.mpr i.prop) hm, fun i j ↦ ?_⟩
    simp only [grid_diagonal, Subtype.val_inj]
  · let T := LinearMap.pi fun i : {i : Fin M // gridLevel v i < L} ↦
      (innerₗ _ (gridBasis v i.val)).comp (samples M)
    refine ⟨T, fun g hg ↦ ?_⟩
    apply nonneg_of_mul_nonneg_right _ hm
    refine le_trans (Finset.sum_nonneg fun i _ ↦ ?_) (grid_form_comparison v L g)
    by_cases h : gridLevel v i < L
    · have h0 : inner ℝ (gridBasis v i) (samples M g) = 0 := congrFun hg ⟨i, h⟩
      simp [h0]
    · exact mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sq_nonneg _)

end DFT.Continuum.Torus.Bose
