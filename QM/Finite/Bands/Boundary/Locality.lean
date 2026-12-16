/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Boundary.SpectralWeight

/-!
# Changing the boundary without a second gap assumption

Transfer the local average of the error polynomial from the
reference system. A level at the chemical potential of the
modified system can be filled independently of its neighbours.

## Main results

* `edge_filling` bounds density changes allowing open-shell fillings.
* `one_gap` compares the two Fermi projectors in the bulk.
-/

namespace QM.Finite.Bands.Boundary

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

variable {ι : Type*} {d : ι → ℕ} {H K : Matrix ι ι ℂ}
variable [Fintype ι] [DecidableEq ι]
variable {μ W δ : ℝ} {n : ℕ} {x : ι}

lemma error_average (hK : K.IsHermitian) (hW : 0 < W)
    (hw : ∀ i, |hK.eigenvalues i - μ| ≤ W)
    {a : ι → ℝ} (ha : ∀ i, Fills μ (hK.eigenvalues i) (a i)) (n : ℕ) (x : ι) :
    ‖(density hK a x : ℂ) - bernsteinMat K μ W n x x‖ ≤ ‖cfc (weight μ W n) K x x‖ := by
  rw [bernsteinMat_eq_cfc hK,local_average hK,local_average hK,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  unfold density
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (step_bound hW (hw i) (ha i) n) (sq_nonneg _)

variable (h : Match d 1 H K) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hW : 0 < W) (hd : 0 ≤ δ)
    (hw : ∀ i, |hH.eigenvalues i - μ| ≤ W) (hk : ∀ i, |hK.eigenvalues i - μ| ≤ W)
    (hg : ∀ i, δ ≤ |hH.eigenvalues i - μ|) (hx : n ≤ d x)

include h hW hd hw hk hg hx

theorem edge_filling {a : ι → ℝ} (ha : ∀ i, Fills μ (hK.eigenvalues i) (a i)) :
    ‖specProj H μ x x - (density hK a x : ℂ)‖ ≤ 2*(1-δ^2/W^2)^n := by
  have he := error_average hK hW hk ha n x
  rw [← approximation h μ W hx,← envelope h hH hK μ W hx] at he
  have hf := norm_cfc_apply_le hH (weight μ W n)
    (fun i => gapped_weight hW hd (hw i) (hg i) n) x x
  have hs := norm_specProj_sub_bernsteinMat_le hH hW hd hw hg n x x
  rw [Matrix.sub_apply] at hs
  rw [norm_sub_rev] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ (bernsteinMat H μ W n x x) _).trans
    (by linarith)

theorem one_gap :
    ‖specProj H μ x x - specProj K μ x x‖ ≤ 2*(1-δ^2/W^2)^n := by
  unfold specProj
  rw [local_average hK]
  exact edge_filling h hH hK hW hd hw hk hg hx (fun i => step_fills μ (hK.eigenvalues i))

end

end QM.Finite.Bands.Boundary
