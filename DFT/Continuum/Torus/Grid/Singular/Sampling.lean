/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Singular.Phase

/-!
# An energy bound on the error of step sampling

Subtraction of the continuous character preserves the translation
eigenvalue of each mesh mode. The error modes in the frequency
box are therefore orthogonal.

## Main results

* `sample_error` controls the squared error by the kinetic energy.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open Finset
open scoped ENNReal Real ComplexConjugate InnerProductSpace

variable {N n spin b : ℕ}

lemma eigen_error (b : ℕ) (k : Fin N → ℤ) (j : Fin N) :
    shift b j (mode b k - torusBasis k) =
      mFourier k (step b j) • (mode b k - torusBasis k) := by
  rw [map_sub, eigen, smul_sub, torusBasis_apply]
  congr 1
  let hp := measurePreserving_add_right (torusMeasure _) (step b j)
  let u := (mFourier k).toLp 2 (torusMeasure _) ℂ
  have he := (mFourier k).coeFn_toLp (p := 2) (𝕜 := ℂ) (torusMeasure _)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u hp, hp.quasiMeasurePreserving.ae he,
    he, Lp.coeFn_smul (mFourier k (step b j)) u] with x hx ht hk hs
  refine hx.trans (ht.trans ?_)
  rw [hs, Pi.smul_apply, smul_eq_mul, character_add, mul_comm]
  exact congrArg (mFourier k (step b j) * ·) hk.symm

lemma in_box (b : ℕ) (u : TorusL2 (Fin N)) (hu : MemWs 1 u) :
    ((b : ℝ) + 1) ^ 2 * ‖sample b u - boxWave u b‖ ^ 2 ≤ N * dirichlet u hu := by
  have he : boxWave u b = ∑ k ∈ modes N b, mFourierCoeff u k • torusBasis k := by
    simp only [boxWave, boxPolynomial, map_sum, map_smul, torusBasis_apply]
  have hs := dirichlet_sum u hu
  rw [sample, he, ← sum_sub_distrib]
  simp_rw [← smul_sub]
  rw [orthogonal_sum b _ (eigen_error b), mul_sum, ← hs.tsum_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.summable.sum_le_tsum (modes N b)
    (fun k _ => mul_nonneg (kSq_nonneg _) (sq_nonneg _))) (Nat.cast_nonneg N))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hb : (b : ℝ) + 1 ≤ sites b := by unfold sites; push_cast; linarith
  have hk := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
    (sq_nonneg _)).trans (mode_error b k)
  nlinarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg ‖mFourierCoeff u k‖)]

lemma outside (b : ℕ) (u : TorusL2 (Fin N)) (hu : MemWs 1 u) :
    ((b : ℝ) + 1) ^ 2 * ‖boxWave u b - u‖ ^ 2 ≤ dirichlet u hu := by
  have hs := dirichlet_sum u hu
  rw [norm_sq_eq_tsum_mFourierCoeff, ← tsum_mul_left, ← hs.tsum_eq]
  refine Summable.tsum_le_tsum (fun k => ?_)
    ((summable_sq_mFourierCoeff _).mul_left _) hs.summable
  rw [← torusBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply, torusBasis_repr,
    torusBasis_repr, coeff_boxWave]
  split_ifs with hk
  · rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (kSq_nonneg _) (sq_nonneg _)
  rw [zero_sub, norm_neg]
  simp only [modes, Fintype.mem_piFinset, mem_Icc, not_forall] at hk
  obtain ⟨i, hi⟩ := hk
  have ht : (b : ℝ) + 1 ≤ |(k i : ℝ)| := by
    exact_mod_cast (show (b : ℤ) + 1 ≤ |k i| by
      have := le_abs_self (k i)
      have := neg_le_abs (k i)
      omega)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) ht 2).trans
    ((sq_abs _).trans_le (sq_le_kSq k i))

theorem sample_error (b : ℕ) (u : TorusL2 (Fin N)) (hu : MemWs 1 u) :
    ((b : ℝ) + 1) ^ 2 * ‖sample b u - u‖ ^ 2 ≤ 2 * (N + 1 : ℝ) * dirichlet u hu := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
    (sample b u) (boxWave u b) u) 2
  have he : ‖sample b u - u‖ ^ 2 ≤
      2 * (‖sample b u - boxWave u b‖ ^ 2 + ‖boxWave u b - u‖ ^ 2) := by
    nlinarith only [h, sq_nonneg (‖sample b u - boxWave u b‖ - ‖boxWave u b - u‖)]
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ((b : ℝ) + 1)),
    in_box b u hu, outside b u hu]

end

end DFT.Continuum.Torus.Grid.Singular
