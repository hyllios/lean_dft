/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Cells

/-! # Exact orthogonality of sampled Fourier modes -/

open Filter Topology MeasureTheory ForMathlib UnitAddTorus Finset
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace DFT.Continuum.Torus.Grid
noncomputable section

variable {N n spin b : ℕ}

private lemma mode_mem (b : ℕ) (k : Fin N → ℤ) :
    MemLp (fun x ↦ mFourier k (snap b x)) 2 (torusMeasure _) :=
  .of_bound ((mFourier k).continuous.measurable.comp (snap_meas b)).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ (character_norm _ _).le)

/-- Fourier mode sampled and extended constantly over each mesh cell. -/
def mode (b : ℕ) (k : Fin N → ℤ) : TorusL2 (Fin N) := (mode_mem b k).toLp _

lemma mode_ae (b : ℕ) (k : Fin N → ℤ) :
    ⇑(mode b k) =ᵐ[torusMeasure _] fun x ↦ mFourier k (snap b x) :=
  (mode_mem b k).coeFn_toLp

lemma mode_norm (b : ℕ) (k : Fin N → ℤ) : ‖mode b k‖ = 1 := by
  have he : ‖mode b k‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ _ : UnitAddTorus (Fin N), (1 : ℝ) ∂torusMeasure _ := by
        apply integral_congr_ae
        filter_upwards [mode_ae b k] with x hx
        rw [real_inner_self_eq_norm_sq, hx, character_norm, one_pow]
      _ = _ := by simp
  nlinarith [norm_nonneg (mode b k)]

/-- Shift the samples forward by one grid step in particle coordinate `j`. -/
def shift (b : ℕ) (j : Fin N) : TorusL2 (Fin N) →ₗᵢ[ℂ] TorusL2 (Fin N) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right (torusMeasure _) (step b j))

lemma eigen (b : ℕ) (k : Fin N → ℤ) (j : Fin N) :
    shift b j (mode b k) = mFourier k (step b j) • mode b k := by
  let hp := measurePreserving_add_right (torusMeasure _) (step b j)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (mode b k) hp,
    hp.quasiMeasurePreserving.ae (mode_ae b k), mode_ae b k,
    Lp.coeFn_smul (mFourier k (step b j)) (mode b k)] with x he ht hm hs
  refine he.trans (ht.trans ?_)
  rw [hs, Pi.smul_apply, hm, snap_shift x _ (step_grid b j), character_add, smul_eq_mul, mul_comm]

lemma shift_orthogonal {k l : Fin N → ℤ} (hk : k ∈ modes N b) (hl : l ∈ modes N b)
    (hne : k ≠ l) (u v : TorusL2 (Fin N))
    (hu : ∀ j, shift b j u = mFourier k (step b j) • u)
    (hv : ∀ j, shift b j v = mFourier l (step b j) • v) : ⟪u, v⟫_ℂ = 0 := by
  obtain ⟨j, hj⟩ := distinct hk hl hne
  let a := mFourier k (step b j)
  let c := mFourier l (step b j)
  have ha : a * conj a = 1 := by
    simp [a, Complex.mul_conj, Complex.normSq_eq_norm_sq, character_norm]
  have h := (shift b j).inner_map_map u v
  rw [hu, hv, inner_smul_left, inner_smul_right] at h
  by_contra hn
  apply hj
  apply mul_right_cancel₀ hn
  calc
    _ = a * (conj a * (c * ⟪u, v⟫_ℂ)) := congrArg (a * ·) h.symm
    _ = _ := by rw [← mul_assoc, ha, one_mul]

lemma mode_orthogonal {k l : Fin N → ℤ} (hk : k ∈ modes N b) (hl : l ∈ modes N b)
    (hne : k ≠ l) : ⟪mode b k, mode b l⟫_ℂ = 0 := by
  exact shift_orthogonal hk hl hne _ _ (eigen b k) (eigen b l)

lemma orthogonal_sum (b : ℕ) (g : (Fin N → ℤ) → TorusL2 (Fin N))
    (hg : ∀ k j, shift b j (g k) = mFourier k (step b j) • g k)
    (c : (Fin N → ℤ) → ℂ) :
    ‖∑ k ∈ modes N b, c k • g k‖ ^ 2 = ∑ k ∈ modes N b, ‖c k‖ ^ 2 * ‖g k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_sum]
  change (RCLike.ofReal (K := ℂ) ‖∑ k ∈ modes N b, c k • g k‖) ^ 2 = _
  rw [← inner_self_eq_norm_sq_to_K, sum_inner]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [inner_sum, sum_eq_single_of_mem k hk]
  · rw [inner_self_eq_norm_sq_to_K, norm_smul, ← mul_pow, Complex.ofReal_pow]
    rfl
  intro l hl hne
  rw [inner_smul_left, inner_smul_right, shift_orthogonal hk hl (Ne.symm hne) _ _
    (hg k) (hg l)]
  simp

/-- No aliasing within the centered frequency box. -/
theorem parseval (b : ℕ) (c : (Fin N → ℤ) → ℂ) :
    ‖∑ k ∈ modes N b, c k • mode b k‖ ^ 2 = ∑ k ∈ modes N b, ‖c k‖ ^ 2 := by
  simpa only [mode_norm, one_pow, mul_one] using orthogonal_sum b (mode b) (eigen b) c

/-- Box projection followed by evaluation at mesh sites. -/
def sample (b : ℕ) (u : TorusL2 (Fin N)) : TorusL2 (Fin N) :=
  ∑ k ∈ modes N b, mFourierCoeff u k • mode b k

lemma sample_ae (b : ℕ) (u : TorusL2 (Fin N)) :
    ⇑(sample b u) =ᵐ[torusMeasure _] fun x ↦ boxPolynomial u b (snap b x) := by
  have he (k : Fin N → ℤ) : ⇑(mFourierCoeff u k • mode b k) =ᵐ[torusMeasure _]
      fun x ↦ mFourierCoeff u k * mFourier k (snap b x) := by
    filter_upwards [Lp.coeFn_smul (mFourierCoeff u k) (mode b k), mode_ae b k] with x hs hk
    rw [hs, Pi.smul_apply, hk, smul_eq_mul]
  refine (Lp.coeFn_finsetSum (modes N b) _).trans ?_
  filter_upwards [ae_all_iff.mpr he] with x hx
  rw [Finset.sum_apply, box_eval]
  exact sum_congr rfl fun k _ ↦ hx k

lemma sample_sq (b : ℕ) (u : TorusL2 (Fin N)) :
    ‖sample b u‖ ^ 2 = ‖boxWave u b‖ ^ 2 := by
  rw [sample, parseval, norm_sq_eq_tsum_mFourierCoeff, tsum_eq_sum (s := modes N b)]
  · exact sum_congr rfl fun k hk ↦ by rw [coeff_boxWave, ite_eq_left hk]
  intro k hk
  rw [coeff_boxWave, ite_eq_right hk, norm_zero, zero_pow (by decide : 2 ≠ 0)]

lemma sample_le (b : ℕ) (u : TorusL2 (Fin N)) : ‖sample b u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sample, parseval, norm_sq_eq_tsum_mFourierCoeff]
  exact (summable_sq_mFourierCoeff u).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)

lemma sample_sub (b : ℕ) (u v : TorusL2 (Fin N)) :
    sample b (u - v) = sample b u - sample b v := by
  simp only [sample, ← torusBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply, sub_smul,
    sum_sub_distrib]

end
end DFT.Continuum.Torus.Grid
