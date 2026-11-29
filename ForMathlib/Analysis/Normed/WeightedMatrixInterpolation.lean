/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Interpolation of weighted Euclidean matrix bounds

## Main results

* `ForMathlib.weighted_matrix_interpolation` interpolates two squared ℓ² estimates
  for a rectangular complex matrix between independent positive diagonal weights.

Statement pending approval.
-/

namespace ForMathlib

open Complex Complex.HadamardThreeLines

/-- The three-lines estimate for finite compressions of weighted Hilbert-space operators. -/
theorem weighted_matrix_interpolation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : κ → ι → ℂ) (w : ι → ℝ) (v : κ → ℝ) (hw : ∀ j, 1 ≤ w j) (hv : ∀ i, 1 ≤ v i)
    {C : ℝ} (hC : 0 ≤ C)
    (h₀ : ∀ x : ι → ℂ, (∑ i, ‖∑ j, A i j * x j‖ ^ 2) ≤ C ^ 2 * ∑ j, ‖x j‖ ^ 2)
    (h₁ : ∀ x : ι → ℂ, (∑ i, v i ^ 2 * ‖∑ j, A i j * x j‖ ^ 2) ≤
      C ^ 2 * ∑ j, w j ^ 2 * ‖x j‖ ^ 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) (x : ι → ℂ) :
    (∑ i, v i ^ (2 * θ) * ‖∑ j, A i j * x j‖ ^ 2) ≤
      C ^ 2 * ∑ j, w j ^ (2 * θ) * ‖x j‖ ^ 2
    := by
  classical
  have _ := hC
  let y (z : ℂ) (j : ι) := (w j : ℂ) ^ ((θ : ℂ) - z) * x j
  let f (z : ℂ) : EuclideanSpace ℂ κ :=
    WithLp.toLp 2 fun i => (v i : ℂ) ^ z * ∑ j, A i j * y z j
  let E := ∑ j, w j ^ (2 * θ) * ‖x j‖ ^ 2
  have hw' (j) : 0 < w j := zero_lt_one.trans_le (hw j)
  have hv' (i) : 0 < v i := zero_lt_one.trans_le (hv i)
  have hE : 0 ≤ E := Finset.sum_nonneg fun j _ =>
    mul_nonneg (Real.rpow_nonneg (hw' j).le _) (sq_nonneg _)
  have hpow (a : ℝ) (ha : 0 < a) (z : ℂ) : ‖(a : ℂ) ^ z‖ ^ 2 = a ^ (2 * z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, mul_comm (2 : ℝ)]
    simpa using (Real.rpow_mul_natCast ha.le z.re 2).symm
  have hys (z : ℂ) (j) : ‖y z j‖ ^ 2 = w j ^ (2 * (θ - z.re)) * ‖x j‖ ^ 2 := by
    simp only [y, norm_mul, mul_pow, hpow _ (hw' j), sub_re, ofReal_re]
  have hnorm (z : ℂ) : ‖f z‖ ^ 2 =
      ∑ i, v i ^ (2 * z.re) * ‖∑ j, A i j * y z j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖(v i : ℂ) ^ z * _‖ ^ 2 = _
    rw [norm_mul, mul_pow, hpow _ (hv' i)]
  have hd : Differentiable ℂ f := by
    apply (differentiable_piLp 2).2
    intro i
    change Differentiable ℂ (fun z : ℂ => (v i : ℂ) ^ z * ∑ j, A i j * y z j)
    apply (differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr (hv' i).ne'))).mul
    apply Differentiable.fun_sum
    intro j _
    apply Differentiable.const_mul
    exact (((differentiable_id.const_sub (θ : ℂ)).const_cpow
      (.inl (ofReal_ne_zero.mpr (hw' j).ne'))).mul_const (x j))
  have hzero (z : ℂ) (hz : z.re = 0) : ‖f z‖ ^ 2 ≤ C ^ 2 * E := by
    simpa only [hnorm, hz, mul_zero, Real.rpow_zero, one_mul, hys, sub_zero, E] using
      (show ‖f z‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖y z j‖ ^ 2 from by
        simpa only [hnorm, hz, mul_zero, Real.rpow_zero, one_mul] using h₀ (y z))
  have hone (z : ℂ) (hz : z.re = 1) : ‖f z‖ ^ 2 ≤ C ^ 2 * E := by
    have he (j) : w j ^ 2 * ‖y z j‖ ^ 2 = w j ^ (2 * θ) * ‖x j‖ ^ 2 := by
      rw [hys, hz, ← mul_assoc, ← Real.rpow_two (w j), ← Real.rpow_add (hw' j)]
      ring_nf
    simpa only [hnorm, hz, mul_one, Real.rpow_two, E, he] using h₁ (y z)
  have hstrip : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    let H := ∑ i, v i ^ 2
    refine ⟨√(H * (C ^ 2 * E)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖f z‖ ≤ _
    apply Real.le_sqrt_of_sq_le
    rw [hnorm]
    have hI : z.re ∈ Set.Icc 0 1 := hz
    have hy : (∑ j, ‖y z j‖ ^ 2) ≤ E := by
      apply Finset.sum_le_sum
      intro j _
      rw [hys]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (hw j) (by linarith [hI.1])
    calc (∑ i, v i ^ (2 * z.re) * ‖∑ j, A i j * y z j‖ ^ 2) ≤
        ∑ i, H * ‖∑ j, A i j * y z j‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          refine le_trans ?_ (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_le (hv i) (by linarith [hI.2])
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((h₀ _).trans (mul_le_mul_of_nonneg_left hy (sq_nonneg _)))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hbound {z : ℂ} (hz : ‖f z‖ ^ 2 ≤ C ^ 2 * E) : ‖f z‖ ≤ √(C ^ 2 * E) :=
    Real.le_sqrt_of_sq_le hz
  have ht := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := (θ : ℂ))
    (show (θ : ℂ) ∈ verticalClosedStrip 0 1 from hθ) hd.diffContOnCl hstrip
    (fun z hz => hbound (hzero z hz)) (fun z hz => hbound (hone z hz))
  have hn : ‖f (θ : ℂ)‖ ≤ √(C ^ 2 * E) := by
    refine ht.trans_eq ?_
    by_cases h : √(C ^ 2 * E) = 0
    · rw [h, ofReal_re]
      by_cases hθ0 : θ = 0 <;> by_cases hθ1 : θ = 1 <;> simp_all
    · rw [← Real.rpow_add (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)), sub_add_cancel,
        Real.rpow_one]
  have hh := Real.sq_sqrt (mul_nonneg (sq_nonneg C) hE)
  have hsq : ‖f (θ : ℂ)‖ ^ 2 ≤ C ^ 2 * E := (sq_le_sq₀ (norm_nonneg _)
    (Real.sqrt_nonneg _)).2 hn |>.trans_eq hh
  simpa only [hnorm, y, sub_self, cpow_zero, one_mul, ofReal_re, E] using hsq

/-- A uniform interpolation bound on finite compressions passes to a full weighted
sequence whenever its matrix rows converge against the input. -/
theorem weighted_series_interpolation {ι κ : Type*} (A : κ → ι → ℂ) (w : ι → ℝ) (v : κ → ℝ)
    (hw : ∀ j, 1 ≤ w j) (hv : ∀ i, 1 ≤ v i) {C : ℝ} (hC : 0 ≤ C)
    (h₀ : ∀ (S : Finset ι) (P : Finset κ) (x : ι → ℂ),
      (∑ i ∈ P, ‖∑ j ∈ S, A i j * x j‖ ^ 2) ≤ C ^ 2 * ∑ j ∈ S, ‖x j‖ ^ 2)
    (h₁ : ∀ (S : Finset ι) (P : Finset κ) (x : ι → ℂ),
      (∑ i ∈ P, v i ^ 2 * ‖∑ j ∈ S, A i j * x j‖ ^ 2) ≤
        C ^ 2 * ∑ j ∈ S, w j ^ 2 * ‖x j‖ ^ 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) {x : ι → ℂ} {y : κ → ℂ}
    (hx : Summable fun j => w j ^ (2 * θ) * ‖x j‖ ^ 2)
    (hy : ∀ i, HasSum (fun j => A i j * x j) (y i)) :
    Summable (fun i => v i ^ (2 * θ) * ‖y i‖ ^ 2) ∧
      (∑' i, v i ^ (2 * θ) * ‖y i‖ ^ 2) ≤ C ^ 2 * ∑' j, w j ^ (2 * θ) * ‖x j‖ ^ 2 := by
  classical
  have hfin (S : Finset ι) (P : Finset κ) :
      (∑ i ∈ P, v i ^ (2 * θ) * ‖∑ j ∈ S, A i j * x j‖ ^ 2) ≤
        C ^ 2 * ∑ j ∈ S, w j ^ (2 * θ) * ‖x j‖ ^ 2 := by
    let extend (z : S → ℂ) (j : ι) := if h : j ∈ S then z ⟨j,h⟩ else 0
    have h := weighted_matrix_interpolation (fun (i : P) (j : S) => A i j)
      (fun j => w j) (fun i => v i) (fun j => hw _) (fun i => hv _) hC
      (fun z => ?_) (fun z => ?_) hθ (fun j => x j)
    · simp_rw [← Finset.sum_coe_sort P, ← Finset.sum_coe_sort S]
      exact h
    · have hz := h₀ S P (extend z)
      simp_rw [← Finset.sum_coe_sort P, ← Finset.sum_coe_sort S] at hz
      simpa only [extend, dite_eq_left (Subtype.prop _)] using hz
    · have hz := h₁ S P (extend z)
      simp_rw [← Finset.sum_coe_sort P, ← Finset.sum_coe_sort S] at hz
      simpa only [extend, dite_eq_left (Subtype.prop _)] using hz
  have hnonneg (j) := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw j)) (2*θ))
    (sq_nonneg ‖x j‖)
  have hb (P : Finset κ) : (∑ i ∈ P, v i ^ (2 * θ) * ‖y i‖ ^ 2) ≤
      C ^ 2 * ∑' j, w j ^ (2 * θ) * ‖x j‖ ^ 2 := by
    apply le_of_tendsto (tendsto_finsetSum P fun i _ => ((hy i).norm.pow 2).const_mul (v i ^ (2*θ)))
    exact Filter.Eventually.of_forall fun S => (hfin S P).trans
      (mul_le_mul_of_nonneg_left (hx.sum_le_tsum S fun j _ => hnonneg j) (sq_nonneg _))
  have hn (i) := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hv i)) (2*θ)) (sq_nonneg ‖y i‖)
  exact ⟨summable_of_sum_le hn hb, Real.tsum_le_of_sum_le hn hb⟩

open scoped lp

/-- Interpolation of a continuous linear map on ℓ² which also preserves, and is bounded
on, the upper weighted domain. -/
theorem weighted_lp_interpolation {ι κ : Type*}
    (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (w : ι → ℝ) (v : κ → ℝ)
    (hw : ∀ j, 1 ≤ w j) (hv : ∀ i, 1 ≤ v i) {C : ℝ} (hC : 0 ≤ C)
    (h₀ : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    (h₁ : ∀ x : ℓ²(ι, ℂ), Summable (fun j => w j ^ 2 * ‖x j‖ ^ 2) →
      Summable (fun i => v i ^ 2 * ‖T x i‖ ^ 2) ∧
        (∑' i, v i ^ 2 * ‖T x i‖ ^ 2) ≤ C ^ 2 * ∑' j, w j ^ 2 * ‖x j‖ ^ 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) (x : ℓ²(ι, ℂ))
    (hx : Summable fun j => w j ^ (2 * θ) * ‖x j‖ ^ 2) :
    Summable (fun i => v i ^ (2 * θ) * ‖T x i‖ ^ 2) ∧
      (∑' i, v i ^ (2 * θ) * ‖T x i‖ ^ 2) ≤ C ^ 2 * ∑' j, w j ^ (2 * θ) * ‖x j‖ ^ 2 := by
  classical
  let A (i : κ) (j : ι) := T (lp.single 2 j (1 : ℂ)) i
  let F (S : Finset ι) (z : ι → ℂ) : ℓ²(ι, ℂ) := ∑ j ∈ S, lp.single 2 j (z j)
  have hF (S z j) : F S z j = if j ∈ S then z j else 0 := by
    simp only [F, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
  have hT (i j z) : T (lp.single 2 j z) i = A i j * z := by
    have e : lp.single 2 j z = z • (lp.single 2 j (1 : ℂ) : ℓ²(ι, ℂ)) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hTF (S z i) : T (F S z) i = ∑ j ∈ S, A i j * z j := by
    simp only [F, map_sum, lp.coeFn_sum, Finset.sum_apply, hT]
  have hrow (i) : HasSum (fun j => A i j * x j) (T x i) := by
    have h := ((lp.hasSum_single (by norm_num) x).mapL T).mapL
      (lp.evalCLM ℂ (fun _ : κ => ℂ) 2 i)
    exact h.congr_fun fun j => (hT i j (x j)).symm
  apply weighted_series_interpolation A w v hw hv hC _ _ hθ hx hrow
  · intro S P z
    have hs : HasSum (fun i => ‖T (F S z) i‖ ^ 2) (‖T (F S z)‖ ^ 2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num) (T (F S z))
    have hn : ‖F S z‖ ^ 2 = ∑ j ∈ S, ‖z j‖ ^ 2 := by
      simpa [F] using lp.norm_sum_single (p := 2) (by norm_num) z S
    simp_rw [← hTF]
    calc (∑ i ∈ P, ‖T (F S z) i‖ ^ 2) ≤ ‖T (F S z)‖ ^ 2 :=
          (hs.summable.sum_le_tsum P fun _ _ => sq_nonneg _).trans_eq hs.tsum_eq
      _ ≤ (C * ‖F S z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h₀ _) 2
      _ = _ := by rw [mul_pow, hn]
  · intro S P z
    have he (j) (hj : j ∉ S) : w j ^ 2 * ‖F S z j‖ ^ 2 = 0 := by simp [hF, hj]
    have hs : HasSum (fun j => w j ^ 2 * ‖F S z j‖ ^ 2)
        (∑ j ∈ S, w j ^ 2 * ‖F S z j‖ ^ 2) := hasSum_sum_of_ne_finset_zero he
    obtain ⟨hout, hbound⟩ := h₁ (F S z) hs.summable
    simp_rw [← hTF]
    refine (hout.sum_le_tsum P fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans ?_
    rw [hs.tsum_eq] at hbound
    exact hbound.trans_eq (congrArg (C ^ 2 * ·) (Finset.sum_congr rfl fun j hj => by simp [hF, hj]))

end ForMathlib
