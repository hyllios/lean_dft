/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Heat
import DFT.Continuum.Torus.Bose.BoxInverse
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Real Fourier fields in the periodic box

## Main results

* `field_closed` realizes real L² fields as a closed subset of the sequence space.
* `hs_sub` records closure of the target space under subtraction.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open scoped lp ComplexConjugate

/-- Complex Fourier coefficients with the L² metric. -/
abbrev Fields (D : ℕ) := ℓ²(Mom D, ℂ)

/-- L² norm of a square-summable Fourier field. -/
def l2 (V : Fn D) : ℝ := √(normL2Sq V)

/-- Bessel H² norm of the depletion variation. -/
def h2 (f : Fn D) : ℝ := √(normHsBSq 2 f)

variable {V U : Fn D}

lemma fields_iff : Memℓp V 2 ↔ MemL2 V := by
  rw [memℓp_gen_iff (by norm_num)]
  norm_num [MemL2]

lemma fields_mem (x : Fields D) : MemL2 x.val := fields_iff.mp x.prop

lemma fields_norm (x : Fields D) : l2 x.val = ‖x‖ := by
  have he : ‖x‖ ^ 2 = normL2Sq x.val := by
    simpa [normL2Sq] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  change √(normL2Sq x.val) = ‖x‖
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

lemma l2_sq (V : Fn D) : l2 V ^ 2 = normL2Sq V := Real.sq_sqrt (nx_normL2Sq_nonneg _)

lemma l2_nonneg (V : Fn D) : 0 ≤ l2 V := Real.sqrt_nonneg _

lemma l2_pos (hv : MemL2 V) (hne : V ≠ 0) : 0 < l2 V := by
  let x : Fields D := ⟨V,fields_iff.mpr hv⟩
  rw [show V = x.val from rfl, fields_norm]
  exact norm_pos_iff.mpr fun h ↦ hne (congrArg Subtype.val h)

lemma l2_add (hv : MemL2 V) (hu : MemL2 U) : l2 (V+U) ≤ l2 V + l2 U := by
  let x : Fields D := ⟨V,fields_iff.mpr hv⟩
  let y : Fields D := ⟨U,fields_iff.mpr hu⟩
  simpa only [← fields_norm, lp.coeFn_add, x, y] using norm_add_le x y

lemma l2_sub (hv : MemL2 V) (hu : MemL2 U) : l2 (V-U) ≤ l2 V + l2 U := by
  let x : Fields D := ⟨V,fields_iff.mpr hv⟩
  let y : Fields D := ⟨U,fields_iff.mpr hu⟩
  simpa only [← fields_norm, lp.coeFn_sub, x, y] using norm_sub_le x y

lemma along_mem (hv : MemL2 V) (z : ℂ) : MemL2 (along V z) := by
  let x : Fields D := ⟨V,fields_iff.mpr hv⟩
  exact fields_mem (z • x)

lemma along_l2 (hv : MemL2 V) {t : ℝ} (ht : 0 ≤ t) : l2 (along V t) = t * l2 V := by
  let x : Fields D := ⟨V,fields_iff.mpr hv⟩
  change l2 ((t : ℂ) • x).val = t * l2 x.val
  rw [fields_norm, fields_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

lemma attractive_mem (hv : MemL2 V) : MemL2 (attractive V) := by
  simpa [MemL2, attractive] using hv

lemma attractive_l2 (V : Fn D) : l2 (attractive V) = l2 V := by
  simp [l2, normL2Sq, attractive]

lemma field_closed (D : ℕ) : IsClosed {x : Fields D | IsReal x.val} := by
  have hc (p : Mom D) : Continuous (fun x : Fields D ↦ x.val p) :=
    (lp.evalCLM ℂ (fun _ : Mom D ↦ ℂ) 2 p).continuous
  simp only [IsReal, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_eq (hc (-p)) (continuous_star.comp (hc p))

private lemma weighted_l2 (V : Fn D) :
    MemL2 (scale w V) ↔ MemHsB 2 V := by
  simp only [MemL2, MemHsB, scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, w, Real.rpow_two]

lemma scale_sub (r : Mom D → ℝ) (V U : Fn D) :
    scale r (V-U) = scale r V - scale r U := by
  funext p
  simp [scale, mul_sub]

lemma hs_sub (hv : MemHsB 2 V) (hu : MemHsB 2 U) : MemHsB 2 (V-U) := by
  rw [← weighted_l2, scale_sub]
  exact qb_memL2_sub ((weighted_l2 _).mpr hv) ((weighted_l2 _).mpr hu)

lemma h2_sub (hv : MemHsB 2 V) (hu : MemHsB 2 U) : h2 (V-U) ≤ h2 V + h2 U := by
  have he (f : Fn D) : h2 f = l2 (scale w f) := by
    simp only [h2, l2, normL2Sq, normHsBSq, scale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, w, Real.rpow_two]
  rw [he, he, he, scale_sub]
  exact l2_sub ((weighted_l2 _).mpr hv) ((weighted_l2 _).mpr hu)

end DFT.Continuum.Torus.Bose.Box
