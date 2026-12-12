/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.KatoRellich
import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.EssentialSpectrum.Defs

/-!
# Rank-one shifts in the variational principle

## Main results

* `LinearPMap.essSpectrum_shiftOne` preserves the Weyl essential spectrum when shifting an
  eigenvalue on a single normalized direction. The operator domain is definitionally unchanged.
-/

open Filter Topology ContinuousLinearMap InnerProductSpace
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (A : H →ₗ.[ℂ] H) (w : H) (c : ℝ)

/-- Add the rank-one operator `x ↦ c ⟪w,x⟫ w` on the original domain. -/
noncomputable def shiftOne : H →ₗ.[ℂ] H :=
  ⟨A.domain, A.toFun + (((c : ℂ) • rankOne ℂ w w).toLinearMap.comp A.domain.subtype)⟩

omit [CompleteSpace H] in
theorem shiftOne_apply (x : A.domain) :
    A.shiftOne w c x = A x + (c : ℂ) • inner ℂ w (x : H) • w := rfl

theorem isSelfAdjoint_shiftOne (hA : IsSelfAdjoint A) : IsSelfAdjoint (A.shiftOne w c) := by
  let T := (c : ℂ) • rankOne ℂ w w
  let B := T.toLinearMap.toPMap ⊤
  have he : A.shiftOne w c = A + B := LinearPMap.ext (inf_top_eq A.domain).symm fun _ _ _ ↦ rfl
  rw [he]
  refine LinearPMap.isSelfAdjoint_add_of_relBound hA (B := B) ?_ le_top
    (a := 0) (b := ‖T‖) le_rfl zero_lt_one (norm_nonneg _) ?_
  · intro x y
    change inner ℂ (T (x : H)) (y : H) = inner ℂ (x : H) (T (y : H))
    exact (InnerProductSpace.isSymmetric_rankOne_self (𝕜 := ℂ) w).smul (c := (c : ℂ))
      (by simp) _ _
  · intro x
    rw [zero_mul, zero_add]; exact T.le_opNorm (x : H)

omit [CompleteSpace H] in
/-- A form gap on the orthogonal complement of a normalized eigenvector
bounds the full form by the squared distance to its ground-state projection. -/
theorem form_gap_of_orthogonal (hA : A.IsSymmetric) (v : A.domain) (hv : ‖(v : H)‖ = 1)
    {e δ : ℝ} (he : A v = (e : ℂ) • (v : H))
    (hgap : ∀ y : A.domain, inner ℂ (v : H) (y : H) = 0 →
      (e+δ)*‖(y : H)‖^2 ≤ (inner ℂ (y : H) (A y)).re) (x : A.domain) :
    (e+δ)*‖(x : H)‖^2 ≤ (inner ℂ (x : H) (A x)).re + δ*‖inner ℂ (v : H) (x : H)‖^2 := by
  let a := inner ℂ (v : H) (x : H)
  let y := x - a • v
  have iv : inner ℂ (v : H) (v : H) = 1 := by rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
  have ortho : inner ℂ (v : H) (y : H) = 0 := by
    change inner ℂ (v : H) ((x : H) - a • (v : H)) = 0
    rw [inner_sub_right,inner_smul_right,iv,mul_one,sub_self]
  have orthoA : inner ℂ (v : H) (A y) = 0 := by
    rw [← hA v y,he,inner_smul_left,ortho,mul_zero]
  have decomp : x = a • v + y := by dsimp [y]; abel
  have orthoScaled : inner ℂ (a • (v : H)) (y : H) = 0 := by rw [inner_smul_left,ortho,mul_zero]
  have normEq : ‖(x : H)‖^2 = ‖a‖^2 + ‖(y : H)‖^2 := by
    rw [decomp,Submodule.coe_add,Submodule.coe_smul]
    simpa only [sq,norm_smul,hv,mul_one] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orthoScaled
  have valEq : (inner ℂ (x : H) (A x)).re = e*‖a‖^2 + (inner ℂ (y : H) (A y)).re := by
    rw [decomp,map_add,LinearPMap.map_smul,Submodule.coe_add,Submodule.coe_smul,he,inner_add_left,
      inner_add_right,inner_add_right,inner_smul_left,inner_smul_left,inner_smul_right,
      inner_smul_right,iv,orthoA,mul_zero,add_zero,inner_smul_right,inner_smul_right,
      inner_eq_zero_symm.mp ortho,mul_zero,mul_zero,zero_add]
    rw [mul_one,show (starRingEnd ℂ) a * (a * (e : ℂ)) = (e : ℂ) * (a * (starRingEnd ℂ) a) by ring,
      Complex.mul_conj,Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  change _ ≤ _ + δ*‖a‖^2
  rw [normEq,valEq]
  linarith only [hgap y ortho]

/-- A finite rank-one correction vanishes in norm along every weakly null sequence. -/
theorem essSpectrum_shiftOne (hA : IsSelfAdjoint A) :
    essSpectrum (A.isSelfAdjoint_shiftOne w c hA) = essSpectrum hA := by
  ext lam
  have hcor (u : ℕ → A.domain)
      (hw : Tendsto (fun j ↦ inner ℂ w (u j : H)) atTop (𝓝 0)) :
      Tendsto (fun j ↦ (c : ℂ) • inner ℂ w (u j : H) • w) atTop (𝓝 0) := by
    simpa using (hw.smul_const w).const_smul (c : ℂ)
  have he (u : A.domain) :
      A.shiftOne w c u - (lam : ℂ) • (u : H) =
        (A u - (lam : ℂ) • (u : H)) + (c : ℂ) • inner ℂ w (u : H) • w := by
    rw [shiftOne_apply]; abel
  constructor
  · rintro ⟨u, hn, hw, hd⟩
    refine ⟨u, hn, hw, tendsto_zero_iff_norm_tendsto_zero.mp ?_⟩
    have h := (tendsto_zero_iff_norm_tendsto_zero.mpr hd).sub (hcor u (hw w))
    rw [sub_zero] at h
    exact h.congr fun j ↦ by
      have hje := he (u j)
      exact (congrArg (· - (c : ℂ) • inner ℂ w (u j : H) • w) hje).trans (add_sub_cancel_right ..)
  · rintro ⟨u, hn, hw, hd⟩
    refine ⟨u, hn, hw, tendsto_zero_iff_norm_tendsto_zero.mp ?_⟩
    have h := (tendsto_zero_iff_norm_tendsto_zero.mpr hd).add (hcor u (hw w))
    simpa only [he, add_zero] using h

end LinearPMap
