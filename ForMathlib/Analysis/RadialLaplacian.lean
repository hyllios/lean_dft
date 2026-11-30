/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The Laplacian of a radial function

For `x ≠ 0` in a real inner product space of dimension `d`, and `φ` of class `C²` near `‖x‖`,
`Δ (φ ∘ ‖·‖)(x) = φ''(r) + (d - 1)/r · φ'(r)` with `r = ‖x‖`.

The proof reduces each second directional derivative to one variable. For a unit vector `e`,
`‖x + t e‖ = √(r² + 2 t ⟪x, e⟫ + t²)`, and summing over an orthonormal basis uses
`Σ ⟪x, e_i⟫² = r²`.

## Main results

* `ForMathlib.iteratedFDeriv_two_apply_eq_deriv_deriv`: `D²f(x)(v, v)` is the second derivative of
  `t ↦ f(x + t v)` at `0`.
* `ForMathlib.laplacian_comp_norm`: the radial Laplacian.
-/

namespace ForMathlib

open InnerProductSpace Filter Topology Module Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `D²f(x)(v, v)` is the second derivative of `t ↦ f(x + t v)` at `t = 0`. -/
lemma iteratedFDeriv_two_apply_eq_deriv_deriv {f : E → F} {x : E} (v : E)
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ 2 f x ![v, v] = deriv (deriv fun t : ℝ => f (x + t • v)) 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id (x := t)) v)
  have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
    simpa using hc.tendsto 0
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hderiv : (deriv fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (x + t • v) v := by
    filter_upwards [hcont.eventually hev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [hderiv.deriv_eq, iteratedFDeriv_two_apply]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa using hfd.hasFDerivAt
  have h0 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v)) (fderiv ℝ (fderiv ℝ f) x v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd' (hline 0)
  have h1 := HasDerivAt.clm_apply h0 (hasDerivAt_const (0 : ℝ) v)
  rw [h1.deriv]
  simp

/-- One direction of the radial Laplacian: for a unit vector `e` and `r = ‖x‖ > 0`, the second
derivative of `t ↦ φ ‖x + t e‖` at `0` is `φ''(r) c²/r² + φ'(r) (1/r - c²/r³)`, `c = ⟪x, e⟫`. -/
lemma deriv_deriv_comp_norm_line {φ : ℝ → ℝ} {x e : E} (hx : x ≠ 0) (he : ‖e‖ = 1)
    (hφ : ContDiffAt ℝ 2 φ ‖x‖) :
    deriv (deriv fun t : ℝ => φ ‖x + t • e‖) 0 =
      deriv (deriv φ) ‖x‖ * (⟪x, e⟫_ℝ / ‖x‖) ^ 2 +
        deriv φ ‖x‖ * (1 / ‖x‖ - ⟪x, e⟫_ℝ ^ 2 / ‖x‖ ^ 3) := by
  set r := ‖x‖ with hr_def
  set c := ⟪x, e⟫_ℝ with hc_def
  have hr : 0 < r := norm_pos_iff.mpr hx
  -- `‖x + t e‖ = √(q t)` with `q t = r² + 2 t c + t²`.
  set q : ℝ → ℝ := fun t => r ^ 2 + 2 * t * c + t ^ 2
  have hnorm : ∀ t : ℝ, ‖x + t • e‖ = Real.sqrt (q t) := fun t => by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs, he, mul_one, sq_abs]
    congr 1; simp only [q]; rw [← hr_def, ← hc_def]; ring
  have hq0 : 0 < q 0 := by simp [q]; positivity
  set h : ℝ → ℝ := fun t => Real.sqrt (q t)
  have hqd : ∀ t, HasDerivAt q (2 * c + 2 * t) t := fun t => by
    have h3 := HasDerivAt.const_add (r ^ 2)
      (HasDerivAt.add (HasDerivAt.const_mul (2 * c) (hasDerivAt_id (x := t))) (hasDerivAt_pow 2 t))
    convert h3 using 1
    · ext s; simp [q]; ring
    · simp
  -- `q > 0` near `0`.
  have hqpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < q t :=
    (continuous_iff_continuousAt.mp (by fun_prop : Continuous q) 0).eventually (lt_mem_nhds hq0)
  have hhd : ∀ t, 0 < q t → HasDerivAt h ((c + t) / h t) t := fun t ht => by
    have := (hqd t).sqrt ht.ne'
    convert this using 1
    simp only [h]; field_simp
  -- Derivatives of `φ`.
  have hφev : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ φ s :=
    (hφ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hφ' : DifferentiableAt ℝ (deriv φ) r := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ φ) r :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have : deriv φ = fun s => fderiv ℝ φ s 1 := funext fun s => rfl
    rw [this]; exact h1.clm_apply (differentiableAt_const _)
  have hcont_h : ContinuousAt h 0 := (hhd 0 hq0).continuousAt
  have hh0 : h 0 = r := by simp [h, q, Real.sqrt_sq hr.le]
  have hφev' : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ (h t) := by
    have := hcont_h.tendsto; rw [hh0] at this; exact this.eventually hφev
  -- First derivative of `g t = φ (h t)` near `0`.
  set G : ℝ → ℝ := fun t => deriv φ (h t) * ((c + t) / h t)
  have hg : (deriv fun t : ℝ => φ ‖x + t • e‖) =ᶠ[𝓝 0] G := by
    filter_upwards [hqpos, hφev'] with t ht hφt
    have heq : (fun t : ℝ => φ ‖x + t • e‖) = fun t => φ (h t) := funext fun t => by rw [hnorm]
    rw [heq]
    exact (hφt.hasDerivAt.comp t (hhd t ht)).deriv
  rw [hg.deriv_eq]
  -- Second derivative at `0`.
  have hh' : HasDerivAt h (c / r) 0 := by simpa [hh0] using hhd 0 hq0
  have hA : HasDerivAt (fun t => deriv φ (h t)) (deriv (deriv φ) r * (c / r)) 0 := by
    have hφ'' : HasDerivAt (deriv φ) (deriv (deriv φ) r) (h 0) := by
      rw [hh0]; exact hφ'.hasDerivAt
    exact hφ''.comp (0 : ℝ) hh'
  have hB : HasDerivAt (fun t => (c + t) / h t) ((1 * r - (c + 0) * (c / r)) / r ^ 2) 0 := by
    have := HasDerivAt.div (HasDerivAt.const_add c (hasDerivAt_id (x := (0 : ℝ)))) hh'
      (by rw [hh0]; exact hr.ne')
    rw [hh0] at this
    exact this
  show deriv (fun t => deriv φ (h t) * ((c + t) / h t)) 0 = _
  refine ((hA.mul hB).deriv).trans ?_
  simp only [hh0, add_zero]
  field_simp

variable [FiniteDimensional ℝ E]

/-- **The Laplacian of a radial function**: for `x ≠ 0` and `φ` of class `C²` near `r = ‖x‖`,
`Δ (φ ∘ ‖·‖)(x) = φ''(r) + (d - 1)/r · φ'(r)`, `d = dim E`. -/
theorem laplacian_comp_norm {φ : ℝ → ℝ} {x : E} (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ ‖x‖) :
    (Δ (fun y : E => φ ‖y‖) : E → ℝ) x =
      deriv (deriv φ) ‖x‖ + ((finrank ℝ E - 1) / ‖x‖) * deriv φ ‖x‖ := by
  have hf : ContDiffAt ℝ 2 (fun y => φ ‖y‖) x := hφ.comp x (contDiffAt_norm ℝ hx)
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  change ∑ i, iteratedFDeriv ℝ 2 (fun y => φ ‖y‖) x ![b i, b i] = _
  rw [Finset.sum_congr rfl fun i _ => by
    rw [iteratedFDeriv_two_apply_eq_deriv_deriv _ hf,
      deriv_deriv_comp_norm_line hx (b.orthonormal.1 i) hφ]]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsum : ∑ i, ⟪x, b i⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, real_inner_comm (b i) x]
  have hcard : (Finset.univ : Finset (Fin (finrank ℝ E))).card = finrank ℝ E := by simp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, hcard]
  simp_rw [div_pow, ← Finset.sum_div, hsum]
  simp only [nsmul_eq_mul]
  field_simp

end ForMathlib
