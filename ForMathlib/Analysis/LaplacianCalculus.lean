/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.RadialLaplacian
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Calculus rules for the Laplacian

For real functions on a finite-dimensional real inner product space:

* `ForMathlib.laplacian_finset_sum`, `ForMathlib.laplacian_const_mul`: linearity.
* `ForMathlib.laplacian_mul`: `Δ(f g) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf`.
* `ForMathlib.laplacian_exp_comp`: `Δ(e^F) = e^F (ΔF + ‖∇F‖²)`.
* `ForMathlib.deriv_deriv_norm_add_smul`: `d²/dt² ‖w + t u‖ |_{t=0} = ‖u‖²/‖w‖ - ⟪w, u⟫²/‖w‖³`.
* `ForMathlib.laplacian_norm_clm_sub`: for a linear map `P : E → V` with `‖P† w‖² = λ ‖w‖²`, and
  `P x ≠ v`, `Δ ‖P · - v‖ (x) = (dim V - 1) λ / ‖P x - v‖`.
-/

namespace ForMathlib

open InnerProductSpace Filter Topology Module Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian as a sum of second derivatives along an orthonormal basis. -/
lemma laplacian_eq_sum_fderiv_fderiv (f : E → ℝ) (x : E) :
    (Δ f : E → ℝ) x = ∑ i, fderiv ℝ (fderiv ℝ f) x (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [iteratedFDeriv_two_apply]

/-- `Σ_i Df(b_i) Dg(b_i) = ⟪∇f, ∇g⟫`. -/
lemma sum_fderiv_mul_fderiv (f g : E → ℝ) (x : E) :
    ∑ i, fderiv ℝ f x (stdOrthonormalBasis ℝ E i) * fderiv ℝ g x (stdOrthonormalBasis ℝ E i) =
      inner ℝ (gradient f x) (gradient g x) := by
  have key : ∀ (h : E → ℝ) (v : E), fderiv ℝ h x v = inner ℝ (gradient h x) v := fun h v => by
    simp [gradient]
  rw [← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key f, key g, real_inner_comm (stdOrthonormalBasis ℝ E i) (gradient g x)]

/-- Linearity of the Laplacian: constant multiples. -/
lemma laplacian_const_mul (c : ℝ) {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    (Δ (fun y => c * f y) : E → ℝ) x = c * (Δ f : E → ℝ) x :=
  laplacian_smul c hf

/-- Linearity of the Laplacian: finite sums. -/
lemma laplacian_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (h : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    (Δ (fun y => ∑ i ∈ s, f i y) : E → ℝ) x = ∑ i ∈ s, (Δ (f i) : E → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laplacian_eq_sum_fderiv_fderiv]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : ContDiffAt ℝ 2 (fun y => ∑ i ∈ s, f i y) x :=
      ContDiffAt.sum fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := (h a (Finset.mem_insert_self a s)).laplacian_add hs
    rw [show (fun y => f a y + ∑ i ∈ s, f i y) = f a + fun y => ∑ i ∈ s, f i y from rfl, this,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

omit [FiniteDimensional ℝ E] in
lemma eventually_differentiableAt {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)

omit [FiniteDimensional ℝ E] in
lemma hasFDerivAt_fderiv {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

/-- **Product rule for the Laplacian**: `Δ(f g) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf`. -/
theorem laplacian_mul {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    (Δ (fun y => f y * g y) : E → ℝ) x =
      f x * (Δ g : E → ℝ) x + 2 * inner ℝ (gradient f x) (gradient g x) +
        g x * (Δ f : E → ℝ) x := by
  have hev : fderiv ℝ (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with y hfy hgy
    exact fderiv_mul hfy hgy
  have hD := ((hf.differentiableAt (by norm_num)).hasFDerivAt.smul (hasFDerivAt_fderiv hg)).add
    ((hg.differentiableAt (by norm_num)).hasFDerivAt.smul (hasFDerivAt_fderiv hf))
  have hD' : HasFDerivAt (fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y) _ x := hD
  rw [laplacian_eq_sum_fderiv_fderiv, hev.fderiv_eq, hD'.fderiv, laplacian_eq_sum_fderiv_fderiv,
    laplacian_eq_sum_fderiv_fderiv, ← sum_fderiv_mul_fderiv, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- **Chain rule for `exp`**: `Δ(e^F) = e^F (ΔF + ‖∇F‖²)`. -/
theorem laplacian_exp_comp {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ 2 F x) :
    (Δ (fun y => Real.exp (F y)) : E → ℝ) x =
      Real.exp (F x) * ((Δ F : E → ℝ) x + ‖gradient F x‖ ^ 2) := by
  have hev : fderiv ℝ (fun y => Real.exp (F y)) =ᶠ[𝓝 x]
      fun y => Real.exp (F y) • fderiv ℝ F y := by
    filter_upwards [eventually_differentiableAt hF] with y hy
    exact (hy.hasFDerivAt.exp).fderiv
  have hE : HasFDerivAt (fun y => Real.exp (F y)) (Real.exp (F x) • fderiv ℝ F x) x :=
    (hF.differentiableAt (by norm_num)).hasFDerivAt.exp
  have hD := hE.smul (hasFDerivAt_fderiv hF)
  have hD' : HasFDerivAt (fun y => Real.exp (F y) • fderiv ℝ F y) _ x := hD
  rw [laplacian_eq_sum_fderiv_fderiv, hev.fderiv_eq, hD'.fderiv, laplacian_eq_sum_fderiv_fderiv,
    ← real_inner_self_eq_norm_sq, ← sum_fderiv_mul_fderiv, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- `d²/dt² ‖w + t u‖` at `t = 0` is `‖u‖²/‖w‖ - ⟪w, u⟫²/‖w‖³`, for `w ≠ 0`. -/
lemma deriv_deriv_norm_add_smul {w : V} (hw : w ≠ 0) (u : V) :
    deriv (deriv fun t : ℝ => ‖w + t • u‖) 0 =
      ‖u‖ ^ 2 / ‖w‖ - inner ℝ w u ^ 2 / ‖w‖ ^ 3 := by
  by_cases hu : u = 0
  · subst hu; simp
  set k := ‖u‖
  have hk : 0 < k := norm_pos_iff.mpr hu
  set e : V := k⁻¹ • u
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk]
    exact inv_mul_cancel₀ hk.ne'
  set g : ℝ → ℝ := fun s => ‖w + s • e‖
  have hfun : (fun t : ℝ => ‖w + t • u‖) = fun t => g (k * t) := funext fun t => by
    simp only [g, e, smul_smul]; congr 3; field_simp
  have h1 : deriv (fun t => g (k * t)) = fun t => k * deriv g (k * t) :=
    funext fun t => by rw [deriv_comp_mul_left]; rfl
  have h2 : deriv (fun t => k * deriv g (k * t)) 0 = k * (k * deriv (deriv g) 0) := by
    rw [deriv_const_mul_field']
    dsimp only
    rw [deriv_comp_mul_left, mul_zero, smul_eq_mul]
  have hg := deriv_deriv_comp_norm_line (φ := id) hw he contDiffAt_id
  have hd1 : deriv (id : ℝ → ℝ) = fun _ => 1 := funext fun _ => deriv_id _
  rw [hd1] at hg
  simp only [deriv_const', zero_mul, one_mul, zero_add] at hg
  rw [hfun, h1, h2]
  change k * (k * deriv (deriv fun t : ℝ => id ‖w + t • e‖) 0) = _
  rw [hg]
  have hinner : inner ℝ w u = k * inner ℝ w e := by
    simp only [e, inner_smul_right]; field_simp
  rw [hinner]
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  field_simp

/-- **The Laplacian of `‖P x - v‖`**: for a continuous linear map `P : E → V` with
`‖P† w‖² = λ ‖w‖²` and `P x ≠ v`, `Δ ‖P · - v‖ (x) = (dim V - 1) λ / ‖P x - v‖`. -/
theorem laplacian_norm_clm_sub (P : E →L[ℝ] V) {lam : ℝ}
    (hP : ∀ w, ‖ContinuousLinearMap.adjoint P w‖ ^ 2 = lam * ‖w‖ ^ 2) (v : V) {x : E}
    (hx : P x ≠ v) :
    (Δ (fun y => ‖P y - v‖) : E → ℝ) x = ((finrank ℝ V : ℝ) - 1) * lam / ‖P x - v‖ := by
  set w := P x - v
  have hw : w ≠ 0 := sub_ne_zero.mpr hx
  have hsmooth : ContDiffAt ℝ 2 (fun y => ‖P y - v‖) x :=
    (contDiffAt_norm ℝ hw).comp x ((P.contDiff.sub contDiff_const).contDiffAt)
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  change ∑ i, iteratedFDeriv ℝ 2 (fun y => ‖P y - v‖) x ![b i, b i] = _
  have hline : ∀ i, iteratedFDeriv ℝ 2 (fun y => ‖P y - v‖) x ![b i, b i] =
      ‖P (b i)‖ ^ 2 / ‖w‖ - inner ℝ w (P (b i)) ^ 2 / ‖w‖ ^ 3 := fun i => by
    rw [iteratedFDeriv_two_apply_eq_deriv_deriv _ hsmooth, ← deriv_deriv_norm_add_smul hw]
    congr 2; funext t
    simp only [w, map_add, map_smul]; abel_nf
  simp_rw [hline]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  -- `Σ_i ⟪w, P b_i⟫² = ‖P† w‖² = λ ‖w‖²`
  have hA : ∑ i, inner ℝ w (P (b i)) ^ 2 = lam * ‖w‖ ^ 2 := by
    rw [← hP, ← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, sq, real_inner_comm (b i)]
  -- `Σ_i ‖P b_i‖² = Σ_α ‖P† c_α‖² = dim V · λ`
  set c := stdOrthonormalBasis ℝ V
  have hB : ∑ i, ‖P (b i)‖ ^ 2 = finrank ℝ V * lam := by
    have : ∀ i, ‖P (b i)‖ ^ 2 = ∑ α, inner ℝ (ContinuousLinearMap.adjoint P (c α)) (b i) ^ 2 :=
      fun i => by
        rw [← real_inner_self_eq_norm_sq, ← c.sum_inner_mul_inner]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [ContinuousLinearMap.adjoint_inner_left, sq, real_inner_comm (c α)]
    simp_rw [this]
    rw [Finset.sum_comm]
    have : ∀ α, ∑ i, inner ℝ (ContinuousLinearMap.adjoint P (c α)) (b i) ^ 2 = lam := fun α => by
      rw [show lam = lam * ‖c α‖ ^ 2 by rw [c.orthonormal.1 α]; ring, ← hP,
        ← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq, real_inner_comm (b i)]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hA, hB]
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  field_simp

end ForMathlib
