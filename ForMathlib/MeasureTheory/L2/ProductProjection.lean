/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# One-factor projections in a product L² space

A product of two normalized orbitals determines two partial inner products
and a joint inner product. The two one-factor projection errors together
bound the error of the joint ground-state projection.
-/

namespace MeasureTheory.L2
open MeasureTheory MeasureTheory.Measure Filter
open scoped InnerProductSpace ComplexConjugate ENNReal
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
local notation "HX" => Lp ℂ 2 μ
local notation "HY" => Lp ℂ 2 ν
local notation "HXY" => Lp ℂ 2 (μ.prod ν)

omit [SigmaFinite μ] [SigmaFinite ν] in
private lemma product_mem (f : HX) (g : HY) : MemLp (fun z : X × Y => f z.1 * g z.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable f).comp_fst.mul
    (Lp.aestronglyMeasurable g).comp_snd)).mpr
  simpa only [Pi.mul_apply,norm_mul,mul_pow] using ((Lp.memLp f).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).mul_prod
    ((Lp.memLp g).integrable_norm_pow (by decide : (2:ℕ) ≠ 0))

/-- The simple tensor of two complex L² functions, in the concrete product measure. -/
def productVector (f : HX) (g : HY) : HXY := (product_mem f g).toLp _

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem productVector_ae (f : HX) (g : HY) :
    ⇑(productVector f g) =ᵐ[μ.prod ν] fun z => f z.1 * g z.2 := (product_mem f g).coeFn_toLp

theorem productVector_inner (f h : HX) (g k : HY) :
    inner ℂ (productVector f g) (productVector h k) = inner ℂ f h * inner ℂ g k := by
  simp only [L2.inner_def,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [productVector_ae f g,productVector_ae h k] with z hf hh
  rw [hf,hh]
  simp only [RCLike.inner_apply,map_mul]
  ring

private lemma productVector_norm (f : HX) (g : HY) : ‖productVector f g‖ = ‖f‖ * ‖g‖ := by
  have h := productVector_inner f f g g
  simp only [inner_self_eq_norm_sq_to_K] at h
  have eq : ‖productVector f g‖^2 = (‖f‖*‖g‖)^2 := by
    apply Complex.ofReal_injective
    rw [mul_pow]
    push_cast
    exact h
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp eq

omit [SigmaFinite μ] [SigmaFinite ν] in
private lemma product_left_add (f h : HX) (g : HY) :
    productVector (f+h) g = productVector f g + productVector h g := by
  apply Lp.ext
  filter_upwards [productVector_ae (f+h) g,productVector_ae f g,productVector_ae h g,
    Lp.coeFn_add (productVector f g) (productVector h g),
    (quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_add f h)] with z h1 h2 h3 h4 h5
  rw [h1,h4,Pi.add_apply,h2,h3,h5,Pi.add_apply,add_mul]

omit [SigmaFinite μ] [SigmaFinite ν] in
private lemma product_right_add (f : HX) (g h : HY) :
    productVector f (g+h) = productVector f g + productVector f h := by
  apply Lp.ext
  filter_upwards [productVector_ae f (g+h),productVector_ae f g,productVector_ae f h,
    Lp.coeFn_add (productVector f g) (productVector f h),
    (quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (Lp.coeFn_add g h)] with z h1 h2 h3 h4 h5
  rw [h1,h4,Pi.add_apply,h2,h3,h5,Pi.add_apply,mul_add]

/-- Insert the normalized second orbital, retaining the first variable. -/
def insertLeft (g : HY) (hg : ‖g‖ = 1) : HX →ₗᵢ[ℂ] HXY where
  toFun f := productVector f g
  map_add' f h := product_left_add f h g
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [productVector_ae (c • f) g,productVector_ae f g,Lp.coeFn_smul c (productVector f g),
      (quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_smul c f)] with z h1 h2 h3 h4
    simp only [RingHom.id_apply] at *
    rw [h1,h3,Pi.smul_apply,h2,h4,Pi.smul_apply]
    simp [smul_eq_mul,mul_assoc]
  norm_map' f := by change ‖productVector f g‖ = _; rw [productVector_norm,hg,mul_one]

/-- Insert the normalized first orbital, retaining the second variable. -/
def insertRight (f : HX) (hf : ‖f‖ = 1) : HY →ₗᵢ[ℂ] HXY where
  toFun g := productVector f g
  map_add' g h := product_right_add f g h
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [productVector_ae f (c • g),productVector_ae f g,Lp.coeFn_smul c (productVector f g),
      (quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (Lp.coeFn_smul c g)] with z h1 h2 h3 h4
    simp only [RingHom.id_apply] at *
    rw [h1,h3,Pi.smul_apply,h2,h4,Pi.smul_apply]
    simp [smul_eq_mul,mul_left_comm]
  norm_map' g := by change ‖productVector f g‖ = _; rw [productVector_norm,hf,one_mul]

private lemma norm_square_integral {T : Type*} [MeasurableSpace T] {m : Measure T} (a : Lp ℂ 2 m) :
    ‖a‖^2 = ∫ x, ‖a x‖^2 ∂m := by
  have h := L2.inner_def (𝕜 := ℂ) a a
  rw [inner_self_eq_norm_sq_to_K] at h
  have eq : (fun x => inner ℂ (a x) (a x)) = fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [eq, integral_complex_ofReal] at h
  exact Complex.ofReal_injective (by push_cast; exact h)

/-- The coefficient against a unit orbital is square integrable in the spectator coordinate. -/
lemma fibre_coefficient_mem {F : X × Y → ℂ} (hF : MemLp F 2 (μ.prod ν)) (g : HY) (hg : ‖g‖ = 1) :
    MemLp (fun x => ∫ y, conj (g y) * F (x,y) ∂ν) 2 μ := by
  have hm : AEStronglyMeasurable (fun z : X × Y => conj (g z.2) * F z) (μ.prod ν) :=
    ((Lp.aestronglyMeasurable g).comp_snd).star.mul hF.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm.integral_prod_right').mpr
  have hi := hF.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  apply hi.integral_prod_left.mono' (hm.integral_prod_right'.norm.pow 2)
  filter_upwards [hi.prod_right_ae,hF.aestronglyMeasurable.prodMk_left] with x hx hmeas
  have hf := (memLp_two_iff_integrable_sq_norm hmeas).2 hx
  let a := hf.toLp _
  have bound := norm_inner_le_norm (𝕜 := ℂ) g a
  rw [hg,one_mul] at bound
  have innerEq : inner ℂ g a = ∫ y, conj (g y) * F (x,y) ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with y hy
    simp only [RCLike.inner_apply,mul_comm,hy,a]
  have mass : ‖a‖^2 = ∫ y, ‖F (x,y)‖^2 ∂ν := by
    rw [norm_square_integral]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun y hy => by exact congrArg (fun t : ℂ => ‖t‖^2) hy)
  rw [innerEq] at bound
  change |‖_‖^2| ≤ _
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [mass] using pow_le_pow_left₀ (norm_nonneg _) bound 2

/-- The adjoint of insertion into the first variable is the fibre integral
against the conjugate of the second orbital. -/
theorem insertLeft_adjoint_ae (g : HY) (hg : ‖g‖ = 1) (u : HXY) :
    ⇑((insertLeft g hg).toContinuousLinearMap.adjoint u) =ᵐ[μ]
      fun x => ∫ y, conj (g y) * u (x,y) ∂ν := by
  let F (x : X) := ∫ y, conj (g y) * u (x,y) ∂ν
  have hm : MemLp F 2 μ := fibre_coefficient_mem (Lp.memLp u) g hg
  suffices eq : (insertLeft g hg).toContinuousLinearMap.adjoint u = hm.toLp F by
    rw [eq]; exact hm.coeFn_toLp
  apply ext_inner_left ℂ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (productVector b g) u = _
  rw [L2.inner_def,L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) (productVector b g) u
  have ae : (fun z => inner ℂ (productVector b g z) (u z)) =ᵐ[μ.prod ν]
      fun z => conj (b z.1) * (conj (g z.2) * u z) := by
    filter_upwards [productVector_ae b g] with z hz
    simp only [RCLike.inner_apply,hz,map_mul]
    ring
  rw [integral_congr_ae ae,integral_prod _ (hi.congr ae)]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [integral_const_mul,RCLike.inner_apply,hx,mul_comm]

/-- The corresponding adjoint in the other variable. -/
theorem insertRight_adjoint_ae (f : HX) (hf : ‖f‖ = 1) (u : HXY) :
    ⇑((insertRight f hf).toContinuousLinearMap.adjoint u) =ᵐ[ν]
      fun y => ∫ x, conj (f x) * u (x,y) ∂μ := by
  let F (y : Y) := ∫ x, conj (f x) * u (x,y) ∂μ
  have swap : MemLp (fun z : Y × X => u z.swap) 2 (ν.prod μ) :=
    (Lp.memLp u).comp_measurePreserving (measurePreserving_swap (μ := ν) (ν := μ))
  have hm : MemLp F 2 ν := fibre_coefficient_mem swap f hf
  suffices eq : (insertRight f hf).toContinuousLinearMap.adjoint u = hm.toLp F by
    rw [eq]; exact hm.coeFn_toLp
  apply ext_inner_left ℂ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (productVector f b) u = _
  rw [L2.inner_def,L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) (productVector f b) u
  have ae : (fun z => inner ℂ (productVector f b z) (u z)) =ᵐ[μ.prod ν]
      fun z => conj (b z.2) * (conj (f z.1) * u z) := by
    filter_upwards [productVector_ae f b] with z hz
    simp only [RCLike.inner_apply,hz,map_mul]
    ring
  rw [integral_congr_ae ae,integral_prod_symm _ (hi.congr ae)]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with y hy
  rw [integral_const_mul,RCLike.inner_apply,hy,mul_comm]

/-- Two partial projections count the joint orbital twice. The sum of their
squared norms is at most the total squared norm plus this common contribution. -/
theorem partial_projection_bound (f : HX) (g : HY) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (u : HXY) :
    ‖(insertLeft g hg).toContinuousLinearMap.adjoint u‖^2 +
      ‖(insertRight f hf).toContinuousLinearMap.adjoint u‖^2 ≤
        ‖u‖^2 + ‖inner ℂ (productVector f g) u‖^2 := by
  let L : HX →L[ℂ] HXY := (insertLeft g hg).toContinuousLinearMap
  let R : HY →L[ℂ] HXY := (insertRight f hf).toContinuousLinearMap
  let l := L.adjoint u
  let r := R.adjoint u
  let c := inner ℂ (productVector f g) u
  have cl : inner ℂ f l = c := L.adjoint_inner_right f u
  have cr : inner ℂ g r = c := R.adjoint_inner_right g u
  have mixed : R.adjoint (L l) = c • g := by
    apply ext_inner_left ℂ
    intro y
    rw [R.adjoint_inner_right,inner_smul_right]
    change inner ℂ (productVector f y) (productVector l g) = _
    rw [productVector_inner,cl]
  have contract : ‖R.adjoint (u-L l)‖ ≤ ‖u-L l‖ := by
    apply (R.adjoint.le_opNorm _).trans
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (insertRight f hf).norm_toContinuousLinearMap_le
  have hi : inner ℂ u (L l) = inner ℂ l l := (L.adjoint_inner_left l u).symm
  have right : ‖u-L l‖^2 = ‖u‖^2 - ‖l‖^2 := by
    rw [@norm_sub_sq ℂ,hi,show ‖L l‖ = ‖l‖ from (insertLeft g hg).norm_map _,
      inner_self_eq_norm_sq_to_K]
    norm_cast
    ring
  have left : ‖r-c • g‖^2 = ‖r‖^2 - ‖c‖^2 := by
    rw [@norm_sub_sq ℂ,inner_smul_right,← inner_conj_symm r g,cr,Complex.mul_conj,
      show RCLike.re ((Complex.normSq c : ℝ) : ℂ) = Complex.normSq c from rfl,Complex.normSq_eq_norm_sq,norm_smul,hg,mul_one]
    ring
  rw [map_sub,mixed] at contract
  have sq := pow_le_pow_left₀ (norm_nonneg _) contract 2
  change ‖r-c • g‖^2 ≤ ‖u-L l‖^2 at sq
  rw [left,right] at sq
  change ‖l‖^2 + ‖r‖^2 ≤ ‖u‖^2 + ‖c‖^2
  linarith


/-- The projection estimate on arbitrary measurable representatives, in the
integral form used to integrate one-particle spectral gaps. -/
theorem integral_partial_projection_bound {F : X × Y → ℂ} (hF : MemLp F 2 (μ.prod ν))
    (f : HX) (g : HY) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    (∫ x, ‖∫ y, conj (g y) * F (x,y) ∂ν‖^2 ∂μ) +
    (∫ y, ‖∫ x, conj (f x) * F (x,y) ∂μ‖^2 ∂ν) ≤
    (∫ z, ‖F z‖^2 ∂μ.prod ν) + ‖∫ z, conj (f z.1 * g z.2) * F z ∂μ.prod ν‖^2 := by
  let u := hF.toLp F
  have ae : ⇑u =ᵐ[μ.prod ν] F := hF.coeFn_toLp
  have rev := (measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae ae
  have left : ‖(insertLeft g hg).toContinuousLinearMap.adjoint u‖^2 =
      ∫ x, ‖∫ y, conj (g y) * F (x,y) ∂ν‖^2 ∂μ := by
    rw [norm_square_integral]
    apply integral_congr_ae
    filter_upwards [insertLeft_adjoint_ae g hg u, ae_ae_of_ae_prod ae] with x hx h
    rw [hx, integral_congr_ae (h.mono fun y hy => congrArg (fun t => conj (g y) * t) hy)]
  have right : ‖(insertRight f hf).toContinuousLinearMap.adjoint u‖^2 =
      ∫ y, ‖∫ x, conj (f x) * F (x,y) ∂μ‖^2 ∂ν := by
    rw [norm_square_integral]
    apply integral_congr_ae
    filter_upwards [insertRight_adjoint_ae f hf u, ae_ae_of_ae_prod rev] with y hy h
    change ∀ᵐ x ∂μ, u (x,y) = F (x,y) at h
    rw [hy, integral_congr_ae (h.mono fun x hx => congrArg (fun t => conj (f x) * t) hx)]
  have mass : ‖u‖^2 = ∫ z, ‖F z‖^2 ∂μ.prod ν := by
    rw [norm_square_integral]
    exact integral_congr_ae (ae.mono fun z hz => congrArg (fun t : ℂ => ‖t‖^2) hz)
  have both : inner ℂ (productVector f g) u = _ := show _ = ∫ z, conj (f z.1 * g z.2) * F z ∂μ.prod ν by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [productVector_ae f g,ae] with z hp hu
    simp only [RCLike.inner_apply,hp,hu,mul_comm]
  simpa only [left,right,mass,both] using partial_projection_bound f g hf hg u


end
end MeasureTheory.L2
