/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Hardy's inequality

For `d ≥ 3` and a Schwartz function `f : ℝ^d → F` with values in a real inner product space
(for example `ℂ`),
`∫ ‖f x‖² / ‖x‖² dx ≤ (2 / (d - 2))² ∫ Σ_i ‖∂_i f x‖² dx`,
and the left-hand side is integrable.

## Proof

For `ε > 0` let `q = ‖x‖² + ε²` and `w_i = x_i / q`. Then `Σ_i ∂_i w_i = d/q - 2‖x‖²/q² ≥ (d-2)/q`.
Integrating by parts against `g = ‖f‖²`, whose derivative is `∂_i g = 2⟪f, ∂_i f⟫`,
`(d - 2) ∫ g/q ≤ -Σ_i ∫ ∂_i g · w_i = -2 ∫ ⟪f, Df(x) x⟫ / q`. Pointwise,
`2 ‖f‖ ‖Df(x) x‖ / q ≤ t g/q + Σ_i ‖∂_i f‖² / t` (with `‖Df(x) x‖² ≤ ‖x‖² Σ_i ‖∂_i f‖²` and
`‖x‖² ≤ q`), so with `t = (d-2)/2` we get `∫ g/q ≤ (2/(d-2))² ∫ Σ_i ‖∂_i f‖²`. Fatou's lemma
gives the limit `ε → 0`.

## Main results

* `SchwartzMap.integrable_norm_sq_div_norm_sq`: `‖f x‖² / ‖x‖²` is integrable.
* `SchwartzMap.hardy_inequality`: **Hardy's inequality**.
* `SchwartzMap.hardy_inequality_of_orthonormalBasis`,
  `SchwartzMap.integrable_norm_sq_div_norm_sq_of_orthonormalBasis`:
  the same on any finite-dimensional real inner product space, with the derivatives taken along an
  orthonormal basis (transferred through the isometry `b.repr`).
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SchwartzMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The `i`-th coordinate vector. -/
local notation "e" i => EuclideanSpace.single i (1 : ℝ)

/-- `‖h‖²` is integrable for a Schwartz function `h`. -/
lemma integrable_norm_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : 𝓢(W, V)) :
    Integrable (fun x => ‖h x‖ ^ 2) := by
  have := (h.integrable (μ := volume)).norm.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 h)
    h.continuous.norm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_norm]; exact norm_le_seminorm ℝ h x)
  simpa [sq] using this

/-- `‖∂_v h‖²` is integrable for a Schwartz function `h`. -/
lemma integrable_norm_fderiv_sq (h : 𝓢(E, F)) (v : E) :
    Integrable (fun x => ‖fderiv ℝ h x v‖ ^ 2) := by
  refine (integrable_norm_sq (fderivCLM ℝ E F h)).const_mul (‖v‖ ^ 2) |>.mono'
    ((h.smooth ⊤).continuous_fderiv (by simp) |>.clm_apply continuous_const |>.norm.pow 2
      |>.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), fderivCLM_apply, ← mul_pow]
  gcongr
  rw [mul_comm]; exact (fderiv ℝ h x).le_opNorm v

/-! ### The regularized field `x / (‖x‖² + ε²)` -/

/-- The regularized radial field, `i`-th component: `x_i / (‖x‖² + ε²)`. -/
noncomputable def hardyField (ε : ℝ) (i : Fin d) (x : E) : ℝ := x i / (‖x‖ ^ 2 + ε ^ 2)

/-- Its derivative `∂_i w_i = 1/q - 2 x_i² / q²`. -/
noncomputable def hardyDiv (ε : ℝ) (i : Fin d) (x : E) : ℝ :=
  1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x i ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2

lemma sq_apply_le (x : E) (i : Fin d) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma hasFDerivAt_hardyField {ε : ℝ} (hε : 0 < ε) (i : Fin d) (x : E) :
    HasFDerivAt (hardyField ε i)
      ((‖x‖ ^ 2 + ε ^ 2)⁻¹ • EuclideanSpace.proj i -
        (x i * ((‖x‖ ^ 2 + ε ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x := by
  have hq : ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun y : E => y i) (EuclideanSpace.proj i : E →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => ‖y‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const _
  have h3 := (hasDerivAt_inv hq).hasFDerivAt.comp x h2
  have h4 := h1.mul h3
  have hfun : hardyField ε i =
      (fun y : E => y i) * ((fun y => y⁻¹) ∘ fun y : E => ‖y‖ ^ 2 + ε ^ 2) := by
    funext y; simp [hardyField, div_eq_mul_inv]
  rw [hfun]
  refine h4.congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply,
    smul_eq_mul]
  simp
  ring

lemma fderiv_hardyField_apply {ε : ℝ} (hε : 0 < ε) (i : Fin d) (x : E) :
    fderiv ℝ (hardyField ε i) x (e i) = hardyDiv ε i x := by
  rw [(hasFDerivAt_hardyField hε i x).fderiv, hardyDiv]
  simp [EuclideanSpace.inner_single_right]
  ring

lemma continuous_hardyField {ε : ℝ} (hε : 0 < ε) (i : Fin d) :
    Continuous (hardyField (d := d) ε i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous.div (by fun_prop)
    fun x => by positivity)

lemma continuous_hardyDiv {ε : ℝ} (hε : 0 < ε) (i : Fin d) :
    Continuous (hardyDiv (d := d) ε i) := by
  unfold hardyDiv
  have hc : Continuous fun x : E => ‖x‖ ^ 2 + ε ^ 2 := by fun_prop
  have hi : Continuous fun x : E => x i := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous
  exact (continuous_const.div hc fun x => by positivity).sub
    ((continuous_const.mul (hi.pow 2)).div (hc.pow 2) fun x => by positivity)

lemma abs_hardyField_le {ε : ℝ} (hε : 0 < ε) (i : Fin d) (x : E) : |hardyField ε i x| ≤ 1 / ε := by
  have hq : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hxi : |x i| ≤ ‖x‖ := by
    have := sq_apply_le x i
    exact abs_le_of_sq_le_sq' (by simpa using this) (norm_nonneg _) |>.2 |> fun h => by
      rw [abs_le]; exact ⟨by nlinarith [abs_le_of_sq_le_sq' (by simpa using this) (norm_nonneg x)],
        by linarith [le_abs_self (x i)]⟩
  rw [hardyField, abs_div, abs_of_pos hq, div_le_div_iff₀ hq hε, one_mul]
  nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - ε)]

lemma abs_hardyDiv_le {ε : ℝ} (hε : 0 < ε) (i : Fin d) (x : E) : |hardyDiv ε i x| ≤ 3 / ε ^ 2 := by
  have hq : ε ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 := by nlinarith [norm_nonneg x]
  have hε2 : 0 < ε ^ 2 := by positivity
  have hq0 : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have h1 : 1 / (‖x‖ ^ 2 + ε ^ 2) ≤ 1 / ε ^ 2 := one_div_le_one_div_of_le hε2 hq
  have h2 : x i ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 ≤ 1 / ε ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hε2, one_mul]
    have := sq_apply_le x i
    nlinarith [sq_nonneg (x i), mul_le_mul this hq (by positivity) (by positivity)]
  have h3 : 0 ≤ x i ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by positivity
  have h4 : 0 ≤ 1 / (‖x‖ ^ 2 + ε ^ 2) := by positivity
  have e1 : 2 * x i ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 = 2 * (x i ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) := by ring
  have e2 : 3 / ε ^ 2 = 3 * (1 / ε ^ 2) := by ring
  rw [hardyDiv, abs_le, e1, e2]
  constructor <;> linarith

/-- `Σ_i ∂_i w_i ≥ (d - 2) / q`. -/
lemma sum_hardyDiv_ge {ε : ℝ} (hε : 0 < ε) (x : E) :
    ((d : ℝ) - 2) / (‖x‖ ^ 2 + ε ^ 2) ≤ ∑ i, hardyDiv ε i x := by
  have hq : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hs : ∑ i, hardyDiv ε i x = d / (‖x‖ ^ 2 + ε ^ 2) - 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
    simp only [hardyDiv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    ring
  have key : (d : ℝ) / (‖x‖ ^ 2 + ε ^ 2) - 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 -
      ((d : ℝ) - 2) / (‖x‖ ^ 2 + ε ^ 2) = 2 * ε ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
    field_simp; ring
  have : 0 ≤ 2 * ε ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by positivity
  rw [hs]; linarith


/-! ### Integration by parts -/

lemma hasFDerivAt_norm_sq_apply (f : 𝓢(E, F)) (x : E) :
    HasFDerivAt (fun y => ‖f y‖ ^ 2) (2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x)) x :=
  f.differentiableAt.hasFDerivAt.norm_sq

lemma fderiv_norm_sq_apply' (f : 𝓢(E, F)) (x v : E) :
    fderiv ℝ (fun y => ‖f y‖ ^ 2) x v = 2 * inner ℝ (f x) (fderiv ℝ f x v) := by
  rw [(hasFDerivAt_norm_sq_apply f x).fderiv]
  simp

lemma integrable_inner_fderiv (f : 𝓢(E, F)) (v : E) :
    Integrable (fun x => 2 * inner ℝ (f x) (fderiv ℝ f x v)) := by
  refine ((integrable_norm_sq f).add (integrable_norm_fderiv_sq f v)).mono'
    ((continuous_const.mul (f.continuous.inner ((f.smooth ⊤).continuous_fderiv (by simp)
      |>.clm_apply continuous_const))).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_two]
  simp only [Pi.add_apply]
  have h1 := abs_real_inner_le_norm (f x) (fderiv ℝ f x v)
  nlinarith [sq_nonneg (‖f x‖ - ‖fderiv ℝ f x v‖), norm_nonneg (f x), norm_nonneg (fderiv ℝ f x v)]

/-- Integration by parts: `∫ ‖f‖² ∂_i w_i = -∫ 2⟪f, ∂_i f⟫ w_i`. -/
lemma integral_norm_sq_mul_hardyDiv (f : 𝓢(E, F)) {ε : ℝ} (hε : 0 < ε) (i : Fin d) :
    ∫ x, ‖f x‖ ^ 2 * hardyDiv ε i x =
      -∫ x, 2 * inner ℝ (f x) (fderiv ℝ f x (e i)) * hardyField ε i x := by
  have hw : ∀ x, ‖hardyField ε i x‖ ≤ 1 / ε := fun x => abs_hardyField_le hε i x
  have hdw : ∀ x, ‖hardyDiv ε i x‖ ≤ 3 / ε ^ 2 := fun x => abs_hardyDiv_le hε i x
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := hardyField ε i) (g := fun y => ‖f y‖ ^ 2) (v := e i)
    (by simp_rw [fderiv_hardyField_apply hε]
        exact (integrable_norm_sq f).bdd_mul (continuous_hardyDiv hε i).aestronglyMeasurable
          (ae_of_all _ hdw))
    (by simp_rw [fderiv_norm_sq_apply']
        exact (integrable_inner_fderiv f _).bdd_mul
          (continuous_hardyField hε i).aestronglyMeasurable
          (ae_of_all _ hw))
    ((integrable_norm_sq f).bdd_mul (continuous_hardyField hε i).aestronglyMeasurable
      (ae_of_all _ hw))
    (fun x _ => (hasFDerivAt_hardyField hε i x).differentiableAt)
    (fun x _ => (hasFDerivAt_norm_sq_apply f x).differentiableAt)
  simp_rw [fderiv_hardyField_apply hε, fderiv_norm_sq_apply'] at key
  calc ∫ x, ‖f x‖ ^ 2 * hardyDiv ε i x = ∫ x, hardyDiv ε i x * ‖f x‖ ^ 2 := by
        simp_rw [mul_comm]
    _ = -∫ x, hardyField ε i x * (2 * inner ℝ (f x) (fderiv ℝ f x (e i))) := by
        rw [key, neg_neg]
    _ = _ := by simp_rw [mul_comm (hardyField ε i _)]

/-! ### The pointwise bound -/

/-- `-Σ_i 2⟪a, D_i⟫ w_i ≤ t ‖a‖²/q + Σ_i ‖D_i‖² / t`. -/
lemma neg_sum_le {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (a : F) (D : Fin d → F) (x : E) :
    -∑ i, 2 * inner ℝ a (D i) * hardyField ε i x ≤
      t * (‖a‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) + (∑ i, ‖D i‖ ^ 2) / t := by
  set q := ‖x‖ ^ 2 + ε ^ 2 with hq_def
  have hq : 0 < q := by positivity
  set S := ∑ i, |x i| * ‖D i‖
  set G := ∑ i, ‖D i‖ ^ 2
  have hS : -∑ i, 2 * inner ℝ a (D i) * hardyField ε i x ≤ 2 * ‖a‖ * S / q := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hardyField]
    have h1 := abs_real_inner_le_norm a (D i)
    have h2 : -(inner ℝ a (D i) * x i) ≤ ‖a‖ * (|x i| * ‖D i‖) := by
      calc -(inner ℝ a (D i) * x i) ≤ |inner ℝ a (D i) * x i| := neg_le_abs _
        _ = |inner ℝ a (D i)| * |x i| := abs_mul _ _
        _ ≤ ‖a‖ * ‖D i‖ * |x i| := by gcongr
        _ = _ := by ring
    have : -(2 * inner ℝ a (D i) * (x i / q)) = 2 * (-(inner ℝ a (D i) * x i)) / q := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hq.le
  have hS2 : S ^ 2 ≤ ‖x‖ ^ 2 * G := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |x i|) (fun i => ‖D i‖)
    simpa [sq_abs, ← EuclideanSpace.real_norm_sq_eq] using this
  have hxq : ‖x‖ ^ 2 ≤ q := by rw [hq_def]; nlinarith
  have hG : 0 ≤ G := Finset.sum_nonneg fun i _ => by positivity
  have key : 2 * ‖a‖ * S ≤ t * ‖a‖ ^ 2 + q * G / t := by
    have he : t * ‖a‖ ^ 2 + S ^ 2 / t - 2 * ‖a‖ * S = (t * ‖a‖ - S) ^ 2 / t := by
      field_simp; ring
    have h1 : 0 ≤ (t * ‖a‖ - S) ^ 2 / t := by positivity
    have h2 : S ^ 2 / t ≤ q * G / t := by
      gcongr; nlinarith
    linarith
  calc -∑ i, 2 * inner ℝ a (D i) * hardyField ε i x ≤ 2 * ‖a‖ * S / q := hS
    _ ≤ (t * ‖a‖ ^ 2 + q * G / t) / q := by gcongr
    _ = t * (‖a‖ ^ 2 / q) + G / t := by field_simp

/-! ### Hardy's inequality -/

lemma integrable_norm_sq_div {ε : ℝ} (hε : 0 < ε) (f : 𝓢(E, F)) :
    Integrable (fun x => ‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) := by
  have hc : Continuous fun x : E => 1 / (‖x‖ ^ 2 + ε ^ 2) :=
    continuous_const.div ((continuous_norm.pow 2).add continuous_const) fun x =>
      (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + ε ^ 2).ne'
  refine ((integrable_norm_sq f).bdd_mul (c := 1 / ε ^ 2) hc.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)).congr (ae_of_all _ fun x => by simp only; ring)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [norm_nonneg x])

lemma integrable_sum_norm_fderiv_sq (f : 𝓢(E, F)) :
    Integrable (fun x => ∑ i, ‖fderiv ℝ f x (e i)‖ ^ 2) :=
  integrable_finsetSum _ fun _ _ => integrable_norm_fderiv_sq f _

/-- Hardy's inequality for the regularized weight `1 / (‖x‖² + ε²)`. -/
theorem hardy_inequality_regularized (hd : 3 ≤ d) (f : 𝓢(E, F)) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, ‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
      (2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, ∑ i, ‖fderiv ℝ f x (e i)‖ ^ 2 := by
  set c : ℝ := (d : ℝ) - 2
  have hc : 0 < c := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    simp only [c]; linarith
  set t := c / 2
  have ht : 0 < t := by positivity
  set I := ∫ x, ‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)
  set J := ∫ x, ∑ i, ‖fderiv ℝ f x (e i)‖ ^ 2
  have hI := integrable_norm_sq_div hε f
  have hJ := integrable_sum_norm_fderiv_sq f
  have hdiv : ∀ i, Integrable (fun x => ‖f x‖ ^ 2 * hardyDiv ε i x) := fun i =>
    (integrable_norm_sq f).mul_bdd (continuous_hardyDiv hε i).aestronglyMeasurable
      (ae_of_all _ fun x => abs_hardyDiv_le hε i x)
  have hfld : ∀ i, Integrable
      (fun x => 2 * inner ℝ (f x) (fderiv ℝ f x (e i)) * hardyField ε i x) := fun i =>
    (integrable_inner_fderiv f _).mul_bdd (continuous_hardyField hε i).aestronglyMeasurable
      (ae_of_all _ fun x => abs_hardyField_le hε i x)
  have step1 : c * I ≤ ∑ i, ∫ x, ‖f x‖ ^ 2 * hardyDiv ε i x := by
    rw [← integral_finsetSum _ fun i _ => hdiv i, ← integral_const_mul]
    refine integral_mono (hI.const_mul c) (integrable_finsetSum _ fun i _ => hdiv i) fun x => ?_
    simp only
    rw [← Finset.mul_sum, mul_div_assoc', mul_comm c, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (sum_hardyDiv_ge hε x) (by positivity)
  have step2 : ∑ i, ∫ x, ‖f x‖ ^ 2 * hardyDiv ε i x =
      ∫ x, -∑ i, 2 * inner ℝ (f x) (fderiv ℝ f x (e i)) * hardyField ε i x := by
    rw [Finset.sum_congr rfl fun i _ => integral_norm_sq_mul_hardyDiv f hε i, integral_neg,
      integral_finsetSum _ fun i _ => hfld i, Finset.sum_neg_distrib]
  have step3 : ∫ x, -∑ i, 2 * inner ℝ (f x) (fderiv ℝ f x (e i)) * hardyField ε i x ≤
      t * I + J / t := by
    rw [← integral_const_mul, ← integral_div, ← integral_add (hI.const_mul t) (hJ.div_const t)]
    exact integral_mono (integrable_finsetSum _ fun i _ => hfld i).neg
      ((hI.const_mul t).add (hJ.div_const t)) fun x =>
        neg_sum_le hε ht (f x) (fun i => fderiv ℝ f x (e i)) x
  have h : c * I ≤ t * I + J / t := by linarith
  have h' : c / 2 * I ≤ 2 * J / c := by
    have : J / (c / 2) = 2 * J / c := by field_simp
    simp only [t] at h; rw [this] at h; linarith
  calc I = (c / 2 * I) / (c / 2) := by field_simp
    _ ≤ (2 * J / c) / (c / 2) := div_le_div_of_nonneg_right h' (by positivity)
    _ = (2 / c) ^ 2 * J := by field_simp

/-- The `L¹` bound behind Hardy's inequality, as a lower Lebesgue integral. -/
lemma lintegral_norm_sq_div_le (hd : 3 ≤ d) (f : 𝓢(E, F)) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2) ≤
      ENNReal.ofReal ((2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, ∑ i, ‖fderiv ℝ f x (e i)‖ ^ 2) := by
  set C := (2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, ∑ i, ‖fderiv ℝ f x (e i)‖ ^ 2
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  let Fn : ℕ → E → ENNReal := fun n x => ENNReal.ofReal (‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε n ^ 2))
  have hmeas : ∀ n, Measurable (Fn n) := fun n =>
    ENNReal.measurable_ofReal.comp
      ((f.continuous.norm.pow 2).div ((continuous_norm.pow 2).add continuous_const) fun x =>
        (by have := hε n; positivity : (0 : ℝ) < ‖x‖ ^ 2 + ε n ^ 2).ne').measurable
  have hbound : ∀ n, ∫⁻ x, Fn n x ≤ ENNReal.ofReal C := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_div (hε n) f)
      (ae_of_all _ fun x => by have := hε n; positivity)]
    exact ENNReal.ofReal_le_ofReal (hardy_inequality_regularized hd f (hε n))
  have hpt : ∀ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2) ≤ liminf (fun n => Fn n x) atTop := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hx2 : ‖x‖ ^ 2 ≠ 0 := by positivity
    have ht : Tendsto (fun n => Fn n x) atTop (𝓝 (ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2))) := by
      refine ENNReal.tendsto_ofReal (tendsto_const_nhds.div ?_ hx2)
      have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n => ‖x‖ ^ 2 + ε n ^ 2) atTop (𝓝 (‖x‖ ^ 2 + 0 ^ 2)) :=
        (h0.pow 2).const_add _
      rwa [zero_pow two_ne_zero, add_zero] at h1
    exact ht.liminf_eq.ge
  calc ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2)
      ≤ ∫⁻ x, liminf (fun n => Fn n x) atTop := lintegral_mono hpt
    _ ≤ liminf (fun n => ∫⁻ x, Fn n x) atTop := lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal C :=
        liminf_le_of_frequently_le (Frequently.of_forall hbound)

lemma aestronglyMeasurable_norm_sq_div (f : 𝓢(E, F)) :
    AEStronglyMeasurable (fun x : E => ‖f x‖ ^ 2 / ‖x‖ ^ 2) :=
  ((f.continuous.norm.pow 2).measurable.div (continuous_norm.pow 2).measurable).aestronglyMeasurable

/-- `‖f x‖² / ‖x‖²` is integrable for a Schwartz function `f` on `ℝ^d`, `d ≥ 3`. -/
theorem integrable_norm_sq_div_norm_sq (hd : 3 ≤ d) (f : 𝓢(E, F)) :
    Integrable (fun x : E => ‖f x‖ ^ 2 / ‖x‖ ^ 2) := by
  refine ⟨aestronglyMeasurable_norm_sq_div f, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ x, ‖‖f x‖ ^ 2 / ‖x‖ ^ 2‖ₑ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2) :=
        lintegral_congr fun x => Real.eNorm_eq_ofReal (by positivity)
    _ ≤ _ := lintegral_norm_sq_div_le hd f
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Hardy's inequality**: for `d ≥ 3` and a Schwartz function `f : ℝ^d → F`,
`∫ ‖f x‖² / ‖x‖² ≤ (2 / (d - 2))² ∫ Σ_i ‖∂_i f x‖²`. -/
theorem hardy_inequality (hd : 3 ≤ d) (f : 𝓢(E, F)) :
    ∫ x, ‖f x‖ ^ 2 / ‖x‖ ^ 2 ≤
      (2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, ∑ i, ‖fderiv ℝ f x (e i)‖ ^ 2 := by
  have hC : 0 ≤ (2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, ∑ i, ‖fderiv ℝ f x (e i)‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity)
    (aestronglyMeasurable_norm_sq_div f)]
  exact ENNReal.toReal_le_of_le_ofReal hC (lintegral_norm_sq_div_le hd f)

/-! ### Any finite-dimensional inner product space -/

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (b : OrthonormalBasis (Fin d) ℝ V)

/-- `f ∘ b.repr.symm`, a Schwartz function on `ℝ^d`. -/
noncomputable def toEuclidean (f : 𝓢(V, F)) : 𝓢(E, F) :=
  compCLMOfContinuousLinearEquiv ℝ b.repr.symm.toContinuousLinearEquiv f

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma toEuclidean_apply (f : 𝓢(V, F)) (y : E) : toEuclidean b f y = f (b.repr.symm y) := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma fderiv_toEuclidean_apply (f : 𝓢(V, F)) (y : E) (i : Fin d) :
    fderiv ℝ (toEuclidean b f) y (e i) = fderiv ℝ f (b.repr.symm y) (b i) := by
  have h : (toEuclidean b f : E → F) = f ∘ b.repr.symm.toContinuousLinearEquiv := rfl
  rw [h, b.repr.symm.toContinuousLinearEquiv.comp_right_fderiv]
  simp [b.repr_symm_single]

include b in
/-- **Hardy's inequality** on a finite-dimensional real inner product space, with the derivatives
taken along an orthonormal basis: `‖f x‖² / ‖x‖²` is integrable. -/
theorem integrable_norm_sq_div_norm_sq_of_orthonormalBasis (hd : 3 ≤ d) (f : 𝓢(V, F)) :
    Integrable (fun x : V => ‖f x‖ ^ 2 / ‖x‖ ^ 2) := by
  have h := integrable_norm_sq_div_norm_sq hd (toEuclidean b f)
  have hmp := b.measurePreserving_repr
  rw [← hmp.integrable_comp_emb b.repr.toHomeomorph.measurableEmbedding] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [toEuclidean_apply]

/-- **Hardy's inequality** on a finite-dimensional real inner product space:
`∫ ‖f x‖² / ‖x‖² ≤ (2 / (d - 2))² ∫ Σ_i ‖∂_{b i} f x‖²`. -/
theorem hardy_inequality_of_orthonormalBasis (hd : 3 ≤ d) (f : 𝓢(V, F)) :
    ∫ x, ‖f x‖ ^ 2 / ‖x‖ ^ 2 ≤
      (2 / ((d : ℝ) - 2)) ^ 2 * ∫ x, ∑ i, ‖fderiv ℝ f x (b i)‖ ^ 2 := by
  have h := hardy_inequality hd (toEuclidean b f)
  have hmp := b.measurePreserving_repr_symm
  have hemb := b.repr.symm.toHomeomorph.measurableEmbedding
  have e1 : ∫ y : E, ‖toEuclidean b f y‖ ^ 2 / ‖y‖ ^ 2 = ∫ x : V, ‖f x‖ ^ 2 / ‖x‖ ^ 2 := by
    rw [← hmp.integral_comp hemb]
    simp [toEuclidean_apply]
  have e2 : ∫ y : E, ∑ i, ‖fderiv ℝ (toEuclidean b f) y (e i)‖ ^ 2 =
      ∫ x : V, ∑ i, ‖fderiv ℝ f x (b i)‖ ^ 2 := by
    simp_rw [fderiv_toEuclidean_apply]
    exact hmp.integral_comp hemb (fun x => ∑ i, ‖fderiv ℝ f x (b i)‖ ^ 2)
  rwa [e1, e2] at h

end General

end SchwartzMap
