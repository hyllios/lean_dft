/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Kinetic energy of the illustrative one-particle model

## Main results

* `oneParticle_kinetic_rate` differentiates the kinetic energy and substitutes the model equation.
* `model_damping_bound` gives the negative current square and the two error terms.
-/

namespace DFT.Continuum.Torus.TDDFT

open ForMathlib Complex MeasureTheory
open scoped ComplexConjugate

variable {D : ℕ}
local notation "S" => TorusL2 (Fin D)
local notation "μ" => torusMeasure (Fin D)
local notation "R" => Lp ℝ 2 μ

/-- Derivative of the actual current along a smooth spatial coordinate line. -/
theorem currentLine_hasDerivAt {f g : ℝ → ℂ} {x : ℝ} {b : ℂ}
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : HasDerivAt g b x) :
    HasDerivAt (fun y => 2 * (conj (f y) * deriv f y).im)
      (2 * (conj (f x) * b).im) x := by
  simp_rw [fun y => (hf y).deriv]
  have hc := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hf x)
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt x (hc.mul hg)
  convert hi.const_mul 2 using 1
  · rfl
  change _ = 2 * (conj (g x) * g x + conj (f x) * b).im
  rw [conj_mul', add_im, ← ofReal_pow, ofReal_im, zero_add]

/-- The sign from spatial integration by parts holds for weak H¹ derivatives on both sides. -/
private theorem inner_weakDeriv_parts (j : Fin D) {f f' v v' : S}
    (hf : HasWeakDeriv j f f') (hv : HasWeakDeriv j v v') :
    inner ℂ f v' = -inner ℂ f' v := by
  let b := torusBasis (d := Fin D)
  rw [← b.repr.inner_map_map f v', ← b.repr.inner_map_map f' v, lp.inner_eq_tsum, lp.inner_eq_tsum,
    ← tsum_neg]
  apply tsum_congr
  intro n
  simp only [b, torusBasis_repr, RCLike.inner_apply', (hasWeakDeriv_iff _ _ _).mp hf n,
    (hasWeakDeriv_iff _ _ _).mp hv n, map_mul, conj_I, conj_ofReal, map_ofNat, map_intCast]
  ring

/-- The differential of the squared gradient norm along the model equation at
one time. The spatial derivatives are weak L² derivatives and the Schrödinger
equation holds almost everywhere. Here `d=2 Im(conj ψ Δψ)` is the divergence
of the current, as computed componentwise in `currentLine_hasDerivAt`.
The identification `G=|∇ψ|²` specifies the nonlinear potential in the paper. -/
theorem oneParticle_kinetic_rate {t : ℝ} (ψ v : S) (g : Fin D → ℝ → S)
    (h L : Fin D → S) (V G d : R)
    (hψ : ∀ j, HasWeakDeriv j ψ (g j t))
    (hG : ∀ᵐ x ∂μ, G x = ∑ j, ‖g j t x‖ ^ 2)
    (hL : ∀ j, ∃ u, HasWeakDeriv j ψ u ∧ HasWeakDeriv j u (L j)) (hv : ∀ j, HasWeakDeriv j v (h j))
    (ht : ∀ j, HasDerivAt (g j) (h j) t)
    (hd : ∀ᵐ x ∂μ, d x = 2 * (conj (ψ x) * (∑ j, L j) x).im)
    (hEq : ∀ᵐ x ∂μ, I * v x = -(∑ j, L j) x + ((V x + (∑ j, ‖g j t x‖ ^ 2) - d x : ℝ) : ℂ) * ψ x) :
    HasDerivAt (fun s => ∑ j, ‖g j s‖ ^ 2)
      (∫ x, d x * (V x + G x - d x) ∂μ) t := by
  have hh j : inner ℝ (g j t) (h j) = -(inner ℂ (L j) v).re := by
    change (∫ x, inner ℝ ((g j t) x) (h j x) ∂μ) = _
    obtain ⟨u, hu, hu'⟩ := hL j
    rw [hu.unique (hψ j)] at hu'
    have he := congrArg Complex.re (inner_weakDeriv_parts j hu' (hv j))
    change (∫ x, (inner ℂ ((g j t) x) (h j x)).re ∂μ) = _
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)).trans he
  have hstep :=  HasDerivAt.sum (u := Finset.univ) (fun j _ => (ht j).norm_sq)
  simp only [Finset.sum_fn] at hstep
  apply hstep.congr_deriv
  have hi := L2.integrable_inner (𝕜 := ℂ) (∑ j, L j) v
  simp_rw [hh]
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← Complex.re_sum, ← sum_inner]
  rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re hi, ← integral_neg,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hEq, hd, hG] with x he hd hg
  rw [← hg] at he
  have hvx : v x = I * (∑ j, L j) x - I * ((V x + G x - d x : ℝ) : ℂ) * ψ x := by
    linear_combination (-(I : ℂ)) * he + v x * I_sq
  rw [hvx, hd]
  simp [mul_re, mul_im]
  ring

/-- Completion of the square before applying Young's inequality. -/
theorem model_damping_bound (V G d : R) :
    (∫ x, d x * (V x + G x - d x) ∂μ) ≤ -‖d‖ ^ 2 + ‖d‖ * (‖V‖ + ‖G‖) := by
  have h : (∫ x, d x * (V x + G x - d x) ∂μ) = inner ℝ d (V + G - d) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (V + G) d, Lp.coeFn_add V G] with x hs ha
    simp only [Pi.sub_apply, Pi.add_apply] at hs ha
    change d x * _ = (V + G - d) x * d x
    rw [hs, ha, mul_comm]
  rw [h, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq]
  nlinarith [real_inner_le_norm d V, real_inner_le_norm d G]

/-- The L² norm of the squared gradient magnitude is its L⁴ norm squared. -/
theorem norm_gradSq_eq_lpNorm_four_sq (G : R) (m : UnitAddTorus (Fin D) → ℝ)
    (hm : MemLp m 4 μ) (hG : ∀ᵐ x ∂μ, G x = m x ^ 2) :
    ‖G‖ = lpNorm m 4 μ ^ 2 := by
  have hpow : (fun x => G x) =ᵐ[μ] fun x => ‖m x‖ ^ (2 : ℝ) := hG.mono fun x hx => by
    simpa [Real.rpow_two, Real.norm_eq_abs] using hx
  rw [Lp.norm_def, eLpNorm_congr_ae hpow,
    eLpNorm_norm_rpow m hm.aestronglyMeasurable (by norm_num), ← ENNReal.toReal_rpow]
  norm_num
  rfl

end DFT.Continuum.Torus.TDDFT
