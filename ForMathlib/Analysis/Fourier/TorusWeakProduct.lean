/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import ForMathlib.Analysis.Fourier.TorusDeriv
import ForMathlib.Analysis.Fourier.TorusMul

/-!
# A weak product rule for position-space states on the torus

Fourier expansion of the product of two square-integrable functions gives the
Leibniz rule whenever the product and its formal derivative have L² representatives.
This permits derivatives of a spatial gauge multiplier to be applied to a state.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex MeasureTheory UnitAddTorus ForMathlib Filter
open scoped ComplexConjugate

variable {d : Type*} [Fintype d]

private theorem hasSum_product_coeff (f g : TorusL2 d) (k : d → ℤ) :
    HasSum (fun l => mFourierCoeff f l * mFourierCoeff g (k-l))
      (mFourierCoeff (fun x => f x * g x) k) := by
  have hm : MemLp (fun x => conj (mFourier (-k) x * g x)) 2 (torusMeasure d) :=
    (memLp_mFourier_mul (-k) g).star
  let L := innerSL ℂ (hm.toLp _)
  have action (u : TorusL2 d) : L u = mFourierCoeff (fun x => u x * g x) k := by
    change inner ℂ (hm.toLp _) u = _
    rw [L2.inner_def, mFourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, hx, Complex.conj_conj, smul_eq_mul]
    ring
  have basis (l : d → ℤ) : L (torusBasis l) = mFourierCoeff g (k-l) := by
    rw [action, ← mFourierCoeff_mFourier_mul l g]
    apply mFourierCoeff_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure d) (𝕜 := ℂ)
      (mFourier l)] with x hx
    rw [torusBasis_apply]
    exact congrArg (· * g x) hx
  have h := (torusBasis.hasSum_repr f).mapL L
  simp only [map_smul, torusBasis_repr, basis, smul_eq_mul] at h
  rwa [action] at h

/-- Distributional product rule with a given square-integrable representative
for each side. The two derivative terms separately belong to L¹. -/
theorem weak_product [DecidableEq d] (a : d) {f df g dg u du : TorusL2 d}
    (hf : HasWeakDeriv a f df) (hg : HasWeakDeriv a g dg)
    (hu : ⇑u =ᵐ[torusMeasure d] fun x => f x * g x)
    (hd : ⇑du =ᵐ[torusMeasure d] fun x => df x * g x + f x * dg x) :
    HasWeakDeriv a u du := by
  rw [hasWeakDeriv_iff] at hf hg ⊢
  intro k
  have h₁ := hasSum_product_coeff df g k
  have h₂ := hasSum_product_coeff f dg k
  have h := (hasSum_product_coeff f g k).mul_left (2 * Real.pi * I * k a)
  rw [mFourierCoeff_congr_ae hd, mFourierCoeff_congr_ae hu,
    mFourierCoeff_add_of_integrable (f := fun x => df x*g x) (g := fun x => f x*dg x)
      ((Lp.memLp df).integrable_mul (Lp.memLp g))
      ((Lp.memLp f).integrable_mul (Lp.memLp dg))]
  apply (h₁.add h₂).unique
  apply h.congr_fun
  intro l
  simp only [Pi.add_apply, hf, hg, Pi.sub_apply, Int.cast_sub]
  ring

end DFT.Continuum.Torus.TDDFT.RingCurrent
