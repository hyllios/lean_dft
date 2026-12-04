/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Position.Solution
import QM.ManyBody.Torus.OneBody

/-!
# Multiplying a wavefunction by an L² one-body factor

On the probability torus, the product of a square-integrable potential evaluated at
one particle and an arbitrary square-integrable state belongs to L¹. Expanding the
potential in the L² Fourier basis under a bounded linear functional identifies the
Fourier coefficients of this physical product.

## Main results

* `mFourierCoeff_proj_mul` gives the convolution in a single particle's momentum.
* `mulOne_eq_iff_ae` and `mulOne_ae_eq_product` identify the coefficient-space
  product in Lemma 3.4 (arXiv:2611.22942, lines 670–678) almost everywhere.

Statements pending approval.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib
open scoped ComplexConjugate

variable {N D : ℕ}

/-- Fourier expansion of the L¹ product of two L² factors, one depending only on particle `j`. -/
theorem hasSum_proj_mul (f : TorusL2 (Fin D)) (ψ : TorusL2 (Fin N × Fin D))
    (j : Fin N) (n : Fin N × Fin D → ℤ) :
    HasSum (fun q => mFourierCoeff f q * mFourierCoeff ψ (n - blockMom j q))
      (mFourierCoeff (fun y => f (proj j y) * ψ y) n) := by
  have hmp := measurePreserving_proj (D := D) j
  let T := (Lp.compMeasurePreservingₗᵢ ℂ (proj j) hmp
    (E := ℂ) (p := 2)).toContinuousLinearMap
  have hχ : MemLp (fun y => conj (mFourier (-n) y * ψ y)) 2 (torusMeasure (Fin N × Fin D)) :=
    (memLp_mFourier_mul (-n) ψ).star
  let L := (innerSL ℂ (hχ.toLp _)).comp T
  have hL (v : TorusL2 (Fin D)) :
      L v = mFourierCoeff (fun y => v (proj j y) * ψ y) n := by
    change inner ℂ (hχ.toLp _) (T v) = _
    rw [L2.inner_def, mFourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [hχ.coeFn_toLp, Lp.coeFn_compMeasurePreserving v hmp] with y hy hv
    change inner ℂ (hχ.toLp _ y) (Lp.compMeasurePreserving (proj j) hmp v y) = _
    rw [hy, hv, RCLike.inner_apply, Complex.conj_conj, smul_eq_mul, Function.comp_apply]
    ring
  have hb (q : Mom D) : L (torusBasis q) = mFourierCoeff ψ (n - blockMom j q) := by
    rw [hL, ← mFourierCoeff_mFourier_mul (blockMom j q) ψ]
    apply mFourierCoeff_congr_ae
    have ha := hmp.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp
      (p := 2) (μ := torusMeasure (Fin D)) (𝕜 := ℂ) (mFourier q))
    filter_upwards [ha] with y hy
    simp only [torusBasis_apply, mFourier_blockMom, Function.comp_apply] at hy ⊢
    rw [hy]
  have h := (torusBasis.hasSum_repr f).mapL L
  simp only [map_smul, torusBasis_repr, hb, smul_eq_mul] at h
  rwa [hL] at h

/-- Coefficient identity for the product with a function of a single particle position. -/
theorem mFourierCoeff_proj_mul (f : TorusL2 (Fin D)) (ψ : TorusL2 (Fin N × Fin D))
    (j : Fin N) (n : Fin N × Fin D → ℤ) :
    mFourierCoeff (fun y => f (proj j y) * ψ y) n =
      ∑' q, mFourierCoeff f q * mFourierCoeff ψ (n - blockMom j q) :=
  (hasSum_proj_mul f ψ j n).tsum_eq.symm

variable [NeZero N]

/-- The coefficient product equals a square-integrable function's coefficients exactly
when the physical product equals that function almost everywhere. -/
theorem mulOne_eq_iff_ae (f : Fn D) (hf : MemL2 f) (Ψ : Wf N D) (hΨ : MemL2N Ψ)
    (g : TorusL2 (Fin N × Fin D)) :
    mulOne f Ψ = toWf g ↔
      (fun y => fnToL2 f hf (proj 0 y) * wfToL2 Ψ hΨ y) =ᵐ[torusMeasure (Fin N × Fin D)] g := by
  have hi : Integrable (fun y => fnToL2 f hf (proj (0 : Fin N) y) * wfToL2 Ψ hΨ y)
      (torusMeasure (Fin N × Fin D)) :=
    ((Lp.memLp (fnToL2 f hf)).comp_measurePreserving (measurePreserving_proj 0)).integrable_mul
      (Lp.memLp (wfToL2 Ψ hΨ))
  have hc (pv : Fin N → Mom D) :
      mFourierCoeff (fun y => fnToL2 f hf (proj 0 y) * wfToL2 Ψ hΨ y) (Function.uncurry pv) =
        mulOne f Ψ pv := by
    simp only [mFourierCoeff_proj_mul, mFourierCoeff_fnToL2, wfToL2, mFourierCoeff_ofCoeff,
      wfCoeff, curry_sub_blockMom, mulOne]
  constructor
  · intro h
    refine ae_eq_of_mFourierCoeff_eq hi (integrable_torusL2 g) fun n => ?_
    simpa only [Function.uncurry_curry, toWf] using
      (hc (Function.curry n)).trans (congrFun h (Function.curry n))
  · intro h
    funext pv
    exact (hc pv).symm.trans (mFourierCoeff_congr_ae h _)

/-- Whenever the convolution is square summable, its L² reconstruction is the physical
product a.e.; the Sobolev conclusion of Lemma 3.4 implies the required summability. -/
theorem mulOne_ae_eq_product (f : Fn D) (hf : MemL2 f) (Ψ : Wf N D) (hΨ : MemL2N Ψ)
    (hprod : MemL2N (mulOne f Ψ)) :
    ⇑(wfToL2 (mulOne f Ψ) hprod) =ᵐ[torusMeasure (Fin N × Fin D)]
      fun y => fnToL2 f hf (proj 0 y) * wfToL2 Ψ hΨ y :=
  ((mulOne_eq_iff_ae _ _ _ _ _).mp (toWf_wfToL2 _ _).symm).symm

end QM.ManyBody.Torus
