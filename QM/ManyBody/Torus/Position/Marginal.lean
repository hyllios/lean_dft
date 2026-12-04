/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Position.Current
import QM.ManyBody.Torus.Position.Solution

/-!
# The complex one-particle marginal

For two arbitrary square-integrable wavefunctions on the unit torus, integrating the
product of the conjugate of the first and the second over the other particles gives
an integrable function of the first particle. This is the bilinear density in
arXiv:2611.22942, lines 586–591 and Lemma 3.3.

## Main results

* `mFourierCoeff_rhoBilFn` identifies the marginal's Fourier coefficients with `rhoBil`.
* `rhoBil_eq_iff_ae` gives equality with any integrable representative almost everywhere.

Statements pending approval.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib
open scoped ComplexConjugate

variable {N D : ℕ} [NeZero N]

/-- The particle-number-scaled marginal, conjugate-linear in the first wavefunction. -/
noncomputable def rhoBilFn (ψ φ : UnitAddTorus (Fin N × Fin D) → ℂ) (x : UnitAddTorus (Fin D)) : ℂ :=
  N * marginal (fun y => conj (ψ y) * φ y) x

/-- The complex marginal is integrable for any two square-integrable states. -/
theorem integrable_rhoBilFn (ψ φ : TorusL2 (Fin N × Fin D)) :
    Integrable (rhoBilFn ψ φ) (torusMeasure (Fin D)) :=
  (integrable_marginal (integrable_conj_mul ψ φ)).const_mul (N : ℂ)

/-- Fubini in the particle variables followed by Parseval on the full torus. -/
theorem mFourierCoeff_rhoBilFn (Ψ Φ : Wf N D) (hΨ : MemL2N Ψ) (hΦ : MemL2N Φ) (m : Mom D) :
    mFourierCoeff (rhoBilFn (wfToL2 Ψ hΨ) (wfToL2 Φ hΦ)) m = rhoBil Ψ Φ m := by
  let ψ := wfToL2 Ψ hΨ
  let φ := wfToL2 Φ hΦ
  change mFourierCoeff (fun x => (N : ℂ) * marginal (fun y => conj (ψ y) * φ y) x) m = _
  rw [mFourierCoeff_const_mul', mFourierCoeff_marginal (integrable_conj_mul ψ φ), rhoBil]
  congr 1
  have he : ∀ y, mFourier (-m) (proj 0 y) * (conj (ψ y) * φ y) =
      conj (ψ y) * (mFourier (blockMom 0 (-m)) y * φ y) := fun y => by
    rw [mFourier_blockMom]
    ring
  change (∫ y, mFourier (-m) (proj 0 y) * (conj (ψ y) * φ y) ∂_) = _
  simp only [he, integral_conj_mul_mFourier_mul, ψ, φ, mFourierCoeff_wfToL2_apply,
    curry_sub_blockMom_neg, update_zero_add]
  have hc : ∀ g : (Fin N → Mom D) → ℂ, ∑' n, g (Function.curry n) = ∑' pv, g pv :=
    fun g => (Equiv.curry (Fin N) (Fin D) ℤ).tsum_eq g
  rw [hc (fun pv => conj (Ψ pv) * Φ (pv + (Pi.single (0 : Fin N) m : Fin N → Mom D)))]

/-- Coefficient equality characterizes a.e. equality on the full L¹ domain. -/
theorem rhoBil_eq_iff_ae (Ψ Φ : Wf N D) (hΨ : MemL2N Ψ) (hΦ : MemL2N Φ)
    (g : UnitAddTorus (Fin D) → ℂ) (hg : Integrable g (torusMeasure (Fin D))) :
    rhoBil Ψ Φ = mFourierCoeff g ↔
      rhoBilFn (wfToL2 Ψ hΨ) (wfToL2 Φ hΦ) =ᵐ[torusMeasure (Fin D)] g := by
  constructor
  · intro h
    exact ae_eq_of_mFourierCoeff_eq (integrable_rhoBilFn _ _) hg fun m =>
      (mFourierCoeff_rhoBilFn _ _ _ _ _).trans (congrFun h m)
  · intro h
    funext m
    rw [← mFourierCoeff_rhoBilFn Ψ Φ hΨ hΦ m, mFourierCoeff_congr_ae h]

end QM.ManyBody.Torus
