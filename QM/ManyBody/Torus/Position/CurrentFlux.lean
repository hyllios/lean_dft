/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusDivergenceParts
import QM.ManyBody.Torus.Position.Marginal

/-!
# Current flux and its mixed marginal in position space

## Main results

* `current_flux_parts` transfers the derivative between a potential and the physical current.
* `polarized_current` expresses the difference of diagonal currents by the two mixed marginals.
* `equal_current_flux` tests equal current divergences with an arbitrary H¹ potential difference.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open ForMathlib Complex MeasureTheory UnitAddTorus
open scoped ComplexConjugate

variable {N D : ℕ} [NeZero N]
local notation "X" => TorusL2 (Fin N × Fin D)
local notation "S" => TorusL2 (Fin D)
local notation "μ" => torusMeasure (Fin D)

/-- The flux step at TeX 539–542 for the physical current, valid for H¹
potentials when the current and its distributional divergence belong to L². -/
theorem current_flux_parts {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) (g : Fin D → X)
    (hg : ∀ a, HasWeakDerivMulti (Pi.single (0, a) 1) (wfToL2 Ψ hΨ.memL2N) (g a))
    (J G : Fin D → S) (d F : S)
    (hJ : ∀ a, ⇑(J a) =ᵐ[μ] fun x => (currentFn (wfToL2 Ψ hΨ.memL2N) (fun b => g b) a x : ℂ))
    (hd : ∀ m, mFourierCoeff d m = divCurrent Ψ m) (hG : ∀ a, HasWeakDeriv a F (G a)) :
    (∫ x, conj (d x) * F x ∂μ) = -∑ a, ∫ x, conj (J a x) * G a x ∂μ := by
  apply weak_divergence_parts _ _ _ _ hG
  intro m
  simp only [hd, divCurrent_eq_sum hΨ g hg, fun a => mFourierCoeff_congr_ae (hJ a) m]

/-- For two states with the same current divergence, moving the derivative
onto an H¹ test potential gives the same flux. -/
theorem equal_current_flux {Ψ Φ : Wf N D} (hΨ : MemHsN 2 Ψ) (hΦ : MemHsN 2 Φ)
    (g h : Fin D → X)
    (hg : ∀ a, HasWeakDerivMulti (Pi.single (0, a) 1) (wfToL2 Ψ hΨ.memL2N) (g a))
    (hh : ∀ a, HasWeakDerivMulti (Pi.single (0, a) 1) (wfToL2 Φ hΦ.memL2N) (h a))
    (J K G : Fin D → S) (d F : S)
    (hJ : ∀ a, ⇑(J a) =ᵐ[μ] fun x => (currentFn (wfToL2 Ψ hΨ.memL2N) (fun b => g b) a x : ℂ))
    (hK : ∀ a, ⇑(K a) =ᵐ[μ] fun x => (currentFn (wfToL2 Φ hΦ.memL2N) (fun b => h b) a x : ℂ))
    (hd : ∀ m, mFourierCoeff d m = divCurrent Ψ m) (he : divCurrent Ψ = divCurrent Φ)
    (hG : ∀ a, HasWeakDeriv a F (G a)) :
    (∑ a, ∫ x, conj (J a x) * G a x ∂μ) = ∑ a, ∫ x, conj (K a x) * G a x ∂μ := by
  exact neg_inj.mp ((current_flux_parts hΨ g hg J G d F hJ hd hG).symm.trans
    (current_flux_parts hΦ h hh K G d F hK (fun m => (hd m).trans (congrFun he m)) hG))

/-- Pointwise polarization of the physical current, after integrating in all
other particle coordinates. For actual weak gradients `g`, `h` these are
exactly the mixed marginals at TeX 1248–1252. -/
theorem polarized_current (ψ φ : X) (g h : Fin D → X) (a : Fin D) :
    ∀ᵐ x ∂μ, currentFn ψ (fun b => g b) a x - currentFn φ (fun b => h b) a x =
      2 * ((rhoBilFn (fun y => ψ y - φ y) (g a) x).im -
        (rhoBilFn (fun y => g a y - h a y) φ x).im) := by
  let u := fun z => conj (ψ z) * g a z
  let w := fun z => conj (φ z) * g a z
  let v := fun z => conj (φ z) * h a z
  have hu := (integrable_comp_glue (integrable_conj_mul ψ (g a))).prod_right_ae
  have hw := (integrable_comp_glue (integrable_conj_mul φ (g a))).prod_right_ae
  have hv := (integrable_comp_glue (integrable_conj_mul φ (h a))).prod_right_ae
  filter_upwards [hu, hw, hv] with x hux hwx hvx
  have h₁ : marginal (fun y => conj (ψ y - φ y) * g a y) x =
      marginal u x - marginal w x := by
    simp only [marginal, map_sub, sub_mul, u, w, integral_sub hux hwx]
  have h₂ : marginal (fun y => conj (g a y - h a y) * φ y) x =
      conj (marginal w x - marginal v x) := by
    rw [marginal, marginal, marginal, ← integral_sub hwx hvx, ← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by simp [mul_sub, mul_comm]
  change 2 * N * (marginal u x).im - 2 * N * (marginal v x).im = _
  simp only [rhoBilFn, h₁, h₂, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    Complex.sub_im, Complex.conj_im]
  ring

end QM.ManyBody.Torus
