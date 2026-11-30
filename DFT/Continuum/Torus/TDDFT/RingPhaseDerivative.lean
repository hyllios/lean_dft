/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingSpatialPhase
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Weak spatial derivative of a ring gauge phase

On the one-dimensional ring an H² function and its first derivative have
absolutely convergent Fourier series. Differentiating their periodic lift
allows the ordinary chain rule to be used for the phase exponential.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex UnitAddTorus ForMathlib Set MeasureTheory

private abbrev RingFun := C(UnitAddTorus (Fin 1), ℂ)

/-- Covering map from the real line to the unit ring. -/
def coordinate (r : ℝ) : UnitAddTorus (Fin 1) := fun _ => (r : UnitAddCircle)

theorem continuous_coordinate : Continuous coordinate := continuous_pi fun _ => AddCircle.continuous_mk' 1

private theorem char_lift (k : Mom 1) (r : ℝ) :
    mFourier k (coordinate r) = exp ((kComp k 0*r : ℝ) * I) := by
  change mFourier k (fun _ => (r : UnitAddCircle)) = _
  rw [mFourier_apply_coe k (fun _ => r), Fin.sum_univ_one]
  congr 1
  simp only [kComp, ofReal_mul, ofReal_ofNat, ofReal_intCast]
  ring

theorem lift_deriv {f : Fn 1} (hs : Summable f) (hd : Summable (dx f)) (r : ℝ) :
    HasDerivAt (fun s => contOfCoeff f hs (coordinate s))
      (contOfCoeff (dx f) hd (coordinate r)) r := by
  let g k (s : ℝ) := f k * mFourier k (coordinate s)
  let h k (s : ℝ) := dx f k * mFourier k (coordinate s)
  have deriv k s : HasDerivAt (g k) (h k s) s := by
    simp only [g,h,char_lift]
    have der := ((((hasDerivAt_id s).const_mul (kComp k 0)).ofReal_comp.mul_const I).cexp).const_mul (f k)
    apply der.congr_deriv
    simp only [id_eq, dx, derivativeSymbol, kComp, ofReal_mul, ofReal_ofNat, ofReal_intCast, mul_one]
    ring
  have bound k s : ‖h k s‖ ≤ ‖dx f k‖ := by
    simp only [h, char_lift, norm_mul, norm_exp_ofReal_mul_I, mul_one, le_refl]
  have at_zero : Summable (fun k => g k 0) := by simpa [g,char_lift] using hs
  simpa only [contOfCoeff_apply, g, h] using hasDerivAt_tsum hd.norm deriv bound at_zero r

private theorem coeff_deriv_lift (F G : RingFun)
    (h : ∀ s, HasDerivAt (fun t => F (coordinate t)) (G (coordinate s)) s) (k : Mom 1) :
    mFourierCoeff G k = derivativeSymbol k * mFourierCoeff F k := by
  let f s := F (coordinate s)
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have cd : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun s => (h s).differentiableAt, by
      change Continuous (deriv (fun s => F (coordinate s)))
      simp_rw [funext fun s => (h s).deriv]
      exact G.continuous.comp continuous_coordinate⟩
  have projection (x : Fin 1 → ℝ) : coordinate (x 0) = torusProj x := by
    ext j
    fin_cases j
    rfl
  have projf : f ∘ P = F ∘ torusProj := funext fun x => congrArg F (projection x)
  have smooth := cd.comp P.contDiff
  have dh : pderiv 0 (F ∘ torusProj) = G ∘ torusProj := by
    funext x
    rw [← projf, pderiv, ((h (x 0)).hasFDerivAt.comp x P.hasFDerivAt).fderiv]
    change ((Pi.single (0 : Fin 1) 1 : Fin 1 → ℝ) 0) • G (coordinate (x 0)) = G (torusProj x)
    simp [projection]
  have e := boxCoeff_pderiv_of_contDiff_one (projf ▸ smooth) 0
    (fun x => congrArg F (torusProj_add_single x 0)) k
  rw [dh] at e
  exact (boxCoeff_comp_torusProj G k).symm.trans (e.trans (congrArg (_ * ·) (boxCoeff_comp_torusProj F k)))

/-- The complex exponential of a spatial Fourier profile, taken in position space. -/
noncomputable def spatialExponential (f : Fn 1) (hs : Summable f) :
    C(UnitAddTorus (Fin 1), ℂ) :=
  ⟨fun y => exp (I * contOfCoeff f hs y),
    continuous_exp.comp (continuous_const.mul (contOfCoeff f hs).continuous)⟩

/-- Fourier form of the ordinary spatial chain rule for an H² phase. -/
theorem exponential_dx {f : Fn 1} (hf : MemHs 2 f) :
    let s := (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 2) hf)).of_norm
    let E := mFourierCoeff (spatialExponential f s)
    dx E = I • product (dx f) E ∧ MemHs 2 E := by
  intro s E
  have df := (dx_bound 1 hf).1
  let ds := (summable_norm_H1 df).of_norm
  let D := contOfCoeff (dx f) ds
  let F := spatialExponential f s
  let G : RingFun := I • (D * F)
  have chain t : HasDerivAt (fun r => F (coordinate r)) (G (coordinate t)) t := by
    have h := ((lift_deriv s ds t).const_mul I).cexp
    apply h.congr_deriv
    change exp (I * contOfCoeff f s (coordinate t)) * (I * D (coordinate t)) =
      I * (D (coordinate t) * exp (I * contOfCoeff f s (coordinate t)))
    ring
  have grad : dx E = mFourierCoeff G := funext fun k => (coeff_deriv_lift F G chain k).symm
  have rule : dx E = I • product (dx f) E := by
    rw [grad, product_continuous ds F]
    funext k
    exact mFourierCoeff_const_mul' I (D * F) k
  have l2 := continuous_coeff_l2 F
  have d2 : MemL2 (dx E) := grad ▸ continuous_coeff_l2 G
  have h1 : MemHs 1 E := by
    apply (l2.add d2).congr
    intro k
    simp only [dx, norm_mul, mul_pow, symbol_norm_sq, pow_one, add_mul, one_mul]
    rfl
  have dp := (product_bound.choose_spec.2 (dx f) E df h1).1
  refine ⟨rule, memHs_two_of_dx l2 ?_⟩
  rw [rule]
  simpa only [MemHs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_I, one_mul] using dp

private theorem product_H2 {f g : Fn 1} (hf : MemHs 2 f) (hg : MemHs 2 g) :
    MemHs 2 (product f g) := by
  have f1 := memHs_mono (by decide : 1 ≤ 2) hf
  have g1 := memHs_mono (by decide : 1 ≤ 2) hg
  have df := (dx_bound 1 hf).1
  have dg := (dx_bound 1 hg).1
  have prod := product_bound.choose_spec.2
  apply memHs_two_of_dx (prod f g f1 g1).1.memL2
  rw [dx_product_of_summable (summable_norm_H1 f1).of_norm (summable_norm_H1 df).of_norm g1]
  exact (prod _ _ df g1).1.add (prod _ _ f1 dg).1

/-- The initial phase has one additional derivative, which its exponential preserves. -/
theorem exponential_H3 {f : Fn 1} (hf : MemHs 3 f) :
    MemHs 3 (mFourierCoeff (spatialExponential f
      (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 3) hf)).of_norm)) := by
  let E := mFourierCoeff (spatialExponential f
    (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 3) hf)).of_norm)
  have ⟨grad, h2⟩ := exponential_dx (memHs_mono (by decide : 2 ≤ 3) hf)
  have prod := product_H2 (dx_bound 2 hf).1 h2
  have d2 : MemHs 2 (dx E) := by
    rw [show dx E = _ from grad]
    simpa only [MemHs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_I, one_mul] using prod
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (add_nonneg zero_le_one
    (pow_nonneg (kSq_nonneg k) 3)) (sq_nonneg _)) _ (h2.memL2.add d2)
  intro k
  simp only [dx, norm_mul, mul_pow, symbol_norm_sq]
  nlinarith only [mul_nonneg (kSq_nonneg k) (sq_nonneg ‖E k‖)]

end DFT.Continuum.Torus.TDDFT.RingCurrent
