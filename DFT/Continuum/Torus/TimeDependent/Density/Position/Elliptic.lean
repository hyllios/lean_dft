/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Krho.Unique
import ForMathlib.Analysis.Fourier.TorusDeriv

/-!
# The elliptic operator on the position torus

## Main results

* `hasWeakDeriv_kGradCoeff` identifies the Fourier gradient with the periodic weak derivative.
* `hasSum_kAct_weakForm` evaluates the action of the distribution `-div(ρ ∇u)` on any
  Sobolev test function of order one.
* `kAct_eq_iff_weakForm` characterizes equations with square-integrable right-hand side.
  Lemma 3.2 uses densities in H⁴ in dimensions at most three. Their Fourier coefficients
  are summable by `memHs_two_of_memHs_four` and `summable_of_memHs_two`.

All public statements are pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib Complex
open scoped ComplexConjugate
variable {D : ℕ}

/-- The reconstructed component of the Fourier gradient satisfies periodic integration by parts. -/
theorem hasWeakDeriv_kGradCoeff {u : Fn D} (hu : MemHs 1 u) (a : Fin D) :
    HasWeakDeriv a (fnToL2 u hu.memL2)
      (fnToL2 (kGradCoeff a u) (hu.memL2_kGradCoeff a)) := by
  apply (hasWeakDeriv_iff _ _ _).2
  intro n
  simp only [mFourierCoeff_fnToL2, kGradCoeff, kComp]
  push_cast
  ring

private theorem hasSum_flux_pair {ρ u v : Fn D} (hρ : Summable ρ)
    (hu : MemL2 u) (hv : MemL2 v) :
    HasSum (fun n => conj (v n) * ∑' q, ρ q * u (n - q))
      (∫ x, conj (fnToL2 v hv x) * (contOfCoeff ρ hρ x * fnToL2 u hu x)
        ∂torusMeasure (Fin D)) := by
  have hF : MemLp (fun x => contOfCoeff ρ hρ x * fnToL2 u hu x) 2 (torusMeasure (Fin D)) := by
    refine (Lp.memLp (fnToL2 u hu)).of_le_mul (c := ‖contOfCoeff ρ hρ‖)
      ((contOfCoeff ρ hρ).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((contOfCoeff ρ hρ).norm_coe_le_norm _) (norm_nonneg _)
  have h : HasSum (fun n => conj (mFourierCoeff (fnToL2 v hv) n) * mFourierCoeff (hF.toLp _) n)
      (∫ x, conj (fnToL2 v hv x) * hF.toLp _ x ∂torusMeasure (Fin D)) :=
    hasSum_prod_mFourierCoeff _ _
  have hcoeff : ∀ n, mFourierCoeff (hF.toLp _) n = ∑' q, ρ q * u (n - q) := fun n => by
    rw [mFourierCoeff_congr_ae hF.coeFn_toLp, mFourierCoeff_contOfCoeff_mul]
    simp only [mFourierCoeff_fnToL2]
  have heq := integral_congr_ae (hF.coeFn_toLp.mono
    (fun x hx => congrArg (conj (fnToL2 v hv x) * ·) hx))
  simpa only [mFourierCoeff_fnToL2, hcoeff, heq] using h

/-- On the form domain, the coefficient pairing converges to the physical Dirichlet form. -/
theorem hasSum_kAct_weakForm {ρ u v : Fn D} (hρ : Summable ρ)
    (hu : MemHs 1 u) (hv : MemHs 1 v) :
    HasSum (fun n => conj (v n) * kAct ρ u n)
      (∑ a, ∫ x, conj (fnToL2 (kGradCoeff a v) (hv.memL2_kGradCoeff a) x) *
        (contOfCoeff ρ hρ x * fnToL2 (kGradCoeff a u) (hu.memL2_kGradCoeff a) x)
          ∂torusMeasure (Fin D)) := by
  apply (hasSum_sum (s := Finset.univ) fun a _ =>
    hasSum_flux_pair hρ (hu.memL2_kGradCoeff a) (hv.memL2_kGradCoeff a)).congr_fun
  intro n
  have hpt : ∀ a q, conj (kGradCoeff a v n) * (ρ q * kGradCoeff a u (n - q)) =
      conj (v n) * ((kComp n a * kComp (n - q) a : ℝ) : ℂ) * ρ q * u (n - q) := by
    intro a q
    simp only [kGradCoeff, map_mul, conj_I, conj_ofReal]
    push_cast
    linear_combination
      (-(kComp n a : ℂ) * kComp (n - q) a * conj (v n) * ρ q * u (n - q)) * I_sq
  have hsa := fun a => ((summable_mul_sub hρ (hu.memL2_kGradCoeff a) n).mul_left
    (conj (kGradCoeff a v n))).congr (hpt a)
  calc conj (v n) * kAct ρ u n
      = ∑' q, conj (v n) * (kDot n (n - q) : ℂ) * ρ q * u (n - q) := by
        rw [kAct, ← tsum_mul_left, ← (Equiv.subLeft n).tsum_eq
          (fun q => conj (v n) * ((kDot n q : ℂ) * ρ (n - q) * u q))]
        simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_assoc]
    _ = ∑' q, ∑ a, conj (v n) * ((kComp n a * kComp (n - q) a : ℝ) : ℂ) * ρ q * u (n - q) := by
        refine tsum_congr fun q => ?_
        rw [← sum_kComp_mul]
        push_cast
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a, ∑' q, conj (v n) * ((kComp n a * kComp (n - q) a : ℝ) : ℂ) * ρ q * u (n - q) :=
        Summable.tsum_finsetSum fun a _ => hsa a
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← tsum_mul_left]
        exact tsum_congr fun q => (hpt a q).symm

/-- An L² source equals the distributional divergence with a minus sign precisely when
its Fourier coefficients solve the elliptic equation. -/
theorem kAct_eq_iff_weakForm {ρ u : Fn D} (hρ : Summable ρ) (hu : MemHs 1 u)
    (F : TorusL2 (Fin D)) :
    kAct ρ u = mFourierCoeff F ↔
      ∀ (v : Fn D) (hv : MemHs 1 v),
        ∫ x, conj (fnToL2 v hv.memL2 x) * F x ∂torusMeasure (Fin D) =
          ∑ a, ∫ x, conj (fnToL2 (kGradCoeff a v) (hv.memL2_kGradCoeff a) x) *
            (contOfCoeff ρ hρ x * fnToL2 (kGradCoeff a u) (hu.memL2_kGradCoeff a) x)
              ∂torusMeasure (Fin D) := by
  have hparse (v : Fn D) (hv : MemHs 1 v) :
      HasSum (fun n => conj (v n) * mFourierCoeff F n)
        (∫ x, conj (fnToL2 v hv.memL2 x) * F x ∂torusMeasure (Fin D)) := by
    have hp : HasSum (fun n => conj (mFourierCoeff (fnToL2 v hv.memL2) n) * mFourierCoeff F n)
        (∫ x, conj (fnToL2 v hv.memL2 x) * F x ∂torusMeasure (Fin D)) :=
      hasSum_prod_mFourierCoeff _ _
    simpa only [mFourierCoeff_fnToL2] using hp
  constructor
  · intro h v hv
    have hp := hasSum_kAct_weakForm hρ hu hv
    rw [h] at hp
    exact (hparse v hv).unique hp
  · intro h
    funext m
    let v : Fn D := fun n => if n = m then 1 else 0
    have hv : MemHs 1 v := summable_of_ne_finset_zero (s := {m}) (fun n hn => by
      simp only [Finset.mem_singleton] at hn
      simp [v, hn])
    have heq := (hasSum_kAct_weakForm hρ hu hv).tsum_eq.trans
      ((h v hv).symm.trans (hparse v hv).tsum_eq.symm)
    simpa [v, apply_ite, ite_mul] using heq

end DFT.Continuum.Torus.TimeDependent.Density
