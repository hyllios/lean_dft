/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Position.Elliptic
import QM.ManyBody.Torus.Position.Current
import ForMathlib.Analysis.Fourier.TorusSobolevWeak

/-!
# Position-space equations for the nonlinear potentials

## Main results

* `exists_position_bilap` realizes the bilaplacian of the prescribed density as a sum
  of square-integrable fourth weak derivatives.
* `isVPsi_iff_weakForm` gives the mean-zero elliptic equation for the potential at a
  fixed time, given the representatives of its source terms.
* `nlsPot_eq_iff_weakCurrent` gives the current correction as a distributional divergence
  against all smooth periodic tests.

All public statements are pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus
open MeasureTheory UnitAddTorus ForMathlib Complex
open scoped ComplexConjugate
variable {D N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The sum of the mixed fourth weak derivatives represents the bilaplacian in L². -/
theorem exists_position_bilap {r : Fn D} (hr : MemHs 4 r) :
    ∃ G : Fin D → Fin D → TorusL2 (Fin D),
      (∀ a b, HasWeakDerivList [a,a,b,b] (fnToL2 r hr.memL2) (G a b)) ∧
      mFourierCoeff (⇑(∑ a, ∑ b, G a b)) = bilap r := by
  classical
  let α (a b : Fin D) : Fin D → ℕ := Pi.single a 2 + Pi.single b 2
  have hdeg (a b : Fin D) : ∑ i, α a b i ≤ 4 := by
    simp [α, Finset.sum_add_distrib, Pi.single_apply]
  choose G hG using fun a b => (memHs_iff_hasWeakDerivMulti 4 r hr.memL2).mp hr (α a b) (hdeg a b)
  have hlist (a b : Fin D) : HasWeakDerivList [a,a,b,b] (fnToL2 r hr.memL2) (G a b) := by
    apply (hasWeakDerivMulti_iff_list (α a b) [a,a,b,b] _ _ _).mp (hG a b)
    intro i
    by_cases hi : i = a <;> by_cases hj : i = b <;>
      simp_all [α, Pi.single_apply, Ne.symm]
  refine ⟨G, hlist, funext fun m => ?_⟩
  have hcoeff (a b : Fin D) : mFourierCoeff (G a b) m =
      ((kComp m a ^ 2 * kComp m b ^ 2 : ℝ) : ℂ) * r m := by
    rw [(hasWeakDerivList_iff _ _ _).mp (hlist a b), mFourierCoeff_fnToL2]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, kComp]
    push_cast
    ring_nf
    simp
  have hsum : mFourierCoeff (⇑(∑ a, ∑ b, G a b)) m =
      ∑ a, ∑ b, mFourierCoeff (G a b) m := by
    simp only [← torusBasis_repr, map_sum, lp.coeFn_sum, Finset.sum_apply]
  rw [hsum, bilap, ← sum_kComp_sq, sq, Finset.sum_mul]
  simp only [hcoeff, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]

/-- The physical mean and weak Poisson equation characterize the nonlinear potential. -/
theorem isVPsi_iff_weakForm (Vee : Fn D) (ρ ρ'' : ℝ → Fn D) (t : ℝ) (Ψ : Wf N D)
    (V : Fn D) (hV : MemHs 2 V) (hρ : Summable (ρ t))
    (Q B R : TorusL2 (Fin D)) (hQ : mFourierCoeff Q = qPsi Vee Ψ)
    (hB : mFourierCoeff B = bilap (ρ t)) (hR : mFourierCoeff R = ρ'' t) :
    IsVPsi Vee ρ ρ'' t Ψ V ↔
      (∫ x, fnToL2 V hV.memL2 x ∂torusMeasure (Fin D)) = 0 ∧
      ∀ (v : Fn D) (hv : MemHs 1 v),
        ∫ x, conj (fnToL2 v hv.memL2 x) * (((2 : ℂ)⁻¹ • (Q - R - B)) : TorusL2 (Fin D)) x
          ∂torusMeasure (Fin D) =
          ∑ a, ∫ x, conj (fnToL2 (kGradCoeff a v) (hv.memL2_kGradCoeff a) x) *
            (contOfCoeff (ρ t) hρ x *
              fnToL2 (kGradCoeff a V) ((memHs_mono (by decide : 1 ≤ 2) hV).memL2_kGradCoeff a) x)
              ∂torusMeasure (Fin D) := by
  let F : TorusL2 (Fin D) := (2 : ℂ)⁻¹ • (Q - R - B)
  have hc (m) : mFourierCoeff F m = (2 : ℂ)⁻¹ * (qPsi Vee Ψ m - ρ'' t m - bilap (ρ t) m) := by
    rw [← congrFun hQ m, ← congrFun hB m, ← congrFun hR m]
    simp only [F, ← torusBasis_repr, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hz : (∫ x, fnToL2 V hV.memL2 x ∂torusMeasure (Fin D)) = V 0 := by
    rw [← mFourierCoeff_fnToL2 V hV.memL2 0]
    simp only [mFourierCoeff, neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul]
    rfl
  rw [hz, ← kAct_eq_iff_weakForm hρ (memHs_mono (by decide : 1 ≤ 2) hV) F]
  constructor
  · intro h
    refine ⟨h.2.1, funext fun m => ?_⟩
    rw [hc]
    linear_combination (1/2 : ℂ) * h.2.2 m
  · rintro ⟨h0, h⟩
    refine ⟨hV, h0, fun m => ?_⟩
    rw [congrFun h m, hc]
    ring

/-- The distributional correction is determined by the marginal current of the state. -/
theorem nlsPot_eq_iff_weakCurrent (V ρ' : ℝ → Fn D) (Ψ : ℝ → Wf N D) (t : ℝ)
    (hΨ : MemHsN 2 (Ψ t)) (g : Fin D → TorusL2 (Fin N × Fin D))
    (hg : ∀ a, HasWeakDerivMulti (Pi.single (0, a) 1)
      (wfToL2 (Ψ t) (memL2N_of_memHsN hΨ)) (g a))
    (U W R : TorusL2 (Fin D)) (hW : mFourierCoeff W = V t) (hR : mFourierCoeff R = ρ' t) :
    mFourierCoeff U = nlsPot V ρ' Ψ t ↔
      ∀ φ : (Fin D → ℝ) → ℂ, IsTorusTest φ →
        ∫ x in torusBox (Fin D), (U - W + R : TorusL2 (Fin D)) (torusProj x) * φ x =
          ∑ a, ∫ x in torusBox (Fin D),
            (currentFn (wfToL2 (Ψ t) (memL2N_of_memHsN hΨ)) (fun b => g b) a (torusProj x) : ℂ)
              * pderiv a φ x := by
  rw [← neg_divCurrent_iff_weak hΨ g hg]
  have hc (m) : mFourierCoeff (U - W + R : TorusL2 (Fin D)) m =
      mFourierCoeff U m - V t m + ρ' t m := by
    rw [← congrFun hW m, ← congrFun hR m]
    simp only [← torusBasis_repr, map_sub, map_add, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply,
      Pi.add_apply]
  simp only [funext_iff, hc, nlsPot, Pi.sub_apply]
  exact forall_congr' fun m => by constructor <;> intro h <;> linear_combination h

end DFT.Continuum.Torus.TimeDependent.Density
