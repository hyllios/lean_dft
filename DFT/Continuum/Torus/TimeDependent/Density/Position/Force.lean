/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Position.Stress
import DFT.Continuum.Torus.TimeDependent.Density.Position.InteractionStress
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Pot
/-!
# The force source as a distribution on smooth periodic tests

## Main results

* `qPsi_eq_weak_force` evaluates the L² force source of equation (2.5) against any
  smooth periodic test. The kinetic term is the double divergence of the marginal
  kinetic stress. The pair terms use the Laplacian and the divergence of the two
  density products in the printed formula.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus
open MeasureTheory UnitAddTorus ForMathlib Complex
open scoped ComplexConjugate
variable {D N : ℕ} [NeZero N]

private theorem test_pairing {F : UnitAddTorus (Fin D) → ℂ} (hF : Integrable F (torusMeasure _))
    {φ : (Fin D → ℝ) → ℂ} (hφ : IsTorusTest φ) :
    HasSum (fun n => boxCoeff φ (-n) * mFourierCoeff F n)
      (∫ x in torusBox (Fin D), F (torusProj x) * φ x) := by
  rw [integral_box_mul_eq_tsum_of_integrable hF hφ.1.continuous (summable_norm_boxCoeff hφ)]
  apply Summable.hasSum
  refine Summable.of_norm_bounded (((summable_norm_boxCoeff hφ).comp_injective
    neg_injective).mul_right (∫ t, ‖F t‖ ∂torusMeasure (Fin D))) fun n => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_mFourierCoeff_le _ _) (norm_nonneg _)

private theorem test_partial {F : UnitAddTorus (Fin D) → ℂ} (hF : Integrable F (torusMeasure _))
    {φ : (Fin D → ℝ) → ℂ} (hφ : IsTorusTest φ) (i : Fin D) :
    HasSum (fun n => boxCoeff φ (-n) * (-I * (kComp n i : ℂ)) * mFourierCoeff F n)
      (∫ x in torusBox (Fin D), F (torusProj x) * pderiv i φ x) := by
  apply (test_pairing hF (hφ.pderiv i)).congr_fun
  intro n
  simp only [boxCoeff_pderiv hφ, Pi.neg_apply, Int.cast_neg, kComp]
  push_cast
  ring

private theorem test_second_partial {F : UnitAddTorus (Fin D) → ℂ}
    (hF : Integrable F (torusMeasure _)) {φ : (Fin D → ℝ) → ℂ} (hφ : IsTorusTest φ)
    (i j : Fin D) :
    HasSum (fun n => -boxCoeff φ (-n) * (kComp n i : ℂ) * kComp n j * mFourierCoeff F n)
      (∫ x in torusBox (Fin D), F (torusProj x) * pderiv i (pderiv j φ) x) := by
  apply (test_partial hF (hφ.pderiv j) i).congr_fun
  intro n
  simp only [boxCoeff_pderiv hφ, Pi.neg_apply, Int.cast_neg, kComp]
  push_cast
  ring_nf
  simp

private theorem marginal_integrable {f g : UnitAddTorus (Fin N × Fin D) → ℂ}
    (hf : MemLp f 2 (torusMeasure _)) (hg : MemLp g 2 (torusMeasure _)) :
    Integrable (rhoBilFn f g) (torusMeasure _) := by
  apply Integrable.const_mul
  exact integrable_marginal (hf.star.integrable_mul hg)

/-- Distributional form of equation (2.5) at the wavefunction regularity of Lemma 3.5
(statement pending approval). The factor N is included in each marginal. -/
theorem qPsi_eq_weak_force (hD : D ≤ 3) {w : UnitAddTorus (Fin D) → ℂ} (hw : PosVee w)
    {a : Wf N D} (ha : MemH12 a)
    (g : Fin D → TorusL2 (Fin N × Fin D))
    (hg : ∀ i, HasWeakDerivMulti (Pi.single (0, i) 1) (wfToL2 a (memL2N_of_memHsN ((memH12_iff_memHsN_one_pSqN _).1 ha).1)) (g i)) :
    ∃ hQ : MemL2 (qPsi (mFourierCoeff w) a), ∀ φ : (Fin D → ℝ) → ℂ, IsTorusTest φ →
      let ψ := wfToL2 a (memL2N_of_memHsN ((memH12_iff_memHsN_one_pSqN _).1 ha).1)
      let W := fun y => w (proj 0 y - proj (1 : Fin N) y)
      ∫ x in torusBox (Fin D), fnToL2 (qPsi (mFourierCoeff w) a) hQ (torusProj x) * φ x =
        4 * (∑ i, ∑ j, ∫ x in torusBox (Fin D),
          rhoBilFn (g i) (g j) (torusProj x) * pderiv i (pderiv j φ) x) +
        2 * (N - 1 : ℂ) * ((∑ i, ∫ x in torusBox (Fin D),
          rhoBilFn ψ (W * ⇑ψ) (torusProj x) * pderiv i (pderiv i φ) x) +
          ∑ i, ∫ x in torusBox (Fin D),
            (rhoBilFn (g i) (W * ⇑ψ) (torusProj x) + rhoBilFn (W * ⇑ψ) (g i) (torusProj x)) *
              pderiv i φ x) := by
  obtain ⟨_, _, hb⟩ := nx_qPsi_bound (N := N) hD (posVee_veeAssumption hw)
  have hQ := (hb a ha).1
  refine ⟨hQ, fun φ hφ => ?_⟩
  let ψ := wfToL2 a (memL2N_of_memHsN ((memH12_iff_memHsN_one_pSqN _).mp ha).1)
  let W := fun y => w (proj 0 y - proj (1 : Fin N) y)
  let K (i j : Fin D) := rhoBilFn (g i) (g j)
  let P := rhoBilFn ψ (W * ⇑ψ)
  let L (i : Fin D) := rhoBilFn (g i) (W * ⇑ψ)
  let R (i : Fin D) := rhoBilFn (W * ⇑ψ) (g i)
  have ha1 := ((memH12_iff_memHsN_one_pSqN _).mp ha).1
  have hW : MemLp (W * ⇑ψ) 2 (torusMeasure _) := memLp_pairDiff_mul_of_posVee hw ha1
  have hK (i j) : Integrable (K i j) (torusMeasure _) := integrable_rhoBilFn _ _
  have hP : Integrable P (torusMeasure _) := marginal_integrable (Lp.memLp ψ) hW
  have hL (i) : Integrable (L i) (torusMeasure _) := marginal_integrable (Lp.memLp _) hW
  have hR (i) : Integrable (R i) (torusMeasure _) := marginal_integrable hW (Lp.memLp _)
  have hsumK := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => test_second_partial (hK i j) hφ i j
  have hsumP := hasSum_sum (s := Finset.univ) fun i _ => test_second_partial hP hφ i i
  have hsumD := hasSum_sum (s := Finset.univ) fun i _ => test_partial ((hL i).add (hR i)) hφ i
  have htotal := (hsumK.mul_left (4 : ℂ)).add ((hsumP.add hsumD).mul_left (2 * ((N : ℂ) - 1)))
  dsimp only
  refine (test_pairing (integrable_torusL2 (fnToL2 _ hQ)) hφ).unique (htotal.congr_fun ?_)
  intro n
  rw [mFourierCoeff_fnToL2, qPsi_eq_qKin_qVee]
  have hk := qKin_eq_marginal_symbol ha1 ha1 g g hg hg n
  change (N : ℂ) * qKin a a n = ∑ i, ∑ j,
    (kComp n i : ℂ) * kComp n j * mFourierCoeff (K i j) n at hk
  have hkin : 4 * (∑ i, ∑ j, -boxCoeff φ (-n) * (kComp n i : ℂ) *
      kComp n j * mFourierCoeff (K i j) n) = -4 * boxCoeff φ (-n) * ((N : ℂ) * qKin a a n) := by
    rw [hk]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change _ = 4 * (∑ i, ∑ j, -boxCoeff φ (-n) * (kComp n i : ℂ) *
      kComp n j * mFourierCoeff (K i j) n) + 2 * ((N : ℂ) - 1) *
    ((∑ i, -boxCoeff φ (-n) * (kComp n i : ℂ) * kComp n i * mFourierCoeff P n) +
      ∑ i, boxCoeff φ (-n) * (-I * (kComp n i : ℂ)) * mFourierCoeff (L i + R i) n)
  rw [hkin]
  by_cases h01 : (1 : Fin N) = 0
  · have hN : (N : ℂ) - 1 = 0 := by rw [qb_eq_one_of_one_eq_zero h01]; norm_num
    rw [hN]; ring
  have hv := qVee_eq_marginal_symbol h01 hw ha1 ha1 g g hg hg n
  change (N : ℂ) * qVee (mFourierCoeff w) a a n = (kSq n : ℂ) * mFourierCoeff P n +
    I * ∑ i, (kComp n i : ℂ) * (mFourierCoeff (L i) n + mFourierCoeff (R i) n) at hv
  have hsecond : (∑ i, -boxCoeff φ (-n) * (kComp n i : ℂ) * kComp n i * mFourierCoeff P n) =
      -boxCoeff φ (-n) * ((kSq n : ℂ) * mFourierCoeff P n) := by
    rw [← sum_kComp_sq]
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hfirst : (∑ i, boxCoeff φ (-n) * (-I * (kComp n i : ℂ)) * mFourierCoeff (L i + R i) n) =
      -boxCoeff φ (-n) * (I * ∑ i, (kComp n i : ℂ) *
        (mFourierCoeff (L i) n + mFourierCoeff (R i) n)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ * mFourierCoeff (fun y => L i y + R i y) n = _
    rw [mFourierCoeff_add_of_integrable (hL i) (hR i)]
    ring
  rw [hsecond, hfirst, ← mul_add, ← hv]
  ring

end DFT.Continuum.Torus.TimeDependent.Density
