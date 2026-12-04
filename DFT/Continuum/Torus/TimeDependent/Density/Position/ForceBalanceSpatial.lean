/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Position.ForceBalance
import DFT.Continuum.Torus.TimeDependent.Density.Position.Elliptic

/-!
# Spatial actions in the tested force balance

An integrable density has a distributional bi-Laplacian. For an H¹ density and
an L² field the elliptic term can be defined by moving both derivatives onto
the density and the smooth test. These formulas apply before density reproduction
in Lemma 3.10.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus
open MeasureTheory UnitAddTorus ForMathlib Complex Filter Set
open scoped ComplexConjugate

variable {D N : ℕ}

private theorem test_term {F : UnitAddTorus (Fin D) → ℂ} (hF : Integrable F (torusMeasure _))
    {φ : (Fin D → ℝ) → ℂ} (hφ : IsTorusTest φ) :
    HasSum (fun m => boxCoeff φ (-m) * mFourierCoeff F m)
      (∫ z in torusBox (Fin D), F (torusProj z) * φ z) := by
  rw [integral_box_mul_eq_tsum_of_integrable hF hφ.1.continuous (summable_norm_boxCoeff hφ)]
  apply Summable.hasSum
  refine Summable.of_norm_bounded (((summable_norm_boxCoeff hφ).comp_injective
    neg_injective).mul_right (∫ z, ‖F z‖ ∂torusMeasure _)) (fun m => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_mFourierCoeff_le F m) (norm_nonneg _)

/-- The bi-Laplacian of any integrable spatial density is its fourth distributional
derivative, paired against arbitrary smooth periodic tests. -/
theorem hasSum_bilap_smooth {F : UnitAddTorus (Fin D) → ℂ} (hF : Integrable F (torusMeasure _))
    {φ : (Fin D → ℝ) → ℂ} (hφ : IsTorusTest φ) :
    HasSum (fun m => boxCoeff φ (-m) * bilap (mFourierCoeff F) m)
      (∑ i, ∑ j, ∫ z in torusBox (Fin D), F (torusProj z) * pderivList [i,i,j,j] φ z) := by
  apply (hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ)
    fun j _ => test_term hF (hφ.pderivList [i,i,j,j])).congr_fun
  intro m
  have hs (i j : Fin D) : boxCoeff (pderivList [i,i,j,j] φ) (-m) =
      boxCoeff φ (-m) * ((kComp m i ^ 2 * kComp m j ^ 2 : ℝ) : ℂ) := by
    rw [boxCoeff_pderivList hφ]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Pi.neg_apply, Int.cast_neg, kComp]
    push_cast
    ring_nf
    simp
  rw [bilap, ← sum_kComp_sq, sq, Finset.sum_mul]
  simp only [hs,Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem product_coeff {u r : Fn D} (hu : MemL2 u) (hr : MemL2 r) (n : Mom D) :
    HasSum (fun q => u q * r (n-q))
      (mFourierCoeff (fun z => fnToL2 u hu z * fnToL2 r hr z) n) := by
  let U := fnToL2 u hu
  let R := fnToL2 r hr
  have hm : MemLp (fun z => conj (mFourier (-n) z * R z)) 2 (torusMeasure _) :=
    (memLp_mFourier_mul (-n) R).star
  let L := innerSL ℂ (hm.toLp _)
  have hL (b : TorusL2 (Fin D)) : L b = mFourierCoeff (fun z => b z * R z) n := by
    change inner ℂ (hm.toLp _) b = _
    rw [L2.inner_def, mFourierCoeff]
    refine integral_congr_ae (hm.coeFn_toLp.mono fun z hz => ?_)
    change inner ℂ (hm.toLp _ z) (b z) = mFourier (-n) z • (b z * R z)
    rw [hz, RCLike.inner_apply, Complex.conj_conj, smul_eq_mul]
    ring
  have hb (q : Mom D) : L (torusBasis q) = r (n-q) := by
    rw [hL, ← mFourierCoeff_fnToL2 r hr (n-q), ← mFourierCoeff_mFourier_mul q]
    apply mFourierCoeff_congr_ae
    apply (ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin D)) (𝕜 := ℂ) (mFourier q)).mono
    intro z hz
    simp only [torusBasis_apply] at hz ⊢
    rw [hz]
  have hp := (torusBasis.hasSum_repr U).mapL L
  simp only [map_smul, torusBasis_repr, hb, smul_eq_mul] at hp
  simpa only [hL, U, mFourierCoeff_fnToL2] using hp

/-- For an H¹ density and an L² field, the elliptic distribution on smooth tests
is the transpose given by the weak product rule for the density and the test. -/
theorem hasSum_kAct_smooth {r u : Fn D} (hr : MemHs 1 r) (hu : MemL2 u)
    {φ : (Fin D → ℝ) → ℂ} (hφ : IsTorusTest φ) :
    let U := fnToL2 u hu
    let R := fnToL2 r hr.memL2
    let dR := fun i => fnToL2 (kGradCoeff i r) (hr.memL2_kGradCoeff i)
    HasSum (fun m => boxCoeff φ (-m) * kAct r u m)
      (-(∑ i, ((∫ z in torusBox (Fin D), (U (torusProj z) * R (torusProj z)) *
        pderiv i (pderiv i φ) z) + ∫ z in torusBox (Fin D),
        (U (torusProj z) * dR i (torusProj z)) * pderiv i φ z))) := by
  intro U R dR
  have H := (hasSum_sum (s := Finset.univ) fun i _ =>
    (test_term ((Lp.memLp U).integrable_mul (Lp.memLp R)) ((hφ.pderiv i).pderiv i)).add
    (test_term ((Lp.memLp U).integrable_mul (Lp.memLp (dR i))) (hφ.pderiv i))).neg
  apply H.congr_fun
  intro m
  let d (i : Fin D) := boxCoeff (pderiv i φ) (-m)
  let dd (i : Fin D) := boxCoeff (pderiv i (pderiv i φ)) (-m)
  have Hsum := hasSum_sum (s := Finset.univ) fun i _ =>
    ((product_coeff hu hr.memL2 m).mul_left (dd i)).add
      ((product_coeff hu (hr.memL2_kGradCoeff i) m).mul_left (d i))
  symm
  change -(∑ i, (dd i * mFourierCoeff (fun z => fnToL2 u hu z * fnToL2 r hr.memL2 z) m +
    d i * mFourierCoeff (fun z => fnToL2 u hu z * fnToL2 _ (hr.memL2_kGradCoeff i) z) m)) = _
  rw [← Hsum.tsum_eq, kAct, ← tsum_mul_left, ← tsum_neg]
  apply tsum_congr
  intro q
  rw [← sum_kComp_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dd,d,boxCoeff_pderiv (hφ.pderiv i),boxCoeff_pderiv hφ, kGradCoeff,kComp,
    Pi.neg_apply, Pi.sub_apply, Int.cast_neg, Int.cast_sub]
  push_cast
  ring_nf
  simp

private theorem test_force_algebra (b x y z : ℂ) :
    b * (-x - 2*y + z) = -(b*x) + 2 * -(b*y) + b*z := by ring

/-- The force-balance formula in the proof of Lemma 3.10 on every smooth spatial test.
The represented density is the quantum marginal a.e. The field is the actual nonlinear
potential, Q represents the force identified by `qPsi_eq_weak_force`, and the
gradient of the quantum density is taken weakly. -/
theorem paper_force_balance_position [NeZero N] (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c τ : ℝ}
    (data : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (hτ : τ ∈ Ioc 0 T)
    {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} (hΨ : InClass Ψ τ)
    (hV : ∀ t ∈ Icc 0 τ, IsVPsi v ρ ρ'' t (Ψ t) (V t))
    (hsol : IsSolution v (nlsPot V ρ' Ψ) Ψ₀ τ Ψ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ∃ (R U Q : TorusL2 (Fin D)) (dR : Fin D → TorusL2 (Fin D)),
      (fun z => (densityFn (wfToL2 (Ψ t) (hsol.1.1 t ht).memL2N) z : ℂ)) =ᵐ[torusMeasure _] R ∧
      mFourierCoeff U = nlsPot V ρ' Ψ t ∧ mFourierCoeff Q = qPsi v (Ψ t) ∧
      (∀ i, HasWeakDeriv i R (dR i)) ∧ ∀ φ : (Fin D → ℝ) → ℂ, IsTorusTest φ →
        let J := fun s : ℝ => ∑' m : Mom D, boxCoeff φ (-m) * (-divCurrent (Ψ s) m)
        HasDerivWithinAt (fun s => marginalTest φ (Ψ s)) (J t) (Icc 0 τ) t ∧
        HasDerivWithinAt J
          (-(∑ i, ∑ j, ∫ z in torusBox (Fin D), R (torusProj z) * pderivList [i,i,j,j] φ z) +
            2 * (∑ i, ((∫ z in torusBox (Fin D), (U (torusProj z) * R (torusProj z)) *
              pderiv i (pderiv i φ) z) + ∫ z in torusBox (Fin D),
              (U (torusProj z) * dR i (torusProj z)) * pderiv i φ z)) +
            ∫ z in torusBox (Fin D), Q (torusProj z) * φ z) (Icc 0 τ) t := by
  obtain ⟨B,hB⟩ := hΨ.2.1
  have h1 := memHs_mono (by decide : 1 ≤ 2) (density_memHs_two hD (hB t ht).1)
  have hU := (nlsPot_real_memHs hD data hτ (paper_aux_isNLS hD hv data hτ hΨ hV hsol) t ht).2.memL2
  obtain ⟨_,_,hQb⟩ := nx_qPsi_bound (N := N) hD hv
  have hQ := (hQb _ (hB t ht).1).1
  let R := fnToL2 _ h1.memL2
  let U := fnToL2 _ hU
  let Q := fnToL2 _ hQ
  let dR := fun i => fnToL2 _ (h1.memL2_kGradCoeff i)
  refine ⟨R, U, Q, dR, (density_eq_iff_ae _ _ _ _).1 rfl,
    funext (mFourierCoeff_fnToL2 _ _), funext (mFourierCoeff_fnToL2 _ _),
    hasWeakDeriv_kGradCoeff h1, ?_⟩
  intro φ hφ J
  have htime := paper_force_balance_distribution hD hv data hτ hΨ hV hsol φ hφ t ht
  refine ⟨htime.2.2.1, ?_⟩
  have hb := hasSum_bilap_smooth (integrable_torusL2 R) hφ
  have hK := hasSum_kAct_smooth h1 hU hφ
  have hq := test_term (integrable_torusL2 Q) hφ
  have ha := (hb.neg.add (hK.neg.mul_left 2)).add hq
  have hR : mFourierCoeff (⇑R) = density (Ψ t) := funext (mFourierCoeff_fnToL2 _ _)
  have hQc : mFourierCoeff (⇑Q) = qPsi v (Ψ t) := funext (mFourierCoeff_fnToL2 _ _)
  rw [hR, hQc] at ha
  have he := ha.congr_fun (g := fun m => boxCoeff φ (-m) * (-bilap (density (Ψ t)) m -
      2 * kAct (density (Ψ t)) (nlsPot V ρ' Ψ t) m + qPsi v (Ψ t) m)) fun m => by
    exact test_force_algebra _ _ _ _
  apply htime.2.2.2.congr_deriv
  simpa only [neg_neg] using he.tsum_eq

end DFT.Continuum.Torus.TimeDependent.Density
