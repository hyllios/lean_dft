/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.DualAttainment
import QM.ManyBody.Torus.Ring.DensityPairing

/-!
# Bilinear forms for the variational energy on the full ring form domain

## Main results

* `densityEmbedding_diagonal` identifies the periodic H¹ density in the L¹ pairing.
* `excessForm` is the real bilinear form of the energy above the ground energy.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory AddCircle UnitAddTorus ForMathlib Set SturmLiouville
open DFT.Continuum.Line.GroundState
open QM.ManyBody.Torus.Ring

variable {n spin : ℕ}

private def fieldMap : periodicSpace →ₗ[ℝ] C(UnitAddCircle, ℝ) where
  toFun := circleField
  map_add' u v := by
    ext x
    obtain ⟨t, ht, rfl⟩ := eq_coe_Ioc x
    simp only [ContinuousMap.add_apply, circleField_eval _ (Ioc_subset_Icc_self ht)]
    exact fnE_add _ _ (Ioc_subset_Icc_self ht)
  map_smul' c u := by
    ext x
    obtain ⟨t, ht, rfl⟩ := eq_coe_Ioc x
    simp only [ContinuousMap.smul_apply, circleField_eval _ (Ioc_subset_Icc_self ht)]
    exact fnE_smul' _ _ (Ioc_subset_Icc_self ht)

def densityEmbedding : periodicSpace →ₗ[ℝ] CircleL1 :=
  (ContinuousMap.toLp 1 AddCircle.haarAddCircle ℝ).toLinearMap.comp fieldMap

lemma densityEmbedding_continuous : Continuous densityEmbedding := by
  have hc : Continuous fieldMap := (fieldMap.mkContinuous ‖evE‖ (fun u => by
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    intro x
    obtain ⟨t, ht, rfl⟩ := eq_coe_Ioc x
    change |circleField u (t : UnitAddCircle)| ≤ _
    rw [circleField_eval _ (Ioc_subset_Icc_self ht)]
    exact abs_fnE_le _ (Ioc_subset_Icc_self ht))).continuous
  exact (ContinuousMap.toLp 1 AddCircle.haarAddCircle ℝ).continuous.comp hc

lemma densityEmbedding_injective : Function.Injective densityEmbedding := by
  intro u v h
  have he : fieldMap u = fieldMap v := ContinuousMap.toLp_injective AddCircle.haarAddCircle h
  apply Subtype.ext
  apply eq_of_fnE
  intro t ht
  exact (circleField_eval u ht).symm.trans
    ((congrArg (fun f : C(UnitAddCircle, ℝ) => f (t : UnitAddCircle)) he).trans
      (circleField_eval v ht))

lemma densityEmbedding_total {S : Type} [Fintype S] (u : S → TorusL2 (Fin (n + 1)))
    (hu : ∀ s, MemWs 1 (u s)) :
    densityEmbedding (totalDensityRep u hu) = densityPairing u u := by
  let d := totalDensityRep u hu
  let pull := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ _ period_cover
  apply pull.injective
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ period_cover).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ period_cover).symm
  have ht := period_cover.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) AddCircle.haarAddCircle (circleField d))
  have hs := period_cover.quasiMeasurePreserving.ae_eq_comp (densityPairing_self u)
  filter_upwards [ht, hs, totalDensityRep_ae u hu, ae_restrict_mem measurableSet_Ioo]
    with t he₁ he₂ he₃ hI
  exact he₁.trans ((circleField_eval d (Ioo_subset_Icc_self hI)).trans (he₃.trans he₂.symm))

lemma densityEmbedding_diagonal (u : fermionDomain (n + 1) spin) :
    densityEmbedding (totalDensityRep u.val u.prop.1) = densityPairing u.val u.val :=
  densityEmbedding_total u.val u.prop.1

abbrev FormDomain (n : ℕ) (spin : ℕ := 1) := fermionDomain (n + 1) spin

/-- Weak coordinate derivative in a specified spin component of the form domain. -/
def formGradient (j : Fin (n + 1)) (s : Fin (n + 1) → Fin (spin + 1)) :
    FormDomain n spin →ₗ[ℂ] TorusL2 (Fin (n + 1)) where
  toFun u := (u.prop.1 s (Pi.single j 1) (by simp)).choose
  map_add' u v := by
    apply eq_of_mFourierCoeff_eq
    intro k
    have hc (z : FormDomain n spin) := (hasWeakDerivMulti_iff _ _ _).mp
      (z.prop.1 s (Pi.single j 1) (by simp)).choose_spec k
    simp only [← torusBasis_repr, map_add, lp.coeFn_add, Pi.add_apply]
    simp only [torusBasis_repr, hc]
    simp only [Submodule.coe_add, Pi.add_apply, ← torusBasis_repr, map_add, lp.coeFn_add]
    simp [mul_add]
  map_smul' c u := by
    apply eq_of_mFourierCoeff_eq
    intro k
    have hc (z : FormDomain n spin) := (hasWeakDerivMulti_iff _ _ _).mp
      (z.prop.1 s (Pi.single j 1) (by simp)).choose_spec k
    simp only [← torusBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply]
    simp only [torusBasis_repr, hc]
    simp only [Submodule.coe_smul, Pi.smul_apply, ← torusBasis_repr, map_smul, lp.coeFn_smul]
    simp [mul_left_comm]

/-- Physical L² inner product of two spinors, viewed over the reals. -/
def spinMassForm : LinearMap.BilinMap ℝ (FormDomain n spin) ℝ :=
  ∑ s : Fin (n + 1) → Fin (spin + 1),
    let g := ((LinearMap.proj s).comp (fermionDomain (n + 1) spin).subtype).restrictScalars ℝ
    (ContinuousLinearMap.toLinearMap₁₂ (innerSL ℝ)).compl₁₂ g g

lemma spinMassForm_self (u : FormDomain n spin) : spinMassForm u u = ∑ s, ‖u.val s‖ ^ 2 := by
  simp [spinMassForm, LinearMap.compl₁₂_apply, real_inner_self_eq_norm_sq]

private def kineticForm : LinearMap.BilinMap ℝ (FormDomain n spin) ℝ :=
  ∑ j : Fin (n + 1), ∑ s : Fin (n + 1) → Fin (spin + 1),
    let g := (formGradient j s).restrictScalars ℝ
    (ContinuousLinearMap.toLinearMap₁₂ (innerSL ℝ)).compl₁₂ g g

private def interactionForm (W : RingInteraction n spin) : LinearMap.BilinMap ℝ (FormDomain n spin) ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (W.form u v).re)
    (fun _ _ _ => by simp)
    (fun c u v => by
      change (W.form ((c : ℂ) • u) v).re = _
      rw [map_smulₛₗ, LinearMap.smul_apply]
      simp)
    (fun _ _ _ => by simp)
    (fun c u v => by change (W.form u ((c : ℂ) • v)).re = _; simp)

def formInclusion : FormDomain n spin →ₗ[ℝ] RingSpinor (n + 1) spin where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Polarize the physical density in L¹. On a diagonal its Sobolev representative is
recovered by the left inverse, as shown by `densityEmbedding_diagonal`. -/
private def potentialForm (v : RingDual) : LinearMap.BilinMap ℝ (FormDomain n spin) ℝ :=
  let i := formInclusion (n := n) (spin := spin)
  ((ContinuousLinearMap.toLinearMap₁₂ densityPairing).compl₁₂ i i).compr₂
    (v.toLinearMap.comp densityEmbedding.leftInverse)

/-- Real bilinear form whose diagonal is the variational excess above the ground energy. -/
def excessForm (W : RingInteraction n spin) (v : RingDual) : LinearMap.BilinMap ℝ (FormDomain n spin) ℝ :=
  kineticForm + interactionForm W + potentialForm v - ringGroundEnergy W v • spinMassForm

lemma excessForm_apply (W : RingInteraction n spin) (v : RingDual) (u : FormDomain n spin) :
    excessForm W v u u = spinorKinetic u.val u.prop.1 + (W.form u u).re +
      v (totalDensityRep u.val u.prop.1) - ringGroundEnergy W v * ∑ s, ‖u.val s‖ ^ 2 := by
  have hd := densityEmbedding.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr densityEmbedding_injective) (totalDensityRep u.val u.prop.1)
  rw [densityEmbedding_diagonal] at hd
  simp only [excessForm, kineticForm, spinMassForm, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq]
  change _ + _ + v (densityEmbedding.leftInverse (densityPairing u.val u.val)) - _ = _
  rw [hd]
  rfl

end DFT.Continuum.Torus.GroundState
