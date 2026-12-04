/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.Compactness
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Multiplication

/-!
# The regularized differential equation in the exchange sector

## Main results

Each projected trajectory solves the full-sector ODE with projected one-body forcing.
Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter Topology MeasureTheory
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

local notation3 "S" => ↥(exchangeSector N D fermionic)

omit [NeZero N] in
/-- On the exchange sector the coefficient projection is the spectral projection. -/
theorem spectralProject_apply_sector (L : ℝ) (y : S) :
    (spectralProject b E hf L y.val).val = b.energyProjection E hf L y := by
  have hm : Memℓp (⇑y.val) 2 := y.val.property
  simp only [spectralProject, dite_eq_left hm]
  exact congrArg (b.energyProjection E hf L)
    ((exchangeSector N D fermionic).toSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self y)

/-- The energy projection fixes vectors in its range. -/
theorem energyProjection_apply_range (L : ℝ) (y : (b.energyProjection E hf L).range) :
    b.energyProjection E hf L y.val = y.val := by
  obtain ⟨v, hv⟩ := y.prop
  rw [← hv]
  exact LinearMap.congr_fun ((spectralCutoff_projection b E hf).1 L).1.isIdempotentElem v

set_option maxHeartbeats 1200000 in -- Work through both nested Hilbert subtypes.
include he in
/-- The projected nonlinear ODE in the ambient Hilbert space, with its continuous right side. -/
theorem spectral_approximate_ode (hD : D ≤ 3) (hv : VeeAssumption Vee)
    {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ} {x₀ : S} (data : DensityData N fermionic
      x₀.val ρ ρ' ρ'' T c) (hτ : τ ∈ Ioc 0 T) {L : ℕ → ℝ}
    {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x) (n : ℕ) :
    let F := fun t => sectorPotentialAction
      (nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val) (ψ n t).val
    let P := b.energyProjection E hf (L n)
    let H := fun t => (spectralGraphOperator b E hf (L n) he hv 0 (ψ n t)).val
    ContinuousOn (fun t => P (F t)) (Icc 0 τ) ∧ ContinuousOn H (Icc 0 τ) ∧
      (∀ t, hamAct Vee 0 (ψ n t).val.val = ⇑(H t).val) ∧
      ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun s => (ψ n s).val)
        (-I • (H t + P (F t))) (Icc 0 τ) t := by
  classical
  let P := b.energyProjection E hf (L n)
  let W (t : ℝ) := nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val
  let F (t : ℝ) := sectorPotentialAction (W t) (ψ n t).val
  let A := spectralGraphOperator b E hf (L n) he hv 0
  let H (t : ℝ) := (A (ψ n t)).val
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have hc : ContinuousOn (ψ n) (Icc 0 τ) := fun t ht =>
    ((d.ode n t (hsub ht)).mono hsub).continuousWithinAt
  obtain ⟨hw, _, hlip, _, htime⟩ := data.spectralPotential_props b E hf he hD hv (L n)
  obtain ⟨K, _, hk⟩ := hlip 1
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 τ) :
      Tendsto (fun s => ‖ψ n s - ψ n t‖ ^ 2) (𝓝[Icc 0 τ] t) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hc t ht)).pow 2
  have hW (t : ℝ) (ht : t ∈ Icc 0 τ) :
      Tendsto (fun s => normL2Sq (W s - W t)) (𝓝[Icc 0 τ] t) (𝓝 0) := by
    have h := ((hdiff t ht).const_mul (2*K)).add
      (((htime (ψ n t) t).mono_left nhdsWithin_le_nhds).const_mul 2)
    simp only [mul_zero, add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => tsum_nonneg fun _ => sq_nonneg _) ?_ h
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hb := hk s (ψ n s) (ψ n t) (d.unit n s (hsub hs)).le (d.unit n t (hsub ht)).le
    have hh := nx_normL2Sq_sub_le
      (qb_memL2_sub (hw s (ψ n s)).memL2 (hw s (ψ n t)).memL2)
      (qb_memL2_sub (hw s (ψ n t)).memL2 (hw t (ψ n t)).memL2)
    exact hh.trans (by linarith)
  obtain ⟨J, _, hj⟩ := spectral_current_control b E hf (L n) he hD hv
  have hFc : ContinuousOn F (Icc 0 τ) := by
    intro t ht
    refine spectral_potAct_tendsto hD W (fun s => (ψ n s).val) (W t) (ψ n t).val (B := B)
      (hw t (ψ n t)).memL2 (d.approx_h2 n t ht).1
      (nx_H11_le_H12 (d.approx_h12 n t ht).1).1 ?_ (hW t ht) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨(hw s (ψ n s)).memL2, (d.approx_h2 n s hs).1,
        (nx_H11_le_H12 (d.approx_h12 n s hs).1).1, (d.approx_h2 n s hs).2⟩
    · have h := (hdiff t ht).const_mul (2*J)
      rw [mul_zero] at h
      refine squeeze_zero (fun _ => normH11Sq_nonneg' _) (fun s => ?_) h
      obtain ⟨_, hm, hb, _⟩ := hj (ψ n s - ψ n t)
      exact (nx_H11_le_H12 hm).2.trans (by linarith)
  have hPF : ContinuousOn (fun t => P (F t)) (Icc 0 τ) := P.continuous.comp_continuousOn hFc
  have hH (t : ℝ) : ⇑(H t).val = hamAct Vee 0 (ψ n t).val.val := by
    simpa [H, A, hamK] using spectralGraphOperator_apply b E hf (L n) he hv 0 (ψ n t)
  have hcH : ContinuousOn H (Icc 0 τ) :=
    (P.range.subtypeL.continuous.comp A.continuous).comp_continuousOn hc
  refine ⟨hPF, hcH, fun t => (hH t).symm, fun t ht => ?_⟩
  have hsum : hamAct Vee (W t) (ψ n t).val.val = ((H t + F t).val : Wf N D) := by
    rw [rg_hamAct_eq _ _ 0]
    change hamK Vee 0 _ - _ + _ = ⇑(H t).val + ⇑(F t).val
    rw [hH t, show ⇑(F t).val = potAct (W t) (ψ n t).val.val from
      sectorPotentialAction_apply hD _ _ (hw t (ψ n t)).memL2 (d.approx_h2 n t ht).1]
    simp [hamK]
  have hfield : (spectralLin b E hf (L n) Vee (W t) (ψ n t)).val = -I • (H t + P (F t)) := by
    change -I • (spectralProject b E hf (L n) _).val = _
    rw [hsum, spectralProject_apply_sector, map_add, energyProjection_apply_range b E hf (L n) (A (ψ n t))]
  rw [← hfield]
  exact ((P.range.subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    ((d.ode n t (hsub ht)).mono hsub))

end DFT.Continuum.Torus.TimeDependent.Density
