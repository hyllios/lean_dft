/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.GalerkinExistence
import DFT.Continuum.Torus.TimeDependent.Density.Position.Main

/-!
# Integrability on each actual spin Galerkin trajectory

## Main results

* `spin_cutoff_time_regular` gives strong H² continuity for the actual current
  divergence and potential. Statement pending approval.
-/

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus

open Set Filter Topology MeasureTheory
open scoped ComplexConjugate

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- Squared spatial Sobolev norm is integrable on a compact time interval of strong continuity. -/
theorem _root_.DFT.Continuum.Torus.TDDFT.ContHs.integrable_sq {s : ℕ} {T : ℝ} (hT : 0 ≤ T) {f : ℝ → Fn D} (h : ContHs s f T) :
    IntervalIntegrable (fun t => normHsSq s (f t)) volume 0 T := by
  have hc q : ContinuousOn (fun t => f t q) (Icc 0 T) := fun t ht =>
    tendsto_coeff (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (h.1 u hu).sub (h.1 t ht)) (h.2 t ht) q
  obtain ⟨B,hB⟩ := h.bdd
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  apply IntegrableOn.of_bound (isCompact_Icc.measure_lt_top) _ B
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (nx_normHsSq_nonneg s _)] using (hB t ht).2
  · exact AEStronglyMeasurable.tsum fun q =>
      (continuousOn_const.mul ((hc q).norm.pow 2)).aestronglyMeasurable measurableSet_Icc

private theorem orbital_time {S : Finset (Fin N → Mom D)} {T : ℝ}
    {ψ : ℝ → NxE S} (hc : ContinuousOn ψ (Icc 0 T)) :
    ContH12 (fun t => nxExt S (ψ t)) T ∧ ContHs 2 (fun t => divCurrent (nxExt S (ψ t))) T := by
  classical
  let X t := nxExt S (ψ t)
  have hm t : NxSupp S (X t) := nx_supp_ext _
  have hmode p : ContinuousOn (fun t => X t p) (Icc 0 T) := by
    by_cases hp : p ∈ S
    · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : S => ℂ) ⟨p,hp⟩).continuous.comp_continuousOn hc).congr
        fun u _ => nxExt_apply_mem (ψ u) ⟨p,hp⟩
    · simpa only [X,nxExt,dif_neg hp] using (continuousOn_const (c := (0:ℂ)) (s := Icc 0 T))
  have hj m : ContinuousOn (fun t => divCurrent (X t) m) (Icc 0 T) := by
    let F p t := ((kDot m (p 0) + kDot m (p 0 + m) : ℝ) : ℂ) *
      (conj (X t p) * X t (Function.update p 0 (p 0 + m)))
    have hf p : ContinuousOn (F p) (Icc 0 T) :=
      continuousOn_const.mul ((Complex.continuous_conj.comp_continuousOn (hmode p)).mul (hmode _))
    refine ((continuousOn_const (c := Complex.I * (N : ℂ))).mul (continuousOn_finsetSum S (fun p _ => hf p))).congr (fun t ht => ?_)
    rw [nx_divCurrent_eq ((hm t).memHsN 2)]
    congr 1
    exact tsum_eq_sum fun p hp => by simp [(hm t) p hp]
  refine ⟨⟨fun t _ => (hm t).memH12,fun t ht => ?_⟩,⟨fun t _ => nx_divCurrent_memHs (hm t) 2,fun t ht => ?_⟩⟩
  · have h := ((tendsto_iff_norm_sub_tendsto_zero.mp (hc t ht)).pow 2).const_mul
      (∑ p ∈ S, (1 + kSq (totalMom p)^2)*(1 + kSqN p))
    refine squeeze_zero (fun u => normH12Sq_nonneg' ((hm u).memH12.sub (hm t).memH12)) (fun u => ?_) (by simpa using h)
    rw [← nxExt_sub]
    exact (nx_normH12Sq_le_L2 (nx_supp_ext _)).trans_eq (by rw [← nx_norm_sq])
  · let A := nxMS S
    let F q u := (1 + kSq q^2) * ‖divCurrent (X u) q - divCurrent (X t) q‖^2
    have he u : normHsSq 2 (divCurrent (X u) - divCurrent (X t)) = ∑ q ∈ A, F q u := by
      apply tsum_eq_sum
      intro q hq
      simp only [Pi.sub_apply,nx_divCurrent_supp (hm u) q hq,nx_divCurrent_supp (hm t) q hq,
        sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    have hF (q : Mom D) : ContinuousOn (F q) (Icc 0 T) :=
      continuousOn_const.mul (((hj q).sub continuousOn_const).norm.pow 2)
    have h := (continuousOn_finsetSum A (fun q _ => hF q)).continuousWithinAt ht
    rw [show (fun u => normHsSq 2 (divCurrent (nxExt S (ψ u)) - divCurrent (nxExt S (ψ t)))) =
      (fun u => ∑ q ∈ A, F q u) from funext he]
    simpa [F] using h.tendsto

/-- The fixed cutoff gives both strong time statements before the uniform estimates or extraction. -/
theorem spin_cutoff_time_regular {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T τ c : ℝ} (d : SpinFieldData ρ ρ' ρ'' T c) (hτ : τ ∈ Ioc 0 T)
    (S : Finset (Fin N → Mom D)) (ψ : ℝ → SpinCutoffSpace (Fin N → σ) S)
    (hc : ContinuousOn ψ (Icc 0 τ)) :
    ContHs 2 (fun t => ∑ i, divCurrent (spinCutoffExt S (ψ t) i)) τ ∧
      ContHs 2 (fun t => spinCutoffField v ρ ρ' ρ'' T S t (ψ t)) τ := by
  have ha i := orbital_time ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N → σ => NxE S) i).continuous.comp_continuousOn hc)
  have hj := ContHs.finite_sum _ (fun i => (ha i).2)
  have hn : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have he := spin_field_continuous hD hv d.lower_pos d.trajectory d.positive hτ
    (fun t => spinCutoffExt S (ψ t)) (fun i => (ha i).1)
    (fun t ht => (spinEllipticField_spec hD hv d _ (fun i => (nx_supp_ext _).memH12) (hn ht)).2)
  have hρ : ContHs 2 ρ' τ := ⟨fun t ht => d.trajectory.2.2.1.1 t (hn ht),fun t ht =>
    (d.trajectory.2.2.1.2 t (hn ht)).mono_left (nhdsWithin_mono t hn)⟩
  refine ⟨hj,((he.sub hj).sub hρ).congr_Icc ?_⟩
  intro t ht
  simp only [spinCutoffField,nx_clamp_of_mem (hn ht)]
  rfl

end DFT.Continuum.Torus.TimeDependent.Density
