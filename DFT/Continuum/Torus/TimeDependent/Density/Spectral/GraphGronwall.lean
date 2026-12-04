/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.GraphCommutatorRate
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.GalerkinBounds
import ForMathlib.Analysis.ODE.PositiveLogGronwall

/-!
# Lemma 3.7, graph propagation from the integrated potential

## Main results

* `spectral_graph_gronwall` bounds actual cutoff solutions using only their normalized
  initial data, projected equation and integrated H² potential estimate.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set MeasureTheory ForMathlib
open scoped lp InnerProductSpace

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hv : VeeAssumption Vee)
variable {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

private theorem sqrt_interval {u : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hp : ∀ s, 0 ≤ u s)
    (hi : IntervalIntegrable u volume 0 t) :
    IntervalIntegrable (fun s => √(u s)) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, √(u s)) ≤ t + ∫ s in (0 : ℝ)..t, u s := by
  have hb (s : ℝ) : √(u s) ≤ 1 + u s := by nlinarith [sq_nonneg (√(u s) - 1), Real.sq_sqrt (hp s)]
  have hm := (intervalIntegrable_const (μ := volume) (a := 0) (b := t) (c := (1 : ℝ))).add hi
  have hs := hm.mono_fun'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable_restrict_uIoc)
    (Filter.Eventually.of_forall fun s => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hb s)
  refine ⟨hs, ?_⟩
  have h := intervalIntegral.integral_mono_on ht hs hm (fun s _ => hb s)
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const] at h
  simpa using h

set_option maxHeartbeats 800000 in -- Compare the projected graph on a dependent cutoff range.
include he hv in
/-- Integration of TeX 920–926 on the original unshifted graph. The conclusion
holds for each normalized spectral trajectory having the indicated nonlinear
velocity, given only the integrated potential bound. -/
theorem spectral_graph_gronwall (hD : D ≤ 3)
    (hlower : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee 0 u)
    (x₀ : exchangeSector N D fermionic) (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c) :
    ∃ C ≥ (0 : ℝ), ∀ L (_hp : 1/2 < ‖b.energyProjection E hf L x₀‖) (τ : ℝ), τ ∈ Ioc 0 T →
      let p : (b.energyProjection E hf L).range := ⟨b.energyProjection E hf L x₀, x₀, rfl⟩
      ∀ ψ : ℝ → (b.energyProjection E hf L).range,
      let W := fun t => nxU Vee ρ ρ' ρ'' T t (ψ t).val.val
      let G := fun t => normL2SqN (hamAct Vee 0 (ψ t).val.val)
      ψ 0 = (‖p‖⁻¹ : ℝ) • p →
      (∀ t ∈ Icc 0 τ, ‖ψ t‖ = 1 ∧ HasDerivWithinAt ψ
        (spectralLin b E hf L Vee (W t) (ψ t)) (Icc 0 τ) t) →
      IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ →
      ∀ t ∈ Icc 0 τ, G t ≤ G 0 * Real.exp (C * ∫ s in (0 : ℝ)..t, √(normHsSq 2 (W s))) ∧
        normHsSqN 2 (ψ t).val.val ≤ C * normL2SqN (hamAct Vee 0 x₀.val) *
          Real.exp (C * (τ + ∫ s in (0 : ℝ)..τ, normHsSq 2 (W s))) := by
  obtain ⟨C,hC,hr⟩ := spectral_graph_commutator_rate b E hf he hv hD hlower
  obtain ⟨K,hK,hk⟩ := spectralGraph_h2_le (N := N) hv 0
  refine ⟨C+8*K, by positivity, ?_⟩
  intro L hp τ hτ
  dsimp only
  intro ψ h0 hn hi t ht
  let H := hamAct (N := N) Vee 0
  let G := fun s => normL2SqN (H (ψ s).val.val)
  let W := fun s => nxU Vee ρ ρ' ρ'' T s (ψ s).val.val
  let u := fun s => normHsSq 2 (W s)
  let d := fun s => 2 * (innerN (H (ψ s).val.val)
    (H (potAct (W s) (ψ s).val.val) - potAct (W s) (H (ψ s).val.val))).im
  have hw := data.spectralPotential_props b E hf he hD hv L
  have sub : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc le_rfl ht.2
  have hG s (hs : s ∈ Icc 0 t) := hr L ψ (Icc 0 τ) s (W s) (hw.1 s _) (hw.2.1 s _) (hn s (sub hs)).2
  have hle (s : ℝ) (hs : s ∈ Icc 0 t) : 1 ≤ G s := by
    have hτs := (spectralCutoff_graph b E hf he hv L).1
    obtain ⟨v,hv'⟩ := (ψ s).property
    have hx : MemHsN 2 (ψ s).val.val := hv' ▸ hτs v
    have h := spectral_graph_floor hv hx hlower
    have hn2 : ‖(ψ s).val.val‖ ^ 2 = normL2SqN (ψ s).val.val := by
      simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (ψ s).val.val
    change ‖ψ s‖^2 = _ at hn2
    rw [(hn s (sub hs)).1, one_pow] at hn2
    exact hn2.trans_le h
  have hu (s : ℝ) : 0 ≤ u s := nx_normHsSq_nonneg _ _
  have hui : IntervalIntegrable u volume 0 t := hi.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hτ.1.le]; exact sub)
  have hsi := sqrt_interval ht.1 hu hui
  have hcs : C ≤ C + 8*K := by linarith
  have h := positive_integral_gronwall (G := G) (g := d) (a := fun s => (C+8*K)*√(u s)) ht.1
    (fun s hs => by linarith [hle s hs])
    (fun s hs => (hG s hs).1.mono sub)
    (fun s hs => ((le_abs_self _).trans (hG s hs).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg _))
        (ne_normL2SqN_nonneg _))) (hsi.1.const_mul _)
  rw [intervalIntegral.integral_const_mul] at h
  refine ⟨h, ?_⟩
  have hI := intervalIntegral.integral_mono_interval (le_refl 0) ht.1 ht.2
    (Filter.Eventually.of_forall hu) hi
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (hsi.2.trans (add_le_add ht.2 hI)) (by positivity : 0 ≤ C+8*K))
  let p : (b.energyProjection E hf L).range := ⟨b.energyProjection E hf L x₀,x₀,rfl⟩
  have h0G := spectralGraph_initial_le b E hf L he hv 0 x₀ data.mem_H2 hp
  change normL2SqN (hamK Vee 0 (((‖p‖⁻¹ : ℝ) • p).val.val)) ≤ _ at h0G
  rw [← h0] at h0G
  simp only [hamK, Complex.ofReal_zero, zero_smul, add_zero] at h0G
  have hx : MemHsN 2 (ψ t).val.val := by
    obtain ⟨v,hv'⟩ := (ψ t).property
    rw [← hv']; exact (spectralCutoff_graph b E hf he hv L).1 v
  have hcomp := hk _ hx
  simp only [hamK, Complex.ofReal_zero, zero_smul, add_zero] at hcomp
  have hg := spectral_graph_floor hv hx hlower
  have hX : normHsSqN 2 (ψ t).val.val ≤ (2*K)*G t := by
    dsimp only [G,H]; nlinarith [mul_le_mul_of_nonneg_left hg hK]
  calc
    _ ≤ (2*K)*(G 0 * Real.exp ((C+8*K) * ∫ s in (0 : ℝ)..t, √(u s))) :=
      hX.trans (mul_le_mul_of_nonneg_left h (by positivity))
    _ ≤ (2*K) * (4*normL2SqN (H x₀.val) * Real.exp ((C+8*K)*(τ+∫ s in (0 : ℝ)..τ,u s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h0G hexp (Real.exp_pos _).le
        (mul_nonneg (by norm_num) (ne_normL2SqN_nonneg _))) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, show 2*K*(4*normL2SqN (H x₀.val)) = 8*K*normL2SqN (H x₀.val) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith : 8*K ≤ C+8*K) (ne_normL2SqN_nonneg _)) (Real.exp_pos _).le

set_option maxHeartbeats 800000 in -- Compare the projected graph on a dependent cutoff range.
include he hv in
/-- The graph estimate is uniform along the very trajectories selected in
Lemma 3.7. Only their potential bound (3.9) enters the Grönwall step. -/
theorem paper_lemma_3_7_graph (hD : D ≤ 3)
    (hlower : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee 0 u)
    (x₀ : exchangeSector N D fermionic) (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c) :
    ∃ τ ∈ Ioc 0 T, ∃ B ≥ (0 : ℝ), ∀ L > (0 : ℝ), 1/2 < ‖b.energyProjection E hf L x₀‖ →
      let p : (b.energyProjection E hf L).range := ⟨b.energyProjection E hf L x₀,x₀,rfl⟩
      ∃ ψ : ℝ → (b.energyProjection E hf L).range,
        let W := fun t => nxU Vee ρ ρ' ρ'' T t (ψ t).val.val
        ψ 0 = (‖p‖⁻¹ : ℝ) • p ∧
          (∀ t ∈ Icc 0 T, ‖ψ t‖ = 1 ∧ HasDerivWithinAt ψ
            (spectralLin b E hf L Vee (W t) (ψ t)) (Icc 0 T) t) ∧
          ∀ t ∈ Icc 0 τ, normHsSqN 2 (ψ t).val.val ≤ B := by
  obtain ⟨τ,hτ,B,hB,hψ⟩ := paper_lemma_3_7 b E hf he hD hv x₀ data
  obtain ⟨C,hC,hgraph⟩ := spectral_graph_gronwall b E hf he hv hD hlower x₀ data
  let A := C * normL2SqN (hamAct Vee 0 x₀.val)
  have ha : 0 ≤ A := mul_nonneg hC (ne_normL2SqN_nonneg _)
  refine ⟨τ,hτ,A * Real.exp (C*(τ+B)), by positivity, ?_⟩
  intro L hL hp
  obtain ⟨ψ,h₀,hn,-,-,-,-,hi,hb⟩ := hψ L hL hp
  have hs : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have hg := hgraph L hp τ hτ ψ h₀ (fun t ht => ⟨(hn t (hs ht)).1,(hn t (hs ht)).2.mono hs⟩) hi
  refine ⟨ψ,h₀,hn,fun t ht => (hg t ht).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add (le_refl τ) hb) hC)) ha

end DFT.Continuum.Torus.TimeDependent.Density
