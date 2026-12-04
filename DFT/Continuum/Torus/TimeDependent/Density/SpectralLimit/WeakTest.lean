/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.WeakEquation
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.CutoffH2
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Graph-Sobolev time tests

## Main results

`SpectralWeakTest.of_graph_H1` admits the absolutely continuous representatives
of all graph-valued H¹ curves. `SpectralWeakTest.cutoff_converges` gives strong
H² and sector convergence of their projected values at almost every time.
Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter MeasureTheory Topology
open scoped lp

variable {N D : ℕ} {fermionic : Bool} {Vee : Fn D}
local notation3 "S" => ↥(exchangeSector N D fermionic)

private theorem interval_of_two {X : Type*} [NormedAddCommGroup X] {t : ℝ} {f : ℝ → X}
    (ht : 0 ≤ t) (hf : MemLp f 2 (volume.restrict (Icc 0 t))) : IntervalIntegrable f volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 (hf.integrable (by norm_num))

/-- The physical graph embeds into the product of two sector spaces. A graph-valued
H¹ test has an L² velocity there and a representative equal to its Bochner primitive. -/
theorem SpectralWeakTest.of_graph_H1 {t : ℝ} (ht : 0 ≤ t) (g w : ℝ → S × S)
    (hg : MemLp g 2 (volume.restrict (Icc 0 t))) (hw : MemLp w 2 (volume.restrict (Icc 0 t)))
    (hp : ∀ r ∈ Icc 0 t, g r = g 0 + ∫ s in (0 : ℝ)..r, w s)
    (hA : ∀ᵐ r ∂volume.restrict (Ioc 0 t), MemHsN 2 (g r).1.val ∧
      hamAct Vee 0 (g r).1.val = (g r).2.val) :
    SpectralWeakTest Vee t (fun r => (g r).1) (fun r => (w r).1) (fun r => (g r).2) := by
  have hwi : IntervalIntegrable w volume 0 t := interval_of_two ht hw
  refine ⟨interval_of_two ht hg.fst,
    interval_of_two ht hw.fst,
    interval_of_two ht hg.snd, ?_, hA⟩
  intro r hr
  have hi := (ContinuousLinearMap.fst ℝ S S).intervalIntegral_comp_comm
    (hwi.mono_set (c := 0) (d := r) (by
      rw [uIcc_of_le hr.1, uIcc_of_le ht]
      exact Icc_subset_Icc le_rfl hr.2))
  exact (congrArg Prod.fst (hp r hr)).trans (congrArg ((g 0).1 + ·) hi.symm)

variable [NeZero N] {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic))
variable (E : ι → ℝ) (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

include he in
/-- Along any cofinal sequence, the projections of a weak test converge strongly in
the physical H² norm and hence in the sector at almost every time. -/
theorem SpectralWeakTest.cutoff_converges (hv : VeeAssumption Vee) {t : ℝ} {y v A : ℝ → S}
    (h : SpectralWeakTest Vee t y v A) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      Tendsto (fun n => normHsSqN 2 (⇑(b.energyProjection E hf (L n) (y s)).val - ⇑(y s).val))
        atTop (𝓝 0) ∧ Tendsto (fun n => b.energyProjection E hf (L n) (y s)) atTop (𝓝 (y s)) := by
  filter_upwards [h.graph] with s hs
  have hd := (spectralCutoff_tendsto_H2 b E hf he hv (y s) hs.1).comp hL
  refine ⟨hd, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have hl : Tendsto (fun n => ‖b.energyProjection E hf (L n) (y s) - y s‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hd
    let z := b.energyProjection E hf (L n) (y s) - y s
    have hn : ‖z‖ ^ 2 = normL2SqN z.val := by
      change ‖z.val‖ ^ 2 = _
      simpa only [normL2SqN, Real.rpow_two, ENNReal.toReal_ofNat] using
        (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z.val)
    refine hn.le.trans ?_
    have hp := (spectralCutoff_graph b E hf he hv (L n)).1 (y s)
    exact ne_normL2SqN_le_H2 (ne_memHsN_sub hp hs.1)
  simpa using hl.sqrt

end DFT.Continuum.Torus.TimeDependent.Density
