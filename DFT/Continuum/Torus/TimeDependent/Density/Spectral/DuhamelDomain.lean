/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Dynamics

/-!
# H² continuity of the Duhamel integral

## Main results

The time convolution with the unitary group is continuous in H² up to both endpoints
when both components of the forcing graph are Bochner integrable.
The statement is (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set MeasureTheory Filter

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

local notation3 "S" => ↥(exchangeSector N D fermionic)

include he in
/-- For L¹ forcing in the Hamiltonian graph, its spectral Duhamel convolution is continuous
in H² on the closed time interval, with Hamiltonian image given by convolving the image. -/
theorem spectral_duhamel_contHs (hv : VeeAssumption Vee) {T : ℝ} (hT : 0 ≤ T)
    (F H : ℝ → S) (hF : IntervalIntegrable F volume 0 T) (hH : IntervalIntegrable H volume 0 T)
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 T), MemHsN 2 (F s).val ∧
      hamAct Vee 0 (F s).val = (H s).val) :
    ContHsN 2 (fun t => (∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (F s)).val) T ∧
      ∀ t ∈ Icc 0 T, hamAct Vee 0 (∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (F s)).val =
        (∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (H s)).val := by
  let back (A : ℝ → S) (s : ℝ) := b.spectralEvolution E (-s) (A s)
  let primitive (A : ℝ → S) (t : ℝ) := ∫ s in (0 : ℝ)..t, back A s
  let conv (A : ℝ → S) (t : ℝ) := ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (A s)
  have hback (A : ℝ → S) (hA : IntervalIntegrable A volume 0 T) :
      IntervalIntegrable (back A) volume 0 T := by
    have hm : AEStronglyMeasurable A (volume.restrict (uIoc 0 T)) := hA.def'.aestronglyMeasurable
    have hn : AEStronglyMeasurable (fun s : ℝ => -s) (volume.restrict (uIoc 0 T)) :=
      continuous_neg.aestronglyMeasurable
    have hp := (b.continuous_spectralEvolution E).comp_aestronglyMeasurable (hn.prodMk hm)
    apply hA.mono_fun hp
    exact Eventually.of_forall fun s => ((b.spectralEvolution E (-s)).norm_map _).le
  have hfactor (A : ℝ → S) (t : ℝ) : conv A t = b.spectralEvolution E t (primitive A t) := by
    simp only [conv, primitive, back, sub_eq_add_neg, b.spectralEvolution_add]
    exact (b.spectralEvolution E t).toLinearIsometry.intervalIntegral_comp_comm _
  have hcont (A : ℝ → S) (hA : IntervalIntegrable A volume 0 T) :
      ContinuousOn (conv A) (Icc 0 T) := by
    have hp : ContinuousOn (primitive A) (Icc 0 T) := by
      simpa only [uIcc_of_le hT] using
        intervalIntegral.continuousOn_primitive_interval' (hback A hA) left_mem_uIcc
    have hpair : ContinuousOn (fun t => (t, primitive A t)) (Icc 0 T) :=
      continuousOn_id.prodMk hp
    have hu := (b.continuous_spectralEvolution E).comp_continuousOn hpair
    exact hu.congr fun t _ => hfactor A t
  have graph (t : ℝ) (ht : t ∈ Icc 0 T) :
      MemHsN 2 (conv F t).val ∧ hamAct Vee 0 (conv F t).val = (conv H t).val := by
    have hs : Ioc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
    have hsub (A : ℝ → S) (hA : IntervalIntegrable A volume 0 T) :
        IntegrableOn (back A) (Ioc 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 (hback A hA)).mono_set hs
    have hb := spectral_hamiltonian_integral b E he hv (hsub F hF) (hsub H hH) (by
      filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) h] with s hs'
      exact spectralEvolution_graph b E he hv (-s) _ _ hs'.1 hs'.2)
    rw [hfactor, hfactor]
    apply spectralEvolution_graph b E he hv
    · simpa only [primitive, intervalIntegral.integral_of_le ht.1] using hb.1
    · simpa only [primitive, intervalIntegral.integral_of_le ht.1] using hb.2
  exact ⟨spectral_graph_contHs hv (hcont F hF) (hcont H hH) graph, fun t ht => (graph t ht).2⟩

end DFT.Continuum.Torus.TimeDependent.Density
