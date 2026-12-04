/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.WeakEquation
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Dynamics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Duhamel representation from the weak equation

## Main results

`spectral_mild_of_weak_equation` tests with backward free orbits through the
physical Hamiltonian eigenbasis. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set MeasureTheory
open scoped InnerProductSpace

variable {N D : ℕ} {fermionic : Bool}
local notation3 "S" => ↥(exchangeSector N D fermionic)

variable [NeZero N] {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic))
variable (E : ι → ℝ) {Vee : Fn D}
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

private theorem retarded_integrable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : ℝ → X → X) (hc : Continuous (fun p : ℝ × X => U p.1 p.2)) (F : ℝ → X)
    {τ t : ℝ} (hF : ContinuousOn F (Icc 0 τ)) (ht : t ∈ Icc 0 τ) :
    IntervalIntegrable (fun s => U (t - s) (F s)) volume 0 t := by
  have hp : ContinuousOn (fun s : ℝ => (t-s, F s)) (Icc 0 t) :=
    (continuous_const.sub continuous_id).continuousOn.prodMk (hF.mono (Icc_subset_Icc le_rfl ht.2))
  exact (hc.comp_continuousOn hp).intervalIntegrable_of_Icc ht.1

set_option maxHeartbeats 850000 in -- Match the Hamiltonian graph with the nested sector and basis.
include he in
/-- Testing with backward homogeneous solutions gives the retarded Duhamel identity
from the weak equation, before proving strong time regularity of the limiting state. -/
theorem spectral_mild_of_weak_equation (hv : VeeAssumption Vee) {τ : ℝ}
    (x₀ : S) (x F : ℝ → S) (hF : ContinuousOn F (Icc 0 τ))
    (hw : SpectralWeakEquation Vee τ x₀ x F) (t : ℝ) (ht : t ∈ Icc 0 τ) :
    x t = b.spectralEvolution E t x₀ -
      I • ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (F s) := by
  apply b.repr.injective
  apply lp.ext
  funext i
  simp only [b.repr_apply_apply, inner_sub_right, inner_smul_right]
  let u := b i
  let a := (E i : ℂ) • u
  let y (s : ℝ) := b.spectralEvolution E (s - t) u
  let A (s : ℝ) := b.spectralEvolution E (s - t) a
  let v (s : ℝ) := -I • A s
  have hgraph : hamAct Vee 0 u.val = ⇑a.val := (he i).2
  have hyc : Continuous y := (b.continuous_spectralEvolution_apply E u).comp
    (continuous_id.sub continuous_const)
  have hAc : Continuous A := (b.continuous_spectralEvolution_apply E a).comp
    (continuous_id.sub continuous_const)
  have hvc : Continuous v := hAc.const_smul (-I)
  have hd (s : ℝ) : HasDerivAt y (v s) s :=
    (spectralEvolution_hasDerivAt b E he hv (s - t) u a (he i).1 hgraph).comp_sub_const s t
  have hy : SpectralWeakTest Vee t y v A := by
    refine ⟨hyc.intervalIntegrable .., hvc.intervalIntegrable .., hAc.intervalIntegrable ..,
      fun s _ => ?_, Filter.Eventually.of_forall fun s => ?_⟩
    · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r (_ : r ∈ uIcc 0 s) => hd r) (hvc.intervalIntegrable ..)
      rw [h]
      abel
    · exact spectralEvolution_graph b E he hv (s - t) u a (he i).1 hgraph
  have heq := hw t ht y v A hy
  have hmove (s : ℝ) (z : S) : inner ℂ (y s) z =
      inner ℂ u (b.spectralEvolution E (t - s) z) := by
    rw [← (b.spectralEvolution E (t - s)).inner_map_map (y s) z]
    simp only [y, ← b.spectralEvolution_add, sub_add_sub_cancel, sub_self,
      b.spectralEvolution_zero]
  have heval (s : ℝ) : inner ℂ (v s) (x s) -
        I * (inner ℂ (A s) (x s) + inner ℂ (y s) (F s)) =
        -I * inner ℂ u (b.spectralEvolution E (t - s) (F s)) := by
    rw [hmove]
    simp only [v, inner_smul_left, map_neg, Complex.conj_I, neg_neg]
    ring
  simp only [heval, intervalIntegral.integral_const_mul] at heq
  simp only [hmove, sub_self, sub_zero, b.spectralEvolution_zero] at heq
  let K (s : ℝ) := b.spectralEvolution E (t - s) (F s)
  have hK : IntervalIntegrable K volume 0 t :=
    retarded_integrable (fun r w => b.spectralEvolution E r w) (b.continuous_spectralEvolution E)
      F hF ht
  have hi := (innerSL ℂ u).intervalIntegral_comp_comm hK
  change (∫ s in (0 : ℝ)..t, inner ℂ u (K s)) = inner ℂ u (∫ s in (0 : ℝ)..t, K s) at hi
  change inner ℂ u (x t) - inner ℂ u (b.spectralEvolution E t x₀) =
    -I * (∫ s in (0 : ℝ)..t, inner ℂ u (K s)) at heq
  rw [hi] at heq
  linear_combination heq

end DFT.Continuum.Torus.TimeDependent.Density
