/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Duhamel

/-!
# Continuous strong derivative in the Duhamel formula

## Main results

The Hamiltonian maps H²-continuous curves to Hilbert-continuous curves. On these curves
the mild formula is equivalent to the strong equation with a continuous L² derivative.
All declarations are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set MeasureTheory Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}

local notation3 "S" => ↥(exchangeSector N D fermionic)

/-- Applying the unshifted Hamiltonian to an H²-continuous curve gives a continuous L² curve. -/
theorem spectral_hamiltonian_continuousOn (hv : VeeAssumption Vee) {T : ℝ} {ψ H : ℝ → S}
    (hψ : ContHsN 2 (fun t => (ψ t).val) T)
    (hH : ∀ t ∈ Icc 0 T, hamAct Vee 0 (ψ t).val = (H t).val) :
    ContinuousOn H (Icc 0 T) := by
  obtain ⟨C, _, hb⟩ := ne_ham0_bound (N := N) hv
  have hn (z : S) : normL2SqN z.val = ‖z‖ ^ 2 := by
    simpa [normL2SqN] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z.val).symm
  intro t ht
  have hlim := (hψ.2 t ht).const_mul C
  simp only [mul_zero] at hlim
  have hh : Tendsto (fun r => ‖H r - H t‖ ^ 2) (𝓝[Icc 0 T] t) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h := (hb _ (ne_memHsN_sub (hψ.1 r hr) (hψ.1 t ht))).2
    rw [ne_ham0_sub hv (hψ.1 r hr) (hψ.1 t ht), hH r hr, hH t ht] at h
    rw [← hn (H r - H t)]
    exact h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt

variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

include he in
/-- The spectral mild equation for an H²-continuous curve is equivalent to the strong
Schrödinger equation with a continuous within-interval L² derivative. -/
theorem spectral_strong_duhamel_iff (hv : VeeAssumption Vee) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : S) (ψ H F : ℝ → S) (hF : ContinuousOn F (Icc 0 T))
    (hψ : ContHsN 2 (fun t => (ψ t).val) T)
    (hH : ∀ t ∈ Icc 0 T, hamAct Vee 0 (ψ t).val = (H t).val) :
    (ψ 0 = x₀ ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (-I • (H t + F t)) (Icc 0 T) t) ∧
      ContinuousOn (fun t => -I • (H t + F t)) (Icc 0 T)) ↔
      ∀ t ∈ Icc 0 T, ψ t = b.spectralEvolution E t x₀ -
        I • ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t-s) (F s) := by
  have hbase := spectral_duhamel_iff b E he hv hT x₀ ψ H F hF
    (fun t ht => ⟨hψ.1 t ht, hH t ht⟩)
  constructor
  · rintro ⟨h0, hd, _⟩
    exact hbase.1 ⟨h0, hd⟩
  · intro hmild
    obtain ⟨h0, hd⟩ := hbase.2 hmild
    exact ⟨h0, hd, ((spectral_hamiltonian_continuousOn hv hψ hH).add hF).const_smul (-I)⟩

end DFT.Continuum.Torus.TimeDependent.Density
