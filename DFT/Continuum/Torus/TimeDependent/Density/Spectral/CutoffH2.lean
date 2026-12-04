/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.HamiltonianGraph

/-!
# Strong convergence of energy cutoffs on the Hamiltonian domain

## Main results

* `spectralCutoff_tendsto_H2`: the physical spectral projections tend strongly to the
  identity in H² on the exchange sector. (statement pending approval)
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hv : VeeAssumption Vee)

include he hv in
/-- Strong convergence of the interacting energy projections in the ordinary H² norm on
the full H² domain in the selected exchange sector. -/
theorem spectralCutoff_tendsto_H2 (x : exchangeSector N D fermionic) (hx : MemHsN 2 x.val) :
    Tendsto (fun L => normHsSqN 2
      (⇑(b.energyProjection E hf L x).val - ⇑x.val)) atTop (𝓝 0)
  := by
  let P (L : ℝ) := b.energyProjection E hf L
  obtain ⟨y, hy⟩ := spectral_hamiltonian_image hv x hx
  obtain ⟨C, _, hC⟩ := spectralGraph_h2_le (N := N) hv 0
  have hconv (z : exchangeSector N D fermionic) :
      Tendsto (fun L => ‖P L z - z‖ ^ 2) atTop (𝓝 0) := by
    have hz := (spectralCutoff_projection b E hf).2 z
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hz).pow 2
  have hn (z : exchangeSector N D fermionic) : normL2SqN z.val = ‖z‖ ^ 2 := by
    simpa [normL2SqN] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z.val).symm
  have hl := ((hconv y).add (hconv x)).const_mul C
  simp only [add_zero, mul_zero] at hl
  refine squeeze_zero (fun _ => ne_normHsSqN_nonneg _ _) (fun L => ?_) hl
  obtain ⟨hd, hc⟩ := spectralCutoff_graph b E hf he hv L
  let a := (⇑(P L x).val - ⇑x.val)
  have ha := ne_memHsN_sub (hd x) hx
  have hact : hamK Vee 0 a = ⇑(P L y - y).val := by
    simp only [a, hamK, ofReal_zero, zero_smul, add_zero, ne_ham0_sub hv (hd x) hx, P,
      hc x y hx hy, hy]
    rfl
  exact (hC a ha).trans_eq (by rw [hact, hn (P L y - y), ← hn (P L x - x)]; rfl)

end DFT.Continuum.Torus.TimeDependent.Density
