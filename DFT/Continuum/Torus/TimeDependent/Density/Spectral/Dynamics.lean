/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.HamiltonianGraph
import ForMathlib.Analysis.InnerProductSpace.SpectralEvolution

/-!
# Evolution on the interacting Hamiltonian domain

## Main results

The unitary group preserves H², commutes with the physical Hamiltonian, is strongly continuous
in H², and has generator −iH₀ there. Statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set
open scoped lp InnerProductSpace

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hv : VeeAssumption Vee)

local notation3 "S" => ↥(exchangeSector N D fermionic)

include he hv in
/-- The spectral evolution carries the physical H² graph onto itself at every real time. -/
theorem spectralEvolution_graph (t : ℝ) (x y : S) (hx : MemHsN 2 x.val)
    (hy : hamAct Vee 0 x.val = y.val) :
    MemHsN 2 (b.spectralEvolution E t x).val ∧
      hamAct Vee 0 (b.spectralEvolution E t x).val = (b.spectralEvolution E t y).val := by
  apply (spectral_hamiltonian_graph_iff b E he hv _ _).2
  intro i
  rw [b.spectralEvolution_repr, b.spectralEvolution_repr,
    (spectral_hamiltonian_graph_iff b E he hv x y).1 ⟨hx, hy⟩ i]
  ring

include he hv in
/-- The spectral unitary group has the physical generator −iH₀ on the H² domain. -/
theorem spectralEvolution_hasDerivAt (t : ℝ) (x y : S) (hx : MemHsN 2 x.val)
    (hy : hamAct Vee 0 x.val = y.val) :
    HasDerivAt (fun u => b.spectralEvolution E u x) (-I • b.spectralEvolution E t y) t := by
  exact b.hasDerivAt_spectralEvolution E
    ((spectral_hamiltonian_graph_iff b E he hv x y).1 ⟨hx, hy⟩) t

include he hv in
/-- The Hamiltonian flow of every H² state is continuous in the H² topology. -/
theorem spectralEvolution_contHs (x : S) (hx : MemHsN 2 x.val) (T : ℝ) :
    ContHsN 2 (fun t => (b.spectralEvolution E t x).val) T := by
  obtain ⟨y, hy⟩ := spectral_hamiltonian_image hv x hx
  exact spectral_graph_contHs hv (b.continuous_spectralEvolution_apply E x).continuousOn
    (b.continuous_spectralEvolution_apply E y).continuousOn
    (fun t _ => spectralEvolution_graph b E he hv t x y hx hy)

end DFT.Continuum.Torus.TimeDependent.Density
