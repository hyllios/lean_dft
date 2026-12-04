/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.WeakTest
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.HamiltonianGraph

/-!
# Testing the sector equation on the full many-body space

## Main results

* `exchange_projection_graph` projects an arbitrary ambient H² test and its Hamiltonian image.
* `SpectralWeakEquation.ambient_graph_H1` gives the weak equation with the original
  full-space time-dependent test, including both endpoint traces.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter MeasureTheory Topology
open scoped lp
variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hv : VeeAssumption Vee)

local notation "X" => ℓ²(Fin N → Mom D, ℂ)
local notation3 "S" => ↥(exchangeSector N D fermionic)
local notation3 "Q" => (exchangeSector N D fermionic).toSubmodule.orthogonalProjectionOnto

include he hv in
/-- The exchange projection preserves the ambient H² graph and commutes there with
the Hamiltonian. Symmetry against each sector eigenvector proves the result. -/
theorem exchange_projection_graph {u a : X} (hu : MemHsN 2 u) (ha : hamAct Vee 0 u = a) :
    MemHsN 2 (Q u).val ∧ hamAct Vee 0 (Q u).val = (Q a).val := by
  apply (spectral_hamiltonian_graph_iff b E he hv _ _).mpr
  intro i
  rw [b.repr_apply_apply, b.repr_apply_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change inner ℂ (b i).val a = (E i : ℂ) * inner ℂ (b i).val u
  simp only [lp.inner_eq_tsum, RCLike.inner_apply']
  change innerN (b i).val a = (E i : ℂ) * innerN (b i).val u
  rw [← ha, ne_ham0_sym hv (he i).1 hu, (he i).2, ne_inner_smul_left, Complex.conj_ofReal]

include he hv in
/-- Strong H² convergence of the energy cutoffs applied to an arbitrary ambient
graph vector. Their limit is exactly the exchange projection of the vector. -/
theorem spectralCutoff_ambient_test {u a : X} (hu : MemHsN 2 u) (ha : hamAct Vee 0 u = a)
    (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) :
    Tendsto (fun L => normHsSqN 2 (⇑(b.energyProjection E hf L (Q u)).val - ⇑(Q u).val))
      atTop (𝓝 0) :=
  spectralCutoff_tendsto_H2 b E hf he hv _ (exchange_projection_graph b E he hv hu ha).1

include he hv in
/-- The interval weak equation against any full-space H¹(time;H²) graph test
representative, with unrestricted endpoints. No strong solution or Duhamel
identity is used in lifting the sector equation to these ambient tests. -/
theorem SpectralWeakEquation.ambient_graph_H1 {τ t : ℝ} {x₀ : S} {x F : ℝ → S}
    (h : SpectralWeakEquation Vee τ x₀ x F) (ht : t ∈ Icc 0 τ) (g w : ℝ → X × X)
    (hg : MemLp g 2 (volume.restrict (Icc 0 t))) (hw : MemLp w 2 (volume.restrict (Icc 0 t)))
    (hp : ∀ r ∈ Icc 0 t, g r = g 0 + ∫ s in (0 : ℝ)..r, w s)
    (hA : ∀ᵐ s ∂volume.restrict (Ioc 0 t), MemHsN 2 (g s).1 ∧ hamAct Vee 0 (g s).1 = (g s).2) :
    inner ℂ (g t).1 (x t).val - inner ℂ (g 0).1 x₀.val =
      ∫ s in (0 : ℝ)..t, inner ℂ (w s).1 (x s).val -
        Complex.I * (inner ℂ (g s).2 (x s).val + inner ℂ (g s).1 (F s).val) := by
  let R : (X × X) →L[ℂ] (S × S) := (Q).prodMap Q
  have hi : IntervalIntegrable w volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hw.integrable (by norm_num))
  have hp' (r : ℝ) (hr : r ∈ Icc 0 t) : R (g r) = R (g 0) + ∫ s in (0 : ℝ)..r, R (w s) := by
    rw [hp r hr, map_add]
    congr 1
    apply (R.intervalIntegral_comp_comm _).symm
    apply hi.mono_set
    rw [uIcc_of_le ht.1, uIcc_of_le hr.1]
    exact Icc_subset_Icc le_rfl hr.2
  have test := SpectralWeakTest.of_graph_H1 (Vee := Vee) ht.1
    (fun s => R (g s)) (fun s => R (w s)) (hg.continuousLinearMap_comp R)
    (hw.continuousLinearMap_comp R) hp'
    (hA.mono fun _ hs => exchange_projection_graph b E he hv hs.1 hs.2)
  have heq := h t ht _ _ _ test
  change inner ℂ (Q (g t).1) (x t) - inner ℂ (Q (g 0).1) x₀ = ∫ s in (0 : ℝ)..t,
    inner ℂ (Q (w s).1) (x s) - Complex.I *
      (inner ℂ (Q (g s).2) (x s) + inner ℂ (Q (g s).1) (F s)) at heq
  simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] using heq

end DFT.Continuum.Torus.TimeDependent.Density
