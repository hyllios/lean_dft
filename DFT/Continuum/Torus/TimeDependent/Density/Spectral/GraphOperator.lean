/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.ODE

/-!
# The Hamiltonian on a finite spectral subspace

## Main results

The restriction of the shifted Hamiltonian is a symmetric continuous linear map.
Statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped lp InnerProductSpace

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hV : VeeAssumption Vee)

local notation3 "X" => ↥(b.energyProjection E hf L).range

include he hV in
private theorem graph_range_h2 (x : X) : MemHsN 2 x.val.val := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact (spectralCutoff_graph b E hf he hV L).1 y

private theorem graph_fixed (x : X) : b.energyProjection E hf L x.val = x.val := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact LinearMap.congr_fun ((spectralCutoff_projection b E hf).1 L).1.isIdempotentElem y

include he hV in
private theorem graph_exists (K : ℝ) (x : X) : ∃ y : X, ⇑y.val.val = hamK Vee K x.val.val := by
  have hx := graph_range_h2 b E hf L he hV x
  obtain ⟨_, _, hb⟩ := ne_ham0_bound (N := N) hV
  have hm := (hb x.val.val hx).1
  have hsym := rg_isSymm_hamK hV 0 x.val.prop
  simp only [hamK, ofReal_zero, zero_smul, add_zero] at hsym
  let a := hamAct Vee 0 x.val.val
  have hlp : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [MemL2N] using hm
  let v : exchangeSector N D fermionic := ⟨⟨a, hlp⟩, hsym⟩
  let z : X := ⟨b.energyProjection E hf L v, v, rfl⟩
  have hcomm := (spectralCutoff_graph b E hf he hV L).2 x.val v hx rfl
  rw [graph_fixed b E hf L x] at hcomm
  refine ⟨z + (K : ℂ) • x, ?_⟩
  change (⇑(b.energyProjection E hf L v).val : Wf N D) + (K : ℂ) • (x.val.val : Wf N D) = _
  rw [← hcomm]
  rfl

/-- The restriction of the shifted Hamiltonian to the energy cutoff space. -/
noncomputable def spectralGraphOperator
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hV : VeeAssumption Vee) (K : ℝ) : X →L[ℂ] X := by
  haveI : FiniteDimensional ℂ X := ((spectralCutoff_projection b E hf).1 L).2
  let A (x : X) := (graph_exists b E hf L he hV K x).choose
  have hA (x : X) : ⇑(A x).val.val = hamK Vee K x.val.val :=
    (graph_exists b E hf L he hV K x).choose_spec
  let M : X →ₗ[ℂ] X :=
    { toFun := A
      map_add' := fun x y => by
        apply Subtype.ext
        apply Subtype.ext
        apply lp.ext
        exact calc
          ⇑(A (x + y)).val.val = hamK Vee K ((x.val.val : Wf N D) + (y.val.val : Wf N D)) := hA _
          _ = _ := nx_hamK_add hV K (graph_range_h2 b E hf L he hV x)
            (graph_range_h2 b E hf L he hV y)
          _ = _ := congrArg₂ (· + ·) (hA x).symm (hA y).symm
      map_smul' := fun c x => by
        apply Subtype.ext
        apply Subtype.ext
        apply lp.ext
        exact calc
          ⇑(A (c • x)).val.val = hamK Vee K (c • (x.val.val : Wf N D)) := hA _
          _ = _ := nx_hamK_smul K c _
          _ = _ := congrArg (c • ·) (hA x).symm }
  exact M.toContinuousLinearMap

/-- The restricted operator agrees with the full shifted Hamiltonian in coefficients. -/
theorem spectralGraphOperator_apply (K : ℝ) (x : X) :
    ⇑((spectralGraphOperator b E hf L he hV K x).val.val) = hamK Vee K x.val.val := by
  exact (graph_exists b E hf L he hV K x).choose_spec

/-- Symmetry of the restricted shifted Hamiltonian for the physical inner product. -/
theorem spectralGraphOperator_symmetric (K : ℝ) :
    (spectralGraphOperator b E hf L he hV K).toLinearMap.IsSymmetric := by
  intro x y
  have hp (u v : X) : inner ℂ u v = innerN u.val.val v.val.val := by
    change inner ℂ u.val.val v.val.val = _
    simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]
  change inner ℂ (spectralGraphOperator b E hf L he hV K x) y =
    inner ℂ x (spectralGraphOperator b E hf L he hV K y)
  rw [hp, hp, spectralGraphOperator_apply, spectralGraphOperator_apply]
  exact (rg_hamK_sym hV K (graph_range_h2 b E hf L he hV x)
    (graph_range_h2 b E hf L he hV y)).symm

end DFT.Continuum.Torus.TimeDependent.Density
