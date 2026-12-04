/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.CutoffLipschitz
import DFT.Continuum.Torus.TimeDependent.Density.Spin.CutoffField
import DFT.Continuum.Torus.TimeDependent.Density.Spin.GalerkinExchange

/-!
# The true finite-spin cutoff solution

## Main results

* `spin_galerkin_exists` constructs the actual shared-field solution for
  arbitrarily entangled cutoff data. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- On a fixed cutoff the spin field is bounded on norm balls, uniformly in time. -/
theorem spinCutoffField_bounded {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (d : SpinFieldData ρ ρ' ρ'' T c)
    (S : Finset (Fin N → Mom D)) (R : ℝ) :
    ∃ C ≥ 0, ∀ t (x : SpinCutoffSpace (Fin N → σ) S), ‖x‖ ≤ R →
      normL2Sq (spinCutoffField v ρ ρ' ρ'' T S t x) ≤ C := by
  let b := ∑ p ∈ S, (1+kSq (totalMom p)^2)*(1+kSqN p)
  have hb : 0 ≤ b := Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (by have := kSqN_nonneg p; linarith)
  obtain ⟨C,hC,H⟩ := spin_cutoff_field_bounds (N := N) (σ := σ) hD hv d.lower_pos
    d.trajectory d.positive (mul_nonneg hb (sq_nonneg R))
  refine ⟨C,hC,fun t x hx => ?_⟩
  let u := nxClamp T t
  have hu : u ∈ Icc 0 T := nx_clamp_mem d.time_pos.le t
  let X := spinCutoffExt S x
  let V := spinEllipticField v (ρ u) (ρ'' u) X
  have hB (i : Fin N → σ) : MemH12 (X i) ∧ normH12Sq (X i) ≤ b * R^2 := by
    refine ⟨(nx_supp_ext (x i)).memH12,(nx_normH12Sq_le_L2 (nx_supp_ext (x i))).trans ?_⟩
    rw [← nx_norm_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le x i).trans hx) 2) hb
  have h := (H u hu X V hB (spinEllipticField_spec hD hv d X (fun i => (hB i).1) hu).2).2
  have he : spinCutoffField v ρ ρ' ρ'' T S t x = V - ρ' u - ∑ i, divCurrent (X i) := by
    dsimp [spinCutoffField,V,u,X]; abel
  rwa [he]

/-- Global well-posedness on the cutoff and simultaneous exchange for a common field.
For a unit initial vector the full spin norm is identically one on the entire interval. -/
theorem spin_galerkin_exists {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (d : SpinFieldData ρ ρ' ρ'' T c)
    (S : Finset (Fin N → Mom D)) (hS : NxPermInv S) (x₀ : SpinCutoffSpace (Fin N → σ) S)
    {fermi : Bool} (hs : SpinExchange fermi (spinCutoffExt S x₀)) :
    let F := fun t x => spinCutoffLin S v (spinCutoffField v ρ ρ' ρ'' T S t x) x
    ∃ ψ : ℝ → SpinCutoffSpace (Fin N → σ) S, ψ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (F t (ψ t)) (Icc 0 T) t) ∧
      ContinuousOn (fun t => F t (ψ t)) (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, ‖ψ t‖ = ‖x₀‖) ∧
      (∀ t ∈ Icc 0 T, SpinExchange fermi (spinCutoffExt S (ψ t))) ∧
      ∀ φ : ℝ → SpinCutoffSpace (Fin N → σ) S, φ 0 = x₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (F t (φ t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, φ t = ψ t := by
  intro F
  have hW := spinCutoffField_mem_real (σ := σ) hD hv d S
  obtain ⟨ψ,hi,hd,hc,hn,hu⟩ := spin_cutoff_ode hD hv _ (fun t x => (hW t x).1) (fun t x => (hW t x).2)
    (spinCutoffField_lipschitz hD hv d) (spinCutoffField_bounded hD hv d S)
    (spinCutoffField_time hD hv d S) d.time_pos.le x₀
  exact ⟨ψ,hi,hd,hc,hn,spin_cutoff_exchange hS hD hv
    (fun t => ⟨(hW t (ψ t)).2,(hW t (ψ t)).1⟩) hd (hi.symm ▸ hs),hu⟩

end DFT.Continuum.Torus.TimeDependent.Density
