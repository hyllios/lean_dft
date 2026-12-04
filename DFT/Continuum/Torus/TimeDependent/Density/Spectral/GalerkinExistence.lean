/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.ODE
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Potential

/-!
# Existence and uniqueness for the spectral Galerkin equation

Lemma 3.6 of Lauritsen–Lewin–Oldenburg (arXiv:2611.22942).

## Main results

* `paper_lemma_3_6_PiL` gives the unique normalized solution of the spectral Galerkin
  equation. The statement is (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Topology
open scoped InnerProductSpace

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ a : ℝ, {i | E i ≤ a}.Finite) (L : ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

local notation3 "X" => ↥(b.energyProjection E hf L).range

set_option maxHeartbeats 1000000 in -- Elaborate the ODE on the nested Hilbert subspace.
include he in
/-- Lemma 3.6. With the inclusive spectral projection of the interacting Hamiltonian and
the normalized projected initial datum, equation (3.6) has a unique C¹ solution on [0,T].
The potential witness solves (2.4) and enters the Hamiltonian through (2.7). -/
theorem paper_lemma_3_6_PiL (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (Ψ₀ : exchangeSector N D fermionic) (hdata : DensityData N fermionic Ψ₀.val ρ ρ' ρ'' T c)
    (_hL : 0 < L) (hproj : 1 / 2 < ‖b.energyProjection E hf L Ψ₀‖) :
    let p : X := ⟨b.energyProjection E hf L Ψ₀, Ψ₀, rfl⟩
    let x₀ : X := (‖p‖⁻¹ : ℝ) • p
    ∃ ψ : ℝ → X, ψ 0 = x₀ ∧ (∀ t ∈ Icc 0 T, ‖ψ t‖ = 1) ∧
      (∃ V : ℝ → Fn D,
        (∀ t ∈ Icc 0 T, IsVPsi Vee ρ ρ'' t (ψ t).val.val (V t) ∧
          HasDerivWithinAt ψ (spectralLin b E hf L Vee
            (nlsPot V ρ' (fun s => (ψ s).val.val) t) (ψ t)) (Icc 0 T) t) ∧
        ContinuousOn (fun t => spectralLin b E hf L Vee
          (nlsPot V ρ' (fun s => (ψ s).val.val) t) (ψ t)) (Icc 0 T)) ∧
      ∀ φ : ℝ → X, φ 0 = x₀ → ∀ W : ℝ → Fn D,
        (∀ t ∈ Icc 0 T, IsVPsi Vee ρ ρ'' t (φ t).val.val (W t) ∧
          HasDerivWithinAt φ (spectralLin b E hf L Vee
            (nlsPot W ρ' (fun s => (φ s).val.val) t) (φ t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, φ t = ψ t := by
  dsimp only
  let p : X := ⟨b.energyProjection E hf L Ψ₀, Ψ₀, rfl⟩
  let x₀ : X := (‖p‖⁻¹ : ℝ) • p
  have hp : 0 < ‖p‖ := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hproj
  have hx₀ : ‖x₀‖ = 1 := by
    rw [show x₀ = (‖p‖⁻¹ : ℝ) • p from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  let G (t : ℝ) (x : X) := nxU Vee ρ ρ' ρ'' T t x.val.val
  obtain ⟨hm, hr, hl, hb, ht⟩ := hdata.spectralPotential_props b E hf he hD hVee L
  obtain ⟨ψ, h0, hd, hc, hn, hu⟩ :=
    spectralODE_exists b E hf L he hVee hD (G := G) hm hr hl hb ht hdata.T_pos.le x₀
  have hVs := hdata.spectralPotential_spec b E hf he hD hVee L
  have hW (φ : ℝ → X) (W : ℝ → Fn D) (t : ℝ) (ht : t ∈ Icc 0 T)
      (hw : IsVPsi Vee ρ ρ'' t (φ t).val.val (W t)) :
      nlsPot W ρ' (fun s => (φ s).val.val) t = G t (φ t) := by
    have heq := paper_aux_isVPsi_unique hD hdata ht hw (hVs t ht (φ t))
    simp only [G, nlsPot, nxU, nx_clamp_of_mem ht, heq]
  let V (t : ℝ) := nxV Vee ρ ρ'' t (ψ t).val.val
  have hV t (ht : t ∈ Icc 0 T) := hW ψ V t ht (hVs t ht (ψ t))
  refine ⟨ψ, h0, fun t ht => (hn t ht).trans hx₀, ⟨V, ?_, ?_⟩, ?_⟩
  · intro t ht
    exact ⟨hVs t ht (ψ t), (hV t ht) ▸ hd t ht⟩
  · exact hc.congr fun t ht => by rw [hV t ht]
  · intro φ hφ W hw
    exact hu φ hφ fun t ht => (hW φ W t ht (hw t ht).1) ▸ (hw t ht).2

end DFT.Continuum.Torus.TimeDependent.Density
