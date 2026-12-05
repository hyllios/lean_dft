/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.DualAttainment
import ForMathlib.Analysis.Fourier.TorusRellich

/-!
# Compactness for normalized fermions on the ring

## Main results

* `exists_subseq_of_ring_energy_le` extracts a normalized antisymmetric H¹
  limit in the physical L² topology under an upper bound on the total energy.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open ForMathlib Filter Set Topology

variable {n spin : ℕ}

private lemma kinetic_bound_of_energy_le (W : RingInteraction n spin) (v : RingDual) (B : ℝ) :
    ∃ K : ℝ, ∀ u : UnitFermion n spin, internalEnergy W u + v (stateDensity u) ≤ B →
      stateKinetic u ≤ K := by
  obtain ⟨C, _, hC⟩ := many_particle_form_bound v (ε := 1/2) (by norm_num)
  refine ⟨2 * (B + C * (n + 1 : ℕ)), fun u hu => ?_⟩
  have hh := hC n _ u.val.val u.val.prop.1
  rw [u.prop, mul_one] at hh
  change |v (stateDensity u)| ≤ 1 / 2 * stateKinetic u + _ at hh
  unfold internalEnergy at hu
  linarith [(abs_le.mp hh).1, W.nonnegative u.val]

theorem exists_subseq_of_ring_energy_le (W : RingInteraction n spin) (v : RingDual)
    (u : ℕ → UnitFermion n spin) {B : ℝ}
    (hB : ∀ k, internalEnergy W (u k) + v (stateDensity (u k)) ≤ B) :
    ∃ z : UnitFermion n spin, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ s, Tendsto (fun k => (u (φ k)).val.val s) atTop (𝓝 (z.val.val s)) := by
  classical
  obtain ⟨K, hK⟩ := kinetic_bound_of_energy_le W v B
  let S := (Fin (n + 1) → Fin (spin + 1))
  let balls := Set.pi (univ : Set S) (fun _ => torusH1Ball (n + 1) (1 + K))
  have hc : IsCompact balls := isCompact_univ_pi fun _ => isCompact_torusH1Ball _ _
  have hmem (k : ℕ) : (u k).val.val ∈ balls := by
    intro s _
    have hs := (u k).val.prop.1
    let d (j : Fin (n + 1)) (a : S) := ‖((hs a) (Pi.single j 1) (by simp)).choose‖ ^ 2
    apply (mem_torusH1Ball_iff _ (hs s) _).mpr
    apply add_le_add
    · exact (Finset.single_le_sum (fun a _ => sq_nonneg ‖(u k).val.val a‖)
        (Finset.mem_univ s)).trans_eq (u k).prop
    · apply le_trans _ (hK (u k) (hB k))
      exact Finset.sum_le_sum fun j _ =>
        Finset.single_le_sum (fun a _ => show 0 ≤ d j a from sq_nonneg _) (Finset.mem_univ s)
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hc.isSeqCompact hmem
  have hl := tendsto_pi_nhds.mp hlim
  have hsub := mem_fermionDomain_of_tendsto (u := fun k => (u (φ k)).val)
    (fun s => memWs_of_mem_torusH1Ball (hz s trivial)) hl
  have hn : ∑ s, ‖z s‖ ^ 2 = 1 := by
    have hc' := tendsto_finsetSum Finset.univ fun s _ => (hl s).norm.pow 2
    exact tendsto_nhds_unique hc' (tendsto_const_nhds.congr fun k => (u (φ k)).prop.symm)
  exact ⟨⟨⟨z, hsub⟩, hn⟩, φ, hφ, hl⟩

end DFT.Continuum.Torus.GroundState
