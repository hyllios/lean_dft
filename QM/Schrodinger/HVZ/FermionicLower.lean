/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicFiber
import QM.Schrodinger.HVZ.FermionicPartition

/-!
# Lower HVZ inclusion in the antisymmetric sector

## Main results

* `fermionic_hvz_lower_bound` localizes at the fermionic ion energy.
* `fermionic_essSpectrum_subset_Ici` excludes all energies below that threshold.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger.Kato
open SpaceDHilbertSpace MeasureTheory SchwartzMap Filter Topology
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential

namespace QM.Schrodinger.HVZ

variable {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)

private theorem exterior_channel (n : ℕ) :
    ∀ L > 0, ∀ a : Option (Fin (n + 1)), a ≠ none → ∃ i : Fin (n + 1),
      (∀ x, escapeCut L a x ≠ 0 → L < ‖pos i x‖) ∧ ∀ f : 𝓢(Space ((n + 1) * 3), ℂ),
      schwartzIncl volume f ∈ fermionicSector (n + 1) →
      let g := cutMul (escapeCut L a) f
      fermionicEnergy R Z n * (∫ x, ‖g x‖ ^ 2) + (∫ x, nucOf R Z i x * ‖g x‖ ^ 2) ≤
        kinForm g + potForm (molecule (n + 1) R Z).potential g := by
  intro L hL a ha
  cases a with
  | none => exact (ha rfl).elim
  | some i =>
    refine ⟨i, fun _ ↦ far_of_escapeCut_ne_zero hL, fun f hf ↦ ?_⟩
    apply form_ge_split_fermionic R Z
    intro p x
    rw [cutMul_apply' (escapeCut_temp _ _), cutMul_apply' (escapeCut_temp _ _),
      escapeCut_electronPerm, residualPerm_self, (schwartzIncl_mem_fermionic_iff _).mp hf,
      residualPerm_sign, smul_comm]

/-- The variational lower HVZ estimate on normalized or unnormalized antisymmetric trials. -/
theorem fermionic_hvz_lower_bound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Space ((n + 1) * 3) → ℝ, J.HasTemperateGrowth ∧ HasCompactSupport J ∧
      (∀ x, 0 ≤ J x ∧ J x ≤ 1) ∧ ∀ f : 𝓢(Space ((n + 1) * 3), ℂ),
        schwartzIncl volume f ∈ fermionicSector (n + 1) →
        kinForm (cutMul J f) + potForm (molecule (n + 1) R Z).potential (cutMul J f) +
          fermionicEnergy R Z n * (∫ x, (1 - J x ^ 2) * ‖f x‖ ^ 2) - ε * ∫ x, ‖f x‖ ^ 2 ≤
          kinForm f + potForm (molecule (n + 1) R Z).potential f := by
  exact hvz_lower_bound_of_partition R Z n none escapeCut _ _ escapeCut_temp escapeCut_sum_sq
    escapeCut_interior (escapeCut_derivative_bound _) (exterior_channel R Z n) hε

/-- The inverse-radius attraction loss multiplies only the exterior mass. -/
theorem fermionic_exterior_estimate (n : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ t > 0, ∀ f : 𝓢(Space ((n + 1) * 3), ℂ),
      schwartzIncl volume f ∈ fermionicSector (n + 1) →
      let L := (∑ k, ‖R k‖) + t
      let J := escapeCut (N := n + 1) L none
      kinForm (cutMul J f) + potForm (molecule (n + 1) R Z).potential (cutMul J f) +
        (fermionicEnergy R Z n - (∑ k, |Z k|) / t) * (∫ x, (1 - J x ^ 2) * ‖f x‖ ^ 2) -
        G / L ^ 2 * (∫ x, ‖f x‖ ^ 2) ≤ kinForm f + potForm (molecule (n + 1) R Z).potential f := by
  obtain ⟨C, hC, hgrad⟩ := escapeCut_derivative_bound (n + 1)
  refine ⟨(1 / 2) * (((n + 1) * 3 : ℕ) : ℝ) * (Fintype.card (Option (Fin (n + 1))) : ℝ) *
    C ^ 2, by positivity, fun _ ht f hf ↦ ?_⟩
  exact exterior_form_estimate R Z n none escapeCut _ _ escapeCut_temp escapeCut_sum_sq hgrad
    (exterior_channel R Z n) ht f hf

/-- Every singular energy of the spinless fermionic Hamiltonian is at least the ground energy
of the antisymmetric residual ion. -/
theorem fermionic_essSpectrum_subset_Ici (n : ℕ) :
    essSpectrum (isSelfAdjoint_fermionicHamiltonian R Z (n + 1)) ⊆
      Set.Ici (fermionicEnergy R Z n) := by
  rintro lam ⟨u, hn, hw, he⟩
  let S := (fermionicSector (n + 1)).toSubmodule
  refine threshold_le_of_singular R Z n _ (fermionic_hvz_lower_bound R Z n)
    (fun j ↦ ⟨(u j).val.val, (u j).property⟩) hn ?_ he ?_
  · intro g
    exact (hw (S.orthogonalProjectionOnto g)).congr fun j ↦
      S.inner_orthogonalProjectionOnto_eq_of_mem_right (u j).val g
  · intro k
    obtain ⟨g, hg, h1, h2⟩ := exists_fermionic_schwartz_graph_approx R Z (u k)
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨j, hj, hj'⟩ := ((h1.eventually (Metric.ball_mem_nhds _ hδ)).and
      (h2.eventually (Metric.ball_mem_nhds _ hδ))).exists
    rw [dist_eq_norm] at hj hj'
    exact ⟨(molecule (n + 1) R Z).schwartzDom _ (molecule_potential R Z _) (g j), g j, rfl,
      hg j, hj, hj'⟩

end QM.Schrodinger.HVZ
