/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.Ess

/-!
# Molecular ground energy on the Schwartz core

## Main results

* `molEnergy_eq_sInf_schwartz` identifies the molecular ground energy with the infimum of
  the kinetic and potential forms on normalized Schwartz functions (H1).
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem
open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Filter Topology

namespace QM.Schrodinger.HVZ

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)

/-- Every strict upper bound on the ground energy admits a normalized Schwartz trial
function with energy below that bound. -/
private theorem exists_schwartz_form_lt (N : ℕ) {b : ℝ} (hb : molEnergy N R Z < b) :
    ∃ f : 𝓢(Space (N * 3), ℂ), (∫ x, ‖f x‖ ^ 2) = 1 ∧
      kinForm f + potForm (molecule N R Z).potential f < b := by
  let Q := molecule N R Z
  have hQ := molecule_potential R Z N
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (formValues_nonempty_molecule R Z N) hb
  have hcl := (Q.coulombSumHamiltonian_isEssentiallySelfAdjoint _ hQ).isClosable
  obtain ⟨u, hu, hHu⟩ := (mem_graph_closure_iff hcl).mp
    ((mem_graph_iff _).mpr ⟨ψ, rfl, rfl⟩ :
      ((ψ : Q.HS), Q.hamiltonianOperator.closure ψ) ∈ Q.hamiltonianOperator.closure.graph)
  -- Normalize the graph approximants. Their norms tend to one, so both components
  -- of the normalized graph pairs still converge to those of ψ.
  have hn : Tendsto (fun j ↦ ‖(u j : Q.HS)‖) atTop (𝓝 1) := by simpa [hψ] using hu.norm
  let c (j : ℕ) : ℂ := ((‖(u j : Q.HS)‖⁻¹ : ℝ) : ℂ)
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa [c, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp (hn.inv₀ one_ne_zero)
  let v (j : ℕ) : Q.hamiltonianOperator.domain := c j • u j
  have hv : Tendsto (fun j ↦ (v j : Q.HS)) atTop (𝓝 (ψ : Q.HS)) := by
    simpa [v] using hc.smul hu
  have hHv : Tendsto (fun j ↦ Q.hamiltonianOperator (v j)) atTop
      (𝓝 (Q.hamiltonianOperator.closure ψ)) := by
    simpa [v, LinearPMap.map_smul] using hc.smul hHu
  have hform := (Complex.continuous_re.tendsto _).comp (hv.inner hHv)
  obtain ⟨j, hj, hjb⟩ := ((hn.eventually (lt_mem_nhds zero_lt_one)).and
    (hform.eventually (gt_mem_nhds hlt))).exists
  obtain ⟨f, hf⟩ := exists_schwartz_of_mem_domain R Z (v j)
  have hfdom : Q.schwartzDom _ hQ f = v j := Subtype.ext hf.symm
  refine ⟨f, ?_, ?_⟩
  · rw [← norm_schwartzIncl_sq, ← hf]
    simp [v, c, norm_smul, ne_of_gt hj]
  · rw [← Q.form_schwartz _ (molecule_m R Z N) hQ, hfdom, ← hf]
    exact hjb

/-- **H1.** The infimum over unit vectors in the domain of the closed molecular Hamiltonian equals
the infimum of the kinetic and potential energies over normalized Schwartz functions. -/
theorem molEnergy_eq_sInf_schwartz (N : ℕ) : molEnergy N R Z =
    sInf {e : ℝ | ∃ f : 𝓢(Space (N * 3), ℂ), (∫ x, ‖f x‖ ^ 2) = 1 ∧
      e = kinForm f + potForm (molecule N R Z).potential f} := by
  symm
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨f, hf, -⟩ := exists_schwartz_form_lt R Z N (lt_add_one (molEnergy N R Z))
    exact ⟨_, f, hf, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    simpa only [hf, mul_one] using form_ge_molEnergy R Z N f
  · intro b hb
    obtain ⟨f, hf, hfb⟩ := exists_schwartz_form_lt R Z N hb
    exact ⟨_, ⟨f, hf, rfl⟩, hfb⟩

/-- A lower bound for all normalized Schwartz orbitals bounds the closed
molecular ground energy from below. -/
theorem le_molEnergy_of_schwartz (N : ℕ) {b : ℝ}
    (h : ∀ f : 𝓢(Space (N * 3), ℂ), (∫ x, ‖f x‖ ^ 2) = 1 →
      b ≤ kinForm f + potForm (molecule N R Z).potential f) : b ≤ molEnergy N R Z := by
  by_contra! hlt
  obtain ⟨f,hn,hf⟩ := exists_schwartz_form_lt R Z N hlt
  exact hf.not_ge (h f hn)

end QM.Schrodinger.HVZ
