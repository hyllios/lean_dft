/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.WavePackets

/-!
# Electron exchange for the molecular Hamiltonian

## Main results

* `electronPerm` acts isometrically on configuration space.
* `fermionicSector` is the closed subspace of antisymmetric spatial wavefunctions.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger.Kato
open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Filter Topology
open scoped Laplacian

namespace QM.Schrodinger.HVZ

variable {N K : ℕ}

private noncomputable def relabel (perm : Equiv.Perm (Fin N)) (x : Space (N * 3)) :=
  ∑ j, posAdj j (pos (perm j) x)

private lemma pos_relabel (perm : Equiv.Perm (Fin N)) (x : Space (N * 3)) (i : Fin N) :
    pos i (relabel perm x) = pos (perm i) x := by
  simp [relabel, pos_sum, pos_posAdj]

/-- Pull back an electron configuration along the permutation of its particle labels. -/
noncomputable def electronPerm (perm : Equiv.Perm (Fin N)) :
    Space (N * 3) ≃ₗᵢ[ℝ] Space (N * 3) where
  toFun := relabel perm
  invFun := relabel perm.symm
  left_inv x := pos_injective fun j ↦ by simp [pos_relabel]
  right_inv x := pos_injective fun j ↦ by simp [pos_relabel]
  map_add' x y := pos_injective fun j ↦ by simp [pos_relabel, pos_add]
  map_smul' c x := pos_injective fun j ↦ by
    change pos j (relabel perm (c • x)) = (posCLM j) (c • relabel perm x)
    rw [pos_relabel, _root_.map_smul]
    change (posCLM (perm j)) (c • x) = c • pos j (relabel perm x)
    rw [_root_.map_smul, pos_relabel]; rfl
  norm_map' x := by
    change ‖relabel perm x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_pos, norm_sq_eq_sum_pos x]
    simp only [pos_relabel]
    exact Equiv.sum_comp perm (fun j ↦ ‖pos j x‖ ^ 2)

@[simp] theorem pos_electronPerm (perm : Equiv.Perm (Fin N)) (i : Fin N) (x : Space (N * 3)) :
    pos i (electronPerm perm x) = pos (perm i) x := pos_relabel perm x i

/-- Electron relabelling leaves the nuclear attraction and pair repulsion invariant. -/
theorem molecule_potential_electronPerm (R : Fin K → R3) (Z : Fin K → ℝ)
    (perm : Equiv.Perm (Fin N)) (x : Space (N * 3)) :
    (molecule N R Z).potential (electronPerm perm x) = (molecule N R Z).potential x := by
  rw [molecule_potential_eq]
  unfold molecularPotential
  simp only [pos_electronPerm]
  apply congrArg₂ (· + ·)
  · exact Equiv.sum_comp perm (fun i ↦ ∑ k, -Z k / ‖pos i x - R k‖)
  · let g (i j : Fin N) := 1 / ‖pos i x - pos j x‖
    have hg i j : g i j = g j i := by simp [g, norm_sub_rev]
    rw [sum_elecPair_half (fun i j ↦ g (perm i) (perm j)) (fun i j ↦ hg _ _),
      sum_elecPair_half g hg]
    apply congrArg ((1 / 2 : ℝ) * ·)
    let h (i j : Fin N) := if i = j then 0 else g i j
    calc
      _ = ∑ i, ∑ j, h (perm i) (perm j) := by simp [h]
      _ = ∑ i, ∑ j, h (perm i) j := Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp perm (h (perm i))
      _ = _ := Equiv.sum_comp perm fun i ↦ ∑ j, h i j

/-- The pullback of a spatial wavefunction under electron relabelling. -/
noncomputable def exchange (perm : Equiv.Perm (Fin N)) :
    SpaceDHilbertSpace (N * 3) →ₗᵢ[ℂ] SpaceDHilbertSpace (N * 3) :=
  Lp.compMeasurePreservingₗᵢ ℂ (electronPerm perm) (electronPerm perm).measurePreserving

/-- The closed spinless fermionic sector, where every permutation acts by its sign. -/
noncomputable def fermionicSector (N : ℕ) : ClosedSubmodule ℂ (SpaceDHilbertSpace (N * 3)) where
  carrier := {u | ∀ perm : Equiv.Perm (Fin N), exchange perm u = ((perm.sign : ℤ) : ℂ) • u}
  zero_mem' := by simp
  add_mem' hu hv perm := by rw [_root_.map_add, hu perm, hv perm, smul_add]
  smul_mem' c u hu perm := by rw [_root_.map_smul, hu perm, smul_comm]
  isClosed' := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun perm ↦
      isClosed_eq (exchange perm).continuous (continuous_const_smul (((perm.sign : ℤ) : ℂ)))

/-- Electron relabelling on Schwartz trial functions. -/
noncomputable def exchangeSchwartz (perm : Equiv.Perm (Fin N)) :=
  compCLMOfContinuousLinearEquiv (F := ℂ) ℂ (electronPerm perm).toContinuousLinearEquiv

/-- Inclusion of the Schwartz core intertwines the two exchange actions. -/
theorem exchange_schwartzIncl (perm : Equiv.Perm (Fin N)) (f : 𝓢(Space (N * 3), ℂ)) :
    exchange perm (schwartzIncl volume f) = schwartzIncl volume (exchangeSchwartz perm f) := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ (electronPerm perm).measurePreserving).trans
    (((electronPerm perm).measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (schwartzIncl_coe_ae f)).trans (schwartzIncl_coe_ae (exchangeSchwartz perm f)).symm)

variable (R : Fin K → R3) (Z : Fin K → ℝ)

-- heartbeats: elaborating the L² pullback together with the pointwise Schwartz Hamiltonian.
set_option maxHeartbeats 800000 in
/-- Electron exchange commutes with the molecular operator on Schwartz functions. -/
theorem exchange_hamiltonian_schwartz (perm : Equiv.Perm (Fin N)) (f : 𝓢(Space (N * 3), ℂ)) :
    let Q := molecule N R Z
    let hQ := molecule_potential R Z N
    exchange perm (Q.hamiltonianOperator (Q.schwartzDom _ hQ f)) =
      Q.hamiltonianOperator (Q.schwartzDom _ hQ (exchangeSchwartz perm f)) := by
  let Q := molecule N R Z
  have hQ := molecule_potential R Z N
  have hH := Q.hamiltonian_schwartz_ae _ (molecule_m R Z N) hQ
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (electronPerm perm).measurePreserving).trans ?_
  refine ((electronPerm perm).measurePreserving.quasiMeasurePreserving.ae_eq_comp (hH f)).trans ?_
  filter_upwards [hH (exchangeSchwartz perm f)] with x hx
  rw [hx]
  change -(1 / 2 : ℂ) * (Δ (⇑f)) (electronPerm perm x) + _ =
    -(1 / 2 : ℂ) * (Δ (⇑f ∘ electronPerm perm)) x + _
  have hlap := laplacian_comp_symm_apply (electronPerm perm).symm (f.smooth 2)
    (electronPerm perm x)
  simp only [LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply] at hlap
  rw [hlap]
  simp [Q, exchangeSchwartz, molecule_potential_electronPerm]

/-- Every electron permutation acts on both components of the closed Hamiltonian graph. -/
theorem exchange_mem_hamiltonian_graph (perm : Equiv.Perm (Fin N))
    {u v : SpaceDHilbertSpace (N * 3)}
    (h : (u, v) ∈ (molecule N R Z).hamiltonianOperator.closure.graph) :
    (exchange perm u, exchange perm v) ∈ (molecule N R Z).hamiltonianOperator.closure.graph := by
  let Q := molecule N R Z
  have hQ := molecule_potential R Z N
  have hcl := (essSA_molecule R Z N).isClosable
  obtain ⟨w, hu, hv⟩ := (mem_graph_closure_iff hcl).mp h
  choose f hf using fun i ↦ exists_schwartz_of_mem_domain R Z (w i)
  have hdom i : Q.schwartzDom _ hQ (f i) = w i := Subtype.ext (hf i).symm
  apply (mem_graph_closure_iff hcl).mpr
  refine ⟨fun i ↦ Q.schwartzDom _ hQ (exchangeSchwartz perm (f i)), ?_, ?_⟩
  · refine ((exchange perm).continuous.tendsto u |>.comp hu).congr fun i ↦ ?_
    exact (congrArg (exchange perm) (hf i)).trans (exchange_schwartzIncl perm (f i))
  · refine ((exchange perm).continuous.tendsto v |>.comp hv).congr fun i ↦ ?_
    change exchange perm (Q.hamiltonianOperator (w i)) = _
    rw [← hdom i]
    exact exchange_hamiltonian_schwartz R Z perm (f i)

end QM.Schrodinger.HVZ
