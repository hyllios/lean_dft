/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.Antisymmetrizer
import QM.Schrodinger.HVZ.FermionicHamiltonian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Antisymmetric Schwartz functions in the molecular operator domain

## Main results

* `exists_nonzero_fermionic_schwartz` constructs a nonzero antisymmetric Schwartz function for
  every electron count by separating the finite permutation orbit of a configuration.
-/

open QuantumMechanics QM.Schrodinger.Kato QM.ManyBody MeasureTheory
open SpaceDHilbertSpace SchwartzMap Filter Topology

namespace QM.Schrodinger.HVZ

variable {N K : ℕ}

private theorem exists_free_configuration (N : ℕ) :
    ∃ x : Space (N * 3), ∀ p : Equiv.Perm (Fin N), electronPerm p x = x → p = 1 := by
  let a (i : Fin N) : R3 := WithLp.toLp 2 (fun _ ↦ (i.val : ℝ))
  have ha : Function.Injective a := by
    intro i j h
    apply Fin.ext
    have hij : (i.val : ℝ) = (j.val : ℝ) := congrArg (fun y : R3 ↦ y 0) h
    exact_mod_cast hij
  let x := ∑ i, posAdj i (a i)
  have hx (i : Fin N) : pos i x = a i := by simp [x, pos_sum, pos_posAdj]
  refine ⟨x, fun p hp ↦ Equiv.ext fun i ↦ ha ?_⟩
  simpa only [pos_electronPerm, hx, Equiv.Perm.one_apply] using congrArg (pos i) hp

/-- A compact smooth bump at a configuration of distinct particles survives antisymmetrization. -/
theorem exists_nonzero_fermionic_schwartz (N : ℕ) :
    ∃ f : 𝓢(Space (N * 3), ℂ), schwartzIncl volume f ∈ fermionicSector N ∧
      schwartzIncl volume f ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := exists_free_configuration N
  let bad := (Finset.univ.erase (1 : Equiv.Perm (Fin N))).image (fun p ↦ electronPerm p x)
  have hfree : x ∉ bad := by
    intro h
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hp).1 (hx p he)
  obtain ⟨b, hb, hc, hd, -, hb1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (bad.finite_toSet.isClosed.isOpen_compl.mem_nhds hfree)
  let f : 𝓢(Space (N * 3), ℂ) := HasCompactSupport.toSchwartzMap
    (f := fun y ↦ (b y : ℂ)) (hc.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hd)
  have he (p : Equiv.Perm (Fin N)) : exchangeSchwartz p f x = (b (electronPerm p x) : ℂ) := rfl
  have h1 : electronPerm (1 : Equiv.Perm (Fin N)) x = x :=
    pos_injective fun j ↦ by simp
  have hoff (p : Equiv.Perm (Fin N)) (hp : p ≠ 1) : b (electronPerm p x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact hb hs (Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩, rfl⟩)
  have hval : antisymmetricTrial f x = ((N.factorial : ℂ)⁻¹) := by
    simp only [antisymmetricTrial, _root_.smul_apply, _root_.sum_apply, he]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
    · simp [h1, hb1]
    · intro p _ hp
      simp [hoff p hp]
    · simp
  refine ⟨antisymmetricTrial f, antisymmetrize_schwartzIncl f ▸ antisymmetrize_mem _, ?_⟩
  intro hz
  have hinj : Function.Injective (schwartzIncl (d := N * 3) volume) := injective_toLp 2 volume
  have hf0 := hinj (hz.trans (map_zero (schwartzIncl volume)).symm)
  rw [hf0] at hval
  exact (inv_ne_zero factorial_ne_zero') hval.symm

variable (R : Fin K → R3) (Z : Fin K → ℝ)

/-- The signed average commutes with the molecular operator on Schwartz trials. -/
theorem hamiltonian_antisymmetricTrial (f : 𝓢(Space (N * 3), ℂ)) :
    let Q := molecule N R Z
    let hQ := molecule_potential R Z N
    Q.hamiltonianOperator (Q.schwartzDom _ hQ (antisymmetricTrial f)) =
      antisymmetrize N (Q.hamiltonianOperator (Q.schwartzDom _ hQ f)) := by
  let Q := molecule N R Z
  let T := Q.hamiltonianOperator
  let hQ := molecule_potential R Z N
  let v := Q.schwartzDom _ hQ f
  let z : T.closure.domain := ⟨v.val, (LinearPMap.le_closure T).1 v.property⟩
  have hz : T v = T.closure z := (LinearPMap.le_closure T).2 rfl
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).mp
    (antisymmetrize_graph R Z (T.closure.mem_graph z))
  change T.closure y = antisymmetrize N (T.closure z) at hy'
  change T _ = antisymmetrize N (T v)
  rw [hz, ← hy']
  exact (LinearPMap.le_closure T).2 ((hy.trans (antisymmetrize_schwartzIncl f)).symm)

/-- Schwartz functions with the correct exchange symmetry are a graph core for the restriction. -/
theorem exists_fermionic_schwartz_graph_approx (u : (fermionicHamiltonian R Z N).domain) :
    let Q := molecule N R Z
    let hQ := molecule_potential R Z N
    ∃ f : ℕ → 𝓢(Space (N * 3), ℂ),
      (∀ j, schwartzIncl volume (f j) ∈ fermionicSector N) ∧
      Tendsto (fun j ↦ schwartzIncl volume (f j)) atTop (𝓝 u.val.val) ∧
      Tendsto (fun j ↦ Q.hamiltonianOperator (Q.schwartzDom _ hQ (f j))) atTop
        (𝓝 (fermionicHamiltonian R Z N u).val) := by
  let Q := molecule N R Z
  let T := Q.hamiltonianOperator
  let hQ := molecule_potential R Z N
  let v : T.closure.domain := ⟨u.val.val, u.property⟩
  obtain ⟨w, hw, hTw⟩ := (LinearPMap.mem_graph_closure_iff (essSA_molecule R Z N).isClosable).mp
    (T.closure.mem_graph v)
  choose g hg using fun j ↦ exists_schwartz_of_mem_domain R Z (w j)
  let f (j : ℕ) := antisymmetricTrial (g j)
  have he j : antisymmetrize N (w j : Q.HS) = schwartzIncl volume (f j) :=
    (congrArg (antisymmetrize N) (hg j)).trans (antisymmetrize_schwartzIncl _)
  refine ⟨f, fun j ↦ he j ▸ antisymmetrize_mem _, ?_, ?_⟩
  · have h := ((antisymmetrize N).continuous.tendsto _ |>.comp hw).congr he
    rwa [antisymmetrize_eq_self u.val.property] at h
  · have hmap j : antisymmetrize N (T (w j)) = T (Q.schwartzDom _ hQ (f j)) := by
      have hdom : w j = Q.schwartzDom _ hQ (g j) := Subtype.ext (hg j)
      rw [hdom]
      exact (hamiltonian_antisymmetricTrial R Z (g j)).symm
    have h := ((antisymmetrize N).continuous.tendsto _ |>.comp hTw).congr hmap
    change Tendsto _ _ (𝓝 (antisymmetrize N (fermionicHamiltonian R Z N u).val)) at h
    rwa [antisymmetrize_eq_self (fermionicHamiltonian R Z N u).property] at h

end QM.Schrodinger.HVZ
