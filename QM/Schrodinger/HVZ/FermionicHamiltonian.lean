/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.Exchange

/-!
# The molecular Hamiltonian on the fermionic Hilbert space

## Main results

* `fermionicHamiltonian` restricts the closed Hamiltonian to antisymmetric states.
* `isSelfAdjoint_fermionicHamiltonian` proves self-adjointness on that sector.
-/

open QuantumMechanics QM.Schrodinger.Kato LinearPMap Complex
open scoped InnerProductSpace

namespace QM.Schrodinger.HVZ

/-- Spinless antisymmetric spatial wavefunctions with the inherited Hilbert norm. -/
abbrev FermionicSpace (N : ℕ) := ↥(fermionicSector N).toSubmodule

noncomputable instance (N : ℕ) : CompleteSpace (FermionicSpace N) :=
  (fermionicSector N).isClosed.isComplete.completeSpace_coe

variable {N K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)

private theorem preserves_fermionic (u : (molecule N R Z).hamiltonianOperator.closure.domain)
    (hu : (u : SpaceDHilbertSpace (N * 3)) ∈ fermionicSector N) :
    (molecule N R Z).hamiltonianOperator.closure u ∈ fermionicSector N := by
  let A := (molecule N R Z).hamiltonianOperator.closure
  intro perm
  obtain ⟨w, hw, hw'⟩ := (mem_graph_iff A).mp
    (exchange_mem_hamiltonian_graph R Z perm (A.mem_graph u))
  have he : w = (((perm.sign : ℤ) : ℂ) • u) := Subtype.ext (hw.trans (hu perm))
  exact hw'.symm.trans (by rw [he, LinearPMap.map_smul])

/-- The restriction of the closed molecular Hamiltonian to the fermionic Hilbert space. -/
noncomputable def fermionicHamiltonian (R : Fin K → R3) (Z : Fin K → ℝ) (N : ℕ) :
    FermionicSpace N →ₗ.[ℂ] FermionicSpace N where
  domain := (molecule N R Z).hamiltonianOperator.closure.domain.comap
    (fermionicSector N).toSubmodule.subtype
  toFun := {
    toFun := fun u ↦ ⟨(molecule N R Z).hamiltonianOperator.closure ⟨u.val.val, u.property⟩,
      preserves_fermionic R Z _ u.val.property⟩
    map_add' := fun u v ↦ Subtype.ext ((molecule N R Z).hamiltonianOperator.closure.map_add
      ⟨u.val.val, u.property⟩ ⟨v.val.val, v.property⟩)
    map_smul' := fun c u ↦ Subtype.ext ((molecule N R Z).hamiltonianOperator.closure.map_smul
      c ⟨u.val.val, u.property⟩) }

private theorem fermionic_resolvent (t : ℝ) (ht : t ≠ 0) (v : FermionicSpace N) :
    ∃ u : (fermionicHamiltonian R Z N).domain,
      fermionicHamiltonian R Z N u + ((t : ℂ) * I) • (u : FermionicSpace N) = v := by
  let A := (molecule N R Z).hamiltonianOperator.closure
  have hA := isSelfAdjoint_molecule R Z N
  obtain ⟨u, hu⟩ := hA.exists_add_smul_I_eq ht v.val
  -- Uniqueness of the non-real resolvent forces the preimage to transform by the same sign.
  have hsector : (u : SpaceDHilbertSpace (N * 3)) ∈ fermionicSector N := by
    intro perm
    let s : ℂ := ((perm.sign : ℤ) : ℂ)
    obtain ⟨w, hw, hw'⟩ := (mem_graph_iff A).mp
      (exchange_mem_hamiltonian_graph R Z perm (A.mem_graph u))
    have hdiff : A (w - s • u) + ((t : ℂ) * I) • ((w - s • u : A.domain) :
        SpaceDHilbertSpace (N * 3)) = 0 := by
      have h := congrArg (exchange perm) hu
      have hs := v.property perm
      change exchange perm (A u + ((t : ℂ) * I) • (u : SpaceDHilbertSpace (N * 3))) =
        exchange perm v.val at h
      rw [_root_.map_add, _root_.map_smul, hs, ← hu, smul_add] at h
      change _ = s • A u + s • (((t : ℂ) * I) • (u : SpaceDHilbertSpace (N * 3))) at h
      rw [smul_comm s ((t : ℂ) * I)] at h
      rw [LinearPMap.map_sub, LinearPMap.map_smul, Submodule.coe_sub, Submodule.coe_smul,
        smul_sub, hw, hw']
      rw [sub_add_sub_comm, sub_eq_zero]
      exact h
    have hnorm := norm_add_smul_I_sq (A := A)
      (LinearPMap.IsSelfAdjoint.isSymmetric hA) t (w - s • u)
    rw [hdiff, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hnorm
    have hz : ‖((w - s • u : A.domain) : SpaceDHilbertSpace (N * 3))‖ = 0 := by
      by_contra hn
      have hp : 0 < t ^ 2 * ‖((w - s • u : A.domain) : SpaceDHilbertSpace (N * 3))‖ ^ 2 :=
        mul_pos (sq_pos_of_ne_zero ht) (sq_pos_of_ne_zero hn)
      linarith [sq_nonneg ‖A (w - s • u)‖]
    exact hw.symm.trans (sub_eq_zero.mp (norm_eq_zero.mp hz))
  exact ⟨⟨⟨u, hsector⟩, u.property⟩, Subtype.ext hu⟩

private lemma sub_I_smul_eq {H : Type*} [AddCommGroup H] [Module ℂ H] (x y : H) :
    x - I • y = x + (((-1 : ℝ) : ℂ) * I) • y := by
  simp [sub_eq_add_neg]

/-- The fermionic Hamiltonian is self-adjoint on the antisymmetric Hilbert space. -/
theorem isSelfAdjoint_fermionicHamiltonian (N : ℕ) :
    IsSelfAdjoint (fermionicHamiltonian R Z N) := by
  let A := fermionicHamiltonian R Z N
  have hsym : A.IsSymmetric := fun u v ↦
    LinearPMap.IsSelfAdjoint.isSymmetric (isSelfAdjoint_molecule R Z N)
      ⟨u.val.val, u.property⟩ ⟨v.val.val, v.property⟩
  have hplus (y : FermionicSpace N) : ∃ u : A.domain, A u + I • (u : FermionicSpace N) = y := by
    simpa using fermionic_resolvent R Z 1 one_ne_zero y
  have hdense : A.HasDenseDomain := by
    rw [LinearPMap.HasDenseDomain, Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff]
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    obtain ⟨u, hu⟩ := hplus y
    have horth := hy (u : FermionicSpace N) u.property
    have him := Complex.conj_eq_iff_im.mp (isSymmetric_iff_inner_map_self_real.mp hsym u)
    change inner ℂ (u : FermionicSpace N) y = 0 at horth
    rw [← hu, inner_add_right, inner_smul_right (u : FermionicSpace N) (u : FermionicSpace N) I,
      inner_self_eq_norm_sq_to_K, ← hsym u u] at horth
    have hzero := congrArg Complex.im horth
    rw [Complex.add_im, him, zero_add] at hzero
    have hsquare : ‖(u : FermionicSpace N)‖ ^ 2 = 0 := by
      simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.I_mul_im,
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_im] using hzero
    have hnorm : (u : FermionicSpace N) = 0 := norm_eq_zero.mp (by nlinarith [hsquare])
    have : u = 0 := Subtype.ext hnorm
    simpa [this] using hu.symm
  apply hsym.isSelfAdjoint_of_range_eq_top hdense
  · apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨u, hu⟩ := hplus y
    exact ⟨⟨u, u.property, by simp⟩, hu⟩
  · apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨u, hu⟩ := fermionic_resolvent R Z (-1) (by norm_num) y
    refine ⟨⟨u, u.property, by simp⟩, ?_⟩
    change A u - I • (u : FermionicSpace N) = y
    exact (sub_I_smul_eq (A u) (u : FermionicSpace N)).trans hu

end QM.Schrodinger.HVZ
