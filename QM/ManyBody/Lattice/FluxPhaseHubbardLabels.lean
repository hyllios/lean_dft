/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.FluxPhaseHubbardMinimum
import QM.ManyBody.ModeRotation
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Hubbard energies in an arbitrary site ordering

Second quantization of a permutation of the spin orbitals preserves the physical
charge, norm and energy. This lets successive reflections use different cuts.

## Main results

* `exists_relabelled_hubbard_trial` transports a half-filled physical trial state.
* `hubbardEnergy_in_chart` evaluates the Hamiltonian in spatial mode order.
-/

namespace QM.ManyBody

open Matrix Finset Complex

variable {V q : Type*} [Fintype V] {M N K : ℕ}

private noncomputable def occupationShift (i : Fin K) := num i - (2⁻¹ : ℂ) • 1

/-- Hubbard hopping and interaction in the specified numbering of the two spin orbitals per site. -/
noncomputable def labelledHubbard (f : Bool × V → Fin K) (T : Matrix V V ℂ) (U : V → ℝ) :
    FockOp K :=
  (∑ σ : Bool, ∑ x, ∑ y, T x y • (cre (f (σ, x)) * ann (f (σ, y)))) +
  ∑ x, (U x : ℂ) • (occupationShift (f (true, x)) * occupationShift (f (false, x)))

/-- Physical expectation in the specified mode ordering. -/
noncomputable def labelledHubbardEnergy (f : Bool × V → Fin K) (T : Matrix V V ℂ) (U : V → ℝ)
    (Ψ : Fock K) : ℝ := (inner ℂ Ψ (toFockCLM (labelledHubbard f T U) Ψ)).re

/-- The usual spin-major ordering yields the library's magnetic Hubbard Hamiltonian. -/
theorem labelledHubbard_spin_order (T : Matrix (Fin N) (Fin N) ℂ) (U : Fin N → ℝ) :
    labelledHubbard (fun p => mirrorOrbital p.1 p.2) T U = magneticHubbardPH T U := by
  simp [labelledHubbard, magneticHubbardPH, hubbardHamPH, spinOneBody, mirrorOrbital,
    occupationShift, Fintype.sum_bool, Finset.sum_add_distrib, add_comm]

private lemma permUnitary (s : Equiv.Perm (Fin K)) : s.permMatrix ℂ ∈ unitaryGroup (Fin K) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul]
  simp

private lemma perm_conj_H (f g : Bool × V ≃ Fin K) (T : Matrix V V ℂ) (U : V → ℝ) :
    let P := modeRot (Equiv.Perm.permMatrix ℂ (g.symm.trans f))
    P * labelledHubbard f T U * Pᴴ = labelledHubbard g T U := by
  let s : Equiv.Perm _ := g.symm.trans f
  let P := modeRot (s.permMatrix ℂ)
  have hu := permUnitary s
  have inv : Pᴴ * P = 1 := modeRot_conjTranspose_mul hu
  have unit : P * Pᴴ = 1 := modeRot_mul_conjTranspose hu
  have prod (A B : FockOp K) : P * (A * B) * Pᴴ = (P * A * Pᴴ) * (P * B * Pᴴ) := by
    calc _ = P * A * (Pᴴ * P) * B * Pᴴ := by rw [inv, mul_one]; simp only [Matrix.mul_assoc]
         _ = _ := by simp only [Matrix.mul_assoc]
  have hcre (i : Bool × V) : P * cre (f i) * Pᴴ = cre (g i) := by
    rw [show P = modeRot (s.permMatrix ℂ) from rfl, modeRot_mul_cre hu]
    have hcol (j : Fin K) : s.permMatrix ℂ j (f i) = if j = g i then 1 else 0 := by
      change s.toPEquiv.toMatrix j (f i) = _
      rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
      by_cases hj : j = g i
      · subst j; simp [s]
      · have hn : s j ≠ f i := by
          intro h
          have ht : g.symm j = i := f.injective h
          exact hj ((g.symm_apply_eq).mp ht)
        simp [hj, hn, Ne.symm hn]
    simp only [hcol, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hann (i : Bool × V) : P * ann (f i) * Pᴴ = ann (g i) := by
    simpa [ann, conjTranspose_mul, Matrix.mul_assoc] using congrArg Matrix.conjTranspose (hcre i)
  have hon (i : Bool × V) : P * occupationShift (f i) * Pᴴ = occupationShift (g i) := by
    simp only [occupationShift, num, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, unit, prod, hcre, hann]
  change P * _ * Pᴴ = _
  simp only [labelledHubbard, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, prod, hcre, hann, hon]

/-- Every normalized half-filled trial energy can be realized after any permutation of the modes. -/
theorem exists_relabelled_hubbard_trial (f g : Bool × V ≃ Fin (M + M)) (T : Matrix V V ℂ)
    (U : V → ℝ) {Ψ : Fock (M + M)} (hΨ : HalfFilledTrial Ψ) :
    ∃ Φ, HalfFilledTrial Φ ∧ labelledHubbardEnergy g T U Φ = labelledHubbardEnergy f T U Ψ := by
  let s : Equiv.Perm _ := g.symm.trans f
  let u := s.permMatrix ℂ
  let P := modeRot u
  have hu := permUnitary s
  have trial (v : Fock (M + M)) : HalfFilledTrial v ↔ IsNState M v := by
    rw [HalfFilledTrial, IsNState, numSector, Module.End.mem_eigenspace_iff]
    exact and_comm
  refine ⟨modeRotOp u Ψ, (trial _).mpr (((trial _).mp hΨ).modeRotOp hu), ?_⟩
  have hc : labelledHubbard g T U * P = P * labelledHubbard f T U := by
    have hh := perm_conj_H f g T U
    change P * _ * Pᴴ = _ at hh
    rw [← hh, Matrix.mul_assoc, show Pᴴ * P = 1 from modeRot_conjTranspose_mul hu, mul_one]
  have he := congrArg (fun A : FockOp (M + M) => toFockCLM A Ψ) hc
  change toFockCLM (labelledHubbard g T U * P) Ψ = toFockCLM (P * labelledHubbard f T U) Ψ at he
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp] at he
  unfold labelledHubbardEnergy
  change (inner ℂ (modeRotOp u Ψ) (toFockCLM (labelledHubbard g T U) (toFockCLM P Ψ))).re = _
  rw [he]
  exact congrArg Complex.re (ContinuousLinearMap.inner_map_map_of_mem_unitary
    (modeRotOp_mem_unitary hu) Ψ (toFockCLM (labelledHubbard f T U) Ψ))

/-- The two spin orbitals on one half in spin-major order. -/
noncomputable def spinOrbitalEquiv (n : ℕ) : Bool × Fin n ≃ Fin (n + n) :=
  Equiv.ofBijective (fun p => mirrorOrbital p.1 p.2) <| by
    constructor
    · rintro ⟨s, i⟩ ⟨t, j⟩ h
      cases s <;> cases t
      · exact Prod.ext rfl (dnM_injective h)
      · exact (upM_ne_dnM _ _ h.symm).elim
      · exact (upM_ne_dnM _ _ h).elim
      · exact Prod.ext rfl (upM_injective h)
    · intro k
      rcases upM_or_dnM k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨(true, i), rfl⟩
      · exact ⟨(false, i), rfl⟩

/-- Number the spin orbitals with the entire left half preceding the right half. -/
noncomputable def cutOrbitalEquiv (e : Fin N ⊕ Fin N ≃ V) : Bool × V ≃ Fin ((N + N) + (N + N)) :=
  ((Equiv.prodCongr (Equiv.refl Bool) e.symm).trans (Equiv.prodSumDistrib _ _ _)).trans
    (((spinOrbitalEquiv N).sumCongr (spinOrbitalEquiv N)).trans finSumFinEquiv)

omit [Fintype V] in
private lemma cut_inl (e : Fin N ⊕ Fin N ≃ V) (σ : Bool) (x : Fin N) :
    cutOrbitalEquiv e (σ, e (.inl x)) = upM (mirrorOrbital σ x) := by
  simp only [cutOrbitalEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply, Equiv.symm_apply_apply]
  rfl

omit [Fintype V] in
private lemma cut_inr (e : Fin N ⊕ Fin N ≃ V) (σ : Bool) (x : Fin N) :
    cutOrbitalEquiv e (σ, e (.inr x)) = dnM (mirrorOrbital σ x) := by
  simp only [cutOrbitalEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply, Equiv.symm_apply_apply]
  rfl

-- heartbeats: expanding both finite site sums produces four physical hopping blocks.
set_option maxHeartbeats 850000 in
private lemma labelled_chart (e : Fin N ⊕ Fin N ≃ V) (A C : Matrix (Fin N) (Fin N) ℂ)
    (r : Fin N → ℂ) (T : Matrix V V ℂ) (U : V → ℝ) (u : Fin N → ℝ)
    (ht : T.submatrix e e = mirrorHop A C r)
    (hl : ∀ i, U (e (.inl i)) = u i) (hr : ∀ i, U (e (.inr i)) = u i) :
    labelledHubbard (cutOrbitalEquiv e) T U = spatialHubbard A C r u := by
  have h (x y : Fin N ⊕ Fin N) : T (e x) (e y) = mirrorHop A C r x y :=
    congrFun (congrFun ht x) y
  have sumV (f : V → FockOp ((N + N) + (N + N))) : ∑ x, f x =
      (∑ i, f (e (.inl i))) + ∑ i, f (e (.inr i)) := by
    rw [← e.sum_comp f, Fintype.sum_sum_type]
  unfold labelledHubbard
  simp_rw [sumV]
  simp only [cut_inl, cut_inr, h, mirrorHop, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, diagonal_apply, Pi.star_apply, hl, hr]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [spatialHubbard, embeddedHubbard, Finset.sum_add_distrib]
  abel

theorem hubbardEnergy_in_chart (e : Fin N ⊕ Fin N ≃ V) (A C : Matrix (Fin N) (Fin N) ℂ)
    (r : Fin N → ℂ) (T : Matrix V V ℂ) (U : V → ℝ) (u : Fin N → ℝ)
    (ht : T.submatrix e e = mirrorHop A C r)
    (hl : ∀ i, U (e (.inl i)) = u i) (hr : ∀ i, U (e (.inr i)) = u i)
    (Ψ : Fock ((N + N) + (N + N))) :
    labelledHubbardEnergy (cutOrbitalEquiv e) T U Ψ = spatialHubbardEnergy A C r u Ψ := by
  rw [labelledHubbardEnergy, labelled_chart e A C r T U u ht hl hr, EuclideanSpace.inner_eq_star_dotProduct]
  simp [spatialHubbardEnergy, dotProduct, mul_comm, toFockCLM]

end QM.ManyBody
