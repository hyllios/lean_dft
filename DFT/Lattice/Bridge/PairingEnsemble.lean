/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.PairedSiteDensities
import DFT.Scope.Thermal

/-!
# Ensemble representability of the paired-site data

## Main results

* `full_rank_witness` realizes the interacting charges and anomalous matrix.
* `ensemble_exists` gives a representing ground-state ensemble at any fixed
  internal Hamiltonian, including prescribed hopping.
* `zero_hopping_scalar` forces every representing source-only Hamiltonian
  to be scalar.
-/

namespace DFT.Lattice.Bridge.PairedSites

open Matrix QM.ManyBody Pairing DFT.Scope
open scoped ComplexOrder
noncomputable section

private abbrev Config := Finset (Fin 4)

/-- The four paired amplitudes of the rank-one term in the witness. -/
def z : Config → ℂ :=
  (24 : ℂ) • Pi.single ∅ 1 + (26 : ℂ) • Pi.single {0, 1} 1 +
    (44 : ℂ) • Pi.single {2, 3} 1 + (66 : ℂ) • Pi.single {0, 1, 2, 3} 1

/-- Adding the identity fills every direction, including singly occupied states. -/
def witness : FockOp 4 := (1 / 7560 : ℝ) • (1 + vecMulVec z (star z))

/-- The measured observables of the interacting ground state. -/
def Matches (ρ : FockOp 4) : Prop :=
  trv countA ρ = (siteA ground).re ∧ trv countB ρ = (siteB ground).re ∧
  pairingMatrix ρ = pairingMatrix (fockDensity ground)

private lemma z_dot (x : Config → ℂ) :
    star z ⬝ᵥ x = 24 * x ∅ + 26 * x {0, 1} + 44 * x {2, 3} + 66 * x {0, 1, 2, 3} := by
  have he : star z = z := by
    funext s
    simp [z, Pi.single_apply, apply_ite (star : ℂ → ℂ)]
  rw [he, z]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul]

private lemma witness_trace (A : FockOp 4) :
    (witness * A).trace = (A.trace + star z ⬝ᵥ A *ᵥ z) / 7560 := by
  rw [witness, Matrix.smul_mul, trace_smul, Matrix.add_mul, Matrix.one_mul,
    trace_add, trace_mul_comm (vecMulVec _ _), mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
    Complex.real_smul]
  push_cast
  ring

private lemma trace_id : (1 : FockOp 4).trace = 16 := by
  norm_num [trace_one, Fintype.card_finset]

private lemma trace_num (i : Fin 4) : (num i).trace = 8 := by
  have h := congrArg trace (ann_mul_cre_add i i)
  rw [trace_add, trace_mul_comm (ann i), ite_eq_left rfl, trace_id] at h
  unfold num
  linear_combination h / 2

lemma trace_pair (i j : Fin 4) : (ann i * ann j).trace = 0 := by
  have h := congrArg trace (ann_mul_ann_add i j)
  rw [trace_add, trace_mul_comm (ann j), trace_zero] at h
  linear_combination h / 2

private lemma charges :
    trv countA witness = 4 / 3 ∧ trv countB witness = 5 / 3 := by
  unfold countA countB trv
  rw [witness_trace, witness_trace, trace_add, trace_add]
  norm_num [trace_num, add_mulVec, z_dot, num_mulVec, z, Pi.single_apply,
    Finset.ext_iff, Fin.forall_fin_succ, Complex.div_re, Complex.normSq_ofNat]

set_option maxHeartbeats 800000 in -- heartbeats: evaluate the full complex anomalous matrix.
private lemma pairing : pairingMatrix witness = onsite (7 / 15) (11 / 30) := by
  ext i j
  change (witness * (ann i * ann j)).trace = _
  rw [witness_trace, trace_pair, zero_add, ← mulVec_mulVec, z_dot]
  fin_cases i <;> fin_cases j <;>
    norm_num [onsite, ann_mulVec, jwSign, below, Finset.filter_insert, Finset.filter_singleton,
      z, Pi.single_apply, Finset.ext_iff, Fin.forall_fin_succ]

theorem full_rank_witness : witness.PosDef ∧ witness ∈ densMats ∧ Matches witness := by
  have h : witness.PosDef :=
    (PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star z)).smul
      (by norm_num : (0 : ℝ) < 1 / 7560)
  refine ⟨h, ⟨h.posSemidef, ?_⟩, ?_⟩
  · have ht := witness_trace 1
    rw [Matrix.mul_one, one_mulVec, trace_id, z_dot] at ht
    rw [ht]
    norm_num [z, Pi.single_apply, Finset.ext_iff, Fin.forall_fin_succ]
  · rw [Matches, site_densities.1, site_densities.2, anomalous_density, pairing]
    norm_num [charges.1, charges.2, Complex.div_re, Complex.normSq_ofNat]

/-- Two site potentials and two real components per ordered pair of modes. -/
abbrev Source := Bool ⊕ ((Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4))

private def quad (A : FockOp 4) := A + Aᴴ

private def observable : Source → FockOp 4
  | .inl false => countA
  | .inl true => countB
  | .inr (.inl (i, j)) => quad (ann i * ann j)
  | .inr (.inr (i, j)) => quad ((-Complex.I) • (ann i * ann j))

private lemma quad_hermitian (A : FockOp 4) : (quad A).IsHermitian := by
  rw [IsHermitian, quad, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

/-- Add site potentials and complex pair sources to a fixed Hermitian operator. -/
def scScope (T : FockOp 4) (hT : T.IsHermitian) : Scope ℂ Config Source where
  H0 := T
  B := observable
  isHermitian_H0 := hT
  isHermitian_B := by
    rintro (_ | (⟨i, j⟩ | ⟨i, j⟩))
    · rename_i b
      cases b
      · exact (num_isHermitian 0).add (num_isHermitian 1)
      · exact (num_isHermitian 2).add (num_isHermitian 3)
    · exact quad_hermitian _
    · exact quad_hermitian _

private lemma quad_re {ρ : FockOp 4} (hρ : ρ ∈ densMats) (A : FockOp 4) :
    trv (quad A) ρ = 2 * (ρ * A).trace.re := by
  have he : (ρ * Aᴴ).trace = star (ρ * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hρ.1.isHermitian.eq, trace_mul_comm]
  change ((ρ * (A + Aᴴ)).trace).re = _
  rw [Matrix.mul_add, trace_add, he]
  simp [two_mul]

private lemma quad_im {ρ : FockOp 4} (hρ : ρ ∈ densMats) (A : FockOp 4) :
    trv (quad ((-Complex.I) • A)) ρ = 2 * (ρ * A).trace.im := by
  rw [quad_re hρ, Matrix.mul_smul, trace_smul, smul_eq_mul]
  simp [Complex.mul_re]

/-- The measured quadratures determine all complex pair entries. -/
theorem dens_eq_iff (T : FockOp 4) (hT : T.IsHermitian) {ρ τ : FockOp 4}
    (hr : ρ ∈ densMats) (hw : τ ∈ densMats) :
    (scScope T hT).dens ρ = (scScope T hT).dens τ ↔
      trv countA ρ = trv countA τ ∧ trv countB ρ = trv countB τ ∧
        pairingMatrix ρ = pairingMatrix τ := by
  constructor
  · intro h
    refine ⟨congrFun h (.inl false), congrFun h (.inl true), ?_⟩
    ext i j
    apply Complex.ext
    · have h' := congrFun h (.inr (.inl (i, j)))
      change trv (quad (ann i * ann j)) ρ = trv (quad (ann i * ann j)) τ at h'
      rw [quad_re hr, quad_re hw] at h'
      exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h'
    · have h' := congrFun h (.inr (.inr (i, j)))
      change trv (quad ((-Complex.I) • (ann i * ann j))) ρ =
        trv (quad ((-Complex.I) • (ann i * ann j))) τ at h'
      rw [quad_im hr, quad_im hw] at h'
      exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h'
  · rintro ⟨h₁, h₂, h₃⟩
    funext k
    rcases k with (b | (⟨i, j⟩ | ⟨i, j⟩))
    · cases b
      · exact h₁
      · exact h₂
    · change trv (quad (ann i * ann j)) ρ = trv (quad (ann i * ann j)) τ
      rw [quad_re hr, quad_re hw]
      change 2 * (pairingMatrix ρ i j).re = 2 * (pairingMatrix τ i j).re
      rw [h₃]
    · change trv (quad ((-Complex.I) • (ann i * ann j))) ρ =
        trv (quad ((-Complex.I) • (ann i * ann j))) τ
      rw [quad_im hr, quad_im hw]
      change 2 * (pairingMatrix ρ i j).im = 2 * (pairingMatrix τ i j).im
      rw [h₃]

lemma data_iff (T : FockOp 4) (hT : T.IsHermitian) {ρ : FockOp 4} (hr : ρ ∈ densMats) :
    (scScope T hT).dens ρ = (scScope T hT).dens witness ↔ Matches ρ := by
  obtain ⟨_, hw, ha, hb, hp⟩ := full_rank_witness
  rw [Matches, ← ha, ← hb, ← hp]
  exact dens_eq_iff T hT hr hw

/-- The target remains fixed as the internal Hamiltonian varies. The representing
ground-state ensemble can depend on that Hamiltonian. -/
theorem ensemble_exists (T : FockOp 4) (hT : T.IsHermitian) :
    ∃ v Γ, (scScope T hT).IsEnsGS v Γ ∧ Matches Γ := by
  let S := scScope T hT
  obtain ⟨v, Γ, hg, hd, _⟩ := S.ensemble_vrep
    (S.mem_intrinsicInterior_of_posDef full_rank_witness.1 full_rank_witness.2.1)
  exact ⟨v, Γ, hg, (data_iff T hT hg.1).mp hd⟩

/-- With sources alone the witness has the same energy as any representing
ensemble. Its full rank forces the entire Fock space to be a ground space. -/
theorem zero_hopping_scalar {v : Source → ℝ} {Γ : FockOp 4}
    (hg : (scScope 0 isHermitian_zero).IsEnsGS v Γ) (hm : Matches Γ) :
    ∃ E : ℝ, (scScope 0 isHermitian_zero).ham v = (E : ℂ) • (1 : FockOp 4) := by
  let S := scScope 0 isHermitian_zero
  have hd : S.dens Γ = S.dens witness := (data_iff _ _ hg.1).mpr hm
  have h : S.IsEnsGS v witness := by
    refine ⟨full_rank_witness.2.1, ?_⟩
    rw [S.trv_ham, ← hd, show S.H0 = 0 from rfl]
    have he : trv (S.ham v) Γ = S.E v := hg.2
    rw [S.trv_ham, show S.H0 = 0 from rfl] at he
    simpa [trv] using he
  refine ⟨S.E v, full_rank_witness.1.isUnit.mul_right_cancel ?_⟩
  rw [Scope.IsEnsGS.ham_mul S h, Matrix.smul_mul, Matrix.one_mul]
  rfl

end

end DFT.Lattice.Bridge.PairedSites
