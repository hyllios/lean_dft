/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.HubbardParticleHole
import QM.ManyBody.Lattice.FluxPhaseReflection

/-!
# Hubbard hopping phases and particle–hole reflection

The complex hopping Hamiltonian specializes to the existing particle–hole symmetric
Hubbard Hamiltonian on real hoppings. In a spatial ordering of the modes, the two
halves are indexed by `upM` and `dnM`. The latter half is changed from particles to
holes, including both spin orbitals of each site on that half.

## Main results

* `ph_cut_hopping` computes the boundary term under the right particle–hole transformation.
* `ph_cut_onsite` proves invariance of the centered interaction on a right-hand site.
* `spatialHole_half_filling` identifies the physical charge sector of the reflected trials.
-/

namespace QM.ManyBody

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {M : ℕ}

/-- The particle–hole symmetric Hubbard Hamiltonian for complex Peierls hoppings. -/
noncomputable def magneticHubbardPH (t : Matrix (Fin M) (Fin M) ℂ) (U : Fin M → ℝ) :
    FockOp (M + M) :=
  spinOneBody t t + hubbardHamPH 0 U

theorem magneticHubbardPH_real (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    magneticHubbardPH (t.map Complex.ofReal) U = hubbardHamPH t U := by
  simp [magneticHubbardPH, hubbardHamPH, spinOneBody]

theorem magneticHubbardPH_isHermitian {t : Matrix (Fin M) (Fin M) ℂ} (ht : t.IsHermitian)
    (U : Fin M → ℝ) : (magneticHubbardPH t U).IsHermitian :=
  (spinOneBody_isHermitian_of ht ht).add (hubbardHamPH_isHermitian (by rfl) U)

/-- A cut bond becomes simultaneous creation or simultaneous annihilation of the two
mirror modes. The two coefficients retain their complex conjugacy. -/
theorem ph_cut_hopping (i : Fin M) (z : ℂ) :
    let P := phDn (univ : Finset (Fin M))
    P * (z • (cre (upM i) * ann (dnM i)) + star z • (cre (dnM i) * ann (upM i))) * Pᴴ =
      z • (cre (upM i) * cre (dnM i)) + star z • (ann (dnM i) * ann (upM i)) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, phDn_conj_mul,
    phDn_cre_upM, phDn_ann_upM, phDn_cre_dnM, phDn_ann_dnM, sublatticeSign, mem_univ,
    ite_true, one_smul]

/-- At zero on-site potential, a right hopping acquires a minus sign and reverses its
indices under particle–hole conjugation. This holds for every complex bond amplitude. -/
theorem ph_cut_right_hop {i j : Fin M} (hij : i ≠ j) (z : ℂ) :
    let P := phDn (univ : Finset (Fin M))
    P * (z • (cre (dnM i) * ann (dnM j))) * Pᴴ = (-z) • (cre (dnM j) * ann (dnM i)) := by
  have h := ann_mul_cre_add (dnM i) (dnM j)
  rw [ite_eq_right (dnM_injective.ne hij)] at h
  simp only [Matrix.mul_smul, Matrix.smul_mul, phDn_conj_mul, phDn_cre_dnM, phDn_ann_dnM,
    sublatticeSign, mem_univ, ite_true, one_smul, eq_neg_of_add_eq_zero_left h, smul_neg, neg_smul]

/-- Both spin occupations on a right-hand site are complemented. Their two centered
factors change sign together, so the interaction is preserved for either sign of `U`. -/
theorem ph_cut_onsite (i j : Fin M) (U : ℝ) :
    let P := phDn (univ : Finset (Fin M))
    let N := fun k : Fin M => num (dnM k) - (2⁻¹ : ℂ) • 1
    P * ((U : ℂ) • (N i * N j)) * Pᴴ = (U : ℂ) • (N i * N j) := by
  let P := phDn (univ : Finset (Fin M))
  have hf (k : Fin M) : P * (num (dnM k) - (2⁻¹ : ℂ) • 1) * Pᴴ =
      -(num (dnM k) - (2⁻¹ : ℂ) • 1) := by
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      phDn_num_dnM, phDn_mul_conjTranspose]
    module
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul, phDn_conj_mul, hf, hf, neg_mul_neg]

/-- Coefficients in a spatial particle–hole basis with both spin orbitals
on the reflected half changed into holes. -/
noncomputable def spatialHoleCoefficients (Ψ : Fock (M + M)) : FockOp M :=
  fun u v => (phDn univ *ᵥ Ψ.ofLp) (spinConf u v)

lemma commute_number_iff (W : FockOp M) :
    Commute W numTot ↔ ∀ u v, W u v ≠ 0 → u.card = v.card := by
  have hd : (numTot : FockOp M) = diagonal (fun u => (u.card : ℂ)) := by
    refine ext_of_mulVec fun v => funext fun u => ?_
    rw [numTot_mulVec, mulVec_diagonal]
  rw [hd]
  constructor
  · intro h u v hn
    have e := congrFun (congrFun h.eq u) v
    rw [mul_diagonal, diagonal_mul, mul_comm (W u v)] at e
    exact_mod_cast (mul_right_cancel₀ hn e).symm
  · intro h
    apply Matrix.ext
    intro u v
    rw [mul_diagonal, diagonal_mul]
    by_cases hw : W u v = 0
    · simp [hw]
    · rw [h u v hw, mul_comm]

/-- At physical half filling the coefficient matrix of the right-hole transform
commutes with the number operator on one half, and conversely. -/
theorem spatialHole_half_filling (Ψ : Fock (M + M)) :
    Ψ ∈ numSector (M + M) M ↔ Commute (spatialHoleCoefficients Ψ) numTot := by
  rw [mem_numSector_iff, commute_number_iff]
  have eval (u v : Finset (Fin M)) :
      spatialHoleCoefficients Ψ u v = dnPhase univ v * Ψ (spinConf u vᶜ) :=
    phDn_mulVec univ Ψ.ofLp u v
  constructor
  · intro h u v hv
    rw [eval] at hv
    have he := h _ (right_ne_zero_of_mul hv)
    rw [card_spinConf] at he
    have hc := v.card_add_card_compl
    rw [Fintype.card_fin] at hc
    omega
  · intro h w hw
    rw [← spinConf_parts w] at hw ⊢
    let u := upPart w
    let v := dnPart w
    have hn : spatialHoleCoefficients Ψ u vᶜ ≠ 0 := by
      rw [eval, compl_compl]
      exact mul_ne_zero (dnPhase_ne_zero _ _) hw
    have he := h u vᶜ hn
    change (spinConf u v).card = M
    rw [card_spinConf, he, Finset.card_compl_add_card, Fintype.card_fin]

/-- Both polar trial states of a half-filled Fock wavefunction satisfy the
right-hole number constraint. -/
theorem spatialHole_trial_charge {Ψ : Fock (M + M)} (h : Ψ ∈ numSector (M + M) M) :
    let W := spatialHoleCoefficients Ψ
    Commute (CFC.sqrt (W * Wᴴ)) numTot ∧ Commute (CFC.sqrt (Wᴴ * W)) numTot :=
  spatialReflection_charge numTot_isHermitian ((spatialHole_half_filling Ψ).mp h)

end QM.ManyBody
