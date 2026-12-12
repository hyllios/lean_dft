/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.HydrogenLower
import QM.Schrodinger.HVZ.HydrogenIonDomain
import QM.Schrodinger.HVZ.SchwartzCore

/-!
# The atomic threshold in the neutral hydrogen channel

The sharp Coulomb form bound and the closed-operator action on the Slater
orbital give the exact ground energy of one electron at one proton.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QuantumMechanics MeasureTheory SchwartzMap Filter
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Hatom" => molecule 1 ![(0:E)] (fun _ => 1)

lemma hydrogen_atomic_potential (x : Space 3) : (Hatom).potential x = -‖x‖⁻¹ := by
  have hp : pos (0 : Fin 1) x = Space.basis.repr x := by
    ext j
    fin_cases j <;> simp [pos, coord, idx, Space.basis_inner] <;> rfl
  let : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} := ⟨fun p =>
    (lt_irrefl p.1.1) ((Subsingleton.elim p.1.2 p.1.1) ▸ p.2)⟩
  simp [molecule_potential_eq,molecularPotential,hp,div_eq_mul_inv]

/-- A nonzero 1s eigenvector of the closed hydrogen Hamiltonian. -/
theorem atomic_ground_eigenvector :
    ∃ ψ : (Hatom).hamiltonianOperator.closure.domain,
      (ψ : (Hatom).HS) ≠ 0 ∧
      ((ψ : (Hatom).HS) : Space 3 → ℂ) =ᵐ[volume] (fun x => (slater 0 x : ℂ)) ∧
      (Hatom).hamiltonianOperator.closure ψ = (-(1/2) : ℂ) • (ψ : (Hatom).HS) := by
  obtain ⟨ψ,hψ,hH⟩ := atomic_slater_graph Hatom _ (molecule_potential ..) rfl 0
    (by simpa only [sub_zero] using hydrogen_atomic_potential)
  refine ⟨ψ,?_,hψ,?_⟩
  · intro hn
    rw [hn] at hψ
    obtain ⟨x,hx⟩ := hψ.exists
    exact Complex.exp_ne_zero (-((‖x‖:ℝ):ℂ)) (by simpa [slater] using hx.symm)
  · apply Lp.ext
    filter_upwards [hH,hψ,Lp.coeFn_smul (-(1/2) : ℂ) (ψ : (Hatom).HS)] with x h h' hs
    rw [hs,Pi.smul_apply,h',h]
    push_cast
    rfl

/-- The unrestricted, one-electron, one-proton ground energy equals −1/2 Hartree. -/
theorem hydrogen_atomic_ground_energy : molEnergy 1 ![(0:E)] (fun _ => 1) = -(1/2) := by
  apply le_antisymm
  · obtain ⟨ψ,hn,_,hH⟩ := atomic_ground_eigenvector
    have h := formEnergy_mul_le (molecule_formValues_bddBelow ![(0:E)] (fun _ => 1) 1) ψ
    rw [hH,inner_smul_right,inner_self_eq_norm_sq_to_K] at h
    change molEnergy 1 ![(0:E)] (fun _ => 1) * _ ≤ _ at h
    change _ ≤ (-(1/2 : ℂ) * (‖(ψ : (Hatom).HS)‖ : ℂ)^2).re at h
    norm_num [pow_two,Complex.mul_re,Complex.mul_im] at h
    apply le_of_mul_le_mul_right (a := ‖(ψ : (Hatom).HS)‖^2)
    · nlinarith only [h]
    · exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  · apply le_molEnergy_of_schwartz
    intro f hn
    have low := hydrogen_lower_partialSqOf Space.basis Finset.univ 0 (by simp) f
    simp only [partialSqOf_univ_zero,Real.sqrt_sq (norm_nonneg _),← dB_apply] at low
    rw [integral_finsetSum _ (fun i _ => integrable_norm_sq_schwartz (dB i f)),hn] at low
    simp only [kinForm,potForm,hydrogen_atomic_potential,neg_mul,integral_neg,div_eq_inv_mul] at low ⊢
    linarith only [low]

end QM.Dispersion
