/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Coulomb.GroundDensity
import ForMathlib.Analysis.InnerProductSpace.Attainment

/-! # The fermionic ground space at every maximizing nuclear field -/

noncomputable section

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Set Filter

namespace DFT.Continuum.Coulomb.Reconstruction

variable {N K J : ℕ} {R : Fin K → Kato.R3} {Z : Fin K → ℝ}
  {S : Fin J → Kato.R3} {W : Fin J → ℝ} {u : MolecularTrial N} {ρ : Kato.R3 → ℝ}

/-- A ground eigenstate in the antisymmetric sector. -/
def Ground (u : MolecularTrial N) (R : Fin K → Kato.R3) (Z : Fin K → ℝ) :=
  fermionicHamiltonian R Z N (u.operatorVector R Z) = (fermionicEnergy R Z N : ℂ) • u.state

/-- A nuclear field saturates the molecular Lieb dual at the supplied density. -/
def Saturates (N : ℕ) (ρ : Kato.R3 → ℝ) (R : Fin K → Kato.R3) (Z : Fin K → ℝ) :=
  ((fermionicEnergy R Z N - ∫ r, nuclearPotential R Z r * ρ r : ℝ) : EReal) =
    molecularLieb (N := N) (fun v ↦ ∫ r, v.val r * ρ r)

lemma Saturates.congr (h : Saturates N ρ R Z) {σ : Kato.R3 → ℝ} (he : ρ =ᵐ[volume] σ) :
    Saturates N σ R Z := by
  have hp (f : Kato.R3 → ℝ) : (∫ r, f r * σ r) = ∫ r, f r * ρ r :=
    integral_congr_ae (he.mono fun _ hr ↦ by simp [hr])
  unfold Saturates
  simp_rw [hp]
  exact h

lemma Ground.attains (h : Ground u R Z) : Saturates N u.density R Z := by
  have he := u.expectation_eq R Z
  unfold Ground at h
  rw [h, inner_smul_right u.state u.state (fermionicEnergy R Z N : ℂ),
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u.state, u.normalized] at he
  rw [Saturates, (u.ground_density_eq R Z h).1, EReal.coe_eq_coe_iff]
  apply sub_eq_iff_eq_add.mpr
  simpa using he

/-- Ground-state degeneracy is allowed. The same vector minimizes at any maximizing field. -/
theorem Ground.transfer (h : Ground u R Z) (hg : Saturates N u.density S W) : Ground u S W := by
  rw [Saturates, (u.ground_density_eq R Z h).1, EReal.coe_eq_coe_iff, sub_eq_iff_eq_add] at hg
  refine ForMathlib.eigen_of_form_eq (isSelfAdjoint_fermionicHamiltonian S W N)
    (fermionicEnergy_mul_le S W) (u.operatorVector S W) ?_
  change (inner ℂ u.state (fermionicHamiltonian S W N (u.operatorVector S W))).re =
    fermionicEnergy S W N * ‖u.state‖ ^ 2
  rw [u.expectation_eq, u.normalized, one_pow, mul_one, hg]

end DFT.Continuum.Coulomb.Reconstruction
end
