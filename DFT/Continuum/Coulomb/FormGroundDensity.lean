/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.GroundDensity

/-!
# The pure-state molecular ground-density equality on H¹

## Main results

At a normalized fermionic ground state the internal energy is the least among
all antisymmetric H¹ states of the same density. It is also the Lieb supremum
for the full form-domain search, attained by the nuclear field.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ MeasureTheory

namespace DFT.Continuum.Coulomb

variable {N K : ℕ}

/-- A normalized spinless fermionic state of finite kinetic energy. -/
structure MolecularFormTrial (N : ℕ) where
  state : FermionicSpace N
  memH1 : state.val ∈ SobolevSubmodule (N * 3) 1
  normalized : ‖state‖ = 1

/-- Inclusion of the molecular operator domain in the form domain. -/
def MolecularTrial.toFormTrial (u : MolecularTrial N) : MolecularFormTrial N :=
  ⟨u.state, SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2) u.memH2, u.normalized⟩

namespace MolecularFormTrial

variable (u : MolecularFormTrial N)

/-- The one-particle number density of a form-domain trial. -/
noncomputable def density := oneDensity u.state.val

/-- The weak-gradient kinetic energy plus the electron pair-repulsion integral. -/
noncomputable def internalEnergy : ℝ := formKinetic u.memH1 +
  ∫ x, MolecularTrial.repulsion x * ‖u.state.val x‖ ^ 2

/-- On H² the form-domain internal energy recovers the operator-domain internal energy. -/
theorem _root_.DFT.Continuum.Coulomb.MolecularTrial.internalEnergy_toFormTrial
    (w : MolecularTrial N) : w.toFormTrial.internalEnergy = w.internalEnergy := by
  let Q := molecule N (K := 0) Fin.elim0 Fin.elim0
  have h₂ : w.state.val ∈ Q.kineticOperator.closure.domain := by
    rw [kineticOperator_closure_domain]; exact w.memH2
  exact congrArg (· + ∫ x, MolecularTrial.repulsion x * ‖w.state.val x‖ ^ 2)
    (formKinetic_eq_expectation Q rfl w.toFormTrial.memH1 h₂)

/-- Variational inequality for the internal energy on the entire molecular form domain. -/
theorem energy_le (R : Fin K → R3) (Z : Fin K → ℝ) :
    fermionicEnergy R Z N ≤ u.internalEnergy + ∫ r, nuclearPotential R Z r * u.density r := by
  have h := fermionicEnergy_le_form R Z u.memH1 u.state.property u.normalized
  obtain ⟨hn, _, he⟩ := nuclear_density_pairing R Z u.memH1 Filter.EventuallyEq.rfl
  have hr : Integrable fun x => MolecularTrial.repulsion x * ‖u.state.val x‖ ^ 2 := by
    simpa [molecule, molecularPotential, MolecularTrial.repulsion] using
      molecularPotential_integrable (K := 0) Fin.elim0 Fin.elim0 u.memH1
  change _ ≤ _ + ∫ x, ((∑ i, nuclearPotential R Z (pos i x)) + MolecularTrial.repulsion x) * _ at h
  simp_rw [add_mul] at h
  rw [integral_add hn hr, he, add_comm (∫ r, nuclearPotential R Z r * _) _, ← add_assoc] at h
  exact h

end MolecularFormTrial

/-- One-body fields pairing absolutely with every form-domain trial density. -/
def MolecularFormPotential (N : ℕ) := {v : R3 → ℝ // ∀ u : MolecularFormTrial N,
  Integrable fun r => v r * u.density r}

/-- The pure-state variational energy over all normalized antisymmetric H¹ states. -/
noncomputable def molecularFormEnergy (v : MolecularFormPotential N) : EReal :=
  ⨅ u : MolecularFormTrial N, ((u.internalEnergy + ∫ r, v.val r * u.density r : ℝ) : EReal)

/-- The nuclear potential as a form-domain external field. -/
noncomputable def nuclearFormField (N : ℕ) (R : Fin K → R3) (Z : Fin K → ℝ) :
    MolecularFormPotential N :=
  ⟨nuclearPotential R Z, fun u =>
    (nuclear_density_pairing R Z u.memH1 Filter.EventuallyEq.rfl).2.1⟩

/-- The full H¹ variational energy in a nuclear field equals the spectral ground energy. -/
theorem molecularFormEnergy_nuclear (N : ℕ) (R : Fin K → R3) (Z : Fin K → ℝ) :
    molecularFormEnergy (nuclearFormField N R Z) = (fermionicEnergy R Z N : EReal) := by
  apply le_antisymm
  · rw [← molecularTrialEnergy_nuclear N R Z]
    refine le_iInf fun w => ?_
    have h := iInf_le (fun u : MolecularFormTrial N =>
      ((u.internalEnergy + ∫ r, nuclearPotential R Z r * u.density r : ℝ) : EReal)) w.toFormTrial
    rw [w.internalEnergy_toFormTrial] at h
    exact h
  · exact le_iInf fun u => EReal.coe_le_coe_iff.mpr (u.energy_le R Z)

/-- At any normalized molecular ground eigenstate, the internal energy is both the
minimum over H¹ trials of the same density and the maximum dual value over form fields. -/
theorem MolecularTrial.ground_density_form_eq (u : MolecularTrial N)
    (R : Fin K → R3) (Z : Fin K → ℝ)
    (he : fermionicHamiltonian R Z N (u.operatorVector R Z) =
      (fermionicEnergy R Z N : ℂ) • u.state) :
    IsLeast {e | ∃ w : MolecularFormTrial N, w.density =ᵐ[volume] u.density ∧ e = w.internalEnergy}
      u.internalEnergy ∧
    IsGreatest (Set.range fun v : MolecularFormPotential N =>
      molecularFormEnergy v - ((∫ r, v.val r * u.density r : ℝ) : EReal))
      (u.internalEnergy : EReal) := by
  let v := nuclearFormField N R Z
  let pair (ρ : R3 → ℝ) := ∫ r, nuclearPotential R Z r * ρ r
  have attained : fermionicEnergy R Z N = u.internalEnergy + pair u.density := by
    have h := u.expectation_eq R Z
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, u.normalized] at h
    simpa [pair] using h
  constructor
  · refine ⟨⟨u.toFormTrial, Filter.EventuallyEq.rfl, u.internalEnergy_toFormTrial.symm⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hp : pair w.density = pair u.density :=
      integral_congr_ae (hw.mono fun r hr => by simp [hr])
    have h : fermionicEnergy R Z N ≤ w.internalEnergy + pair w.density := w.energy_le R Z
    linarith
  · refine ⟨⟨v, ?_⟩, ?_⟩
    · change molecularFormEnergy (nuclearFormField N R Z) - (pair u.density : EReal) = _
      rw [molecularFormEnergy_nuclear, attained, ← EReal.coe_sub, add_sub_cancel_right]
    · rintro _ ⟨w, rfl⟩
      apply General.sub_coe_le.mpr
      have h := iInf_le (fun a : MolecularFormTrial N =>
        ((a.internalEnergy + ∫ r, w.val r * a.density r : ℝ) : EReal)) u.toFormTrial
      rwa [u.internalEnergy_toFormTrial] at h

/-- Binding supplies a normalized ground eigenstate attaining the full H¹ minimum and dual. -/
theorem fermionic_ground_density_form_lieb (R : Fin K → R3) (Z : Fin K → ℝ) (n : ℕ)
    (hZ : (n : ℝ) < ∑ k, Z k) :
    ∃ u : MolecularTrial (n + 1),
      fermionicHamiltonian R Z (n + 1) (u.operatorVector R Z) =
          (fermionicEnergy R Z (n + 1) : ℂ) • u.state ∧
      IsLeast {e | ∃ w : MolecularFormTrial (n + 1), w.density =ᵐ[volume] u.density ∧
        e = w.internalEnergy} u.internalEnergy ∧
      IsGreatest (Set.range fun v : MolecularFormPotential (n + 1) =>
        molecularFormEnergy v - ((∫ r, v.val r * u.density r : ℝ) : EReal))
        (u.internalEnergy : EReal) := by
  obtain ⟨u, he, -⟩ := fermionic_ground_density_lieb R Z n hZ
  exact ⟨u, he, u.ground_density_form_eq R Z he⟩

end DFT.Continuum.Coulomb
