/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.DensityPairing
import DFT.Continuum.General.Lieb
import QM.Schrodinger.HVZ.FermionicFormBound

/-!
# Molecular constrained search at a bound fermionic ground density

## Main results

The normalized antisymmetric operator domain is common to all finite nuclear fields.
On this domain the molecular expectation splits into kinetic energy, pair repulsion
and the nuclear density pairing. This yields an attained constrained minimum and
an attained potential supremum at a ground density.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ MeasureTheory

namespace DFT.Continuum.Coulomb

variable {N K : ℕ}

/-- A normalized spinless fermionic trial state on the common molecular operator domain. -/
structure MolecularTrial (N : ℕ) where
  state : FermionicSpace N
  memH2 : state.val ∈ SobolevSubmodule (N * 3) 2
  normalized : ‖state‖ = 1

namespace MolecularTrial

variable (u : MolecularTrial N)

/-- The one-particle number density of the trial state. -/
noncomputable def density := oneDensity u.state.val

/-- Electron–electron Coulomb repulsion in configuration space. -/
noncomputable def repulsion (x : Space (N * 3)) : ℝ :=
  ∑ p : {p : Fin N × Fin N // p.1 < p.2}, 1 / ‖pos p.1.1 x - pos p.1.2 x‖

private noncomputable def freeSystem (N : ℕ) := molecule N (K := 0) Fin.elim0 Fin.elim0

private theorem memKinetic : u.state.val ∈ (freeSystem N).kineticOperator.closure.domain := by
  rw [kineticOperator_closure_domain]
  exact u.memH2

/-- The internal energy, given by the kinetic expectation and the pair-repulsion integral. -/
noncomputable def internalEnergy : ℝ :=
  (inner ℂ u.state.val ((freeSystem N).kineticOperator.closure ⟨_, u.memKinetic⟩)).re +
    ∫ x, repulsion x * ‖u.state.val x‖ ^ 2

variable (R : Fin K → R3) (Z : Fin K → ℝ)

private theorem memH1 : u.state.val ∈ SobolevSubmodule (N * 3) 1 :=
  SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2) u.memH2

private theorem memPotential : u.state.val ∈ (molecule N R Z).potentialOperator.domain :=
  mem_molecularPotential_domain R Z u.memH1

private theorem adjoint_eq_closure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →ₗ.[ℂ] H} (h : A.IsEssentiallySelfAdjoint) :
    A.adjoint = A.closure := by
  rw [← h.isUnbounded.adjoint_closure_eq_adjoint]
  exact LinearPMap.isSelfAdjoint_def.mp h

/-- View the trial state in the operator domain for any finite set of nuclei. -/
noncomputable def operatorVector : (fermionicHamiltonian R Z N).domain :=
  ⟨u.state, by
    change u.state.val ∈ (molecule N R Z).hamiltonianOperator.closure.domain
    rw [molecularHamiltonian_closure_domain _ (molecule_potential_eq R Z N)]
    exact u.memH2⟩

/-- The closed molecular Hamiltonian has the internal energy plus the external
density pairing as its expectation on every normalized fermionic H² state. -/
theorem expectation_eq :
    (inner ℂ u.state (fermionicHamiltonian R Z N (u.operatorVector R Z))).re =
      u.internalEnergy + ∫ r, nuclearPotential R Z r * u.density r := by
  let Q := molecule N R Z
  have hH := essSA_molecule R Z N
  have hV := Q.potentialOperator_isSelfAdjoint (by
    rw [show Q.potential = _ from molecule_potential R Z N]
    exact (measurable_coulombSum _).aestronglyMeasurable)
  have hle := LinearPMap.adjoint_add_le_add_adjoint Q.kineticOperator Q.potentialOperator
    hH.hasDenseDomain
  change Q.kineticOperator.adjoint + Q.potentialOperator.adjoint ≤
    Q.hamiltonianOperator.adjoint at hle
  rw [adjoint_eq_closure Q.kineticOperator_isEssentiallySelfAdjoint,
    LinearPMap.isSelfAdjoint_def.mp hV, adjoint_eq_closure hH] at hle
  let w : (Q.kineticOperator.closure + Q.potentialOperator).domain :=
    ⟨u.state.val, u.memKinetic, u.memPotential R Z⟩
  have hw := (hle.2 (x := w) (y := ⟨u.state.val, (u.operatorVector R Z).property⟩) rfl).symm
  change (inner ℂ u.state.val (Q.hamiltonianOperator.closure
    ⟨u.state.val, (u.operatorVector R Z).property⟩)).re = _
  rw [hw, LinearPMap.add_apply, inner_add_right, Complex.add_re]
  change _ + (inner ℂ u.state.val (Q.potentialOperator ⟨_, u.memPotential R Z⟩)).re = _
  rw [molecularPotential_expectation R Z (u.memPotential R Z)]
  obtain ⟨hn, _, he⟩ := nuclear_density_pairing R Z
    (SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2) u.memH2) Filter.EventuallyEq.rfl
  have hr : Integrable fun x => repulsion x * ‖u.state.val x‖ ^ 2 := by
    simpa [molecule, molecularPotential, repulsion] using
      molecularPotential_integrable (K := 0) Fin.elim0 Fin.elim0 u.memH1
  change _ + (∫ x, ((∑ i, nuclearPotential R Z (pos i x)) + repulsion x) * _) = _
  simp_rw [add_mul]
  rw [integral_add hn hr, he]
  change _ + (_ + _) = (_ + _) + _
  rw [add_comm (∫ r, nuclearPotential R Z r * oneDensity u.state.val r) _, ← add_assoc]
  rfl

end MolecularTrial

/-- External fields with an absolutely convergent pairing on every trial density. -/
def MolecularPotential (N : ℕ) := {v : R3 → ℝ // ∀ u : MolecularTrial N,
  Integrable fun r => v r * u.density r}

/-- The variational energy in an external field. The infimum may be minus infinity. -/
noncomputable def molecularTrialEnergy (v : MolecularPotential N) : EReal :=
  ⨅ u : MolecularTrial N, ((u.internalEnergy + ∫ r, v.val r * u.density r : ℝ) : EReal)

/-- The Lieb dual on densities represented by their pairings with admissible fields. -/
noncomputable def molecularLieb (ρ : MolecularPotential N → ℝ) : EReal :=
  ⨆ v, molecularTrialEnergy v - (ρ v : EReal)

/-- The finite nuclear field is admissible on the common trial domain. -/
noncomputable def molecularNuclearField (N : ℕ) (R : Fin K → R3) (Z : Fin K → ℝ) :
    MolecularPotential N :=
  ⟨nuclearPotential R Z, fun u => (nuclear_density_pairing R Z
    (SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2) u.memH2)
    Filter.EventuallyEq.rfl).2.1⟩

private def trialOfVector (R : Fin K → R3) (Z : Fin K → ℝ)
    (w : (fermionicHamiltonian R Z N).domain) (hn : ‖(w : FermionicSpace N)‖ = 1) :
    MolecularTrial N := by
  have h₂ : w.val.val ∈ (molecule N R Z).hamiltonianOperator.closure.domain := w.property
  rw [molecularHamiltonian_closure_domain _ (molecule_potential_eq R Z _)] at h₂
  exact ⟨w.val, h₂, hn⟩

/-- In a nuclear field the trial infimum is the physical fermionic energy, including
when binding has not been assumed. -/
theorem molecularTrialEnergy_nuclear (N : ℕ) (R : Fin K → R3) (Z : Fin K → ℝ) :
    molecularTrialEnergy (molecularNuclearField N R Z) = (fermionicEnergy R Z N : EReal) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
    obtain ⟨_, ⟨w, hn, rfl⟩, hw⟩ := exists_lt_of_csInf_lt (fermionicFormValues_nonempty R Z N)
      (EReal.coe_lt_coe_iff.mp hb)
    let u := trialOfVector R Z w hn
    have hu := iInf_le (fun t : MolecularTrial N =>
      ((t.internalEnergy + ∫ r, nuclearPotential R Z r * t.density r : ℝ) : EReal)) u
    rw [← u.expectation_eq R Z] at hu
    exact (not_lt_of_ge hu) ((EReal.coe_lt_coe_iff.mpr hw).trans hb')
  · refine le_iInf fun u => EReal.coe_le_coe_iff.mpr ?_
    change _ ≤ u.internalEnergy + ∫ r, nuclearPotential R Z r * u.density r
    rw [← u.expectation_eq R Z]
    have h := fermionicEnergy_mul_le R Z (u.operatorVector R Z)
    change fermionicEnergy R Z N * ‖u.state‖ ^ 2 ≤
      (inner ℂ u.state (fermionicHamiltonian R Z N (u.operatorVector R Z))).re at h
    simpa only [u.normalized, one_pow, mul_one] using h

namespace MolecularTrial

/-- At every normalized ground eigenstate, the internal energy is the Lieb value
and the attained minimum among trials with the same density almost everywhere. -/
theorem ground_density_eq (u : MolecularTrial N) (R : Fin K → R3) (Z : Fin K → ℝ)
    (he : fermionicHamiltonian R Z N (u.operatorVector R Z) =
      (fermionicEnergy R Z N : ℂ) • u.state) :
    molecularLieb (N := N) (fun v => ∫ r, v.val r * u.density r) = (u.internalEnergy : EReal) ∧
    IsLeast {e | ∃ w : MolecularTrial N, w.density =ᵐ[volume] u.density ∧ e = w.internalEnergy}
      u.internalEnergy := by
  let v := molecularNuclearField N R Z
  let pair (w : MolecularTrial N) := ∫ r, v.val r * w.density r
  have bound (w : MolecularTrial N) : fermionicEnergy R Z N ≤ w.internalEnergy + pair w := by
    apply EReal.coe_le_coe_iff.mp
    rw [← molecularTrialEnergy_nuclear]
    exact iInf_le _ w
  have attained : fermionicEnergy R Z N = u.internalEnergy + pair u := by
    have h := u.expectation_eq R Z
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, u.normalized] at h
    simpa [v, pair, molecularNuclearField] using h
  constructor
  · apply le_antisymm
    · refine iSup_le fun w => General.sub_coe_le.mpr ?_
      exact iInf_le _ u
    · refine le_trans (b := molecularTrialEnergy v - (pair u : EReal)) ?_
        (le_iSup (fun t : MolecularPotential N =>
        molecularTrialEnergy t - ((∫ r, t.val r * u.density r : ℝ) : EReal)) v)
      apply General.coe_le_sub_coe.mpr
      rw [show molecularTrialEnergy v = _ from molecularTrialEnergy_nuclear N R Z, attained]
  · refine ⟨⟨u, Filter.EventuallyEq.rfl, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hp : pair w = pair u := integral_congr_ae (hw.mono fun r hr => by simp [hr])
    linarith [bound w]

end MolecularTrial

/-- Zhislin binding supplies a normalized fermionic ground state realizing both extrema. -/
theorem fermionic_ground_density_lieb (R : Fin K → R3) (Z : Fin K → ℝ) (n : ℕ)
    (hZ : (n : ℝ) < ∑ k, Z k) :
    ∃ u : MolecularTrial (n + 1),
      fermionicHamiltonian R Z (n + 1) (u.operatorVector R Z) =
          (fermionicEnergy R Z (n + 1) : ℂ) • u.state ∧
      molecularLieb (N := n + 1) (fun v => ∫ r, v.val r * u.density r) =
          (u.internalEnergy : EReal) ∧
      IsLeast {e | ∃ w : MolecularTrial (n + 1), w.density =ᵐ[volume] u.density ∧
        e = w.internalEnergy} u.internalEnergy := by
  obtain ⟨w, hn, he⟩ := fermionic_molecule_ground_state R Z n hZ
  let u := trialOfVector R Z w hn
  exact ⟨u, he, u.ground_density_eq R Z he⟩

end DFT.Continuum.Coulomb
