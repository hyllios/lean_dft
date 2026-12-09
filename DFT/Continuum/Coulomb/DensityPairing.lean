/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.CoulombForm
import QM.Schrodinger.HVZ.FermionicBinding

/-!
# The nuclear potential energy as a density pairing

## Main results

* `nuclear_density_pairing` proves absolute integrability and the pairing identity on H¹.
* `fermionic_ground_state_nuclear_pairing` specializes the identity to a normalized
  eigenstate at the molecular ground energy under Zhislin's binding condition.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ MeasureTheory

namespace DFT.Continuum.Coulomb

variable {N K : ℕ} (R : Fin K → Kato.R3) (Z : Fin K → ℝ)

/-- The external potential of the fixed nuclei, in atomic units. -/
noncomputable def nuclearPotential (r : Kato.R3) := ∑ k, -Z k / ‖r - R k‖

/-- On H¹, every individual electron–nucleus term is absolutely integrable against
the configuration probability. -/
private lemma integrable_nucleus {u : SpaceDHilbertSpace (N * 3)}
    (hu : u ∈ SobolevSubmodule (N * 3) 1) (i : Fin N) (k : Fin K) :
    Integrable fun x => (-Z k / ‖pos i x - R k‖) * ‖u x‖ ^ 2 := by
  let t := nucleusTerm i (R k) (-Z k)
  have h := (t.memHS_smul_of_memH1 hu).norm.integrable_mul (Lp.memLp u).norm
  have hm : Measurable fun x => -Z k / ‖pos i x - R k‖ :=
    measurable_const.div (((contDiff_pos i).continuous.sub continuous_const).norm.measurable)
  apply (integrable_norm_iff
    (hm.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u).norm.pow _))).mp
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [t, nucleusTerm_toFun, norm_mul, pow_two, mul_assoc]

/-- Every H¹ representative gives the nuclear attraction both as a configuration-space
integral and as a one-electron density pairing. Both Bochner integrals are finite. -/
theorem nuclear_density_pairing {u : SpaceDHilbertSpace (N * 3)}
    (hu : u ∈ SobolevSubmodule (N * 3) 1) {ψ : Space (N * 3) → ℂ}
    (hψ : ⇑u =ᵐ[volume] ψ) :
    Integrable (fun x => (∑ i, nuclearPotential R Z (pos i x)) * ‖ψ x‖ ^ 2) ∧
    Integrable (fun r => nuclearPotential R Z r * oneDensity ψ r) ∧
    (∫ x, (∑ i, nuclearPotential R Z (pos i x)) * ‖ψ x‖ ^ 2) =
      ∫ r, nuclearPotential R Z r * oneDensity ψ r := by
  have hi (i : Fin N) : Integrable fun x => nuclearPotential R Z (pos i x) * ‖ψ x‖ ^ 2 := by
    have h := integrable_finsetSum Finset.univ fun k _ => integrable_nucleus R Z hu i k
    refine h.congr ?_
    filter_upwards [hψ] with x hx
    simp [nuclearPotential, Finset.sum_mul, hx]
  obtain ⟨hr, he⟩ := oneDensity_pairing_of_integrable hi
  simp_rw [Finset.sum_mul]
  exact ⟨integrable_finsetSum _ fun i _ => hi i, hr,
    (integral_finsetSum _ fun i _ => hi i).trans he.symm⟩

/-- Under the binding condition, the ground eigenspace contains a normalized state
whose electron–nuclear attraction is the finite pairing with its one-electron density. -/
theorem fermionic_ground_state_nuclear_pairing (n : ℕ) (hZ : (n : ℝ) < ∑ k, Z k) :
    ∃ u : (fermionicHamiltonian R Z (n + 1)).domain, ‖(u : FermionicSpace (n + 1))‖ = 1 ∧
      fermionicHamiltonian R Z (n + 1) u = (fermionicEnergy R Z (n + 1) : ℂ) • u.val ∧
      Integrable (fun x => (∑ i, nucOf R Z i x) * ‖u.val.val x‖ ^ 2) ∧
      Integrable (fun r => nuclearPotential R Z r * oneDensity u.val.val r) ∧
      (∫ x, (∑ i, nucOf R Z i x) * ‖u.val.val x‖ ^ 2) =
        ∫ r, nuclearPotential R Z r * oneDensity u.val.val r := by
  obtain ⟨u, hn, he⟩ := fermionic_molecule_ground_state R Z n hZ
  refine ⟨u, hn, he, ?_⟩
  have h₂ : u.val.val ∈ (molecule (n + 1) R Z).hamiltonianOperator.closure.domain := u.property
  rw [(molecule (n + 1) R Z).molecularHamiltonian_closure_domain
    (molecule_potential_eq R Z _)] at h₂
  exact nuclear_density_pairing R Z (SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2) h₂)
    Filter.EventuallyEq.rfl

end DFT.Continuum.Coulomb
