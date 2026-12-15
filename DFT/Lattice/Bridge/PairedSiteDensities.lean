/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.PairedSites
import DFT.Lattice.Bridge.PairingCompletion

/-!
# An interacting ground density without a Bogoliubov vacuum

## Main results

* `site_densities` and `anomalous_density` evaluate the ground-state observables.
* `defects` gives the strictly positive defect on each site.
* `no_completion` rules out every Hermitian normal completion of those data.
* `no_vacuum` rules out every Bogoliubov vacuum with the same observables.
-/

namespace DFT.Lattice.Bridge.PairedSites

open Matrix QM.ManyBody Pairing
noncomputable section

/-- Spin-summed occupations. -/
def siteA (Ψ : Fock 4) : ℂ := rdm1 Ψ 0 0 + rdm1 Ψ 1 1

def siteB (Ψ : Fock 4) : ℂ := rdm1 Ψ 2 2 + rdm1 Ψ 3 3

private lemma occupation (i : Fin 4) :
    rdm1 ground i i = (star raw ⬝ᵥ num i *ᵥ raw) / 30 := by
  rw [← ground_expectation, num, ← mulVec_mulVec, dotProduct_comm,
    rdm1, EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem site_densities : siteA ground = 4 / 3 ∧ siteB ground = 5 / 3 := by
  obtain ⟨h₀, ha, hb, hf⟩ := raw_values
  norm_num [siteA, siteB, occupation, raw_dot, num_mulVec, h₀, ha, hb, hf]

private lemma pair_entry (i j : Fin 4) :
    pairingMatrix (fockDensity ground) i j =
      (star raw ⬝ᵥ ann i *ᵥ ann j *ᵥ raw) / 30 := by
  change (fockDensity ground * (ann i * ann j)).trace = _
  rw [trace_mul_comm, fockDensity, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
    ground_expectation, ← mulVec_mulVec]

set_option maxHeartbeats 800000 in -- heartbeats: evaluate the sixteen anomalous entries.
/-- The full anomalous density, including all vanishing intersite terms. -/
theorem anomalous_density :
    pairingMatrix (fockDensity ground) = onsite (7 / 15) (11 / 30) := by
  ext i j
  rw [pair_entry, raw_dot]
  fin_cases i <;> fin_cases j <;>
    norm_num [onsite, ann_mulVec, jwSign, below, Finset.filter_insert, Finset.filter_singleton,
      raw, Pi.single_apply, Finset.ext_iff, Fin.forall_fin_succ]

/-- The measured values violate both scalar projector equations. -/
theorem defects :
    (siteA ground).re / 2 * (1 - (siteA ground).re / 2) -
      ‖pairingMatrix (fockDensity ground) 1 0‖ ^ 2 = 1 / 225 ∧
    (siteB ground).re / 2 * (1 - (siteB ground).re / 2) -
      ‖pairingMatrix (fockDensity ground) 3 2‖ ^ 2 = 1 / 225 := by
  rw [site_densities.1, site_densities.2, anomalous_density]
  norm_num [onsite, norm_div, Complex.div_re, Complex.normSq_ofNat]

/-- Every candidate normal matrix may choose arbitrary spin and intersite coherences. -/
theorem no_completion (γ : Matrix (Fin 4) (Fin 4) ℂ) (hγ : γ.IsHermitian)
    (hA : γ 0 0 + γ 1 1 = siteA ground) (hB : γ 2 2 + γ 3 3 = siteB ground) :
    let G := nambuMatrix γ (pairingMatrix (fockDensity ground))
    G * G ≠ G := by
  dsimp only
  intro hp
  rw [anomalous_density] at hp
  have hn : ‖(7 / 15 : ℂ)‖ ≠ ‖(11 / 30 : ℂ)‖ := by norm_num [norm_div]
  have h := (projector_iff (nA := 4 / 3) (nB := 5 / 3) (by norm_num) (by norm_num) hn hγ
    (by simpa using hA.trans site_densities.1)
    (by simpa using hB.trans site_densities.2)).mp hp
  have hbad := h.2.1
  norm_num [norm_div] at hbad

/-- No vacuum for any unitary Bogoliubov transformation represents the ground data. -/
theorem no_vacuum (Ψ : Fock 4) (U : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ)
    (ha : siteA Ψ = siteA ground) (hb : siteB Ψ = siteB ground)
    (hα : pairingMatrix (fockDensity Ψ) = pairingMatrix (fockDensity ground)) :
    ¬ IsBogoliubovVacuum Ψ U := by
  intro hv
  have hp := hv.projector
  rw [generalizedRDM_blocks hv.unit, hα] at hp
  exact no_completion (rdm1 Ψ) (rdm1_isHermitian Ψ) ha hb hp

end

end DFT.Lattice.Bridge.PairedSites
