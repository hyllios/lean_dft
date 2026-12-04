/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.HVZ.Ess
import QM.Schrodinger.HVZ.Upper
import QM.Schrodinger.HVZ.Zhislin
import QM.Schrodinger.Kato.Steiner

/-!
# The HVZ theorem, Zhislin's theorem and ground states of molecules (F3, H6, H7)

Stages H6 and H7 of `docs/proposals/hvz-ground-state-2026-12.md`, no symmetry constraint.
`molEnergy_succ_lt_of_minimizer` (`HVZZhislin`) proves binding from a minimiser of the smaller
system, and `exists_ground_state` (`HVZEss`, H5) produces that minimiser from binding one step
earlier. Induction on the number of electrons removes the hypothesis.

## Main results

* `hvz`: **the HVZ theorem**, `σ_ess(H_{n+1}) = [E_n, ∞)`.
* `zhislin`: if `Σ_k Z_k > n`, then `E_{n+1} < E_n`.
* `molecule_ground_state`: a molecule with `n + 1` electrons and `Σ_k Z_k > n` has a ground state.
* `molecule_ground_state_density`: its density has Steiner's cusp, is continuous, is differentiable
  off the nuclei and integrates to `N`.
-/

open QM.Schrodinger.Kato QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory Set Constants

namespace QM.Schrodinger.HVZ

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)

/-- **The HVZ theorem** (F3). The essential spectrum of the molecular Hamiltonian with `n + 1`
electrons, no symmetry constraint, is `[E_n, ∞)`. -/
theorem hvz (n : ℕ) :
    PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential.essSpectrum
      (isSelfAdjoint_molecule R Z (n + 1)) = Ici (molEnergy n R Z) :=
  Subset.antisymm (essSpectrum_subset_Ici R Z n) fun _ h => hvz_upper R Z n h

/-- **Zhislin's theorem** (H6). If the total nuclear charge exceeds `n`, a molecule binds an
`(n+1)`-st electron: `E_{n+1} < E_n`. -/
theorem zhislin (n : ℕ) (hZ : (n : ℝ) < ∑ k, Z k) : molEnergy (n + 1) R Z < molEnergy n R Z := by
  induction n with
  | zero => exact molEnergy_one_lt_zero (R := R) (Z := Z) (by simpa using hZ)
  | succ m ih =>
    have h1 : molEnergy (m + 1) R Z < molEnergy m R Z := ih (by push_cast at hZ; linarith)
    obtain ⟨ψ, hψ1, hψE⟩ := exists_ground_state R Z m h1
    refine molEnergy_succ_lt_of_minimizer (n := m + 1) (R := R) (Z := Z) hZ ⟨ψ, hψ1, ?_⟩
    rw [hψE, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1]
    simp

/-- **Ground states of molecules** (H7). A molecule with `n + 1` electrons and total nuclear
charge `Σ_k Z_k > n` has a normalised ground state with eigenvalue `E_{n+1}`. -/
theorem molecule_ground_state (n : ℕ) (hZ : (n : ℝ) < ∑ k, Z k) :
    ∃ ψ : (molecule (n + 1) R Z).hamiltonianOperator.closure.domain,
      ‖(ψ : SpaceDHilbertSpace ((n + 1) * 3))‖ = 1 ∧
      (molecule (n + 1) R Z).hamiltonianOperator.closure ψ =
        (molEnergy (n + 1) R Z : ℂ) • (ψ : SpaceDHilbertSpace ((n + 1) * 3)) :=
  exists_ground_state R Z n (zhislin R Z n hZ)

/-- **The density of a molecular ground state** (H7 with K6 and D1). For distinct nuclei and
`Σ_k Z_k > n`, the ground state of `n + 1` electrons has a continuous representative whose density
is continuous, differentiable off the nuclei, integrates to `n + 1` and satisfies Steiner's cusp at
every nucleus. -/
theorem molecule_ground_state_density (n : ℕ) (hZ : (n : ℝ) < ∑ k, Z k)
    (hR : Function.Injective R) :
    ∃ ψ : (molecule (n + 1) R Z).hamiltonianOperator.closure.domain,
      ‖(ψ : SpaceDHilbertSpace ((n + 1) * 3))‖ = 1 ∧
      (molecule (n + 1) R Z).hamiltonianOperator.closure ψ =
        (molEnergy (n + 1) R Z : ℂ) • (ψ : SpaceDHilbertSpace ((n + 1) * 3)) ∧
      ∃ ψt : Space ((n + 1) * 3) → ℂ, Continuous ψt ∧
        (fun x => (ψ : SpaceDHilbertSpace ((n + 1) * 3)) x) =ᵐ[volume] ψt ∧
        Continuous (oneDensity ψt) ∧
        (∀ r : R3, (∀ k, r ≠ R k) → DifferentiableAt ℝ (oneDensity ψt) r) ∧
        ∫ r, oneDensity ψt r = (n + 1 : ℕ) ∧
        ∀ k, HasDerivWithinAt (ForMathlib.sphericalAvg (oneDensity ψt) (R k))
          (-2 * Z k * oneDensity ψt (R k)) (Ici 0) 0 := by
  obtain ⟨ψ, hψ1, hψE⟩ := molecule_ground_state R Z n hZ
  refine ⟨ψ, hψ1, hψE, ?_⟩
  obtain ⟨ψt, hc, hae, hρc, hdiff, hint, hcusp⟩ :=
    steiner_density (molecule (n + 1) R Z) R Z (by omega) rfl rfl hR ψ.2 hψE
  refine ⟨ψt, hc, hae, hρc, hdiff, ?_, hcusp⟩
  rw [hint]
  have h2 : ∫ x, ‖(ψ : SpaceDHilbertSpace ((n + 1) * 3)) x‖ ^ 2 = 1 := by
    rw [← toReal_eLpNorm_two_sq (Lp.memLp _), ← Lp.norm_def]
    exact (congrArg (· ^ 2) hψ1).trans (one_pow 2)
  rw [h2, mul_one]

end QM.Schrodinger.HVZ
