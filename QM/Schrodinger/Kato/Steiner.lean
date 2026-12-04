/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Kato.Local
import QM.Schrodinger.Kato.DensityMarginal

/-!
# Steiner's density cusp for eigenfunctions (K6.1)

Stage K6.1 of the Kato regularity proposal (`git show
8f005a9:docs/proposals/kato-regularity-2026-11.md`) (blueprint `thm:steiner-cusp`). Every `H²`
eigenfunction of the molecular Hamiltonian (atomic units, distinct nuclei) has a continuous
representative `ψ̃` whose one-electron density `ρ` is finite and continuous and satisfies
`ρ̄_{R_k}'(0⁺) = -2 Z_k ρ(R_k)` at every nucleus (Steiner, J. Chem. Phys. 39 (1963) 2365). No decay
hypothesis is needed. The local estimate K6.0 (`exists_local_bound_gaugePhi`) supplies the
domination, and `density_cusp_core` does the rest.

The same representative has a density that is differentiable off the nuclei (D1) and integrates to
`N ∫ |ψ|²` (`steiner_density`).

## Main results

* `steiner_cusp`.
* `steiner_density`.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory Set Filter Topology

namespace QM.Schrodinger.Kato

open ForMathlib

variable {N K : ℕ} (Q : SpaceDQuantumSystem (N * 3)) (R : Fin K → R3) (Z : Fin K → ℝ)
  {ψ : SpaceDHilbertSpace (N * 3)}

/-- The conclusion of K6.0 gives `LocalBound` with any smaller rate and larger constant. -/
lemma localBound_of_bound {φ : Space (N * 3) → ℝ} (hφ : ContDiff ℝ 1 φ) (h2 : MemLp φ 2)
    (h2' : MemLp (fderiv ℝ φ) 2) {C₀ c₀ C c : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c₀) (hCC : C₀ ≤ C)
    (hC : 0 ≤ C)
    (hb : ∀ x₀ x : Space (N * 3), ‖x - x₀‖ ≤ 1 → (|φ x| + ‖fderiv ℝ φ x‖) ^ 2 ≤
      C₀ * ∫ y, Real.exp (-(c₀ * ‖y - x₀‖)) * (φ y ^ 2 + ‖fderiv ℝ φ y‖ ^ 2)) :
    LocalBound φ C c := by
  have hg : Integrable (gradSq φ) := h2.integrable_sq.add
    ((memLp_two_iff_integrable_sq_norm h2'.aestronglyMeasurable).mp h2')
  refine ⟨hφ, hg, fun x₀ x hx => (hb x₀ x hx).trans ?_⟩
  have hc₀ : 0 ≤ c₀ := hc.trans hcc
  have hI0 : 0 ≤ ∫ y, Real.exp (-(c₀ * ‖y - x₀‖)) * (φ y ^ 2 + ‖fderiv ℝ φ y‖ ^ 2) :=
    wInt_nonneg c₀ (gradSq_nonneg φ) x₀
  have hmono : ∫ y, Real.exp (-(c₀ * ‖y - x₀‖)) * (φ y ^ 2 + ‖fderiv ℝ φ y‖ ^ 2) ≤
      wInt c (gradSq φ) x₀ := by
    refine integral_mono (integrable_exp_mul hc₀ hg x₀) (integrable_exp_mul hc hg x₀) fun y => ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (gradSq_nonneg φ y)
    have := norm_nonneg (y - x₀)
    nlinarith
  calc C₀ * _ ≤ C * ∫ y, Real.exp (-(c₀ * ‖y - x₀‖)) * (φ y ^ 2 + ‖fderiv ℝ φ y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hCC hI0
    _ ≤ C * wInt c (gradSq φ) x₀ := mul_le_mul_of_nonneg_left hmono hC

/-- The real and imaginary parts of an eigenfunction, gauged, satisfy `LocalBound` with common
constants, and `cutState` of them is a representative of `ψ`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.exists_localBound_pair (hN : 1 ≤ N) (hm : Q.m = (Constants.ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) :
    ∃ (φr φi : Space (N * 3) → ℝ) (C c : ℝ), 0 < c ∧ 0 ≤ C ∧ LocalBound φr C c ∧
      LocalBound φi C c ∧ (fun x => ψ x) =ᵐ[volume] cutState R Z φr φi := by
  obtain ⟨φr, hφr, haer, hr2, hr2', Cr, cr, hcr, hbr⟩ :=
    Q.exists_local_bound_gaugePhi R Z PartMap.re hN hm hQ hψH hE
  obtain ⟨φi, hφi, haei, hi2, hi2', Ci, ci, hci, hbi⟩ :=
    Q.exists_local_bound_gaugePhi R Z PartMap.im hN hm hQ hψH hE
  set c := min cr ci
  set C := max (max Cr Ci) 0
  have hc : 0 < c := lt_min hcr hci
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨φr, φi, C, c, hc, hC,
    localBound_of_bound hφr hr2 hr2' hc.le (min_le_left _ _)
      ((le_max_left _ _).trans (le_max_left _ _)) hC hbr,
    localBound_of_bound hφi hi2 hi2' hc.le (min_le_right _ _)
      ((le_max_right _ _).trans (le_max_left _ _)) hC hbi, ?_⟩
  filter_upwards [haer, haei] with x hxr hxi
  have hre : Real.exp (jastrowCut R Z x) * φr x = (ψ x).re := by
    rw [hxr, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; rfl
  have him : Real.exp (jastrowCut R Z x) * φi x = (ψ x).im := by
    rw [hxi, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; rfl
  rw [cutState, hre, him]
  exact (Complex.re_add_im _).symm

/-- **Steiner's density cusp** (blueprint `thm:steiner-cusp`). Every `H²` eigenfunction of the
molecular Hamiltonian in atomic units, with distinct nuclei, has a continuous representative `ψ̃`
whose one-electron density `ρ(r) = Σ_i ∫ |ψ̃(r, y)|² dy` is finite and continuous, with
`ρ̄_{R_k}'(0⁺) = -2 Z_k ρ(R_k)` at every nucleus `k`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.steiner_cusp (hN : 1 ≤ N) (hm : Q.m = (Constants.ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hR : Function.Injective R) (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) :
    ∃ ψt : Space (N * 3) → ℂ, Continuous ψt ∧ (fun x => ψ x) =ᵐ[volume] ψt ∧
      Continuous (oneDensity ψt) ∧
      (∀ (i : Fin N) (r : R3), Integrable fun y : OtherSpace i => ‖ψt (embedPos i r y)‖ ^ 2) ∧
      ∀ k, HasDerivWithinAt (sphericalAvg (oneDensity ψt) (R k))
        (-2 * Z k * oneDensity ψt (R k)) (Ici 0) 0 := by
  obtain ⟨φr, φi, C, c, hc, hC, hr, hi, hae⟩ := Q.exists_localBound_pair R Z hN hm hQ hψH hE
  obtain ⟨hcont, hint, hcusp⟩ := density_cusp_core (Z := Z) hR hc hC hr hi
  exact ⟨cutState R Z φr φi, continuous_cutState R Z hr.contDiff.continuous
    hi.contDiff.continuous, hae, hcont, hint, hcusp⟩

/-- **The density of an eigenfunction** (blueprint `thm:steiner-cusp`, `lem:density-diff`). The
representative of `steiner_cusp` also has a density that is differentiable at every point other
than a nucleus (D1) and satisfies `∫ ρ = N ∫ |ψ|²`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.steiner_density (hN : 1 ≤ N) (hm : Q.m = (Constants.ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hR : Function.Injective R) (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) :
    ∃ ψt : Space (N * 3) → ℂ, Continuous ψt ∧ (fun x => ψ x) =ᵐ[volume] ψt ∧
      Continuous (oneDensity ψt) ∧
      (∀ r : R3, (∀ k, r ≠ R k) → DifferentiableAt ℝ (oneDensity ψt) r) ∧
      ∫ r, oneDensity ψt r = N * ∫ x, ‖ψ x‖ ^ 2 ∧
      ∀ k, HasDerivWithinAt (sphericalAvg (oneDensity ψt) (R k))
        (-2 * Z k * oneDensity ψt (R k)) (Ici 0) 0 := by
  obtain ⟨φr, φi, C, c, hc, hC, hr, hi, hae⟩ := Q.exists_localBound_pair R Z hN hm hQ hψH hE
  obtain ⟨hcont, -, hcusp⟩ := density_cusp_core (Z := Z) hR hc hC hr hi
  have hψ2 : Integrable fun x => ‖ψ x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp ψ).aestronglyMeasurable).mp (Lp.memLp ψ)
  have hsq : (fun x => ‖ψ x‖ ^ 2) =ᵐ[volume] fun x => ‖cutState R Z φr φi x‖ ^ 2 :=
    hae.mono fun x hx => by simp only at hx ⊢; rw [hx]
  refine ⟨cutState R Z φr φi, continuous_cutState R Z hr.contDiff.continuous
    hi.contDiff.continuous, hae, hcont,
    fun r hr₀ => differentiableAt_oneDensity_core hc hC hr hi hr₀, ?_, hcusp⟩
  rw [integral_oneDensity (hψ2.congr hsq), integral_congr_ae hsq.symm]

end QM.Schrodinger.Kato
