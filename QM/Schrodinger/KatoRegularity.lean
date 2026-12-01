/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Kinetic
import QM.Schrodinger.Molecular
import ForMathlib.Analysis.Sobolev.WeakRn

/-!
# Kato regularity: the operator side (K2, K3.3)

Stage K2/K3.3 of `docs/proposals/kato-regularity-2026-11.md`, operator side. In atomic units
(`m = ℏ²`) the kinetic energy of `SpaceDQuantumSystem` is `-½Δ`, so `T + λ` is the Fourier
multiplier `besselOp λ` of `ForMathlib/Analysis/Sobolev/WeakRn.lean`, whose weak solutions are
convolutions with the Bessel kernel (`ForMathlib.ae_eq_conv_besselKernel_of_weak`). An eigenvector
of the closure of an essentially self-adjoint Hamiltonian satisfies the eigenvalue equation
weakly, tested against Schwartz functions.

## Main results

* `kineticSymbol_atomic`: `k(ξ) = 2π² ‖ξ‖²` when `m = ℏ²`.
* `besselOp_eq_kineticCLM`: `besselOp λ η = T η + λ η` for Schwartz `η`.
* `inner_hamiltonian_eq_of_eigen`: `⟪H η, ψ⟫ = E ⟪η, ψ⟫` for Schwartz `η` in the domain of `H`
  and `H̄ ψ = E ψ`.
-/

namespace QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Complex Constants
open scoped FourierTransform InnerProductSpace

variable {d : ℕ} (Q : SpaceDQuantumSystem d)

/-- In atomic units `m = ℏ²` the kinetic symbol is `2π² ‖ξ‖²`. -/
lemma kineticSymbol_atomic (hm : Q.m = (ℏ : ℝ) ^ 2) (ξ : Space d) :
    Q.kineticSymbol ξ = ((2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [kineticSymbol, hm]
  congr 1
  have := ℏ_ne_zero
  field_simp

/-- **`T + λ` is the Bessel multiplier**: in atomic units, `besselOp λ η = T η + λ η`. -/
theorem besselOp_eq_kineticCLM (hm : Q.m = (ℏ : ℝ) ^ 2) (lam : ℝ) (η : 𝓢(Space d, ℂ)) :
    ForMathlib.besselOp lam η = Q.kineticCLM η + (lam : ℂ) • η := by
  have h : 𝓕 (ForMathlib.besselOp lam η) = 𝓕 (Q.kineticCLM η + (lam : ℂ) • η) := by
    rw [ForMathlib.besselOp, FourierInvPair.fourier_fourierInv_eq]
    have h2 : ∀ g : 𝓢(Space d, ℂ), 𝓕 g = fourierTransformCLM ℂ g := fun _ => rfl
    rw [h2 (Q.kineticCLM η + _), _root_.map_add, _root_.map_smul, ← h2, ← h2, fourier_kineticCLM]
    ext ξ
    simp only [_root_.add_apply, _root_.smul_apply,
      smulLeftCLM_apply_apply (ForMathlib.besselSymbol_hasTemperateGrowth lam),
      smulLeftCLM_apply_apply Q.kineticSymbol_hasTemperateGrowth, smul_eq_mul,
      kineticSymbol_atomic Q hm, ForMathlib.besselSymbol]
    push_cast; ring
  have h0 := congrArg 𝓕⁻ h
  simpa only [FourierPair.fourierInv_fourier_eq] using h0

/-- **The weak eigenvalue equation**: if `H` is essentially self-adjoint and `H̄ ψ = E ψ`, then
`⟪H η, ψ⟫ = E ⟪η, ψ⟫` for every `η` in the domain of `H`. -/
theorem inner_hamiltonian_eq_of_eigen (hsa : Q.hamiltonianOperator.IsEssentiallySelfAdjoint)
    {ψ : SpaceDHilbertSpace d} (hψ : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψ⟩ = (E : ℂ) • ψ)
    (η : Q.hamiltonianOperator.domain) :
    ⟪Q.hamiltonianOperator η, ψ⟫_ℂ = (E : ℂ) * ⟪(η : SpaceDHilbertSpace d), ψ⟫_ℂ := by
  have hsym := LinearPMap.IsSelfAdjoint.isSymmetric hsa
  have hle := Q.hamiltonianOperator.le_closure
  set x : Q.hamiltonianOperator.closure.domain := ⟨η, hle.1 η.2⟩
  have hx : Q.hamiltonianOperator.closure x = Q.hamiltonianOperator η := (hle.2 rfl).symm
  have := hsym x ⟨ψ, hψ⟩
  rw [hx, hE, inner_smul_right] at this
  exact this

end QuantumMechanics.SpaceDQuantumSystem
