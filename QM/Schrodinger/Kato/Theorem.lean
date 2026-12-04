/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Kato.Gauge

/-!
# Kato's theorem for molecular eigenfunctions (K5)

Stage K5 of the Kato regularity proposal (`git show
8f005a9:docs/proposals/kato-regularity-2026-11.md`) (blueprint `thm:kato-regularity`). For an
eigenfunction `ψ ∈ H²` of the molecular Hamiltonian (atomic units), the real and imaginary parts of
`ψ` are almost everywhere `e^F φ'` with `F` the Jastrow factor and `φ'` of class `C¹`
(`kato_regularity`). The continuous representative `e^F φ'` satisfies Kato's nuclear and
electron–electron cusp conditions at every two-particle coalescence point (Kato 1957, Theorem IIb,
eq. (2.13)): `kato_cusp_nuclear`, `kato_cusp_electron`.

The cut-off gauge `e^{-F_c} ψ` has a `C¹` representative with Hölder gradient for every `α < 1`
(`exists_contDiff_gaugePhi`); `φ' = e^{F_c - F} φ` with `F_c - F` smooth.

## Main results

* `kato_regularity`: `ψ = e^F φ'` a.e., `φ'` of class `C¹`.
* `kato_cusp_nuclear`, `kato_cusp_electron`: **Kato's cusp conditions** for every eigenfunction.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory Set Filter Topology Real

namespace QM.Schrodinger.Kato

variable {N K : ℕ} (Q : SpaceDQuantumSystem (N * 3)) (R : Fin K → R3) (Z : Fin K → ℝ)
  {ψ : SpaceDHilbertSpace (N * 3)} (P : PartMap)

/-- **Kato's theorem, regularity** (blueprint `thm:kato-regularity`): the real and imaginary parts
of an eigenfunction are almost everywhere `e^F φ'` with `φ'` of class `C¹`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.kato_regularity (hN : 1 ≤ N) (hm : Q.m = (Constants.ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) :
    ∃ φ' : Space (N * 3) → ℝ, ContDiff ℝ 1 φ' ∧
      (fun x => P.P (ψ x)) =ᵐ[volume] fun x => Real.exp (jastrow R Z x) * φ' x := by
  obtain ⟨φ, hφ, hae, -⟩ := Q.exists_contDiff_gaugePhi R Z P hN hm hQ hψH hE
  refine ⟨fun x => Real.exp (jastrowCut R Z x - jastrow R Z x) * φ x, ?_, ?_⟩
  · exact (((contDiff_jastrowCut_sub R Z).of_le (by simp)).exp).mul hφ
  · filter_upwards [hae] with x hx
    rw [hx, ← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
    simp

/-- **Kato's nuclear cusp condition for eigenfunctions** (Kato 1957, Theorem IIb). The real (or
imaginary) part of an eigenfunction has a continuous representative `ψ̃ = e^F φ'` (`φ'` of class
`C¹`, `ψ̃ = Re ψ` a.e.) such that at every configuration with electron `i` at nucleus `k` and no
other coalescence, the average of `ψ̃` over electron `i` on spheres about `R_k` has right
derivative `-Z_k ψ̃` at radius `0`; and likewise at electron–electron coalescences
(`kato_cusp_electron`). -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.kato_cusp_nuclear (hN : 1 ≤ N) (hm : Q.m = (Constants.ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) :
    ∃ ψt : Space (N * 3) → ℝ, Continuous ψt ∧ (fun x => P.P (ψ x)) =ᵐ[volume] ψt ∧
      ∀ (X : Space (N * 3)) (i : Fin N) (k : Fin K), pos i X = R k →
        (∀ j k', (j, k') ≠ (i, k) → pos j X ≠ R k') →
        (∀ p : ElecPair N, pos p.1.1 X ≠ pos p.1.2 X) →
        HasDerivWithinAt (ForMathlib.sphericalAvg (fun y => ψt (setPos i y X)) (R k))
          (-Z k * ψt X) (Ici 0) 0 := by
  obtain ⟨φ', hφ', hae⟩ := Q.kato_regularity R Z P hN hm hQ hψH hE
  have hcont : Continuous (jastrow (N := N) R Z) := by
    unfold jastrow
    refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      (continuous_normPos_sub _ _).const_mul _).neg.add
      ((continuous_finsetSum _ fun p _ => continuous_normPos_pair _ _).const_mul _)
  refine ⟨fun x => Real.exp (jastrow R Z x) * φ' x,
    (Real.continuous_exp.comp hcont).mul hφ'.continuous, hae, fun X i k hik hN' hE' => ?_⟩
  exact kato_nuclear_cusp R Z hik hN' hE' (hφ'.differentiable (by simp) X)
    (Eventually.of_forall fun x => hφ'.continuous.continuousAt)

/-- **Kato's electron–electron cusp condition for eigenfunctions** (Kato 1957, Theorem IIb, and
p. 160). Averaging the continuous representative over `x_i - x_j` on spheres of radius `r`, with the
midpoint and the other electrons fixed, gives right derivative `½ ψ̃` at `r = 0` at every
configuration where only electrons `i < j` coincide. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.kato_cusp_electron (hN : 1 ≤ N) (hm : Q.m = (Constants.ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) :
    ∃ ψt : Space (N * 3) → ℝ, Continuous ψt ∧ (fun x => P.P (ψ x)) =ᵐ[volume] ψt ∧
      ∀ (X : Space (N * 3)) (p₀ : ElecPair N), pos p₀.1.1 X = pos p₀.1.2 X →
        (∀ l k, pos l X ≠ R k) →
        (∀ p : ElecPair N, p ≠ p₀ → pos p.1.1 X ≠ pos p.1.2 X) →
        HasDerivWithinAt
          (ForMathlib.sphericalAvg (fun s => ψt (pairPos p₀.1.1 p₀.1.2 s X)) 0)
          ((1 / 2) * ψt X) (Ici 0) 0 := by
  obtain ⟨φ', hφ', hae⟩ := Q.kato_regularity R Z P hN hm hQ hψH hE
  have hcont : Continuous (jastrow (N := N) R Z) := by
    unfold jastrow
    refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      (continuous_normPos_sub _ _).const_mul _).neg.add
      ((continuous_finsetSum _ fun p _ => continuous_normPos_pair _ _).const_mul _)
  refine ⟨fun x => Real.exp (jastrow R Z x) * φ' x,
    (Real.continuous_exp.comp hcont).mul hφ'.continuous, hae, fun X p₀ hX hN' hE' => ?_⟩
  exact kato_electron_cusp R Z p₀ hX hN' hE' (hφ'.differentiable (by simp) X)
    (Eventually.of_forall fun x => hφ'.continuous.continuousAt)

end QM.Schrodinger.Kato
