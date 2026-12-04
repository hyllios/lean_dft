/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import QM.ManyBody.Torus.FilledShell

/-!
# The first filled shell on the square unit torus

In the five-particle Slater basis a configuration is an unordered set of five
distinct Fourier modes. The free Hamiltonian is diagonal in this basis. A state
is specified by its complex amplitudes, with convergent normalization and energy
sums. In position space we compute the density by integrating the squared
normalized determinant over the other four particle positions.

## Main results

* `firstShell_groundEnergy` gives the attained variational minimum.
* `firstShell_fourier_eigenstate` verifies the kinetic eigenvalue on the position determinant.
* `firstShell_density` computes the position marginal of the minimizing determinant.
-/

public section

namespace QM.ManyBody.Torus.Square

open MeasureTheory UnitAddTorus Finset Real
open scoped ComplexConjugate InnerProductSpace

/-- Integer Fourier labels for the two coordinates of the unit torus. -/
abbrev Mode := Fin 2 → ℤ

/-- Slater basis of the five-particle spinless sector in momentum space. -/
abbrev Configuration := {s : Finset Mode // s.card = 5}

/-- Orbitals of the first closed shell, in the order used in its determinant. -/
@[expose] def firstModes : Fin 5 ↪ Mode where
  toFun := ![![0, 0], ![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
  inj' := by decide

/-- Configuration occupied by an ordered family of five distinct plane waves. -/
@[expose] def occupation (m : Fin 5 ↪ Mode) : Configuration :=
  ⟨univ.map m, by simp⟩

/-- Squared Euclidean length of a reciprocal lattice vector. -/
@[expose] def radiusSq (k : Mode) : ℤ := k 0 ^ 2 + k 1 ^ 2

/-- Sum of the occupied one-body eigenvalues for the kinetic operator `-Δ`. -/
@[expose] noncomputable def configurationEnergy (s : Configuration) : ℝ :=
  4 * π ^ 2 * ↑(∑ k ∈ s.val, radiusSq k)

/-- Quadratic form in the five-particle Slater basis, including its finite-energy domain. -/
@[expose] def HasEnergy (a : Configuration → ℂ) (E : ℝ) : Prop :=
  HasSum (fun s ↦ configurationEnergy s * ‖a s‖ ^ 2) E

/-- The five explicit modes are precisely the unit-radius cutoff. -/
theorem firstModes_eq_shell : (occupation firstModes).val = FilledShell.shell 2 1 := by decide

private theorem energy_eq (s : Configuration) :
    FilledShell.energy s.val = configurationEnergy s := by
  simp [FilledShell.energy, configurationEnergy, FilledShell.radiusSq, radiusSq, Fin.sum_univ_two]

private theorem filled_energy : FilledShell.energy (occupation firstModes).val = 16 * π ^ 2 := by
  rw [firstModes_eq_shell]
  exact FilledShell.first_square_and_cube.2.1

/-- The basis determinant with the five specified orbitals attains the lowest energy among
all normalized finite-energy superpositions in the five-fermion sector. -/
theorem firstShell_groundEnergy :
    let a : Configuration → ℂ := Pi.single (occupation firstModes) 1
    HasSum (fun s ↦ ‖a s‖ ^ 2) 1 ∧ HasEnergy a (16 * π ^ 2) ∧
      IsLeast {E | ∃ b : Configuration → ℂ, HasSum (fun s ↦ ‖b s‖ ^ 2) 1 ∧ HasEnergy b E}
        (16 * π ^ 2) := by
  have h := FilledShell.groundEnergy_of_min (d := 2) (N := 5) (occupation firstModes) (by
    intro s
    rw [firstModes_eq_shell]
    exact FilledShell.energy_le_of_card_eq 1 s.val
      (FilledShell.first_square_and_cube.1.trans s.property.symm))
  have he : configurationEnergy (occupation firstModes) = 16 * π ^ 2 :=
    (energy_eq _).symm.trans filled_energy
  simpa only [FilledShell.HasEnergy, energy_eq, he, HasEnergy] using h

/-- The normalized position-space Slater determinant of the ordered plane waves. -/
@[expose] noncomputable def slaterWave (m : Fin 5 ↪ Mode) (X : Fin 5 → UnitAddTorus (Fin 2)) : ℂ :=
  (Matrix.of fun i j ↦ mFourier (m i) (X j)).det / (Real.sqrt 120 : ℝ)

/-- In ordered Fourier coordinates the free kinetic multiplier acts on the actual
position determinant by its ground energy. -/
theorem firstShell_fourier_eigenstate (k : Fin 5 × Fin 2 → ℤ) :
    let ψ := fun X : UnitAddTorus (Fin 5 × Fin 2) ↦ slaterWave firstModes (fun i j ↦ X (i, j))
    let E : ℝ := 4 * π ^ 2 * ↑(∑ i : Fin 5, (k (i, 0) ^ 2 + k (i, 1) ^ 2))
    E • mFourierCoeff ψ k = (16 * π ^ 2) • mFourierCoeff ψ k := by
  have h := FilledShell.slater_fourier_eigenstate (d := 2) firstModes k
  have he : FilledShell.energy (univ.map firstModes) = 16 * π ^ 2 := filled_energy
  have hw (X) : FilledShell.slaterWave firstModes X = slaterWave firstModes X := rfl
  simpa only [he, FilledShell.radiusSq, Fin.sum_univ_two, hw] using h


/-- The actual one-body marginal, obtained by integrating the squared normalized
determinant over four particle positions with probability Haar measure. -/
theorem firstShell_density (x : UnitAddTorus (Fin 2)) :
    5 * (∫ y : UnitAddTorus (Fin 4 × Fin 2), ‖slaterWave firstModes
      (Fin.cons x (fun a b ↦ y (a, b)))‖ ^ 2
      ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle (T := 1))) = 5 := by
  have hm := FilledShell.slater_marginal (n := 4) (d := 2) firstModes x
  change (∫ y : UnitAddTorus (Fin 4 × Fin 2), ‖slaterWave firstModes
    (Fin.cons x (fun a b ↦ y (a, b)))‖ ^ 2
    ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle (T := 1))) = 1 at hm
  rw [hm, mul_one]

end QM.ManyBody.Torus.Square
