/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Reference
import DFT.Lattice.Bridge.Ensemble.Separated

/-!
# Neutral singlet levels and spin degeneracy at separation

Diagonalize the biased atomic singlet Hamiltonian and compare
its first splitting with the zero-spin charge jump. For strong
repulsion a fully polarized state costs no excitation energy.

## Main results

* `singlets` computes all three levels and the first gap.
* `spin_zero` equates the balanced and fully polarized minima.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real

variable {t U θ ν : ℝ}

variable {x y z a b Δ : ℝ}

open Matrix

def singletH (U Δ : ℝ) :=
  Ensemble.Dimer.atomic U - (2 * Δ) • Ensemble.Dimer.bias

def energiesS (U Δ : ℝ) : Fin 3 → ℝ := ![U - 2 * Δ,0,U + 2 * Δ]

lemma diagonal_form (U Δ : ℝ) :
    singletH U Δ = diagonal (fun i => (energiesS U Δ i : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [singletH,Ensemble.Dimer.atomic,Ensemble.Dimer.bias,energiesS,
      diagonal_apply,Complex.real_smul]

theorem singlets (hu : 0 ≤ U) (hd : 0 ≤ Δ) :
    ∃ i j : Fin 3, i ≠ j ∧
      (∀ k, energiesS U Δ i ≤ energiesS U Δ k) ∧
      (∀ k, k ≠ i → energiesS U Δ j ≤ energiesS U Δ k) ∧
      energiesS U Δ j - energiesS U Δ i = |U - 2 * Δ| := by
  rcases le_total U (2 * Δ) with h|h
  · refine ⟨0,1,by decide,?_,?_,?_⟩
    · intro k
      fin_cases k <;> norm_num [energiesS] <;> linarith
    · intro k hk
      fin_cases k <;> norm_num [energiesS] at *; linarith
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    simp [energiesS]
  refine ⟨1,0,by decide,?_,?_,?_⟩
  · intro k
    fin_cases k <;> norm_num [energiesS] <;> linarith
  · intro k hk
    fin_cases k <;> norm_num [energiesS] at *; linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  simp [energiesS]

theorem spin_zero (hd : 0 ≤ Δ) (hc : 2 * Δ ≤ U) :
    IsLeast (energies U Δ 1 1) 0 ∧ IsLeast (energies U Δ 2 0) 0 := by
  have hu : 0 ≤ U := by linarith
  have he := min_eq_left (sub_nonneg.mpr hc)
  constructor
  · simpa only [he,zero_mul] using spin_energy one hu hd (by norm_num)
  simpa only [he,zero_mul] using spin_energy (show Valid 2 0 by norm_num [Valid]) hu hd
    (by norm_num)

end

end DFT.Lattice.Bridge.Fractional
