/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Crossing.Singlets
import DFT.Lattice.Bridge.Crossing.Lines

/-!
# The trimer response in two independent density channels

Odd and even probes are uncoupled. Sum over the entire singlet
basis in each matrix entry, using squared frequency as variable.

## Main results

* `interacting` reduces the Lehmann sum to one odd and two even lines.
* `reference` gives the response of the unperturbed trimer.
-/

namespace DFT.Lattice.Bridge.Crossing

noncomputable section
open Real Matrix Ensemble Ensemble.Dimer

abbrev Channel := Matrix (Fin 2) (Fin 2) ℝ

def spectral (E : Ket) (u : Fin 2 → Ket) (z : ℝ) : Channel :=
  Matrix.of fun i j => ∑ k, 2 * E k * (u i k * u j k) / (z - E k ^ 2)

def response (g x z : ℝ) :=
  spectral (energies g x) ![resolve g x oddSource,resolve g x evenSource] z

def free (z : ℝ) := spectral additive ![oddSource,evenSource] z

def channels (x y : ℝ) : Channel := diagonal ![x,y]

variable {g : ℝ}

theorem interacting (hg : 0 < g) (x z : ℝ) :
    response g x z = channels (2/(z-1)) ((lines g x).response z) := by
  obtain ⟨ho,he,ha,hb⟩ := line_weights hg x
  rw [response, ho, he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spectral, energies, channels, lines, TwoLines.response, oddSource,
      Fin.sum_univ_succ, diagonal_apply]
  rw [← sq, ← sq, ha, hb]

theorem reference (z : ℝ) : free z = channels (2/(z-1)) (8/(z-4)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [free, spectral, additive, channels, oddSource, evenSource,
      Fin.sum_univ_succ, diagonal_apply]
  rw [← sq, mul_pow, halfRoot_sq]
  norm_num

theorem inverse {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (channels s t)⁻¹ = channels s⁻¹ t⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [channels, channels, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hs, ht]

def evenOnly (c : ℝ) := channels 0 c

theorem rank_one {c : ℝ} (hc : c ≠ 0) : (evenOnly c).rank = 1 := by
  classical
  rw [evenOnly, channels, Matrix.rank_diagonal, Fintype.card_subtype]
  have hf : Finset.univ.filter (fun i : Fin 2 => ![(0 : ℝ),c] i ≠ 0) = {1} := by
    ext i
    fin_cases i <;> simp [hc]
  rw [hf, Finset.card_singleton]

end

end DFT.Lattice.Bridge.Crossing
