/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCloud
import QM.ManyBody.BoseMode
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Periodic cubic Bose gas in momentum space

## Main results

* `box` gives the finite-volume thermal profile, including the zero mode.
* `minimum` identifies the lowest one-particle energy above the chemical potential.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic

open QM.ManyBody.BoseMode Filter Topology Set Real
noncomputable section

/-- One representative of each momentum, with the last point equivalent to zero. -/
def mesh (n : ℕ) (k : Fin (n + 1)) : ℝ := ((k.val + 1 : ℕ) : ℝ) / ↑(n + 1 : ℕ)

/-- Nearest-neighbour dispersion in one direction, in units of hopping. -/
def band (x : ℝ) := 4 * sin (π * x) ^ 2

abbrev Mode (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Fin (n + 1)

def energy {n : ℕ} (k : Mode n) :=
  band (mesh n k.1) + band (mesh n k.2.1) + band (mesh n k.2.2)

def origin (n : ℕ) : Mode n := (Fin.last n, Fin.last n, Fin.last n)

def density (β : ℝ) (n : ℕ) (e : ℝ) :=
  (∑ k : Mode n, depletion β (e + energy k)) / (↑(n + 1 : ℕ) : ℝ) ^ 3

variable {β e : ℝ} {n : ℕ}

lemma band_nonneg (x : ℝ) : 0 ≤ band x := by unfold band; positivity

lemma energy_nonneg (k : Mode n) : 0 ≤ energy k :=
  add_nonneg (add_nonneg (band_nonneg _) (band_nonneg _)) (band_nonneg _)

lemma energy_origin (n : ℕ) : energy (origin n) = 0 := by
  have h : mesh n (Fin.last n) = 1 := div_self (by positivity : (↑(n + 1 : ℕ) : ℝ) ≠ 0)
  simp [origin, energy, h, band]

theorem minimum (n : ℕ) (e : ℝ) : IsLeast (range fun k : Mode n ↦ e + energy k) e :=
  ⟨⟨origin n, by simp [energy_origin]⟩,
    by rintro _ ⟨k, rfl⟩; exact le_add_of_nonneg_right (energy_nonneg k)⟩

variable (hb : 0 < β)
include hb

private lemma strict (n : ℕ) : StrictAntiOn (density β n) (Ioi 0) := by
  intro a ha b _ hab
  exact div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun k _ ↦ depletion_lt hb (add_pos_of_pos_of_nonneg ha (energy_nonneg k))
      (add_lt_add_left hab _)) (by positivity)

lemma lowest (n : ℕ) (he : 0 < e) :
    depletion β e / (↑(n + 1 : ℕ) : ℝ) ^ 3 ≤ density β n e := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hh (k : Mode n) : 0 ≤ depletion β (e + energy k) :=
    (inv_pos.mpr (depletion_den_pos hb (add_pos_of_pos_of_nonneg he (energy_nonneg k)))).le
  simpa only [energy_origin, add_zero] using
    Finset.single_le_sum (f := fun k ↦ depletion β (e + energy k))
        (fun k _ ↦ hh k) (Finset.mem_univ (origin n))

/-- The normalized momentum sum has a pole at zero gap for every side length. -/
def box (hb : 0 < β) (n : ℕ) : FiniteProfile where
  D := density β n
  nonneg := fun e he ↦ (div_nonneg (inv_pos.mpr (depletion_den_pos hb he)).le
    (by positivity)).trans (lowest hb n he)
  anti := (strict hb n).antitoneOn
  strict := strict hb n
  decay := by
    have hh (k : Mode n) : Tendsto (fun e ↦ depletion β (e + energy k)) atTop (𝓝 0) :=
      (depletion_decay hb).comp (tendsto_atTop_add_const_right atTop (energy k) tendsto_id)
    simpa only [Finset.sum_const_zero, zero_div] using!
      (tendsto_finsetSum (a := fun _ ↦ (0 : ℝ)) Finset.univ
        (fun k _ ↦ hh k)).div_const ((↑(n + 1 : ℕ) : ℝ) ^ 3)
  cont := by
    intro e he
    apply ContinuousAt.continuousWithinAt
    have hh (k : Mode n) : ContinuousAt (fun x ↦ depletion β (x + energy k)) e := by
      unfold depletion
      fun_prop (disch := exact (depletion_den_pos hb
        (add_pos_of_pos_of_nonneg he (energy_nonneg k))).ne')
    unfold density
    fun_prop
  pole := by
    apply tendsto_atTop_mono' _ _ ((depletion_pole hb).atTop_div_const (by positivity :
      0 < (↑(n + 1 : ℕ) : ℝ) ^ 3))
    filter_upwards [self_mem_nhdsWithin] with e he
    exact lowest hb n he

end
end DFT.Lattice.Bridge.BoseCloud.Cubic
