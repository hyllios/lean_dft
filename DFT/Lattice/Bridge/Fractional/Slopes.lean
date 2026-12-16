/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Minimizers

/-!
# Flat spin regions and the charge jump of separated atoms

At two particles the spin dependence changes precisely at the
transfer threshold. The one-sided slopes at zero magnetization
measure the absolute difference of the two competing costs.

## Main results

* `spin_energy` gives the full two-particle spin dependence.
* `transfer_gap` computes the slope jump at zero spin.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real

variable {t U θ ν : ℝ}

variable {x y z a b Δ : ℝ}

lemma half_capacity (h : x + y = 2) : capacity x y = 2 - |x - y| / 2 := by
  rcases le_total x y with ha|ha
  · rw [capacity,min_eq_left (by linarith : x ≤ 1),min_eq_right (by linarith : 1 ≤ y),
      abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith
  rw [capacity,min_eq_right (by linarith : 1 ≤ x),min_eq_left (by linarith : y ≤ 1),
    abs_of_nonneg (sub_nonneg.mpr ha)]
  linarith

theorem spin_energy (h : Valid x y) (hu : 0 ≤ U) (hd : 0 ≤ Δ) (hn : x + y = 2) :
    IsLeast (energies U Δ x y) (min 0 (U - 2 * Δ) * (1 - |x - y| / 2)) := by
  have hh := minimum h hu hd
  have he : 1 ≤ capacity x y := by linarith [(cap_bounds h).1]
  rw [hn,surface,show baseline 2 = 0 by norm_num [baseline],
    show threshold 2 = 1 by norm_num [threshold],max_eq_left (sub_nonneg.mpr he),
    half_capacity hn] at hh
  convert hh using 1
  rcases le_total U (2 * Δ) with hl|hl
  · rw [min_eq_right (sub_nonpos.mpr hl),min_eq_left hl]
    ring
  rw [min_eq_left (sub_nonneg.mpr hl),min_eq_right hl]
  ring

def balanced (U Δ n : ℝ) := surface U Δ n (capacity (n/2) (n/2))

lemma around (U Δ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    balanced U Δ (2 - θ) = -Δ * (2 - θ) + min U (2 * Δ) * (1 - θ) ∧
    balanced U Δ (2 + θ) = -Δ * (2 - θ) + U * θ + min U (2 * Δ) * (1 - θ) := by
  obtain ⟨hl,hr⟩ := hθ
  constructor
  · rw [balanced,capacity,min_eq_left (by linarith : (2 - θ) / 2 ≤ 1),surface,baseline,
      threshold,max_eq_right (by linarith : 2 - θ - 2 ≤ 0),
      max_eq_left (by linarith : 2 - θ - 1 ≤ 1),
      max_eq_left (by linarith : 0 ≤ (2 - θ) / 2 + (2 - θ) / 2 - 1)]
    ring
  rw [balanced,capacity,min_eq_right (by linarith : 1 ≤ (2 + θ) / 2),surface,baseline,
    threshold,max_eq_left (by linarith : 0 ≤ 2 + θ - 2),
    max_eq_right (by linarith : 1 ≤ 2 + θ - 1),
    max_eq_left (by linarith : 0 ≤ 1 + 1 - (2 + θ - 1))]
  ring

theorem transfer_gap (U Δ : ℝ) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    (balanced U Δ (2 + θ) - balanced U Δ 2) / θ -
      (balanced U Δ 2 - balanced U Δ (2 - θ)) / θ = |U - 2 * Δ| := by
  have he : balanced U Δ 2 = -Δ * 2 + min U (2 * Δ) := by
    simpa using (around U Δ (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)).1
  obtain ⟨hl,hr⟩ := around U Δ ⟨hθ.1.le,hθ.2⟩
  rw [he,hl,hr]
  have h0 := hθ.1
  rcases le_total U (2 * Δ) with ha|ha
  · rw [min_eq_left ha,abs_of_nonpos (sub_nonpos.mpr ha)]
    field_simp
    ring
  rw [min_eq_right ha,abs_of_nonneg (sub_nonneg.mpr ha)]
  field_simp
  ring

end

end DFT.Lattice.Bridge.Fractional
