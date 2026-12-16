/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Flux.Current
import Mathlib.Algebra.Order.Round

/-!
# Opposite one-sided currents at half a flux quantum

Every flux has a minimizing winding number. Exactly at a
crossing the adjacent branches give opposite derivatives.

## Main results

* `crossing` computes both one-sided derivatives of the ground energy.
* `currents` gives the nonzero physical currents of the two states.
-/

namespace QM.Finite.Flux

noncomputable section
open Matrix Real
open scoped ComplexConjugate

namespace Uniform

variable {L : ℕ} [NeZero L] {Φ t : ℝ}
open Filter Topology

def corner (m : ℤ) := (2 * (m : ℝ) + 1) * π

def slopeSize (L : ℕ) (t : ℝ) := 2 * t * sin (π / L) / L

lemma interval_cover (Φ : ℝ) : ∃ m : ℤ, |Φ - 2 * π * m| ≤ π := by
  refine ⟨round (Φ / (2 * π)), ?_⟩
  have hp := Real.pi_pos
  have he := abs_sub_round (Φ / (2 * π))
  rw [div_sub' (by positivity : 2 * π ≠ 0), abs_div, abs_of_pos (by positivity : 0 < 2 * π),
    div_le_iff₀ (by positivity)] at he
  rwa [show 1 / 2 * (2 * π) = π by ring] at he

lemma at_corner (L : ℕ) [NeZero L] (ht : 0 < t) (m : ℤ) :
    energy L t (corner m) = branch L t m (corner m) ∧
    energy L t (corner m) = branch L t (m + 1) (corner m) := by
  constructor <;> apply ground_eq L ht <;> rw [corner, abs_le] <;> push_cast <;>
    constructor <;> linarith [Real.pi_pos]

lemma slopes (L : ℕ) (t : ℝ) (m : ℤ) :
    -current L t m (corner m) = slopeSize L t ∧
    -current L t (m + 1) (corner m) = -slopeSize L t := by
  have he : corner m - 2 * π * m = π := by unfold corner; ring
  have hh : corner m - 2 * π * ((m + 1 : ℤ) : ℝ) = -π := by
    unfold corner
    push_cast
    ring
  rw [current, current, he, hh, neg_div, sin_neg, slopeSize]
  constructor <;> ring

theorem crossing (L : ℕ) [NeZero L] (ht : 0 < t) (m : ℤ) :
    HasDerivWithinAt (energy L t) (slopeSize L t) (Set.Iic (corner m)) (corner m) ∧
    HasDerivWithinAt (energy L t) (-slopeSize L t) (Set.Ici (corner m)) (corner m) := by
  obtain ⟨hl,hr⟩ := at_corner L ht m
  have h₁ := derivative L t (corner m) m
  have h₂ := derivative L t (corner m) (m + 1)
  rw [(slopes L t m).1] at h₁
  rw [(slopes L t m).2] at h₂
  constructor
  · refine h₁.hasDerivWithinAt.congr_of_eventuallyEq ?_ hl
    have hh : 2 * π * m - π < corner m := by unfold corner; linarith [Real.pi_pos]
    filter_upwards [Icc_mem_nhdsLE hh] with φ hφ
    apply ground_eq L ht (m := m)
    unfold corner at hφ
    exact abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  refine h₂.hasDerivWithinAt.congr_of_eventuallyEq ?_ hr
  have hh : corner m < 2 * π * (m + 1 : ℝ) + π := by unfold corner; linarith [Real.pi_pos]
  filter_upwards [Icc_mem_nhdsGE hh] with φ hφ
  apply ground_eq L ht (m := m + 1)
  unfold corner at hφ
  push_cast
  exact abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩

theorem currents (ht : 0 < t) (hL : 3 ≤ L) (m : ℤ) (x : ZMod L) :
    0 < slopeSize L t ∧
    physicalCurrent t (corner m) (plane L m) x = -slopeSize L t ∧
    physicalCurrent t (corner m) (plane L (m + 1)) x = slopeSize L t := by
  have hl : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hs : 0 < sin (π / L) := sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self Real.pi_pos hl)
  rw [physical, physical]
  exact ⟨by unfold slopeSize; positivity, by linarith [(slopes L t m).1],
    by linarith [(slopes L t m).2]⟩

theorem current_limits (ht : 0 < t) (hL : 3 ≤ L) (m : ℤ) (x : ZMod L) :
    Tendsto (fun φ => physicalCurrent t φ (plane L m) x) (𝓝[<] (corner m))
      (𝓝 (-slopeSize L t)) ∧
    Tendsto (fun φ => physicalCurrent t φ (plane L (m + 1)) x) (𝓝[>] (corner m))
      (𝓝 (slopeSize L t)) := by
  obtain ⟨_,hl,hr⟩ := currents ht hL m x
  have hc (j : ℤ) : Continuous (fun φ => physicalCurrent t φ (plane L j) x) := by
    simp only [physical, current]
    fun_prop
  constructor
  · rw [← hl]
    exact (hc m).continuousAt.continuousWithinAt
  rw [← hr]
  exact (hc (m + 1)).continuousAt.continuousWithinAt

end Uniform

end

end QM.Finite.Flux
