/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Bose.Squeezing

/-!
# Ground-state Griffin variables with a quadratic pair source

The auxiliary energy is the squared norm of the shifted annihilator
minus t times the shifted creator. The oscillator is untruncated.

## Main results

* `exists_ground` and `unique_ground` give attainment and uniqueness up to phase.
* `ground_data` computes the amplitude and number of every minimizer.
* `ground_range` characterizes all attainable pairs of Griffin variables.
-/

namespace DFT.Lattice.Bridge.BoseMode.Squeezed

open QM.ManyBody.BoseMode QM.ManyBody.BoseMode.Squeezing
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- Here y and z denote the images of x under annihilation and creation. -/
def energy (φ : ℂ) (t : ℝ) (x y z : Ladder) : ℝ :=
  ‖(y - φ • x) - (t : ℂ) • (z - conj φ • x)‖ ^ 2

/-- Unit ground vector and its two ladder images, defined variationally. -/
def Ground (φ : ℂ) (t : ℝ) (x y z : Ladder) : Prop :=
  Actions x y z ∧ ‖x‖ = 1 ∧ ∀ a b c, Actions a b c → ‖a‖ = 1 →
    energy φ t x y z ≤ energy φ t a b c

variable {φ : ℂ} {t : ℝ} (ht : 0 ≤ t) (hl : t < 1)
  {x y z a b c : Ladder}

include ht hl

theorem exists_ground (φ : ℂ) :
    ∃ x y z, Ground φ t x y z ∧ energy φ t x y z = 0 := by
  obtain ⟨v, w, hv, h⟩ := exists_vacuum ht hl
  have he : energy φ t (displace φ v) (displace φ ((t : ℂ) • w + φ • v))
      (displace φ (w + conj φ • v)) = 0 := by
    simp only [energy, map_add, map_smul, add_sub_cancel_right, sub_self, norm_zero]
    norm_num
  refine ⟨_, _, _, ⟨h.shift φ, by simpa using hv, fun _ _ _ _ _ => ?_⟩, he⟩
  rw [he]
  exact sq_nonneg _

theorem zero_energy (h : Ground φ t x y z) : energy φ t x y z = 0 := by
  obtain ⟨a, b, c, hg, he⟩ := exists_ground ht hl φ
  exact le_antisymm ((h.2.2 _ _ _ hg.1 hg.2.1).trans_eq he) (sq_nonneg _)

private lemma reduce (h : Ground φ t x y z) :
    Actions ((displace φ).symm x) ((t : ℂ) • (displace φ).symm (z - conj φ • x))
      ((displace φ).symm (z - conj φ • x)) := by
  have he := zero_energy ht hl h
  rw [energy, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at he
  simpa only [he, map_smul] using h.1.unshift φ

theorem unique_ground (h : Ground φ t x y z) (k : Ground φ t a b c) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ a = u • x := by
  obtain ⟨u, hu, he⟩ := unique_vacuum (reduce ht hl h) (by simpa using h.2.1)
    (reduce ht hl k) (by simpa using k.2.1)
  exact ⟨u, hu, (displace φ).symm.injective (by rw [map_smul, he])⟩

theorem ground_data (h : Ground φ t x y z) :
    ⟪x, y⟫_ℂ = φ ∧ ‖y‖ ^ 2 = ‖φ‖ ^ 2 + t ^ 2 / (1 - t ^ 2) := by
  have he := zero_energy ht hl h
  rw [energy, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at he
  have hd := vacuum_data ht hl (reduce ht hl h) (by simpa using h.2.1)
  rw [← map_smul, ← he, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.norm_map] at hd
  have hi := hd.1
  constructor
  · rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      h.2.1] at hi
    simpa using sub_eq_zero.mp hi
  have ho : ⟪φ • x, y - φ • x⟫_ℂ = 0 := by rw [inner_smul_left, hi, mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rwa [add_sub_cancel, norm_smul, h.2.1, mul_one, ← sq, ← sq, ← sq, hd.2] at hp

omit ht hl

/-- Squeeze strength for prescribed depletion d. -/
def strength (d : ℝ) := Real.sqrt (d / (1 + d))

lemma inverse_strength {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ strength d ∧ strength d < 1 ∧ strength d ^ 2 / (1 - strength d ^ 2) = d := by
  have hp : 0 < 1 + d := by positivity
  have he : strength d ^ 2 = d / (1 + d) := Real.sq_sqrt (by positivity)
  have hl : d / (1 + d) < 1 := (div_lt_one hp).mpr (by linarith)
  refine ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).mpr (by simpa using hl), ?_⟩
  rw [he, div_eq_iff (sub_pos.mpr hl).ne']
  field_simp
  ring

/-- All compatible Griffin data are ground-state representable with a pair field. -/
theorem ground_range (n : ℝ) (φ : ℂ) :
    (∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∃ x y z, Ground φ t x y z ∧
      ⟪x, y⟫_ℂ = φ ∧ ‖y‖ ^ 2 = n) ↔ ‖φ‖ ^ 2 ≤ n := by
  constructor
  · rintro ⟨t, _, _, x, y, z, h, ha, rfl⟩
    have hu := norm_inner_le_norm (𝕜 := ℂ) x y
    rw [ha, h.2.1, one_mul] at hu
    exact pow_le_pow_left₀ (norm_nonneg _) hu _
  intro hn
  obtain ⟨ht, hl, he⟩ := inverse_strength (sub_nonneg.mpr hn)
  obtain ⟨x, y, z, h, _⟩ := exists_ground ht hl φ
  obtain ⟨ha, hm⟩ := ground_data ht hl h
  exact ⟨_, ht, hl, x, y, z, h, ha, by rw [hm, he, add_sub_cancel]⟩

end
end DFT.Lattice.Bridge.BoseMode.Squeezed
