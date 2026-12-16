/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseLattice.HeatBound
import DFT.Lattice.Bridge.BoseLattice.Cooling

/-!
# Sampling a nodal depletion on periodic grids

## Main results

* `grid_inverse` gives the unique thermal fit for every midpoint grid.
* `grid_bounds` forces the largest fitted potential to diverge even though
  the spectral gap is bounded below independently of the mesh.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral Real Filter Topology
open scoped ComplexOrder
noncomputable section

variable {M : ℕ} [NeZero M] {β : ℝ}

/-- The periodic discretization of -∂² on the unit ring, also for one or two sites. -/
def kinetic (M : ℕ) [NeZero M] : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦
  (if i = j then 2 * (M : ℂ) ^ 2 else 0) -
    (if i + 1 = j then (M : ℂ) ^ 2 else 0) -
    (if i - 1 = j then (M : ℂ) ^ 2 else 0)

lemma kinetic_hermitian : (kinetic M).IsHermitian := by
  ext i j
  simp only [kinetic, conjTranspose_apply, Matrix.of_apply, star_sub, apply_ite star,
    star_mul, star_pow, star_natCast, star_ofNat, star_zero]
  have h₁ : j + 1 = i ↔ i - 1 = j := by rw [sub_eq_iff_eq_add, eq_comm]
  have h₂ : j - 1 = i ↔ i + 1 = j := by rw [sub_eq_iff_eq_add, eq_comm]
  simp only [eq_comm (a := j) (b := i), h₁, h₂, mul_comm ((M : ℂ) ^ 2) 2]
  ring

private lemma kinetic_off (i j : Fin M) (h : i ≠ j) : kinetic M i j ≤ 0 := by
  simp only [kinetic, Matrix.of_apply, h, ↓reduceIte]
  have hp : 0 ≤ (M : ℂ) ^ 2 := pow_nonneg (Nat.cast_nonneg _) _
  exact sub_nonpos.mpr ((sub_nonpos.mpr (by split <;> simp [hp])).trans
    (by split <;> simp [hp]))

private lemma kinetic_sum (i : Fin M) : ∑ j, kinetic M i j = 0 := by
  simp [kinetic, Finset.sum_sub_distrib]
  ring

/-- Site numbers for the continuum depletion sin²(π x), in a cell of length 1/M. -/
def gridNumber (φ : Fin M → ℂ) (i : Fin M) : ℝ :=
  ‖φ i‖ ^ 2 + sin (π * ((i.val + 1/2 : ℝ) / M)) ^ 2 / M

private lemma grid_pos (φ : Fin M → ℂ) (i : Fin M) : 0 < gridNumber φ i - ‖φ i‖ ^ 2 := by
  rw [gridNumber, add_sub_cancel_left]
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hi : (i.val : ℝ) + 1 ≤ M := by exact_mod_cast i.isLt
  refine div_pos (pow_pos (sin_pos_of_pos_of_lt_pi (by positivity) ?_) _) hm
  exact mul_lt_of_lt_one_right pi_pos ((div_lt_one hm).mpr (by linarith))

theorem grid_inverse (hb : 0 < β) (φ : Fin M → ℂ) :
    ∃! p, Thermal (kinetic M) β (gridNumber φ) φ p := by
  obtain ⟨h, u⟩ := thermal_inverse kinetic_hermitian hb (gridNumber φ) φ
  obtain ⟨p, hp⟩ := h.mpr (grid_pos φ)
  exact ⟨p, hp, fun q hq ↦ u q p hq hp⟩

private lemma grid_mass (φ : Fin M → ℂ) :
    ∑ i, (gridNumber φ i - ‖φ i‖ ^ 2) ≤ 1 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  calc
    _ ≤ ∑ _i : Fin M, (1 : ℝ) / M := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [gridNumber, add_sub_cancel_left]
      exact div_le_div_of_nonneg_right (sin_sq_le_one _) hm.le
    _ = 1 := by simp [hm.ne']

theorem grid_bounds (hb : 0 < β) {φ : Fin M → ℂ} {p : (Fin M → ℝ) × (Fin M → ℂ)}
    (fit : Thermal (kinetic M) β (gridNumber φ) φ p) :
    (∃ i, 2 * log (2 * M / π) / β ≤ p.1 i) ∧
    ∃ ha : (field (kinetic M) p.1).PosDef, log 2 / β ≤ lowest ha.isHermitian := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ p.1 Finset.univ_nonempty
    refine ⟨i, ?_⟩
    have low := heat_bound kinetic_off kinetic_sum hb fit (fun j ↦ hi j (Finset.mem_univ _)) 0
    simp only [Fintype.card_fin, gridNumber, add_sub_cancel_left, Fin.val_zero,
      Nat.cast_zero, zero_add, mul_div_cancel₀ _ hm.ne'] at low
    have hsin : 0 ≤ sin (π * (1 / 2 / M)) := by
      have hm' : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.pos M
      exact (sin_pos_of_pos_of_lt_pi (by positivity)
        (mul_lt_of_lt_one_right pi_pos ((div_lt_one hm).mpr (by linarith)))).le
    have hlog := log_le_log (exp_pos _) (low.trans
      (pow_le_pow_left₀ hsin (sin_le (by positivity)) 2))
    rw [log_exp, show π * (1 / 2 / M) = (2 * M / π)⁻¹ by rw [inv_div]; ring,
      log_pow, log_inv] at hlog
    rw [div_le_iff₀ hb]
    push_cast at hlog
    linarith
  · obtain ⟨⟨ha, he⟩, _⟩ := (thermal_iff hb).mp fit
    refine ⟨ha, le_trans ?_ (gap_bounds hb ha he 0).1⟩
    have h := Finset.sum_pos (fun i _ ↦ grid_pos φ i) Finset.univ_nonempty
    apply div_le_div_of_nonneg_right _ hb.le
    apply log_le_log (by norm_num)
    have h₁ := (inv_le_inv₀ one_pos h).mpr (grid_mass φ)
    rw [inv_one] at h₁
    linarith

/-- For the constant continuum amplitude one, the rescaled source is the potential. -/
theorem grid_source (hb : 0 < β) {p : (Fin M → ℝ) × (Fin M → ℂ)}
    (fit : Thermal (kinetic M) β (gridNumber fun _ ↦ (Real.sqrt M : ℂ)⁻¹)
      (fun _ ↦ (Real.sqrt M : ℂ)⁻¹) p) (i : Fin M) :
    (Real.sqrt M : ℂ) * p.2 i = p.1 i := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hn : (Real.sqrt M : ℂ) ≠ 0 := by positivity
  rw [((thermal_iff hb).mp fit).2, mulVec, dotProduct, ← Finset.sum_mul]
  simp [field, Finset.sum_add_distrib, kinetic_sum, diagonal_apply]
  field_simp

end

end DFT.Lattice.Bridge.BoseLattice
