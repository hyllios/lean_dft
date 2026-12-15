/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Variation
import QM.ManyBody.UniformGas.Rounding

/-! # The finite reference energy and cell error at fixed density -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

variable {a δ : ℝ} {k N : ℕ}

open scoped NNReal

variable {ρ : X → ℝ} {L : ℝ≥0} {z : Index} {x : X}

/-- Variation and rounding errors per unit mass. -/
def penalty (L : ℝ≥0) (δ : ℝ) (N k : ℕ) :=
  8 * L * δ + 3 * k / (δ * radius N)

/-- Local upper estimate, including the two error terms. -/
def estimate (ρ : X → ℝ) (L : ℝ≥0) (δ : ℝ) (N k : ℕ) (x : X) :=
  perVolume k * ρ x ^ (4 / 3 : ℝ) + |perVolume k| * penalty L δ N k * ρ x

lemma estimate_integrable (h : Profile ρ) (L : ℝ≥0) (δ : ℝ) (N k : ℕ) :
    Integrable (estimate ρ L δ N k) :=
  (h.power.const_mul _).add (h.integrable.const_mul _)

lemma local_loss (h : Profile ρ) (hl : Slope ρ L) (hd : 0 < δ)
    (hN : 0 < N) (hk : 0 < k) (hx : x ∈ grid δ z) :
    ρ x ^ (4 / 3 : ℝ) -
        occupied δ (level ρ δ z) N k ^ 3 * level ρ δ z ^ (1 / 3 : ℝ) ≤
      penalty L δ N k * ρ x := by
  obtain ⟨ht, hu, he⟩ := occupied_bounds hd (level_nonneg h δ z) hN hk
  have hp := Real.rpow_le_rpow (level_nonneg h _ _) (level_le h hx)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hg := loss ht hu hp
  rw [third (h.nonneg x), ← four_thirds (Real.rpow_nonneg (h.nonneg x) _),
    third (h.nonneg x)] at hg
  refine hg.trans (mul_le_mul_of_nonneg_right ?_ (h.nonneg x))
  rw [penalty, mul_div_assoc]
  linarith [variation h hl hd hx]

lemma point_estimate (h : Profile ρ) (hl : Slope ρ L) (hd : 0 < δ)
    (hN : 0 < N) (hk : 0 < k) (hx : x ∈ grid δ z) :
    perVolume k * (occupied δ (level ρ δ z) N k ^ 3 * level ρ δ z ^ (1 / 3 : ℝ)) ≤
      estimate ρ L δ N k x := by
  rw [estimate, abs_of_nonpos (perVolume_nonpos k)]
  linarith [mul_le_mul_of_nonpos_left (local_loss h hl hd hN hk hx) (perVolume_nonpos k)]

/-- A zero cell infimum costs nothing because the entire cell is left for the residual. -/
def contribution (ρ : X → ℝ) (δ : ℝ) (N : ℕ) (i : Index) :=
  if 0 < level ρ δ i then
    search (cut (corner δ i) δ (level ρ δ i) N) / (N : ℝ) ^ (4 / 3 : ℝ)
  else 0

lemma cell_estimate (h : Profile ρ) (hl : Slope ρ L) (hd : 0 < δ)
    (hN : 0 < N) (hk : 0 < k) (i : Index) :
    contribution ρ δ N i ≤ ∫ x in grid δ i, estimate ρ L δ N k x := by
  let a := level ρ δ i
  let b := perVolume k * (occupied δ a N k ^ 3 * a ^ (1 / 3 : ℝ))
  have hm : volume (grid δ i) = ENNReal.ofReal (δ ^ 3) := cell_volume _ hd.le
  have he : (∫ _ in grid δ i, b) ≤ ∫ x in grid δ i, estimate ρ L δ N k x := by
    apply setIntegral_mono_on (s := grid δ i)
      (integrableOn_const (by rw [hm]; exact ENNReal.ofReal_ne_top))
      (estimate_integrable h L δ N k).integrableOn (cell_measurable _ _)
    exact fun _ hx ↦ point_estimate h hl hd hN hk hx
  rw [setIntegral_const, smul_eq_mul, Measure.real, hm, ENNReal.toReal_ofReal (by positivity)] at he
  refine le_trans ?_ he
  rw [contribution]
  split_ifs with ha
  · exact cut_upper _ hd ha hN hk
  · have hz : a = 0 := le_antisymm (not_lt.mp ha) (level_nonneg h δ i)
    simp [b, hz]

end QM.ManyBody.UniformGas
end
