/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Approximation
import QM.ManyBody.UniformGas.BlockLimit

/-! # Variation of the local integrand within one cell -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

variable {a δ : ℝ} {k N : ℕ}

open scoped NNReal

variable {ρ : X → ℝ} {L : ℝ≥0} {z : Index} {x : X}

/-- Lipschitz constant of the cube root of the density. -/
def Slope (ρ : X → ℝ) (L : ℝ≥0) : Prop := LipschitzWith L (fun x ↦ ρ x ^ (1 / 3 : ℝ))

lemma variation (h : Profile ρ) (hl : Slope ρ L) (hd : 0 < δ) (hx : x ∈ grid δ z) :
    ρ x ^ (1 / 3 : ℝ) - level ρ δ z ^ (1 / 3 : ℝ) ≤ 2 * L * δ := by
  let b := ρ x ^ (1 / 3 : ℝ) - 2 * L * δ
  suffices he : b ≤ level ρ δ z ^ (1 / 3 : ℝ) by unfold b at he; linarith
  by_cases hb : b ≤ 0
  · exact hb.trans (Real.rpow_nonneg (level_nonneg h _ _) _)
  have he : b ^ 3 ≤ level ρ δ z := by
    refine le_csInf ⟨_, mem_image_of_mem ρ hx⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hu := (LipschitzWith.dist_le_mul hl y x).trans
      (mul_le_mul_of_nonneg_left (grid_size hd hx hy) L.coe_nonneg)
    rw [Real.dist_eq, abs_le] at hu
    have hy' : b ≤ ρ y ^ (1 / 3 : ℝ) := by unfold b; linarith
    exact (pow_le_pow_left₀ (not_le.mp hb).le hy' 3).trans_eq (third (h.nonneg y))
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0)
    (Real.rpow_nonneg (level_nonneg h _ _) _) (by rwa [third (level_nonneg h _ _)])

lemma loss {p u t : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) (hp : u ≤ p) :
    p ^ 4 - t ^ 3 * u ≤ (4 * (p - u) + 3 * (u - t)) * p ^ 3 := by
  have hn := ht.trans hu
  have hq := hu.trans hp
  have hr := hn.trans hp
  have h₁ : p ^ 3 + u * p ^ 2 + u ^ 2 * p + u ^ 3 ≤ 4 * p ^ 3 := by
    calc
      _ ≤ p ^ 3 + p * p ^ 2 + p ^ 2 * p + p ^ 3 := by gcongr
      _ = _ := by ring
  have h₂ : (u ^ 2 + u * t + t ^ 2) * u ≤ 3 * p ^ 3 := by
    calc
      _ ≤ (p ^ 2 + p * p + p ^ 2) * p := by gcongr
      _ = _ := by ring
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu)]

end QM.ManyBody.UniformGas
end
