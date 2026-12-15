/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Dilation

/-! # Countable grids of physical cubes -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

/-- Index by the upper corner in units of the mesh width. -/
abbrev Index := Fin 3 → ℤ

def corner (δ : ℝ) (z : Index) : X :=
  WithLp.toLp 2 fun i ↦ ((z i : ℝ) - 1) * δ

def grid (δ : ℝ) (z : Index) := cell (corner δ z) δ

def locate (δ : ℝ) (x : X) : Index := fun i ↦ ⌈x i / δ⌉

variable {δ : ℝ} {x y : X} {z : Index}

lemma mem_grid (hd : 0 < δ) : x ∈ grid δ z ↔ locate δ x = z := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  change x i - ((z i : ℝ) - 1) * δ ∈ Ioc 0 δ ↔ ⌈x i / δ⌉ = z i
  rw [Int.ceil_eq_iff, lt_div_iff₀ hd, div_le_iff₀ hd, mem_Ioc]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

lemma locate_measurable (hd : 0 < δ) : Measurable (locate δ) := by
  apply measurable_to_countable'
  intro i
  rw [show (locate δ ⁻¹' {i}) = grid δ i from Set.ext fun _ ↦ (mem_grid hd).symm]
  exact cell_measurable _ _

lemma grid_partition (hd : 0 < δ) : Pairwise (Function.onFun Disjoint (grid δ)) := by
  intro i j h
  exact Set.disjoint_left.mpr fun _ hi hj ↦
    h (((mem_grid hd).mp hi).symm.trans ((mem_grid hd).mp hj))

lemma grid_covers (hd : 0 < δ) : (⋃ z, grid δ z) = univ :=
  eq_univ_of_forall fun _ ↦ mem_iUnion.mpr ⟨_, (mem_grid hd).mpr rfl⟩

lemma grid_size (hd : 0 < δ) (hx : x ∈ grid δ z) (hy : y ∈ grid δ z) :
    dist y x ≤ 2 * δ := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have he (i : Fin 3) : ‖(y - x) i‖ ^ 2 ≤ δ ^ 2 := by
    have hu := hx i
    have hv := hy i
    simp only [mem_Ioc, PiLp.sub_apply] at hu hv
    gcongr
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine (Finset.sum_le_sum fun i _ ↦ he i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  nlinarith [sq_nonneg δ]

end QM.ManyBody.UniformGas
end
