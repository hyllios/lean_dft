/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Matrix.GramRoot
import ForMathlib.Analysis.Sobolev.Lipschitz
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Noncollinear spin-density gradients

## Main results

* `root_distance` gives the squared-distance estimate for Hilbert-space-valued spinors.
* `spinGradient` bounds the weak derivative energy of the local spin-density square root
  even at changes of rank, including countable mixtures with an H¹ amplitude field.

Roadmap P1 approved by Miguel on 2026-12-15.
-/

noncomputable section

namespace DFT.Continuum.General.Spin

open MeasureTheory Matrix
open scoped MatrixOrder ComplexOrder

/-- Two spin amplitudes. The auxiliary space holds the orbital or ensemble index. -/
abbrev Spinor (H : Type*) [NormedAddCommGroup H] := PiLp 2 (fun _ : Fin 2 => H)

/-- Spin matrices in Hilbert–Schmidt coordinates. -/
abbrev HS := EuclideanSpace ℂ (Fin 2 × Fin 2)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- At each point, contract over the auxiliary degrees of freedom. -/
def density (u : Spinor H) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => inner ℂ (u j) (u i)

/-- The positive matrix square root, with the Hilbert–Schmidt norm. -/
def root (u : Spinor H) : HS :=
  WithLp.toLp 2 fun ij => CFC.sqrt (density u) ij.1 ij.2

private lemma finite_coordinates (u v : Spinor H) :
    ∃ (n : ℕ) (X Y : Matrix (Fin 2) (Fin n) ℂ),
      density u = X * Xᴴ ∧ density v = Y * Yᴴ ∧
      ‖u - v‖ ^ 2 = ∑ i, ∑ j, ‖(X - Y) i j‖ ^ 2 := by
  let V := Submodule.span ℂ (Set.range u.ofLp ∪ Set.range v.ofLp)
  let _ : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).union (Set.finite_range _))
  let a : Fin 2 → V := fun i =>
    ⟨u i, Submodule.subset_span (Or.inl (Set.mem_range_self i))⟩
  let b : Fin 2 → V := fun i =>
    ⟨v i, Submodule.subset_span (Or.inr (Set.mem_range_self i))⟩
  let e := (stdOrthonormalBasis ℂ V).repr
  let mat (c : Fin 2 → V) : Matrix (Fin 2) (Fin (Module.finrank ℂ V)) ℂ :=
    Matrix.of fun i j => e (c i) j
  have he (c : Fin 2 → V) (i j : Fin 2) :
      inner ℂ (c j) (c i) = (mat c * (mat c)ᴴ) i j := by
    rw [← e.inner_map_map, PiLp.inner_apply]
    simp only [RCLike.inner_apply, Matrix.mul_apply, conjTranspose_apply, mat, of_apply]
    rfl
  refine ⟨_, mat a, mat b, Matrix.ext (he a), Matrix.ext (he b), ?_⟩
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖a i - b i‖ ^ 2 = _
  rw [← e.norm_map, EuclideanSpace.norm_sq_eq, map_sub]
  rfl

theorem density_posSemidef (u : Spinor H) : (density u).PosSemidef := by
  obtain ⟨_, X, _, he, _⟩ := finite_coordinates u u
  rw [he]
  exact posSemidef_self_mul_conjTranspose X

/-- Squared distances of the spin roots grow by at most a factor of two. -/
theorem root_distance (u v : Spinor H) : ‖root u - root v‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 := by
  obtain ⟨_, X, Y, hx, hy, he⟩ := finite_coordinates u v
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, he]
  unfold root
  rw [hx, hy]
  exact gramRoot_sub_sq_le X Y

@[simp] theorem root_zero : root (0 : Spinor H) = 0 := by
  have he : density (0 : Spinor H) = 0 := by ext; simp [density]
  ext i
  simp [root, he]

theorem root_lipschitz : LipschitzWith ⟨√2, Real.sqrt_nonneg _⟩ (root (H := H)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, dist_eq_norm]
  change ‖root u - root v‖ ≤ √2 * ‖u - v‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact root_distance u v

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

variable {d : ℕ}

local notation "μd" => (volume : Measure (Fin d → ℝ))

/-- The noncollinear spin gradient estimate. The input field includes the square roots
of the occupation weights. No invertibility or finite-rank hypothesis is required. -/
theorem spinGradient (u : Lp (Spinor H) 2 μd) (v : Fin d → Lp (Spinor H) 2 μd)
    (hv : ∀ j, HasL2DirectionalDerivative (Pi.single j 1) u (v j)) :
    ∃ (g : Lp HS 2 μd) (D : Fin d → Lp HS 2 μd),
      g =ᵐ[volume] (fun x => root (u x)) ∧
      (∀ j, HasL2DirectionalDerivative (Pi.single j 1) g (D j)) ∧
      (∀ j, ‖D j‖ ^ 2 ≤ 2 * ‖v j‖ ^ 2) ∧
      ∑ j, ‖D j‖ ^ 2 ≤ 2 * ∑ j, ‖v j‖ ^ 2 := by
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  choose D hD hn using fun j => (hv j).comp_lipschitz root_lipschitz root_zero
  have he (j : Fin d) : ‖D j‖ ^ 2 ≤ 2 * ‖v j‖ ^ 2 := by
    have hh : ‖D j‖ ≤ √2 * ‖v j‖ := hn j
    simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
      pow_le_pow_left₀ (norm_nonneg _) hh 2
  refine ⟨root_lipschitz.compLp root_zero u, D, ?_, hD, he, ?_⟩
  · exact root_lipschitz.coeFn_compLp root_zero u
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => he j

end DFT.Continuum.General.Spin
