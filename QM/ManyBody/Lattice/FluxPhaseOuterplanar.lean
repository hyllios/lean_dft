/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.LinearAlgebra.Matrix.GramMinors
import ForMathlib.LinearAlgebra.Matrix.NoncrossingSigning
import QM.ManyBody.Lattice.FluxPhaseBipartite

/-!
# Canonical flux on bipartite trees of rings

Use a circular ordering of the vertices in which the occupied edges are noncrossing
chords. The sign of a hopping is positive precisely when its row precedes its column.
All minors attain their largest possible modulus at once.

## Main results

* `outerplanar_flux_minimum` minimizes the half-filled energy for arbitrary edge moduli.
* `twoSquares_flux_minimum` specializes the result to two squares sharing an edge.
-/

open Matrix

namespace QM.ManyBody

/-- The canonical bipartite hopping block associated with a noncrossing vertex order. -/
noncomputable def canonicalFluxBlock {m n : Type*} (x : m → ℝ) (y : n → ℝ)
    (B : Matrix m n ℂ) : Matrix m n ℂ := (orderSigning x y B).map Complex.ofRealHom

theorem canonicalFluxBlock_norm {m n : Type*} (x : m → ℝ) (y : n → ℝ)
    (B : Matrix m n ℂ) (i : m) (j : n) : ‖canonicalFluxBlock x y B i j‖ = ‖B i j‖ := by
  simp [canonicalFluxBlock, orderSigning, apply_ite]

/-- At fixed hopping moduli, the canonical flux minimizes the half-filled energy on
every bipartite support supplied with a noncrossing order of its vertices. -/
theorem outerplanar_flux_minimum {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (B : Matrix (Fin m) (Fin n) ℂ) (hx : Function.Injective x) (hy : Function.Injective y)
    (hd : ∀ i j, x i ≠ y j) (h : NoncrossingSupport x y B) :
    fermiSeaEnergy (bipartiteHop (canonicalFluxBlock x y B)) ≤ fermiSeaEnergy (bipartiteHop B) := by
  apply fermiSeaEnergy_le_of_gram_det
  intro r hr
  apply norm_det_one_add_gram_le_of_minors _ _ _ hr.le
  intro k I J
  rw [canonicalFluxBlock, ← Complex.ofRealHom.map_det_submatrix, Complex.ofRealHom_eq_coe,
    Complex.norm_real, Real.norm_eq_abs]
  exact norm_det_le_orderSigning (x ∘ I) (y ∘ J) (B.submatrix I J)
    (hx.comp I.injective) (hy.comp J.injective) (fun i j => hd (I i) (J j))
    (h.submatrix I J)

/-- The rows and columns follow the outer hexagon. The two missing corner entries leave
seven independently weighted bonds. The two negative entries give π on both squares. -/
theorem twoSquares_flux_minimum (B : Matrix (Fin 3) (Fin 3) ℂ)
    (h₀₂ : B 0 2 = 0) (h₂₀ : B 2 0 = 0) :
    let C : Matrix (Fin 3) (Fin 3) ℂ :=
      !![(‖B 0 0‖ : ℂ), ‖B 0 1‖, 0;
        -‖B 1 0‖, ‖B 1 1‖, ‖B 1 2‖;
        0, ‖B 2 1‖, -‖B 2 2‖]
    fermiSeaEnergy (bipartiteHop C) ≤ fermiSeaEnergy (bipartiteHop B) := by
  let x : Fin 3 → ℝ := ![0, 2, 4]
  let y : Fin 3 → ℝ := ![1, 5, 3]
  have hx : Function.Injective x := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [x]
  have hy : Function.Injective y := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [y]
  have hd : ∀ i j, x i ≠ y j := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [x, y]
  have h : NoncrossingSupport x y B := by
    intro i i' j j' hi hj hb hb'
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      norm_num [x, y, Set.mem_Ioo, min_def, max_def, h₀₂, h₂₀] at *
  convert outerplanar_flux_minimum x y B hx hy hd h using 3
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [canonicalFluxBlock, orderSigning, x, y, h₀₂, h₂₀]

end QM.ManyBody
