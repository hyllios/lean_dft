/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.UCP.HalfSpace

/-!
# Restricting `H¹₀` functions to `{xᵢ < t₀}`

A weakly differentiable `F` restricts to the half-space `{xᵢ < t₀}` with weak derivatives
`1_{xᵢ < t₀} ∂ₖF`, provided `F` is small near the plane in the averaged sense
`(1/δ) ∫_{t₀ - δ < xᵢ < t₀} |F| → 0`: the case `c = eᵢ` of `isWDT_halfL` (`Line/GroundState/UCP/HalfSpace`).

* `HalfT`, `HalfT_eq_HalfL`, `cutT` (the cutoff `θ((t₀ - xᵢ)/δ)`), `slab`.
* **`isWD_cut`**.
-/

open DFT.Continuum.General

open QM.Finite

namespace DFT.Continuum.Line.GroundState

open MeasureTheory Set Real Filter Topology

variable {n : ℕ}

/-- The half-space `xᵢ < t₀`. -/
def HalfT (i : Fin (n + 1)) (t0 : ℝ) : Set (Cfg n) := {x | x i < t0}

lemma measurableSet_HalfT (i : Fin (n + 1)) (t0 : ℝ) : MeasurableSet (HalfT (n := n) i t0) :=
  measurableSet_lt (measurable_pi_apply i) measurable_const

lemma HalfT_eq_HalfL (i : Fin (n + 1)) (t0 : ℝ) :
    HalfT (n := n) i t0 = HalfL (Pi.single i 1) t0 := by
  ext x
  simp [HalfT, HalfL, single_dotProduct]

/-- The cutoff `θ((t₀ - xᵢ)/δ)`. -/
noncomputable def cutT (i : Fin (n + 1)) (t0 δ : ℝ) (x : Cfg n) : ℝ :=
  smoothTransition ((t0 - x i) / δ)

/-- The slab `t₀ - δ < xᵢ < t₀` as a function of `x`. -/
noncomputable def slab (i : Fin (n + 1)) (t0 δ : ℝ) (x : Cfg n) : ℝ :=
  (Ioo (t0 - δ) t0).indicator (fun _ => (1 : ℝ)) (x i)

lemma measurable_slab (i : Fin (n + 1)) (t0 δ : ℝ) : Measurable (slab (n := n) i t0 δ) :=
  (measurable_const.indicator measurableSet_Ioo).comp (measurable_pi_apply i)

lemma slab_nonneg (i : Fin (n + 1)) (t0 δ : ℝ) (x : Cfg n) : 0 ≤ slab i t0 δ x := by
  unfold slab; by_cases h : x i ∈ Ioo (t0 - δ) t0 <;> simp [h]

lemma slab_le_one (i : Fin (n + 1)) (t0 δ : ℝ) (x : Cfg n) : slab i t0 δ x ≤ 1 := by
  unfold slab; by_cases h : x i ∈ Ioo (t0 - δ) t0 <;> simp [h]

/-- **Restriction to `{xᵢ < t₀}`** for `F` small near the plane on average. -/
theorem isWD_cut {F G : Cfg n → ℝ} {k : Fin (n + 1)} (hF : MemLp F 2 (μN n)) (hG : IsWD k F G)
    (i : Fin (n + 1)) (t0 : ℝ)
    (hslab : Tendsto (fun m : ℕ => ((m : ℝ) + 1) *
      ∫ x, slab i t0 (1 / ((m : ℝ) + 1)) x * |F x| ∂μN n) atTop (𝓝 0)) :
    IsWD k ((HalfT i t0).indicator F) ((HalfT i t0).indicator G) := by
  rw [HalfT_eq_HalfL]
  refine isWD_iff_isWDT.2 (isWDT_halfL hF (isWD_iff_isWDT.1 hG) _ t0 ?_)
  simp only [single_dotProduct, one_mul]
  exact hslab

end DFT.Continuum.Line.GroundState
