/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# A real two-level conical intersection

## Main results

* `twoLevel_spectrum` and `twoLevel_crossing_iff` locate the two energies and their crossing.
* `circleEigenvector_spec` gives a continuous real unit upper eigenvector along the circular path.
* `twoLevel_eigenvector_sign` proves that every such choice returns with the opposite sign.
-/

namespace QM.Finite

open Matrix Real Set

/-- A real symmetric two-level Hamiltonian in mean, splitting, and coupling coordinates. -/
def twoLevel (a x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a + x, y; y, a - x]

/-- The mean and half-difference of the diagonal entries give these coordinates
for every real symmetric two-level Hamiltonian. -/
theorem eq_twoLevel_of_isSymm {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) :
    H = twoLevel ((H 0 0 + H 1 1) / 2) ((H 0 0 - H 1 1) / 2) (H 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevel, hH.apply 0 1] <;> ring

/-- The two energies are the mean diagonal entry plus or minus the cone radius. -/
theorem twoLevel_spectrum (a x y E : ℝ) :
    E ∈ spectrum ℝ (twoLevel a x y) ↔ E = a - √(x ^ 2 + y ^ 2) ∨ E = a + √(x ^ 2 + y ^ 2) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  rw [Matrix.det_fin_two]
  change (E - (a + x)) * (E - (a - x)) - (0 - y) * (0 - y) = 0 ↔ _
  have hs := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
  constructor
  · intro h
    have hz : (E - (a - √(x ^ 2 + y ^ 2))) * (E - (a + √(x ^ 2 + y ^ 2))) = 0 := by
      nlinarith only [h, hs]
    simpa only [mul_eq_zero, sub_eq_zero] using hz
  · rintro (rfl | rfl) <;> nlinarith only [hs]

/-- Two independent real coordinates must vanish for the energy levels to coincide. -/
theorem twoLevel_crossing_iff (a x y : ℝ) :
    a - √(x ^ 2 + y ^ 2) = a + √(x ^ 2 + y ^ 2) ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hz : √(x ^ 2 + y ^ 2) = 0 := by linarith
    have hs := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
    rw [hz] at hs
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  · rintro ⟨rfl, rfl⟩
    simp

/-- The upper eigenvector follows the half-angle along the circular path. -/
noncomputable def circleEigenvector (t : ℝ) : Fin 2 → ℝ := ![cos (t / 2), sin (t / 2)]

private lemma circle_unit (t : ℝ) : circleEigenvector t ⬝ᵥ circleEigenvector t = 1 := by
  simp [circleEigenvector, ← sq]

/-- On the circle the Hamiltonian is twice the upper eigenline projector minus the identity. -/
private lemma circle_mulVec (t : ℝ) (v : Fin 2 → ℝ) :
    twoLevel 0 (cos t) (sin t) *ᵥ v =
      (2 * (circleEigenvector t ⬝ᵥ v)) • circleEigenvector t - v := by
  have ht : 2 * (t / 2) = t := by ring
  have hc := Real.cos_two_mul (t / 2)
  have hc' := Real.cos_two_mul_eq_one_sub (t / 2)
  have hs := Real.sin_two_mul (t / 2)
  rw [ht] at hc hc' hs
  funext i
  simp only [Matrix.mulVec, vec2_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · change (0 + cos t) * v 0 + sin t * v 1 =
      2 * (cos (t / 2) * v 0 + sin (t / 2) * v 1) * cos (t / 2) - v 0
    rw [hc, hs]
    ring
  · change sin t * v 0 + (0 - cos t) * v 1 =
      2 * (cos (t / 2) * v 0 + sin (t / 2) * v 1) * sin (t / 2) - v 1
    rw [hc', hs]
    ring

/-- The half-angle formula supplies a continuous normalized eigenvector of eigenvalue +1. -/
theorem circleEigenvector_spec : Continuous circleEigenvector ∧ ∀ t : ℝ,
    circleEigenvector t ⬝ᵥ circleEigenvector t = 1 ∧
    twoLevel 0 (cos t) (sin t) *ᵥ circleEigenvector t = circleEigenvector t := by
  constructor
  · apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_id.div_const 2)
    · exact Real.continuous_sin.comp (continuous_id.div_const 2)
  · intro t
    refine ⟨circle_unit t, ?_⟩
    rw [circle_mulVec, circle_unit, mul_one, two_smul, add_sub_cancel_right]

/-- Every continuous real unit upper eigenvector on a full turn reverses sign. -/
theorem twoLevel_eigenvector_sign (u : ℝ → Fin 2 → ℝ) (hu : ContinuousOn u (Icc 0 (2 * π)))
    (hunit : ∀ t ∈ Icc 0 (2 * π), u t ⬝ᵥ u t = 1)
    (heig : ∀ t ∈ Icc 0 (2 * π), twoLevel 0 (cos t) (sin t) *ᵥ u t = u t) :
    u (2 * π) = -u 0 := by
  let s (t : ℝ) := circleEigenvector t ⬝ᵥ u t
  have repr (t : ℝ) (ht : t ∈ Icc 0 (2 * π)) : u t = s t • circleEigenvector t := by
    have he := heig t ht
    rw [circle_mulVec] at he
    funext i
    have hi := congrFun he i
    change (2 * s t) * circleEigenvector t i - u t i = u t i at hi
    change u t i = s t * circleEigenvector t i
    linarith
  have signs : MapsTo s (Icc 0 (2 * π)) ({-1, 1} : Set ℝ) := by
    intro t ht
    have hn := hunit t ht
    rw [repr t ht, smul_dotProduct, dotProduct_smul, circle_unit] at hn
    change s t * (s t * 1) = 1 at hn
    have hz : (s t + 1) * (s t - 1) = 0 := by nlinarith only [hn]
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith
    · right; exact sub_eq_zero.mp h
  have sc : ContinuousOn s (Icc 0 (2 * π)) := by
    change ContinuousOn (fun t => circleEigenvector t ⬝ᵥ u t) _
    simp only [vec2_dotProduct]
    have hv (i : Fin 2) := (continuous_apply i).comp circleEigenvector_spec.1
    have hw (i : Fin 2) := (continuous_apply i).comp_continuousOn hu
    exact ((hv 0).continuousOn.mul (hw 0)).add ((hv 1).continuousOn.mul (hw 1))
  have hp : (0 : ℝ) ≤ 2 * π := by positivity
  have h0 := left_mem_Icc.mpr hp
  have hπ := right_mem_Icc.mpr hp
  have same := isPreconnected_Icc.constant_of_mapsTo (Set.toFinite _).isDiscrete sc signs hπ h0
  rw [repr _ hπ, repr _ h0, same]
  funext i
  fin_cases i <;> simp [circleEigenvector]

end QM.Finite
