/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Lattice Chern number on a finite periodic grid

For a field of occupied frames, the links are determinants of overlaps of neighboring
frames. The oriented product around each elementary plaquette enters the principal
complex logarithm. The grid can be any finite additive commutative group with steps
`x` and `y`, in particular a rectangular torus with its two coordinate steps.

## Main results

* `latticeChernNumber_integral` gives integrality when both families of links are nonzero.
* `latticeChernNumber_gauge` proves invariance under sitewise unitary changes of frame.
* `latticeChernNumber_eq_of_projector_eq` gives equality for orthonormal frames of the
  same occupied projectors.
-/

namespace QM.Finite

open Matrix

variable {K a n : Type*} [AddCommGroup K] [Fintype K]
variable [Fintype a] [Fintype n] [DecidableEq n]

/-- Determinant of the overlap of the frames at `k` and `k + e`. -/
noncomputable def overlapLink (u : K → Matrix a n ℂ) (e k : K) : ℂ :=
  ((u k)ᴴ * u (k + e)).det

/-- Oriented plaquette product with its two backward links in the denominator. -/
noncomputable def chernPlaquette (u : K → Matrix a n ℂ) (x y k : K) : ℂ :=
  (overlapLink u x k * overlapLink u y (k + x)) /
    (overlapLink u x (k + y) * overlapLink u y k)

/-- Fukui–Hatsugai–Suzuki number using the principal logarithm. -/
noncomputable def latticeChernNumber (u : K → Matrix a n ℂ) (x y : K) : ℂ :=
  (∑ k, Complex.log (chernPlaquette u x y k)) / (2 * Real.pi * Complex.I)

/-- On the periodic grid every edge occurs once in each orientation. -/
private theorem prod_chernPlaquette (u : K → Matrix a n ℂ) (x y : K)
    (hx : ∀ k, overlapLink u x k ≠ 0) (hy : ∀ k, overlapLink u y k ≠ 0) :
    ∏ k, chernPlaquette u x y k = 1 := by
  simp only [chernPlaquette, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have shifted (f : K → ℂ) (e : K) : (∏ k, f (k + e)) = ∏ k, f k :=
    Equiv.prod_comp (Equiv.addRight e) f
  rw [shifted, shifted]
  exact div_self (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => hx k)
    (Finset.prod_ne_zero_iff.mpr fun k _ => hy k))

/-- The sum of principal plaquette logarithms is an integer multiple of 2πi. -/
theorem latticeChernNumber_integral (u : K → Matrix a n ℂ) (x y : K)
    (hx : ∀ k, overlapLink u x k ≠ 0) (hy : ∀ k, overlapLink u y k ≠ 0) :
    ∃ m : ℤ, latticeChernNumber u x y = m := by
  have hp (k : K) : chernPlaquette u x y k ≠ 0 :=
    div_ne_zero (mul_ne_zero (hx k) (hy _)) (mul_ne_zero (hx _) (hy k))
  have he : Complex.exp (∑ k, Complex.log (chernPlaquette u x y k)) = 1 := by
    simpa only [Complex.exp_sum, Complex.exp_log (hp _)] using prod_chernPlaquette u x y hx hy
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨m, ?_⟩
  rw [latticeChernNumber, hm, mul_div_cancel_right₀]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

omit [Fintype K] in
/-- A change of frame multiplies a link by determinant factors at its two endpoints. -/
theorem overlapLink_gauge (u : K → Matrix a n ℂ) (g : K → unitaryGroup n ℂ) (e k : K) :
    overlapLink (fun k => u k * (g k).val) e k =
      (g k).val.det⁻¹ * overlapLink u e k * (g (k + e)).val.det := by
  have h := congrArg Matrix.det (g k).property.1
  simp only [star_eq_conjTranspose, det_mul, det_one] at h
  unfold overlapLink
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (u k)ᴴ, det_mul, det_mul,
    ← inv_eq_of_mul_eq_one_left h, mul_assoc]

/-- Changing the occupied frame independently at each vertex leaves the lattice Chern
number invariant. The determinant phases cancel on each plaquette before taking its log. -/
theorem latticeChernNumber_gauge (u : K → Matrix a n ℂ) (g : K → unitaryGroup n ℂ) (x y : K) :
    latticeChernNumber (fun k => u k * (g k).val) x y = latticeChernNumber u x y := by
  have hn (k : K) : (g k).val.det ≠ 0 := (UnitaryGroup.det_isUnit (g k)).ne_zero
  have path (k e f : K) :
      overlapLink (fun k => u k * (g k).val) e k *
        overlapLink (fun k => u k * (g k).val) f (k + e) =
      (overlapLink u e k * overlapLink u f (k + e)) *
        ((g k).val.det⁻¹ * (g (k + e + f)).val.det) := by
    rw [overlapLink_gauge, overlapLink_gauge]
    field_simp [hn]
  apply congrArg (· / (2 * (Real.pi : ℂ) * Complex.I))
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg Complex.log
  rw [chernPlaquette, mul_comm (overlapLink _ x (k + y)), path, path,
    add_right_comm k y x, mul_div_mul_right _ _ (mul_ne_zero
      (inv_ne_zero (hn k)) (hn _)), chernPlaquette,
    mul_comm (overlapLink u y k)]

/-- Orthonormal frames of the same projectors differ by a sitewise unitary change of frame. -/
theorem exists_unitary_frame_change {ι : Type*} (u v : ι → Matrix a n ℂ)
    (hu : ∀ k, (u k)ᴴ * u k = 1) (hv : ∀ k, (v k)ᴴ * v k = 1)
    (hP : ∀ k, u k * (u k)ᴴ = v k * (v k)ᴴ) :
    ∃ g : ι → unitaryGroup n ℂ, (fun k => u k * (g k).val) = v := by
  have huv (k : ι) : u k * ((u k)ᴴ * v k) = v k := by
    rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc, hv, Matrix.mul_one]
  let g (k : ι) : unitaryGroup n ℂ := ⟨(u k)ᴴ * v k, (by
    constructor
    · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc, huv, hv]
    · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc (v k), ← hP, Matrix.mul_assoc, hu,
        Matrix.mul_one, hu])⟩
  exact ⟨g, funext huv⟩

/-- Orthonormal frames of the same family of occupied projectors give the same number. -/
theorem latticeChernNumber_eq_of_projector_eq (u v : K → Matrix a n ℂ)
    (hu : ∀ k, (u k)ᴴ * u k = 1) (hv : ∀ k, (v k)ᴴ * v k = 1)
    (hP : ∀ k, u k * (u k)ᴴ = v k * (v k)ᴴ) (x y : K) :
    latticeChernNumber u x y = latticeChernNumber v x y := by
  obtain ⟨g, he⟩ := exists_unitary_frame_change u v hu hv hP
  rw [← latticeChernNumber_gauge u g x y, he]

end QM.Finite
