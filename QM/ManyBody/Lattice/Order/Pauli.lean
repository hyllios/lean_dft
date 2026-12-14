/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.XXZ
import QM.ManyBody.Lattice.Order.Free

/-!
# Spin-half rotations in the down-spin basis

## Main results

* The box carries the spin representation used by the rotation bound.
-/
namespace QM.ManyBody.XXZ.Half
open QM.ManyBody.Ising QM.ManyBody.MerminWagner Matrix Finset Complex
open scoped Matrix.Norms.L2Operator symmDiff
noncomputable section

abbrev Vertex (N : ℕ) := ↥(box N)
abbrev Mat (N : ℕ) := Matrix (Basis N) (Basis N) ℂ
variable {N : ℕ}

def toggle (x : Vertex N) := flip (N := N)
  ⟨{x.val}, mem_powerset.mpr (singleton_subset_iff.mpr x.property)⟩

def sign (x : Vertex N) (a : Basis N) : ℂ := if x.val ∈ a.val then -1 else 1

lemma inv (x : Vertex N) (a : Basis N) : toggle x (toggle x a) = a :=
  Subtype.ext (symmDiff_symmDiff_cancel_right _ _)

lemma swapped (x y : Vertex N) (a : Basis N) :
    toggle y (toggle x a) = toggle x (toggle y a) := by
  apply Subtype.ext
  change a.val ∆ {x.val} ∆ {y.val} = a.val ∆ {y.val} ∆ {x.val}
  rw [symmDiff_assoc, symmDiff_comm ({x.val} : Finset _), symmDiff_assoc]

lemma opposite (x : Vertex N) (a : Basis N) : sign x (toggle x a) = -sign x a := by
  unfold sign
  change (if x.val ∈ a.val ∆ {x.val} then (-1 : ℂ) else 1) = _
  by_cases h : x.val ∈ a.val <;> simp [mem_symmDiff, h]

lemma unchanged {x y : Vertex N} (h : x ≠ y) (a : Basis N) :
    sign x (toggle y a) = sign x a := by
  unfold sign
  change (if x.val ∈ a.val ∆ {y.val} then (-1 : ℂ) else 1) = _
  simp [mem_symmDiff, show x.val ≠ y.val from fun he => h (Subtype.ext he)]

def X (x : Vertex N) : Mat N := fun a b => if toggle x a = b then 1 else 0
def Z (x : Vertex N) : Mat N := diagonal (sign x)
def Y (x : Vertex N) : Mat N := (-I) • (Z x * X x)

lemma hx (x : Vertex N) : (X x).IsHermitian := by
  ext a b
  have he : toggle x b = a ↔ toggle x a = b :=
    ⟨fun h => h ▸ (inv x b), fun h => h ▸ (inv x a)⟩
  simp [X, he]

lemma hz (x : Vertex N) : (Z x).IsHermitian := by
  ext a b
  by_cases h : a = b
  · subst b; by_cases h : x.val ∈ a.val <;> simp [Z, sign, h]
  · simp [Z, h, Ne.symm h]

lemma act (x : Vertex N) (M : Mat N) (a b : Basis N) :
    (X x * M) a b = M (toggle x a) b := by
  simp [Matrix.mul_apply, X]

lemma xx (x : Vertex N) : X x * X x = 1 := by
  ext a b
  rw [act]
  simp [X, inv, Matrix.one_apply]

lemma zz (x : Vertex N) : Z x * Z x = 1 := by
  unfold Z
  rw [diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst b; simp [sign]; split <;> norm_num
  · simp [h]

lemma anti (x : Vertex N) : X x * Z x = -(Z x * X x) := by
  ext a b
  rw [act]
  simp [Z, diagonal_apply, X, opposite]
  split <;> simp

lemma hy (x : Vertex N) : (Y x).IsHermitian := by
  rw [IsHermitian, Y, conjTranspose_smul, conjTranspose_mul, (hx x).eq, (hz x).eq, anti]
  simp

lemma cx (x y : Vertex N) : Commute (X x) (X y) := by
  change X x * X y = X y * X x
  ext a b
  rw [act, act]
  simp [X, swapped x y]

lemma cz (x y : Vertex N) : Commute (Z x) (Z y) := by
  change Z x * Z y = Z y * Z x
  simp [Z, diagonal_mul_diagonal, mul_comm]

lemma cross {x y : Vertex N} (h : x ≠ y) : Commute (X x) (Z y) := by
  change X x * Z y = Z y * X x
  ext a b
  rw [act]
  simp [X, Z, diagonal_apply, unchanged h.symm]

lemma cyx {x y : Vertex N} (h : x ≠ y) : Commute (Y x) (X y) :=
  ((cross h.symm).symm.mul_left (cx x y)).smul_left _

lemma cyz {x y : Vertex N} (h : x ≠ y) : Commute (Y x) (Z y) :=
  ((cz x y).mul_left (cross h)).smul_left _

lemma cy (x y : Vertex N) : Commute (Y x) (Y y) := by
  by_cases h : x = y
  · subst y; exact Commute.refl _
  exact ((cyz h).mul_right (cyx h)).smul_right _

def half (A : Mat N) := (1 / 2 : ℂ) • A

private lemma bound (A : Mat N) (ha : A.IsHermitian) (hu : A * A = 1) :
    ‖half A‖ ≤ 1 / 2 := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  have ht := l2_opNorm_conjTranspose_mul_self A
  rw [ha.eq, hu, norm_one] at ht
  have he : ‖A‖ = 1 := by nlinarith [norm_nonneg A]
  simp [half, norm_smul, he]

lemma yx (x : Vertex N) : ⁅half (Y x), half (X x)⁆ = (-I) • half (Z x) := by
  have h : X x * (Z x * X x) = -Z x := by
    rw [← Matrix.mul_assoc, anti, neg_mul, Matrix.mul_assoc, xx, Matrix.mul_one]
  simp only [Ring.lie_def, half, Y, Matrix.smul_mul, Matrix.mul_smul, h,
    Matrix.mul_assoc, xx, Matrix.mul_one]
  module

lemma yz (x : Vertex N) : ⁅half (Y x), half (Z x)⁆ = I • half (X x) := by
  have h : Z x * X x * Z x = -X x := by
    rw [Matrix.mul_assoc, anti, Matrix.mul_neg, ← Matrix.mul_assoc, zz, Matrix.one_mul]
  simp only [Ring.lie_def, half, Y, Matrix.smul_mul, Matrix.mul_smul, h,
    ← Matrix.mul_assoc, zz, Matrix.one_mul]
  module

def spins (N : ℕ) : Spins (Vertex N) (Basis N) (1 / 2) where
  X x := half (X x)
  Y x := half (Y x)
  Z x := half (Z x)
  hx x := (hx x).smul (by simp [IsSelfAdjoint])
  hy x := (hy x).smul (by simp [IsSelfAdjoint])
  hz x := (hz x).smul (by simp [IsSelfAdjoint])
  xx x y := ((cx x y).smul_left _).smul_right _
  yy x y := ((cy x y).smul_left _).smul_right _
  zz x y := ((cz x y).smul_left _).smul_right _
  yx := yx
  yz := yz
  otherX _ _ h := ((cyx h).smul_left _).smul_right _
  otherZ _ _ h := ((cyz h).smul_left _).smul_right _
  nx x := bound _ (hx x) (xx x)
  nz x := bound _ (hz x) (zz x)

def pair (Δ : ℝ) (x y : Vertex N) :=
  bond (spins N) x y + (Δ : ℂ) • ((spins N).Z x * (spins N).Z y)

lemma pair_entry (Δ : ℝ) {x y : Vertex N} (h : x ≠ y) (a b : Basis N) :
    pair Δ x y a b =
      (1 + (Δ : ℂ)) / 4 * (if a = b then 1 else 0) +
      if ¬ (x.val ∈ a.val ↔ y.val ∈ a.val) then
        (1 / 2 : ℂ) * (if toggle y (toggle x a) = b then 1 else 0) -
        (1 + (Δ : ℂ)) / 2 * (if a = b then 1 else 0) else 0 := by
  have hh : (Z x * X x * (Z y * X y)) a b =
      sign x a * (sign y a * X y (toggle x a) b) := by
    rw [Matrix.mul_assoc]
    simp [Z, act, unchanged h.symm]
  change ((half (X x) * half (X y) + half (Y x) * half (Y y) +
    half (Z x) * half (Z y)) + (Δ : ℂ) • (half (Z x) * half (Z y))) a b = _
  simp only [half, Y, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, hh, act]
  simp only [Z, diagonal_mul, diagonal_apply, X, sign]
  by_cases hx : x.val ∈ a.val <;> by_cases hy : y.val ∈ a.val <;>
    simp [hx, hy, mul_ite] <;> split_ifs <;> ring_nf <;> simp [I_sq] <;> ring

end
end QM.ManyBody.XXZ.Half
