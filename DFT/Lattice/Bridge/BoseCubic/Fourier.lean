/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Box
import QM.Finite.Bands.Bloch
import ForMathlib.Analysis.Matrix.DiagonalInverse

/-!
# Cubic hopping in site and momentum coordinates

## Main results

* `complete` resolves the identity by the normalized plane waves.
* `diagonalize` derives the shifted band from the six directed bonds.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic

open QM.ManyBody.BoseMode Filter Topology Set Real
noncomputable section
open QM.Finite Matrix Matrix.Spectral
open scoped ComplexOrder ComplexConjugate

variable {n : ℕ}

abbrev Site (n : ℕ) := Fin 3 → ZMod (n + 1)

private def coord (i : Fin (n + 1)) : ZMod (n + 1) := ↑(i.val + 1 : ℕ)

private lemma coord_inj : Function.Injective (coord (n := n)) := by
  intro i j h
  simp only [coord, Nat.cast_add, Nat.cast_one, add_left_inj] at h
  have he := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt, ← Fin.ext_iff] at he

private def vector (k : Mode n) : Site n := ![coord k.1, coord k.2.1, coord k.2.2]

private lemma bijective : Function.Bijective (vector (n := n)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j h
    exact Prod.ext (coord_inj (congrFun h 0))
      (Prod.ext (coord_inj (congrFun h 1)) (coord_inj (congrFun h 2)))
  · simp [Mode, Site, ZMod.card]
    ring

def wave (k : Mode n) := kPoint (vector k)

def fourier (n : ℕ) : Matrix (Site n) (Mode n) ℂ :=
  Matrix.of fun x k ↦ blochNorm (Site n) * wave k x

theorem complete (n : ℕ) : fourier n * (fourier n)ᴴ = 1 := by
  ext x y
  have he : (∑ k : Mode n, wave k x * star (wave k y)) =
      if x = y then (Fintype.card (Site n) : ℂ) else 0 := by
    rw [← sum_addChar_mul_star x y]
    exact Fintype.sum_bijective _ (kPoint_bijective.comp bijective) _ _ fun _ ↦ rfl
  have hh (k : Mode n) : fourier n x k * star (fourier n y k) =
      (Fintype.card (Site n) : ℂ)⁻¹ * (wave k x * star (wave k y)) := by
    simp only [fourier, of_apply, star_mul, ← blochNorm_sq]
    ring
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, hh, ← Finset.mul_sum, he]
  split
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · exact mul_zero _

lemma modulus (k : Mode n) (x : Site n) :
    fourier n x k * star (fourier n x k) = (Fintype.card (Site n) : ℂ)⁻¹ := by
  have he : wave k x * star (wave k x) = 1 := by
    rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel]
    simp
  simp only [fourier, of_apply, star_mul, ← blochNorm_sq]
  linear_combination (blochNorm (Site n) * star (blochNorm (Site n))) * he

def step (n : ℕ) (j : Fin 3) : Site n := Pi.single j 1

private lemma phase (k : Mode n) (j : Fin 3) (i : Fin (n + 1)) (h : vector k j = coord i) :
    wave k (step n j) + wave k (-step n j) = 2 - (band (mesh n i) : ℂ) := by
  have he : wave k (step n j) =
      Complex.exp (↑(2 * (π * mesh n i)) * Complex.I) := by
    rw [wave, kPoint, AddChar.compAddMonoidHom_apply]
    have hk : kDot (vector k) (step n j) = coord i := by
      simpa [kDot, step, Pi.single_apply] using h
    rw [hk, coord, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    congr 1
    unfold mesh
    push_cast
    ring
  rw [AddChar.map_neg_eq_conj, he, Complex.add_conj, Complex.exp_ofReal_mul_I_re,
    Real.cos_two_mul]
  have hh : 2 * (2 * cos (π * mesh n i) ^ 2 - 1) = 2 - band (mesh n i) := by
    unfold band
    linarith [Real.sin_sq_add_cos_sq (π * mesh n i)]
  rw [hh]
  push_cast
  rfl

/-- Each directed bond contributes -1, even when two neighbours coincide. -/
def hopping (n : ℕ) : Matrix (Site n) (Site n) ℂ :=
  Matrix.of fun x y ↦ -∑ j : Fin 3,
    ((if x + step n j = y then 1 else 0) + (if x + -step n j = y then 1 else 0))

lemma action (v : Site n → ℂ) (x : Site n) :
    (hopping n *ᵥ v) x = -∑ j : Fin 3, (v (x + step n j) + v (x + -step n j)) := by
  simp only [mulVec, dotProduct, hopping, of_apply, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [add_mul, Finset.sum_add_distrib]

lemma uniform_action (e : ℝ) (z : ℂ) :
    field (hopping n) (fun _ ↦ 6 + e) *ᵥ (fun _ ↦ z) = fun _ ↦ (e : ℂ) * z := by
  funext x
  rw [field, Matrix.add_mulVec, Pi.add_apply, action, Matrix.mulVec_diagonal]
  simp
  ring

lemma eigen (e : ℝ) (k : Mode n) :
    field (hopping n) (fun _ ↦ 6 + e) *ᵥ (fourier n).col k =
      ((e + energy k : ℝ) : ℂ) • (fourier n).col k := by
  funext x
  have hh (j : Fin 3) : fourier n (x + step n j) k + fourier n (x + -step n j) k =
      fourier n x k * (wave k (step n j) + wave k (-step n j)) := by
    simp only [fourier, of_apply, AddChar.map_add_eq_mul]
    ring
  rw [field, Matrix.add_mulVec, Pi.add_apply, action, Matrix.mulVec_diagonal]
  simp only [col_apply, Pi.smul_apply, smul_eq_mul, hh, Fin.sum_univ_three,
    phase k 0 k.1 rfl, phase k 1 k.2.1 rfl, phase k 2 k.2.2 rfl, energy]
  push_cast
  ring

theorem diagonalize (n : ℕ) (e : ℝ) :
    field (hopping n) (fun _ ↦ 6 + e) =
      fourier n * diagonal (fun k ↦ ((e + energy k : ℝ) : ℂ)) * (fourier n)ᴴ := by
  have hh : field (hopping n) (fun _ ↦ 6 + e) * fourier n =
      fourier n * diagonal (fun k ↦ ((e + energy k : ℝ) : ℂ)) := by
    ext x k
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (eigen e k) x
  rw [← hh, Matrix.mul_assoc, complete, Matrix.mul_one]

end
end DFT.Lattice.Bridge.BoseCloud.Cubic
