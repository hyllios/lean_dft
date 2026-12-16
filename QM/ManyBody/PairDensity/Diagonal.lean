/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.RDM2

/-!
# Pair, hole and particle-hole tests for diagonal data

The real table W contains occupations on its diagonal and joint occupations
off it. Its lift acts on all ordered pairs, including the exchange entries.

## Main results

* `pair_psd`, `hole_psd` and `move_psd` certify the full complex matrices.
* `contract` reduces contraction to the row sums of W.
-/

namespace QM.ManyBody.PairDensity

noncomputable section
open Matrix Finset
open scoped ComplexOrder

variable {m : ℕ}

abbrev Table (m : ℕ) := Fin m → Fin m → ℝ
abbrev Pair (m : ℕ) := Fin m × Fin m

def one (W : Table m) : Matrix (Fin m) (Fin m) ℂ :=
  diagonal fun i => (W i i : ℂ)

def pairs (W : Table m) : Matrix (Pair m) (Pair m) ℂ :=
  fun p q => (W p.1 p.2 : ℂ) * ((if p = q then 1 else 0) - (if p.swap = q then 1 else 0))

def holes (W : Table m) : Table m :=
  fun i j => 1 - W i i - W j j + W i j

variable {W : Table m}

lemma nonneg_cast {a : ℝ} (ha : 0 ≤ a) : 0 ≤ (a : ℂ) :=
  Complex.nonneg_iff.mpr (by simp [ha])

lemma skew_entry (W : Table m) (i j k l : Fin m) :
    pairs W (i,j) (k,l) = (W i j : ℂ) * (kd i k * kd j l - kd i l * kd j k) := by
  simp only [pairs, Prod.swap_prod_mk, Prod.mk.injEq, kd]
  simp only [and_comm (a := j = k), ite_and, ite_mul, one_mul, zero_mul]

lemma pair_psd (hs : ∀ i j, W i j = W j i) (hp : ∀ i j, 0 ≤ W i j) :
    (pairs W).PosSemidef := by
  let A : Matrix (Pair m) (Pair m) ℂ := fun p q =>
    (if p = q then 1 else 0) - (if p.swap = q then 1 else 0)
  let d : Pair m → ℂ := fun p => ↑(W p.1 p.2 / 2)
  have hd : (diagonal d).PosSemidef :=
    PosSemidef.diagonal fun p => nonneg_cast (div_nonneg (hp _ _) (by norm_num))
  have he : A * diagonal d * Aᴴ = pairs W := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, conjTranspose_apply]
    simp only [A, sub_mul, sum_sub_distrib,
      ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    simp only [pairs, d, Prod.swap_prod_mk, star_sub, apply_ite (star : ℂ → ℂ),
      star_zero, star_one, Complex.ofReal_div, Complex.ofReal_ofNat, hs j i]
    simp only [Prod.mk.injEq, eq_comm (a := k), eq_comm (a := l), and_comm]
    split_ifs <;> ring
  rw [← he]
  exact hd.mul_mul_conjTranspose_same A

lemma one_apply (W : Table m) (i j : Fin m) : one W i j = kd i j * W i i := by
  simp [one, diagonal_apply, kd, ite_mul]

lemma hole_eq (hs : ∀ i j, W i j = W j i) :
    qMat (one W) (pairs W) = pairs (holes W) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [qMat, one_apply, skew_entry, holes, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, kd]
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    by_cases hil : i = l <;> by_cases hjk : j = k <;>
    subst_vars <;> simp_all [eq_comm]
  ring

lemma hole_psd (hs : ∀ i j, W i j = W j i) (hq : ∀ i j, 0 ≤ holes W i j) :
    (qMat (one W) (pairs W)).PosSemidef := by
  rw [hole_eq hs]
  apply pair_psd _ hq
  intro i j
  unfold holes
  rw [hs i j]
  ring

def moments (W : Table m) : Matrix (Fin m) (Fin m) ℂ := fun i j => W i j

lemma move_psd (hm : (moments W).PosSemidef) (hg : ∀ i j, W i j ≤ W i i) :
    (gMat (one W) (pairs W)).PosSemidef := by
  let d : Pair m → ℂ := fun p => ↑(W p.1 p.1 - W p.1 p.2)
  let b : Pair m → ℂ := fun p => kd p.1 p.2
  have hd : (diagonal d).PosSemidef :=
    PosSemidef.diagonal fun p => nonneg_cast (sub_nonneg.mpr (hg _ _))
  have he : gMat (one W) (pairs W) =
      diagonal d + diagonal b * (moments W).submatrix Prod.fst Prod.fst * (diagonal b)ᴴ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [gMat, one_apply, skew_entry, Matrix.add_apply, diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul, submatrix_apply, moments, b, d,
      diagonal_apply, Prod.mk.injEq, Complex.ofReal_sub, kd]
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      by_cases hij : i = j <;> by_cases hkl : k = l <;>
      subst_vars <;> simp_all [eq_comm]
  rw [he]
  exact hd.add ((hm.submatrix Prod.fst).mul_mul_conjTranspose_same _)

lemma contract (W : Table m) (h : ∀ i, ∑ j, W i j = 3 * W i i) (i j : Fin m) :
    ∑ k, pairs W (i,k) (j,k) = 2 * one W i j := by
  by_cases he : i = j
  · subst j
    simp only [pairs, Prod.swap_prod_mk, Prod.mk.injEq, eq_self,
      ite_true, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib]
    simp [one, eq_comm (a := i), ← Complex.ofReal_sum, h]
    ring
  · simp [pairs, one, he, show ∀ k, ¬ (k = j ∧ i = k) from
      fun _ hh => he (hh.2.trans hh.1)]

end
end QM.ManyBody.PairDensity
