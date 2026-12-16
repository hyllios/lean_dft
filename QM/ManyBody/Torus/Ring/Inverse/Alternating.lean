/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Torus.Ring.Inverse.Phase

/-!
# The alternating mode on an even ring

Adjacent sites have opposite sign, including across the seam.
Summation by parts controls its pairing with tests even when
its amplitude grows with refinement.

## Main results

* `centered` gives the zero mean.
* `unavoidable` bounds all gauge choices from below.
* `weak_bound` tests the potential against a mesh function.
-/

namespace QM.ManyBody.Torus.Ring.Inverse

noncomputable section
open Real Filter Topology Function

variable {m : ℕ} {u : Fin m → ℝ} {V : ℝ → ℝ} {E : ℝ}

namespace Alternating

variable {d : ℝ}

def sign (i : Fin m) : ℝ := (-1)^i.val

lemma square (i : Fin m) : sign i ^ 2 = 1 := by
  rw [sign,← pow_mul,mul_comm,pow_mul]
  norm_num

lemma absolute (i : Fin m) : |sign i| = 1 := by simp [sign]

lemma flip (he : Even m) (i : Fin m) : sign (finRotate m i) = -sign i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases h : i = Fin.last n
    · subst i
      rw [finRotate_last,sign,sign,Fin.val_last]
      simpa [pow_succ] using (he.neg_one_pow (α := ℝ)).symm
    rw [sign,sign,coe_finRotate_of_ne_last h,pow_succ,mul_neg_one]

lemma back (he : Even m) (i : Fin m) : sign ((finRotate m).symm i) = -sign i := by
  simpa only [Equiv.apply_symm_apply,neg_neg] using congrArg Neg.neg
    (flip he ((finRotate m).symm i)) |>.symm

lemma sum_zero (he : Even m) : ∑ i : Fin m, sign i = 0 := by
  have hh := Equiv.sum_comp (finRotate m) sign
  simp only [flip he,Finset.sum_neg_distrib] at hh
  linarith

def field (m : ℕ) (A : ℝ) (i : Fin m) := -A*sign i

theorem centered (he : Even m) (A : ℝ) : ∑ i, field m A i = 0 := by
  simp only [field,← Finset.mul_sum,sum_zero he,mul_zero]

theorem unavoidable (hm : 0 < m) (he : Even m) (A c : ℝ) :
    ∃ i, A ≤ |field m A i + c| := by
  let i : Fin m := ⟨0,hm⟩
  have hz : sign i = 1 := by simp [i,sign]
  by_cases hc : 0 ≤ c
  · refine ⟨finRotate m i,?_⟩
    rw [field,flip he,hz]
    exact le_trans (by linarith) (le_abs_self _)
  · refine ⟨i,?_⟩
    rw [field,hz]
    exact le_trans (by linarith) (neg_le_abs _)

theorem weak_bound (he : Even m) {A : ℝ} (ha : 0 ≤ A) (v : Fin m → ℝ) :
    |(∑ i, field m A i * v i)/m| ≤ A/(2*m)*∑ i, |v (finRotate m i)-v i| := by
  have ht := Equiv.sum_comp (finRotate m) (fun i => field m A i * v i)
  have he' : (∑ i, field m A i * v i) =
      (A/2)*∑ i, sign i * (v (finRotate m i)-v i) := by
    simp only [field,flip he,neg_mul_neg] at ht
    simp only [field,mul_sub,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at ht ⊢
    linarith
  rw [he',abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m),abs_mul,
    abs_of_nonneg (by positivity)]
  have hs := Finset.abs_sum_le_sum_abs (fun i => sign i * (v (finRotate m i)-v i)) Finset.univ
  simp only [abs_mul,absolute,one_mul] at hs
  rw [mul_div_right_comm,show A / 2 / m = A/(2*m) by ring]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end Alternating

end

end QM.ManyBody.Torus.Ring.Inverse
