/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Weakest
import DFT.Lattice.Bridge.Current.Stability

/-!
# Reversing the sign on one bond of the ring

The correction changes two diagonal entries and a single
Hermitian pair of off-diagonal entries. The current is unchanged.

## Main results

* `reverse_sign` identifies the changed real part.
* `reverse_fits` preserves all data whenever strict positivity survives.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace Ring

variable {n : ℕ} {K G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

variable {p : Fin (n + 1)} {A J : Fin (n + 1) → ℝ}

def reverse (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (p : Fin (n + 1)) :=
  subtractBond K p (finRotate _ p) (2 * realBond K p)

lemma step_ne (hn : 2 ≤ n) (p : Fin (n + 1)) : p ≠ finRotate _ p := by
  intro h
  have he := congrArg Fin.val h
  rw [coe_finRotate] at he
  split at he <;> simp only [Fin.ext_iff, Fin.val_last] at * <;> omega

lemma no_return (hn : 2 ≤ n) (p : Fin (n + 1)) :
    finRotate _ (finRotate _ p) ≠ p := by
  intro h
  have he := congrArg Fin.val h
  rw [coe_finRotate] at he
  split at he
  · rename_i hq
    have hh := congrArg Fin.val hq
    rw [coe_finRotate] at hh
    split at hh <;> simp only [Fin.ext_iff, Fin.val_last] at * <;> omega
  rw [coe_finRotate] at he
  split at he <;> simp only [Fin.ext_iff, Fin.val_last] at * <;> omega

lemma reverse_im (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (p i l : Fin (n + 1)) :
    (reverse K p i l).im = (K i l).im := by
  have hi (j) : (source p (finRotate _ p) j).im = 0 := by
    simp only [source, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp
  simp [-finRotate_apply, reverse, subtractBond, vecMulVec_apply, Complex.mul_im, hi]

lemma reverse_sparse (hs : Sparse K) (p : Fin (n + 1)) : Sparse (reverse K p) := by
  intro i l hil hl hi
  rw [reverse, subtractBond, Matrix.sub_apply, hs i l hil hl hi, Matrix.smul_apply,
    smul_eq_mul, vecMulVec_apply]
  have he : source p (finRotate _ p) i = 0 ∨ source p (finRotate _ p) l = 0 := by
    simp only [source, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp <;> grind
  rcases he with he|he <;> rw [he] <;> simp

lemma reverse_sign (hn : 2 ≤ n) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (p i : Fin (n + 1)) :
    realBond (reverse K p) i = if i = p then -realBond K i else realBond K i := by
  have hh := step_ne hn p
  have hx : source p (finRotate _ p) p = 1 := by simp [-finRotate_apply, source, hh]
  have hy : source p (finRotate _ p) (finRotate _ p) = -1 := by
    simp [-finRotate_apply, source, hh.symm]
  by_cases he : i = p
  · subst i
    rw [realBond, reverse, subtractBond, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, hx, hy]
    simp [realBond]
    ring
  have ht : source p (finRotate _ p) i * source p (finRotate _ p) (finRotate _ i) = 0 := by
    by_cases h : i = finRotate _ p
    · subst i
      simp [-finRotate_apply, source, no_return hn p, (step_ne hn (finRotate _ p)).symm]
    simp [-finRotate_apply, source, he, h]
  rw [ite_eq_right he, realBond, reverse, subtractBond, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, vecMulVec_apply, ht, mul_zero, sub_zero, realBond]

lemma reverse_fits (hn : 2 ≤ n) (h : Fits K A J) (hv : Valid (reverse K p)) :
    Fits (reverse K p) A J := by
  refine ⟨hv, reverse_sparse h.2.1 _, fun i => ⟨?_, ?_⟩⟩
  · rw [reverse_sign hn]
    split <;> simpa only [abs_neg] using (h.2.2 i).1
  rw [reverse_im, (h.2.2 i).2]

end Ring

end

end DFT.Lattice.Bridge.Current
