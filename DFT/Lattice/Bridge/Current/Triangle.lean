/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Reduction

/-!
# Current conservation on a triangle

Every Hermitian matrix with zero row sums has a single
circulating current and three real bond parameters.

## Main results

* `represented` parametrizes all reduced triangles.
* `square` reduces the energy test to two complex differences.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace Triangle

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

variable {a b c j : ℝ}

def link (a j : ℝ) : ℂ := -a - Complex.I * j

def kernel (a b c j : ℝ) : Mat :=
  !![↑(a + c), link a j, conj (link c j);
     conj (link a j), ↑(a + b), link b j;
     link c j, conj (link b j), ↑(b + c)]

lemma hermitian (a b c j : ℝ) : (kernel a b c j).IsHermitian := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [kernel]

lemma zero_row (a b c j : ℝ) : kernel a b c j *ᵥ 1 = 0 := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, kernel, link] <;> ring

lemma represented {K : Mat} (hh : K.IsHermitian) (hz : K *ᵥ 1 = 0) :
    K = kernel (-(K 0 1).re) (-(K 1 2).re) (-(K 2 0).re) (-(K 0 1).im) := by
  have he (i l : Fin 3) : (K l i).re = (K i l).re :=
    by simpa using congrArg Complex.re (hh.apply i l)
  have hi (i l : Fin 3) : -(K l i).im = (K i l).im :=
    congrArg Complex.im (hh.apply i l)
  have hr (i : Fin 3) : K i 0 + K i 1 + K i 2 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hz i
  have hr' (i : Fin 3) := congrArg Complex.re (hr i)
  have hi' (i : Fin 3) := congrArg Complex.im (hr i)
  simp only [Complex.add_re, Complex.zero_re] at hr'
  simp only [Complex.add_im, Complex.zero_im] at hi'
  ext i l
  fin_cases i <;> fin_cases l <;> apply Complex.ext <;> norm_num [kernel,link] <;>
    linarith only [he 0 1, he 1 2, he 2 0, hi 0 1, hi 1 2, hi 2 0, hi 0 0, hi 1 1,
      hi 2 2, hr' 0, hr' 1, hr' 2, hi' 0, hi' 1, hi' 2]

def determinant (a b c j : ℝ) := a * b + b * c + c * a - j ^ 2

def pivot (a c j : ℝ) (x y : ℂ) := (↑(a + c) : ℂ) * x + link a j * y

set_option maxHeartbeats 600000 in -- heartbeats: expand the complex quadratic form and its square
lemma square (a b c j : ℝ) (u : Fin 3 → ℂ) :
    (a + c) * form (kernel a b c j) u =
      ‖pivot a c j (u 0 - u 2) (u 1 - u 2)‖ ^ 2 +
      determinant a b c j * ‖u 1 - u 2‖ ^ 2 := by
  norm_num [form, dotProduct, mulVec, kernel, link, Fin.sum_univ_three, pivot, determinant,
    Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

end Triangle

end

end DFT.Lattice.Bridge.Current
