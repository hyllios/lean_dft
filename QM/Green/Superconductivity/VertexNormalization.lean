/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Green.Superconductivity.Migdal

/-!
# Relative vertex from the bare propagators

## Main results

* `displacement_eq` sums the two poles of each allowed oscillator transition.
* `normalization` gives the relative vertex integrand in terms of the bare coupling.
-/

namespace QM.Green.Migdal
open QM.Finite
open scoped Real
noncomputable section

def poles (ε ν : ℝ) : ℂ :=
  ((ε : ℂ) - Complex.I * ν)⁻¹ + ((ε : ℂ) + Complex.I * ν)⁻¹

def displacement (r ε : ℝ) (L : ℕ) (m : ℤ) : ℂ :=
  ∑ j ∈ Finset.range L,
    ((((j : ℝ) + 1) * (Real.exp (-r) ^ j - Real.exp (-r) ^ (j + 1)) / partition r L : ℝ) : ℂ) *
      poles ε (2 * π * m * (ε / r))

private lemma two_poles (ε ν : ℝ) :
    poles ε ν = ((2 * ε / (ε ^ 2 + ν ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [poles, Complex.add_re, Complex.add_im, Complex.inv_re, Complex.inv_im,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      one_mul, sub_zero, add_zero, zero_sub, zero_add] <;> ring

variable {r ε : ℝ} {N : ℕ}

theorem displacement_eq (hr : 0 < r) (he : 0 < ε) (L : ℕ) (m : ℤ) :
    displacement r ε L m = ((attenuation r L * (2 / ε * phonon r m) : ℝ) : ℂ) := by
  rw [displacement, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, two_poles,
    ← Complex.ofReal_mul]
  congr 1
  unfold attenuation strength phonon
  congr 1
  have hp : 0 < r ^ 2 + (2 * π * m) ^ 2 := by positivity
  have hq : 0 < ε ^ 2 + (2 * π * m * (ε / r)) ^ 2 := by positivity
  field_simp

theorem normalization (hr : 0 < r) (he : 0 < ε) (g : ℝ)
    (P S : Equiv.Perm (Axis N)) (s t m : ℤ) (L : ℕ) :
    -((ε / r * g ^ 2 : ℝ) : ℂ) * displacement r ε L m *
      triangle P S (ε * fermionFreq r (s - m)) (ε * fermionFreq r (t - m)) =
    (((2 * g ^ 2 / ε) * ε / r * attenuation r L *
      summand (band N) r ε s t m : ℝ) : ℂ) := by
  rw [factorization, displacement_eq hr he]
  unfold summand
  push_cast
  have he' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp

end
end QM.Green.Migdal
