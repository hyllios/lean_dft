/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Dimer

/-!
# The two eigenprojections of the biased dimer

Use the same complex Hermitian site Hamiltonian as in the
resolvent calculation. The occupied projection has trace one
and its diagonal difference is the density update.

## Main results

* `levels` gives the two complementary spectral projections.
* `diagonals` evaluates their charges and imbalances.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K b a v x y : ℝ} {p : ℝ → ℝ}
open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def lower (t v : ℝ) : Mat :=
  (2 : ℂ)⁻¹ • (1 - (energy t v : ℂ)⁻¹ • trialH t v)

def upper (t v : ℝ) : Mat := 1 - lower t v

lemma square (t v : ℝ) : trialH t v * trialH t v = (energy t v : ℂ) ^ 2 • (1 : Mat) := by
  have he : (energy t v : ℂ) ^ 2 = ↑(t ^ 2 + v ^ 2) := by
    exact_mod_cast (show energy t v ^ 2 = t ^ 2 + v ^ 2 from Real.sq_sqrt (by positivity))
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [trialH,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two] <;> ring

lemma lower_hermitian (t v : ℝ) : (lower t v).IsHermitian := by
  have hh : (trialH t v).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trialH]
  simp [IsHermitian,lower,hh.eq]

theorem levels (ht : 0 < t) (v : ℝ) :
    (lower t v).IsHermitian ∧ lower t v * lower t v = lower t v ∧
    lower t v + upper t v = 1 ∧
    trialH t v * lower t v = -(energy t v : ℂ) • lower t v ∧
    trialH t v * upper t v = (energy t v : ℂ) • upper t v := by
  have hn : (energy t v : ℂ) ≠ 0 := by exact_mod_cast (energy_pos ht v).ne'
  have hs : (energy t v : ℂ) • lower t v =
      (2 : ℂ)⁻¹ • ((energy t v : ℂ) • (1 : Mat) - trialH t v) := by
    rw [lower,smul_comm,smul_sub,smul_inv_smul₀ hn]
  have he : trialH t v * lower t v = -(energy t v : ℂ) • lower t v := by
    rw [neg_smul,hs,lower,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,square,
      smul_smul,sq,inv_mul_cancel_left₀ hn (energy t v : ℂ)]
    module
  refine ⟨lower_hermitian _ _,?_,by rw [upper,add_sub_cancel],he,?_⟩
  · nth_rw 1 [lower]
    rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,he,
      smul_smul,mul_neg,inv_mul_cancel₀ hn]
    module
  rw [upper,Matrix.mul_sub,Matrix.mul_one,he,neg_smul,smul_sub,hs]
  module

def charge (P : Mat) := (P 0 0).re + (P 1 1).re

def imbalance (P : Mat) := (P 0 0).re - (P 1 1).re

theorem diagonals (t v : ℝ) :
    charge (lower t v) = 1 ∧ charge (upper t v) = 1 ∧
    imbalance (lower t v) = -v / energy t v ∧ imbalance (upper t v) = v / energy t v := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp [charge,imbalance,upper,lower,trialH,← Complex.ofReal_inv] <;> ring

end

end DFT.Lattice.Bridge.Mixing
