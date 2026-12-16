/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Collective Gibbs sums and the zero-field susceptibility

Remove the common exponential of the lowest source energy.
Each remaining weight appears once. The first and second
moments of a uniform integer on zero through L determine
the derivative at zero field.

## Main results

* `unbiased` gives the zero-source response.
* `slope` computes the susceptibility at every positive size.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}
open Real

def weight (β h : ℝ) (k : ℕ) := exp (-2*β*h*k)
def Z (L : ℕ) (β h : ℝ) := ∑ k ∈ range (L+1), weight β h k
def moment (L : ℕ) (β h : ℝ) := ∑ k ∈ range (L+1), k * weight β h k
def order (L : ℕ) (β h : ℝ) := 1/2 - moment L β h / Z L β h / L

lemma Z_pos (L : ℕ) (β h : ℝ) : 0 < Z L β h :=
  sum_pos (fun _ _ => exp_pos _) (nonempty_range_iff.mpr (by omega))

lemma sum_first (L : ℕ) : (∑ k ∈ range (L+1), (k : ℝ)) = L*(L+1 : ℝ)/2 := by
  induction L with
  | zero => norm_num
  | succ L ih => rw [sum_range_succ,ih]; push_cast; ring

lemma sum_second (L : ℕ) :
    (∑ k ∈ range (L+1), (k : ℝ)^2) = L*(L+1 : ℝ)*(2*(L : ℝ)+1)/6 := by
  induction L with
  | zero => norm_num
  | succ L ih => rw [sum_range_succ,ih]; push_cast; ring

lemma Z_zero (L : ℕ) (β : ℝ) : Z L β 0 = L + (1 : ℝ) := by simp [Z,weight]

lemma moment_zero (L : ℕ) (β : ℝ) : moment L β 0 = L*(L+1 : ℝ)/2 := by
  simp [moment,weight,sum_first]

theorem unbiased (hL : 0 < L) (β : ℝ) : order L β 0 = 0 := by
  rw [order,Z_zero,moment_zero]
  field_simp
  ring

private lemma weight_deriv (β : ℝ) (k : ℕ) :
    HasDerivAt (fun h => weight β h k) (-2*β*k) 0 := by
  have he := ((((hasDerivAt_id' (0 : ℝ)).const_mul (-2*β)).mul_const (k : ℝ))).exp
  simpa [weight] using he

theorem slope (hL : 0 < L) (β : ℝ) :
    HasDerivAt (order L β) (β * (L+2 : ℝ) / 6) 0 := by
  have hz : HasDerivAt (Z L β) ((-2*β)*(L*(L+1 : ℝ)/2)) 0 := by
    rw [← sum_first,mul_sum]
    exact HasDerivAt.fun_sum fun k _ => weight_deriv β k
  have hm : HasDerivAt (moment L β) ((-2*β)*(L*(L+1 : ℝ)*(2*(L : ℝ)+1)/6)) 0 := by
    rw [← sum_second,mul_sum]
    apply HasDerivAt.fun_sum
    intro k _
    convert (weight_deriv β k).const_mul (k : ℝ) using 1
    ring
  have hd := (((hm.div hz (Z_pos L β 0).ne').div_const (L : ℝ)).const_sub (1/2))
  rw [moment_zero,Z_zero] at hd
  convert hd using 1
  · rfl
  field_simp
  ring

end

end DFT.Lattice.Bridge.Collective
