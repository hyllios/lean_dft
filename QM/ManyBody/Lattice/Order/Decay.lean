/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Tour
import QM.ManyBody.Lattice.Order.Rates

/-!
# Summable bounds on connected wall histories

## Main results

* At low temperature the energy gain absorbs the cost of marking a slice.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section

open QM.ManyBody.Ising
open scoped symmDiff

variable {N : ℕ} {s t : Finset Edge}


variable {β Δ : ℝ}

def slicePrice (Δ : ℝ) := price (rate Δ / 16)

lemma slice_pos (hd : 0 < Δ) : 0 < slicePrice Δ :=
  price_pos (div_pos (rate_pos hd) (by norm_num))

def prefactor (Δ : ℝ) := (1+8*(1+Δ)/Δ) * (1+8/rate Δ)^2

lemma prefactor_pos (hd : 0 < Δ) : 0 < prefactor Δ := by
  have := rate_pos hd
  unfold prefactor; positivity

def ready (β Δ : ℝ) := Real.log (slicePrice Δ) + rate Δ ≤ β*Δ/8

lemma entropy {r m : ℕ} (hr : 1 ≤ r) (hb : 0 < β) (hd : 0 < Δ) (hc : ready β Δ) :
    (slicePrice Δ ^ r * Real.exp (rate Δ/16 * (8*m : ℕ))) *
      Real.exp (rate Δ*r-rate Δ*m+(cap m r β Δ-tension β Δ*m)) ≤
      Real.exp (-β*Δ/8-rate Δ/2*m) := by
  conv_lhs => lhs; lhs; lhs; rw [← Real.exp_log (slice_pos hd)]
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  unfold cap
  have h₁ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ (r : ℝ) by exact_mod_cast hr)
    (show 0 ≤ β*Δ by positivity)
  linarith only [h₁,h₂]

private lemma linear_exp {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x + 1 ≤ (1+1/a)*Real.exp (a*x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  field_simp
  nlinarith [show 0 ≤ a^2*x by positivity]

lemma time_cost (hb : 0 < β) (hd : 0 < Δ) :
    tension β Δ + 1 ≤ (1+8*(1+Δ)/Δ) * Real.exp (β*Δ/16) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  unfold tension
  field_simp
  nlinarith [show 0 ≤ β * Δ^2 by positivity]

lemma absorb (m : ℕ) (hb : 0 < β) (hd : 0 < Δ) :
    (m : ℝ) * ((tension β Δ*m+1) * Real.exp (-β*Δ/8-rate Δ/2*m)) ≤
      prefactor Δ * Real.exp (-β*Δ/16) * Real.exp (-rate Δ/4)^m := by
  have hl := rate_pos hd
  have hh : ((m : ℝ)+1)^2 ≤ (1+8/rate Δ)^2 * Real.exp (rate Δ/4*m) := by
    have hu := pow_le_pow_left₀ (by positivity) (linear_exp (Nat.cast_nonneg m)
      (div_pos hl (by norm_num : (0 : ℝ) < 8))) 2
    rwa [mul_pow,one_div,inv_div, sq (Real.exp _),← Real.exp_add,
      show rate Δ/8*m+rate Δ/8*m = rate Δ/4*m by ring] at hu
  have h₀ : 0 ≤ tension β Δ := by unfold tension; positivity
  calc
    _ ≤ (tension β Δ+1) * ((m : ℝ)+1)^2 * Real.exp (-β*Δ/8-rate Δ/2*m) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith only [h₀,Nat.cast_nonneg (α := ℝ) m,show 0 ≤ tension β Δ*m by positivity,
        show 0 ≤ (m : ℝ)^2 by positivity]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul (time_cost hb hd) hh (sq_nonneg _) (by positivity))
        (Real.exp_pos _).le).trans_eq ?_
      unfold prefactor
      rw [mul_mul_mul_comm, mul_assoc,← Real.exp_add,← Real.exp_add,
        ← Real.exp_nat_mul,mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
      congr 2
      ring

end
end QM.ManyBody.XXZ.Order
