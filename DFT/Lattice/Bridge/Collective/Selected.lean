/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Differentiating the geometric distribution at a positive source

The rescaled susceptibility is a difference of two values
of one function. A vanishing source and a diverging extensive
bias sample opposite endpoints of that function.

## Main results

* `scaled_slope` gives the exact identity.
* `small_argument` and `large_argument` give its endpoint limits.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Real Filter Topology

variable {L : ℕ} {β h : ℝ}

def kernel (x : ℝ) := x^2*exp x/(exp x - 1)^2

lemma small_argument : Tendsto kernel (𝓝[>] 0) (𝓝 1) := by
  have hh := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_exp 0)).mono_left
    (nhdsWithin_mono _ (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx))
  simp only [exp_zero,smul_eq_mul,zero_add] at hh
  have he := ((continuous_exp.continuousWithinAt (x := 0)
    (s := Set.Ioi 0)).tendsto).div (hh.pow 2) (by norm_num)
  rw [exp_zero,one_pow,div_one] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  have hn := sub_pos.mpr (one_lt_exp_iff.mpr hp)
  simp only [Pi.div_apply,kernel]
  field_simp

lemma large_argument : Tendsto kernel atTop (𝓝 0) := by
  have hp := tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have he := hp.div ((tendsto_exp_neg_atTop_nhds_zero.const_sub 1).pow 2) (by norm_num)
  rw [zero_div] at he
  refine he.congr fun x => ?_
  simp only [Pi.div_apply,kernel,exp_neg]
  by_cases hx : exp x = 1
  · simp [hx]
  have hn : exp x - 1 ≠ 0 := sub_ne_zero.mpr hx
  field_simp

theorem scaled_slope (hl : 0 < L) (hb : 0 < β) (hh : 0 < h) :
    2*β*L*h^2*deriv (order L β) h =
      kernel (2*β*h) - kernel (2*β*h*(L+1 : ℝ)) := by
  have ha : 0 < exp (2*β*h)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hd : 0 < exp (2*β*h*(L+1 : ℝ))-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have he := (hasDerivAt_id' h).const_mul (2*β)
  have hp := ((he.exp.sub_const 1).const_mul (L : ℝ)).inv (by positivity)
  have hq := ((((he.mul_const (L+1 : ℝ)).exp.sub_const 1).const_mul (L : ℝ)).inv
    (by positivity)).const_mul (L+1 : ℝ)
  have hs := (hp.const_sub (1/2)).add hq
  have hu := hs.congr_of_eventuallyEq (f₁ := order L β) (by
    filter_upwards [lt_mem_nhds hh] with x hx
    rw [closed hl hb hx]
    simp [div_eq_mul_inv])
  rw [hu.deriv,kernel,kernel]
  field_simp
  ring

end

end DFT.Lattice.Bridge.Collective
