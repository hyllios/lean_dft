/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Levels
import QM.Finite.Bands.Response.Fermi

/-!
# Canonical and grand canonical spin populations

A fixed one-particle Gibbs distribution and a chemical potential
at midgap have the same total charge. The responses differ by a
factor two in the effective inverse temperature.

## Main results

* `canonical` and `grand` give both imbalances at the same hopping.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K b a v x y : ℝ} {p : ℝ → ℝ}
open Matrix QM.Finite.Bands.Response

def fill (t v l u : ℝ) := (l : ℂ) • lower t v + (u : ℂ) • upper t v

lemma occupations (t v l u : ℝ) (hn : l + u = 1) :
    charge (fill t v l u) = 1 ∧ imbalance (fill t v l u) = -v / energy t v * (l - u) := by
  obtain ⟨hl,hu,hi,hj⟩ := diagonals t v
  unfold charge at hl hu
  unfold imbalance at hi hj
  simp only [fill,charge,imbalance,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  constructor
  · linear_combination l * hl + u * hu + hn
  · linear_combination l * hi + u * hj

def gibbs (β R : ℝ) := exp (β * R) / (exp (β * R) + exp (-(β * R)))

theorem canonical (t v β : ℝ) :
    let R := energy t v
    let P := fill t v (gibbs β R) (gibbs β (-R))
    charge P = 1 ∧ imbalance P = output t (fun r => tanh (β * r)) v := by
  intro R P
  have hn : gibbs β R + gibbs β (-R) = 1 := by
    rw [gibbs,gibbs,mul_neg,neg_neg,add_comm (exp (-(β * R))),← add_div,div_self (by positivity)]
  have he : gibbs β R - gibbs β (-R) = tanh (β * R) := by
    rw [gibbs,gibbs,mul_neg,neg_neg,add_comm (exp (-(β * R))),← sub_div,tanh_eq]
  exact ⟨(occupations t v _ _ hn).1,by
    unfold P
    rw [(occupations t v _ _ hn).2,he]; rfl⟩

lemma thermal_difference (β R : ℝ) :
    fermi β (-R) - fermi β R = tanh (β / 2 * R) := by
  rw [complement,fermi,tanh_eq]
  have he : exp (β * R) = exp (β / 2 * R) ^ 2 := by
    rw [sq,← exp_add]
    congr 1
    ring
  rw [he,exp_neg]
  field_simp
  ring

theorem grand (t v β : ℝ) :
    let R := energy t v
    let P := fill t v (fermi β (-R)) (fermi β R)
    charge P = 1 ∧ imbalance P = output t (fun r => tanh (β / 2 * r)) v := by
  intro R P
  have hn : fermi β (-R) + fermi β R = 1 := by rw [complement,sub_add_cancel]
  exact ⟨(occupations t v _ _ hn).1,by
    unfold P
    rw [(occupations t v _ _ hn).2,thermal_difference]; rfl⟩

end

end DFT.Lattice.Bridge.Mixing
