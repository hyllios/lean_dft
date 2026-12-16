/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Filling
import DFT.Lattice.Bridge.Mixing.Inverse

/-!
# Scalar shifts in the two thermal ensembles

The reservoir fixes the zero of both site energies. In a single
particle sector the common Boltzmann factor cancels.

## Main results

* `measurement` evaluates the two site observables.
* `unit_iff` determines the scalar at unit filling.
* `fixed` gives the canonical answer for every scalar shift.
-/

namespace DFT.Lattice.Bridge.ThermalDimer

noncomputable section
open Real Filter Topology Propagator QM.Finite.Bands.Response

variable {t v a β n x d : ℝ}

def number (β t a v : ℝ) :=
  fermi β (a - energy t v) + fermi β (a + energy t v)

def split (β t a v : ℝ) :=
  fermi β (a - energy t v) - fermi β (a + energy t v)

def moment (β t a v : ℝ) := Mixing.density t v * split β t a v

theorem measurement (β t a v : ℝ) :
    let P := Mixing.fill t v (fermi β (a - energy t v)) (fermi β (a + energy t v))
    Mixing.charge P = number β t a v ∧ Mixing.imbalance P = moment β t a v := by
  intro P
  obtain ⟨hl,hu,hi,hj⟩ := Mixing.diagonals t v
  unfold Mixing.charge at hl hu
  unfold Mixing.imbalance at hi hj
  simp only [P,Mixing.fill,Mixing.charge,Mixing.imbalance,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    number,moment,split,Mixing.density]
  constructor
  · linear_combination fermi β (a - energy t v) * hl + fermi β (a + energy t v) * hu
  · linear_combination fermi β (a - energy t v) * hi + fermi β (a + energy t v) * hj

lemma inside (β z : ℝ) : 0 < fermi β z ∧ fermi β z < 1 :=
  ⟨by unfold fermi; positivity,inv_lt_one_of_one_lt₀ (by linarith [exp_pos (β*z)])⟩

lemma decreasing (hb : 0 < β) : StrictAnti (fermi β) := by
  intro z w hz
  unfold fermi
  exact inv_strictAnti₀ (by positivity)
    (add_lt_add_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hz hb)) 1)

lemma split_pos (hb : 0 < β) (ht : 0 < t) (a v : ℝ) : 0 < split β t a v :=
  sub_pos.mpr (decreasing hb (by linarith [energy_pos ht v]))

theorem unit_iff (hb : 0 < β) (t a v : ℝ) : number β t a v = 1 ↔ a = 0 := by
  rw [number,← eq_sub_iff_add_eq,← complement,(decreasing hb).injective.eq_iff]
  constructor <;> intro h <;> linarith

lemma unit_moment (β t v : ℝ) :
    moment β t 0 v = Mixing.output t (fun r => tanh (β/2*r)) v := by
  rw [moment,split,zero_sub,zero_add,Mixing.thermal_difference]
  rfl

def weight (β a R : ℝ) :=
  exp (-β * (a-R)) / (exp (-β * (a-R)) + exp (-β * (a+R)))

lemma cancel (β a R : ℝ) : weight β a R = Mixing.gibbs β R := by
  rw [weight,Mixing.gibbs,mul_sub,mul_add,sub_eq_add_neg,neg_mul β R,neg_neg,
    exp_add,exp_add (-β*a),← mul_add,mul_div_mul_left _ _ (exp_pos _).ne']

theorem fixed (β t a v : ℝ) :
    let R := energy t v
    let P := Mixing.fill t v (weight β a R) (weight β a (-R))
    Mixing.charge P = 1 ∧ Mixing.imbalance P = Mixing.output t (fun r => tanh (β*r)) v := by
  simp only [cancel]
  exact Mixing.canonical t v β

end

end DFT.Lattice.Bridge.ThermalDimer
