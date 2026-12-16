/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Propagator.Dyson

/-!
# Biased static reference and local Dyson correction

For each spin the trial potential is (v,-v) in the gauge of a
chemical potential at zero. The reference has two simple poles.

## Main results

* `trial_green` evaluates the local resolvent by matrix inversion.
* `trial_lines` gives its spectral expansion.
* `model_site` reduces a physical site entry to the channel average.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green QM.Green.Dimer
open scoped InnerProductSpace

def energy (t v : ℝ) := √(t^2+v^2)

def trialH (t v : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v : ℂ), -t; -t, -v]

def trialG (t v : ℝ) (z : ℂ) := (z+v)/(z^2-↑(t^2+v^2))

def average (t r : ℝ) (z : ℂ) :=
  (lines t (radius t r) z + lines (-t) (radius t r) z)/2

def correction (t r v : ℝ) (z : ℂ) := average t r z - trialG t v z

variable {t r e U : ℝ} {z : ℂ}

lemma energy_pos (ht : 0 < t) (v : ℝ) : 0 < energy t v := by
  unfold energy
  positivity

lemma factor (t v : ℝ) (z : ℂ) :
    z^2-↑(t^2+v^2) = (z-↑(-energy t v))*(z-↑(energy t v)) := by
  have hh : (energy t v : ℂ)^2 = ↑(t^2+v^2) := by
    exact_mod_cast (show energy t v ^ 2 = t^2+v^2 from Real.sq_sqrt (by positivity))
  rw [← hh,Complex.ofReal_neg]
  ring

theorem trial_green (t v : ℝ) (hz : 0 < z.im) :
    greenFree (trialH t v) z 0 0 = trialG t v z := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![z+v,-t; -t,z-v]
  have hn : z^2-↑(t^2+v^2) ≠ 0 := by
    rw [factor]
    exact mul_ne_zero (sub_ofReal_ne_zero hz _) (sub_ofReal_ne_zero hz _)
  have he : (z • 1 - trialH t v)*A = (z^2-↑(t^2+v^2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,trialH,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] <;> ring
  have hi : greenFree (trialH t v) z = (z^2-↑(t^2+v^2))⁻¹ • A := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul,he,inv_smul_smul₀ hn]
  rw [hi,Matrix.smul_apply,smul_eq_mul,inv_mul_eq_div]
  rfl

theorem trial_lines (ht : 0 < t) (v : ℝ) (hz : 0 < z.im) :
    trialG t v z =
      (strength (-v/2) (energy t v) : ℂ)/(z-↑(-energy t v))+
      (strength (v/2) (energy t v) : ℂ)/(z-↑(energy t v)) := by
  have ha := sub_ofReal_ne_zero hz (-energy t v)
  have hb := sub_ofReal_ne_zero hz (energy t v)
  rw [trialG,factor,div_add_div _ _ ha hb]
  congr 1
  unfold strength
  push_cast
  have hn : (energy t v : ℂ) ≠ 0 := by exact_mod_cast (energy_pos ht v).ne'
  field_simp
  ring

theorem model_site (t r : ℝ) (z : ℂ) (i : Fin 4) :
    model t r z i i = average t r z := by
  have hh := site_blocks i
  rw [model,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,hh.1,hh.2,
    smul_eq_mul,smul_eq_mul,average]
  ring

end

end DFT.Lattice.Bridge.Propagator
