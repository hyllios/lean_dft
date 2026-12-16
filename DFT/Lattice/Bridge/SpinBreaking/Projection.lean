/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Minimum
import DFT.Lattice.Spin.HubbardCertificates

/-!
# Variation after spin projection

Singlet projection removes the triplet amplitude of the intrinsic
determinant. The one remaining ratio covers the exact ground line
at any positive hopping and nonnegative repulsion.

## Main results

* `projection` applies the singlet projector to the determinant coordinates.
* `projected_data` computes the normalized observables.
* `after_projection` gives the error as a square with a unique minimizing ratio.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate
open DFT.Lattice.Spin

def intrinsic (x m : ℝ) : Fin 4 → ℝ :=
  ![x/2,(1+m)/2,(1-m)/2,x/2]

def line (x : ℝ) : Fin 4 → ℝ := ![x/2,1/2,1/2,x/2]

lemma trial_coordinates (x m : ℝ) :
    (trial x m).opposite = fun i => (intrinsic x m i : ℂ) := by
  ext i
  fin_cases i <;> rfl

theorem projection (x m : ℝ) : PSD *ᵥ intrinsic x m = line x := by
  ext i
  fin_cases i <;>
    norm_num [PSD,intrinsic,line,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring

def weight (x : ℝ) := √(2/(1+x^2))

def projected (x : ℝ) : Sector :=
  let v := weight x • line x
  ⟨↑(v 0),↑(v 3),↑(v 1),↑(v 2),0,0⟩

lemma weight_sq (x : ℝ) : weight x ^ 2 = 2/(1+x^2) := sq_sqrt (by positivity)

lemma projected_ionic (x : ℝ) : (projected x).ionic = x^2/(1+x^2) := by
  change ‖((weight x*(x/2) : ℝ) : ℂ)‖^2 + ‖((weight x*(x/2) : ℝ) : ℂ)‖^2 = _
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,weight_sq]
  ring

lemma projected_bond (x : ℝ) : (projected x).bond = 2*x/(1+x^2) := by
  change (conj (((weight x*(x/2) : ℝ) : ℂ) + ↑(weight x*(x/2))) *
     (((weight x*(1/2) : ℝ) : ℂ) + ↑(weight x*(1/2)))).re = _
  simp only [← Complex.ofReal_add,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  calc
    _ = weight x ^ 2 * x := by ring
    _ = _ := by rw [weight_sq]; ring

theorem projected_data (x : ℝ) :
    (projected x).unit ∧ (projected x).left = 1 ∧ (projected x).right = 1 ∧
    (projected x).spin = 0 := by
  have hn : (projected x).neutral = 1/(1+x^2) := by
    change ‖((weight x*(1/2) : ℝ) : ℂ)‖^2 + ‖((weight x*(1/2) : ℝ) : ℂ)‖^2 +
      ‖(0 : ℂ)‖^2 + ‖(0 : ℂ)‖^2 = _
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,weight_sq,norm_zero]
    ring
  have h : (projected x).unit := by
    rw [Sector.unit,projected_ionic,hn,← add_div,add_comm]
    exact div_self (by positivity)
  have he : (projected x).ionic = 2*‖(projected x).b‖^2 := by
    rw [Sector.ionic,show (projected x).a = (projected x).b from rfl]
    ring
  refine ⟨h,?_,?_,?_⟩
  · rw [Sector.left]
    unfold Sector.unit at h
    linarith
  · rw [Sector.right,← he]
    exact h
  · simp [Sector.spin,projected,line]

def ratio (t U : ℝ) := 4*t/(U+cH t U)

theorem projected_energy (t U x : ℝ) :
    (projected x).energy t U = (U*x^2-4*t*x)/(1+x^2) := by
  rw [Sector.energy_formula,projected_ionic,projected_bond]
  ring

variable {t U : ℝ}

lemma plus_pos (ht : 0 < t) (U : ℝ) : 0 < U+cH t U := by
  linarith [neg_le_abs U,abs_lt_cH (t := t) (U := U) ht.ne']

theorem after_projection (ht : 0 < t) (U x : ℝ) :
    (projected x).energy t U - E0 t U =
      (U+cH t U)/(2*(1+x^2))*(x-ratio t U)^2 := by
  have hp := plus_pos ht U
  rw [projected_energy,E0,ratio]
  field_simp
  linear_combination cH_sq (t := t) (U := U)

lemma ratio_range (ht : 0 < t) (hu : 0 ≤ U) :
    0 < ratio t U ∧ ratio t U ≤ 1 := by
  have hp := plus_pos ht U
  have he : 4*t ≤ cH t U := by
    nlinarith [cH_nonneg (t := t) (U := U),cH_sq (t := t) (U := U),sq_nonneg U]
  exact ⟨div_pos (by positivity) hp,(div_le_one hp).mpr (by linarith)⟩

theorem variation (ht : 0 < t) (hu : 0 ≤ U) :
    let x := ratio t U
    (trial x (distortion x)).determinant ∧
    (projected x).energy t U = E0 t U ∧
    ∀ y, y ≠ x → E0 t U < (projected y).energy t U := by
  obtain ⟨hp,hl⟩ := ratio_range ht hu
  refine ⟨trial_det hp.le (circle_eq hp.le hl),?_,?_⟩
  · apply sub_eq_zero.mp
    rw [after_projection ht,sub_self]
    ring
  · intro y hy
    rw [← sub_pos,after_projection ht]
    exact mul_pos (div_pos (plus_pos ht U) (by positivity))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))

end

end DFT.Lattice.Bridge.SpinBreaking
