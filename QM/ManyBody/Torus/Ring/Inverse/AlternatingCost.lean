/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Torus.Ring.Inverse.AlternatingGround

/-!
# Kinetic cost and first differences of the alternating density

The energy and the first differences involve only one power
of the mesh frequency per derivative of the orbital.

## Main results

* `cost` gives the exact kinetic cost.
* `first_error` gives the scaled first difference of density.
-/

namespace QM.ManyBody.Torus.Ring.Inverse

noncomputable section
open Real Filter Topology Function

variable {m : ℕ} {u : Fin m → ℝ} {V : ℝ → ℝ} {E : ℝ}

namespace Alternating

variable {d : ℝ}

def kinetic (m : ℕ) (d : ℝ) := 4*((m : ℝ)*d)^2/(1+d^2)

theorem cost (hm : 0 < m) (he : Even m) (d : ℝ) :
    gridEnergy (fun _ => 0) (orbital (state m d)) = kinetic m d := by
  have hh (i : Fin m) :
      (m : ℝ)^2*‖orbital (state m d) (finRotate m i) - orbital (state m d) i‖^2 =
        kinetic m d := by
    rw [orbital,orbital,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      state,state,flip he,← sub_div,div_pow,sq_sqrt (by positivity),kinetic]
    field_simp
    linear_combination 4*d^2 * square i
  simp only [gridEnergy,hh,zero_mul,add_zero,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma density_error (hd : 0 < d) (i : Fin m) :
    |state m d i ^ 2 - 1| = contrast d := by
  have hc : 0 < contrast d := by unfold contrast; positivity
  rw [density,add_sub_cancel_left,abs_mul,absolute,abs_of_pos hc,mul_one]

theorem first_error (he : Even m) (hd : 0 < d) (i : Fin m) :
    |(m : ℝ)*(state m d (finRotate m i)^2-state m d i^2)| = 4*(m*d)/(1+d^2) := by
  rw [density,density,flip he,contrast]
  have hh : (m : ℝ)*(1+2*d/(1+d^2)* -sign i - (1+2*d/(1+d^2)*sign i)) =
      -(4*(m*d)/(1+d^2))*sign i := by ring
  rw [hh,abs_mul,absolute,mul_one,abs_neg,abs_of_pos (by have := i.pos; positivity)]

end Alternating

end

end QM.ManyBody.Torus.Ring.Inverse
