/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Torus.Ring.Inverse.Alternating

/-!
# An exact family of positive ground orbitals with alternating charge

The inverse carries a factor of the squared mesh size.
Centering removes the constant shift but leaves the entire
alternating term.

## Main results

* `density` computes the normalized density in closed form.
* `ground` realizes the mean-zero field and its exact energy.
-/

namespace QM.ManyBody.Torus.Ring.Inverse

noncomputable section
open Real Filter Topology Function

variable {m : ℕ} {u : Fin m → ℝ} {V : ℝ → ℝ} {E : ℝ}

namespace Alternating

variable {d : ℝ}

def state (m : ℕ) (d : ℝ) (i : Fin m) := (1+d*sign i)/√(1+d^2)
def contrast (d : ℝ) := 2*d/(1+d^2)
def amplitude (m : ℕ) (d : ℝ) := 4*(m : ℝ)^2*d/(1-d^2)
def energy (m : ℕ) (d : ℝ) := -(amplitude m d)*d

theorem density (d : ℝ) (i : Fin m) : state m d i ^ 2 = 1 + contrast d * sign i := by
  rw [state,div_pow,sq_sqrt (by positivity),contrast]
  field_simp
  linear_combination d^2 * square i

lemma normalized (he : Even m) (d : ℝ) : ∑ i, state m d i ^ 2 = (m : ℝ) := by
  simp only [density,Finset.sum_add_distrib,← Finset.mul_sum,sum_zero he]
  simp

lemma numerator (hd : 0 < d) (hu : d < 1) (i : Fin m) : 0 < 1+d*sign i := by
  have hh := (abs_le.mp (absolute i).le).1
  nlinarith [mul_le_mul_of_nonneg_left hh hd.le]

lemma represents (he : Even m) (hd : 0 < d) (hu : d < 1) :
    Represents (extend (field m (amplitude m d))) (state m d) (energy m d) := by
  have hz : (√(1+d^2))⁻¹ ≠ 0 := by positivity
  have hd' : 0 < 1-d^2 := by nlinarith
  have hs : state m d = fun i => (√(1+d^2))⁻¹ * (1+d*sign i) := by
    funext i
    rw [state,div_eq_inv_mul]
  intro i
  rw [hs,scale hz,at_site,field,energy,amplitude,potential,lap,flip he,back he]
  have hi := numerator hd hu i
  field_simp
  linear_combination -4*(m : ℝ)^2*d^2 * square i

theorem ground (hm : 0 < m) (he : Even m) (hd : 0 < d) (hu : d < 1) :
    GridGround (extend (field m (amplitude m d))) (orbital (state m d)) ∧
    gridEnergy (extend (field m (amplitude m d))) (orbital (state m d)) = energy m d :=
  realize (fun i => div_pos (numerator hd hu i) (by positivity))
    (normalized he d) hm (represents he hd hu)

end Alternating

end

end QM.ManyBody.Torus.Ring.Inverse
