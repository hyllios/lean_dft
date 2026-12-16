/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Torus.Ring.Inverse.Quadratic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Necessity of the centered second difference

Sum by parts on the cycle before testing the first variation
with each of the site coordinate vectors.

## Main results

* `first_variation` identifies the derivative in any direction.
* `inverse_iff` characterizes all ground potentials with prescribed energy.
-/

namespace QM.ManyBody.Torus.Ring.Inverse

noncomputable section
open Real Filter Topology Function

variable {m : ℕ} {u : Fin m → ℝ} {V : ℝ → ℝ} {E : ℝ}

def residual (V : ℝ → ℝ) (E : ℝ) (u : Fin m → ℝ) (i : Fin m) :=
  (V (site i)-E)*u i - lap u i

lemma parts (V : ℝ → ℝ) (E : ℝ) (u w : Fin m → ℝ) :
    (∑ i, (2*(m : ℝ)^2*(u (finRotate m i)-u i)*(w (finRotate m i)-w i) +
      2*(V (site i)-E)*u i*w i)) = ∑ i, 2*residual V E u i*w i := by
  let r := finRotate m
  let f (i) := 2*(m : ℝ)^2*(u i - u (r.symm i))*w i
  have he (i) : 2*(m : ℝ)^2*(u (r i)-u i)*(w (r i)-w i) + 2*(V (site i)-E)*u i*w i =
      2*residual V E u i*w i + (f (r i) - f i) := by
    unfold f
    rw [r.symm_apply_apply]
    unfold r residual lap
    ring
  change (∑ i, (2*(m : ℝ)^2*(u (r i)-u i)*(w (r i)-w i) + _)) = _
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Equiv.sum_comp r f,sub_self,add_zero]

theorem first_variation (V : ℝ → ℝ) (E : ℝ) (u w : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ => form V E (fun i => u i+t*w i))
      (∑ i, 2*residual V E u i*w i) 0 := by
  rw [← parts]
  unfold form
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hd (j : Fin m) := ((hasDerivAt_id' (0 : ℝ)).mul_const (w j)).const_add (u j)
  have he := (((hd (finRotate m i)).sub (hd i)).pow 2).const_mul ((m : ℝ)^2)
  have hf := ((hd i).pow 2).const_mul (V (site i)-E)
  convert he.add hf using 1
  norm_num
  ring

theorem inverse_iff (hu : ∀ i, 0 < u i) (hs : ∑ i, u i ^ 2 = (m : ℝ)) (hm : 0 < m) :
    (GridGround V (orbital u) ∧ gridEnergy V (orbital u) = E) ↔ Represents V u E := by
  refine ⟨?_,realize hu hs hm⟩
  rintro ⟨hg,he⟩ i
  let w : Fin m → ℝ := fun j => if i = j then 1 else 0
  have hz := (stationary hm hg he hu w).hasDerivAt_eq_zero (first_variation V E u w)
  have hr : 2*residual V E u i = 0 := by simpa [w,mul_ite] using hz
  rw [potential,← sub_eq_iff_eq_add',eq_div_iff (hu i).ne']
  unfold residual at hr
  linarith

end

end QM.ManyBody.Torus.Ring.Inverse
