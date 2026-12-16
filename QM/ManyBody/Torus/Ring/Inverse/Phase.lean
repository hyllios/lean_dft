/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Torus.Ring.Inverse.Necessity

/-!
# Uniqueness up to phase and additive potential shifts

Taking the pointwise modulus cannot raise the energy.
The ratio to a strictly positive minimizer is constant
by connectedness of the cycle.

## Main results

* `density_inverse` recovers the shifted potential from any complex minimizer.
* `rigidity` shows simplicity when the target orbital is strictly positive.
-/

namespace QM.ManyBody.Torus.Ring.Inverse

noncomputable section
open Real Filter Topology Function

variable {m : ℕ} {u : Fin m → ℝ} {V : ℝ → ℝ} {E : ℝ}

variable {f : Fin m → ℂ}

theorem density_inverse (hm : 0 < m) (hu : ∀ i, 0 < u i)
    (hf : GridGround V f) (hd : ∀ i, ‖f i‖ ^ 2 = u i ^ 2) :
    Represents V u (gridEnergy V f) := by
  have hn : (∑ i, u i^2) = (m : ℝ) := by simp_rw [← hd]; exact hf.1
  have hs : (∑ i, ‖orbital u i‖^2) = (m : ℝ) := by simpa only [real_mass] using hn
  have he : gridEnergy V (orbital u) ≤ gridEnergy V f := by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    have h (j) : ‖f j‖ = u j :=
      (sq_eq_sq₀ (norm_nonneg _) (hu j).le).mp (hd j)
    have ht := abs_norm_sub_norm_le (f (finRotate m i)) (f i)
    rw [h,h] at ht
    rw [real_mass,hd,orbital,orbital,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    gcongr
  exact (inverse_iff hu hn hm).mp
    ⟨⟨hs,fun g hg => he.trans (hf.2 g hg)⟩,le_antisymm he (hf.2 _ hs)⟩

lemma constant_ratio (hm : 0 < m) (z : Fin m → ℂ) (hz : ∀ i, z (finRotate m i) = z i) :
    ∃ c, ∀ i, z i = c := by
  cases m with
  | zero => omega
  | succ n =>
    refine ⟨z 0,fun i => ?_⟩
    have hh := grid_path_bound z i
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa only [hz,sub_self,norm_zero,Finset.sum_const_zero] using hh

theorem rigidity (hm : 0 < m) (hu : ∀ i, 0 < u i) (hs : ∑ i, u i ^ 2 = (m : ℝ))
    (hv : Represents V u E) (hf : GridGround V f) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, f i = (u i : ℂ)*c := by
  obtain ⟨hg,he⟩ := realize hu hs hm hv
  have hh : gridEnergy V f = E :=
    (le_antisymm (hf.2 _ hg.1) (hg.2 _ hf.1)).trans he
  have ht := grid_transform V hu (ratio u f)
  have hc (i) : (u i : ℂ)*ratio u f i = f i :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hu i).ne')
  simp only [hc,local_iff.mp hv,← Finset.mul_sum,hf.1,hh] at ht
  rw [eq_div_iff (by positivity : (m : ℝ) ≠ 0),eq_comm,add_eq_left] at ht
  have hz (i) : ratio u f (finRotate m i) = ratio u f i := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (mul_pos (hu j) (hu _)).le)
        (sq_nonneg _))).mp ht i (Finset.mem_univ _)
    have hp : 0 < (m : ℝ)^2*(u i*u (finRotate m i)) :=
      mul_pos (by positivity) (mul_pos (hu _) (hu _))
    simpa [sub_eq_zero] using (mul_eq_zero.mp hh).resolve_left hp.ne'
  obtain ⟨c,hc'⟩ := constant_ratio hm _ hz
  have h (i) : f i = (u i : ℂ)*c := by rw [← hc' i,hc]
  refine ⟨c,?_,h⟩
  have hn := hf.1
  simp only [h,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Finset.sum_mul,hs] at hn
  have he' : ‖c‖^2 = 1 := (mul_eq_left₀ (by positivity : (m : ℝ) ≠ 0)).mp hn
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using he')

end

end QM.ManyBody.Torus.Ring.Inverse
