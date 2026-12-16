/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Torus.Ring.Inverse.Reconstruct

/-!
# Removing the mesh normalization in the ground inequality

For a positive real trial vector, rescale once before using
the variational principle. This permits free local variations
of a strictly positive ground state.

## Main results

* `trial` gives the homogeneous quadratic lower bound.
* `stationary` proves stationarity against every real direction.
-/

namespace QM.ManyBody.Torus.Ring.Inverse

noncomputable section
open Real Filter Topology Function

variable {m : ℕ} {u : Fin m → ℝ} {V : ℝ → ℝ} {E : ℝ}

def form (V : ℝ → ℝ) (E : ℝ) (u : Fin m → ℝ) :=
  ∑ i, ((m : ℝ)^2*(u (finRotate m i)-u i)^2 + (V (site i)-E)*u i^2)

lemma expand (V : ℝ → ℝ) (E : ℝ) (u : Fin m → ℝ) (c : ℝ) :
    gridEnergy V (fun i => (u i : ℂ)*(c : ℂ)) =
    (c^2*form V E u + E*(∑ i, ‖(u i : ℂ)*(c : ℂ)‖^2))/m := by
  rw [gridEnergy,form,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul,← Complex.ofReal_sub]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

variable (hm : 0 < m) (hg : GridGround V (orbital u)) (he : gridEnergy V (orbital u) = E)
include hm hg he

theorem trial {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) : 0 ≤ form V E w := by
  obtain ⟨c,hc,hn⟩ := normalize_sample hw hm
  have hh := hg.2 _ hn
  rw [he,expand V E,hn,le_div_iff₀ (by positivity : (0 : ℝ) < m)] at hh
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c^2*form V E w) (by positivity)

lemma equality : form V E u = 0 := by
  have h := expand V E u 1
  simp only [Complex.ofReal_one,mul_one,one_pow,one_mul] at h
  have hn : (∑ i, ‖(u i : ℂ)‖^2) = (m : ℝ) := hg.1
  unfold orbital at he
  rw [he,hn,eq_div_iff (by positivity : (m : ℝ) ≠ 0)] at h
  linarith

theorem stationary (hu : ∀ i, 0 < u i) (w : Fin m → ℝ) :
    IsLocalMin (fun t : ℝ => form V E (fun i => u i+t*w i)) 0 := by
  have hp : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < u i+t*w i := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun t : ℝ => u i+t*w i) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hu i))
  refine hp.mono fun t ht => ?_
  change form V E (fun i => u i+0*w i) ≤ _
  simp only [zero_mul,add_zero,equality hm hg he]
  exact trial hm hg he ht

end

end QM.ManyBody.Torus.Ring.Inverse
