/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Torus.Ring.Inverse.AlternatingCost

/-!
# An unbounded inverse despite convergence of energies and gradients

Choose amplitude m to the minus three halves in the orbital.
All the quantities below are the exact scalar errors of the
alternating family when restricted to even grids.

## Main results

* `instability` compares the density, energy, potential and test-function scales.
-/

namespace QM.ManyBody.Torus.Ring.Inverse

noncomputable section
open Real Filter Topology Function

variable {m : ℕ} {u : Fin m → ℝ} {V : ℝ → ℝ} {E : ℝ}

namespace Alternating

variable {d : ℝ}

def noise (m : ℕ) := (√(m : ℝ))⁻¹/m

lemma admissible (hm : 1 < m) : 0 < noise m ∧ noise m < 1 := by
  have hh : (1 : ℝ) < m := by exact_mod_cast hm
  have hr : 1 < √(m : ℝ) := by simpa using Real.sqrt_lt_sqrt zero_le_one hh
  unfold noise
  exact ⟨by positivity,div_lt_one (by positivity) |>.mpr
    ((inv_lt_one_of_one_lt₀ hr).trans hh)⟩

lemma product (hm : 0 < m) : m*noise m = (√(m : ℝ))⁻¹ := mul_div_cancel₀ _ (by positivity)

lemma grow (hm : 1 < m) : 4*√(m : ℝ) ≤ amplitude m (noise m) := by
  obtain ⟨hd,hu⟩ := admissible hm
  have hn : 0 < 1-(noise m)^2 := by nlinarith
  have he : (m : ℝ)^2*noise m = √(m : ℝ) := by
    rw [sq,mul_assoc,product (by omega),← div_eq_mul_inv,div_eq_iff (by positivity),
      ← sq,sq_sqrt (by positivity)]
  rw [amplitude,mul_assoc,he,le_div_iff₀ hn]
  nlinarith [mul_nonneg (sqrt_nonneg (m : ℝ)) (sq_nonneg (noise m))]

theorem instability :
    Tendsto (fun m => contrast (noise m)) atTop (𝓝 0) ∧
    Tendsto (fun m => 4*(m*noise m)/(1+(noise m)^2)) atTop (𝓝 0) ∧
    Tendsto (fun m => kinetic m (noise m)) atTop (𝓝 0) ∧
    Tendsto (fun m => energy m (noise m)) atTop (𝓝 0) ∧
    Tendsto (fun m => amplitude m (noise m)/(2*m)) atTop (𝓝 0) ∧
    Tendsto (fun m => amplitude m (noise m)) atTop atTop := by
  have hr := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs : Tendsto (fun m : ℕ => (√(m : ℝ))⁻¹) atTop (𝓝 0) := hr.inv_tendsto_atTop
  have hd : Tendsto noise atTop (𝓝 0) := hs.div_atTop tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun m : ℕ => m*noise m) atTop (𝓝 0) :=
    hs.congr' ((eventually_gt_atTop 0).mono fun _ hm => (product hm).symm)
  have ha := (hd.pow 2).const_add 1
  have hb := (hd.pow 2).const_sub 1
  norm_num at ha hb
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [contrast,Pi.div_def] using (hd.const_mul 2).div ha one_ne_zero
  · simpa [Pi.div_def] using (hp.const_mul 4).div ha one_ne_zero
  · simpa [kinetic,Pi.div_def] using ((hp.pow 2).const_mul 4).div ha one_ne_zero
  · have hh := ((hp.pow 2).const_mul (-4)).div hb one_ne_zero
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] at hh
    refine hh.congr fun m => ?_
    simp only [Pi.div_apply,energy,amplitude]
    ring
  · have hh := (hp.const_mul 2).div hb one_ne_zero
    rw [mul_zero,zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Pi.div_apply,amplitude]
    have he : (m : ℝ) ≠ 0 := by positivity
    rw [div_right_comm]
    ring_nf
    field_simp
  · exact tendsto_atTop_mono' _ ((eventually_gt_atTop 1).mono fun _ hm => grow hm)
      (hr.const_mul_atTop (by norm_num : (0 : ℝ) < 4))

end Alternating

end

end QM.ManyBody.Torus.Ring.Inverse
