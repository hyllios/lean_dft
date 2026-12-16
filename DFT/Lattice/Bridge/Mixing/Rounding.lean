/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Kinetic

/-!
# Closing the hopping gap

At zero bias the limiting energy develops a corner. Scaling
the bias with hopping retains every interior density and
resolves the divergence of its susceptibility.

## Main results

* `uniform` controls all bias values simultaneously.
* `scaled` resolves the density and susceptibility in the rounded region.
* `corner` gives both derivatives at zero hopping.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K b a v x y : ℝ} {p : ℝ → ℝ}

theorem uniform (ht : 0 ≤ t) (v : ℝ) :
    |-energy t v - (-|v|)| ≤ t := by
  have hh := gap_sq t v
  have hp : 0 ≤ energy t v := Real.sqrt_nonneg _
  rw [abs_le]
  constructor <;> nlinarith [sq_abs v,mul_nonneg ht (abs_nonneg v),abs_nonneg v]

theorem fixed_bias (hv : v ≠ 0) :
    Tendsto (fun t => density t v) (𝓝[>] 0) (𝓝 (-v / |v|)) := by
  have hc : Continuous (fun t => energy t v) := by unfold energy; fun_prop
  have hh : energy 0 v = |v| := by simp [energy,Real.sqrt_sq_eq_abs]
  have he := hc.tendsto 0
  rw [hh] at he
  exact (tendsto_const_nhds.div he (abs_ne_zero.mpr hv)).mono_left nhdsWithin_le_nhds

theorem scaled (ht : 0 < t) (c : ℝ) :
    energy t (c * t) = t * energy 1 c ∧
    density t (c * t) = -c / energy 1 c ∧
    t * slope t (c * t) = -1 / energy 1 c ^ 3 := by
  have he : energy t (c * t) = t * energy 1 c := by
    unfold energy
    rw [show t ^ 2 + (c * t) ^ 2 = t ^ 2 * (1 ^ 2 + c ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le]
  have hp := energy_pos one_pos c
  rw [density,slope,he]
  refine ⟨rfl,?_,?_⟩ <;> field_simp

lemma zero_hopping (v : ℝ) : -energy 0 v = -|v| := by simp [energy,Real.sqrt_sq_eq_abs]

theorem corner :
    HasDerivWithinAt (fun v => -energy 0 v) 1 (Set.Iic 0) 0 ∧
    HasDerivWithinAt (fun v => -energy 0 v) (-1) (Set.Ici 0) 0 := by
  constructor
  · apply (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.congr
    · intro x hx
      rw [zero_hopping,abs_of_nonpos hx,neg_neg]
    simp [zero_hopping]
  apply (hasDerivAt_id' (0 : ℝ)).neg.hasDerivWithinAt.congr
  · intro x hx
    rw [zero_hopping,abs_of_nonneg hx]
    rfl
  simp [zero_hopping]

theorem flat (hx : |x| ≤ 1) : kinetic 0 x + 0 * x = -energy 0 0 ∧
    ∃ u v, State x u v ∧ hop 0 u v = 0 := by
  simpa [kinetic,zero_hopping] using (kinetic_min (le_refl 0) hx).1

end

end DFT.Lattice.Bridge.Mixing
