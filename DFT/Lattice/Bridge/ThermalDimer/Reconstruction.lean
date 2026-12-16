/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalDimer.Scalar

/-!
# Reconstructing the scalar and bias from both site occupations

The two inferred levels fix their mean and separation. Use
the ground-state inverse for the imbalance divided by the
population split to recover the bias.

## Main results

* `forward` shows that every physical fit satisfies the scalar equation.
* `backward` reconstructs a fit from every solution.
-/

namespace DFT.Lattice.Bridge.ThermalDimer

noncomputable section
open Real Filter Topology Propagator QM.Finite.Bands.Response

variable {t v a β n x d : ℝ}

def recover (β t n x d : ℝ) : ℝ × ℝ :=
  ((level β (leftPop n d) + level β (rightPop n d))/2, Mixing.bias t (x / d))

lemma split_bounds (hb : 0 < β) (ht : 0 < t) (a v : ℝ) :
    split β t a v ∈ Set.Ioo |moment β t a v| (cap (number β t a v)) := by
  have hd := split_pos hb ht a v
  constructor
  · rw [moment,abs_mul,abs_of_pos hd]
    exact mul_lt_of_lt_one_left hd (Mixing.density_range ht v)
  have hp := inside β (a - energy t v)
  have hq := inside β (a + energy t v)
  unfold split number cap
  exact lt_min (by linarith) (by linarith)

theorem forward (hb : 0 < β) (ht : 0 < t) (a v : ℝ) :
    let n := number β t a v
    let x := moment β t a v
    let d := split β t a v
    coupling β n x d = 2 * t ∧ recover β t n x d = (a,v) := by
  intro n x d
  have hl : level β (leftPop n d) = a - energy t v := by
    apply Eq.symm
    rw [show leftPop n d = fermi β (a - energy t v) by
      unfold leftPop n d number split; ring]
    exact (level_iff hb (inside _ _) _).mp rfl
  have hr : level β (rightPop n d) = a + energy t v := by
    apply Eq.symm
    rw [show rightPop n d = fermi β (a + energy t v) by
      unfold rightPop n d number split; ring]
    exact (level_iff hb (inside _ _) _).mp rfl
  have hx : x / d = Mixing.density t v :=
    mul_div_cancel_right₀ _ (split_pos hb ht a v).ne'
  constructor
  · rw [coupling,gap,hl,hr,scale,hx,Mixing.at_density ht]
    have hn := energy_pos ht v
    field_simp
    ring
  rw [recover,hl,hr,hx,← (Mixing.bias_iff (v := v) ht (Mixing.density_range ht v)).mp rfl]
  congr 1
  ring

theorem backward (hb : 0 < β) (ht : 0 < t) (hd : d ∈ Set.Ioo |x| (cap n))
    (he : coupling β n x d = 2 * t) :
    let y := recover β t n x d
    number β t y.1 y.2 = n ∧ moment β t y.1 y.2 = x := by
  intro y
  have hd0 := lt_of_le_of_lt (abs_nonneg x) hd.1
  obtain ⟨hp,hq⟩ := valid hd0.le hd.2
  have hr : energy t y.2 = gap β n d / 2 := by
    change energy t (Mixing.bias t (x/d)) = _
    rw [Mixing.at_bias ht (scaled_lt hd.1)]
    change t / scale x d = _
    rw [div_eq_iff (scale_pos hd.1).ne']
    unfold coupling at he
    linarith
  have ha : y.1 = (level β (leftPop n d) + level β (rightPop n d))/2 := rfl
  have hl : fermi β (y.1 - energy t y.2) = leftPop n d := by
    rw [level_iff hb hp,ha,hr,gap]
    ring
  have hu : fermi β (y.1 + energy t y.2) = rightPop n d := by
    rw [level_iff hb hq,ha,hr,gap]
    ring
  have hv : Mixing.density t y.2 = x / d := (Mixing.bias_iff ht (scaled_lt hd.1)).mpr rfl
  rw [number,moment,split,hl,hu,hv,leftPop,rightPop]
  constructor
  · ring
  rw [show (n+d)/2-(n-d)/2 = d by ring,div_mul_cancel₀ _ hd0.ne']

end

end DFT.Lattice.Bridge.ThermalDimer
