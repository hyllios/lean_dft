/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Minimum

/-!
# Loss of local stability of the bonding determinant

Track opposite spin distortions continuously up to the bonding
state. At the threshold the energy cost is quadratic in the loss
of bond order and quartic in the spin polarization.

## Main results

* `instability` exhibits lower energies arbitrarily close to the bonding determinant.
* `critical` gives the exact quartic law at the threshold.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate
open Filter Topology

lemma distortion_limit : Tendsto distortion (𝓝[<] 1) (𝓝 0) := by
  have he : Continuous distortion := by unfold distortion; fun_prop
  simpa [distortion] using he.continuousWithinAt (x := 1) (s := Set.Iio 1) |>.tendsto

lemma energy_shift (t U x m : ℝ) :
    (trial x m).energy t U - (trial 1 0).energy t U = (1-x)*(2*t-U*(1+x)/2) := by
  rw [trial_energy,trial_energy]
  ring

theorem instability {t U : ℝ} (hu : 2 * t < U) :
    ∀ᶠ x in 𝓝[<] (1 : ℝ), (trial x (distortion x)).determinant ∧
      0 < distortion x ∧ (trial x (distortion x)).energy t U < (trial 1 0).energy t U := by
  have hh : Continuous (fun x : ℝ => 2*t-U*(1+x)/2) := by fun_prop
  have he := hh.continuousWithinAt (x := 1) (s := Set.Iio 1)
  have hn := he.tendsto.eventually (gt_mem_nhds (show 2*t-U*(1+1)/2 < 0 by linarith))
  filter_upwards [hn,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds
    (zero_lt_one : (0 : ℝ) < 1))] with x hx h1 hp
  change x < 1 at h1
  change 0 < x at hp
  refine ⟨trial_det hp.le (circle_eq hp.le h1.le),sqrt_pos.mpr (by nlinarith),?_⟩
  rw [← sub_neg,energy_shift]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr h1) hx

theorem critical {x m : ℝ} (he : x ^ 2 + m ^ 2 = 1) (t : ℝ) :
    ((trial x m).energy t (2*t) - (trial 1 0).energy t (2*t))*(1+x)^2 = t*m^4 := by
  rw [energy_shift,show m^4 = (m^2)^2 by ring,show m^2 = 1-x^2 by linarith]
  ring

end

end DFT.Lattice.Bridge.SpinBreaking
