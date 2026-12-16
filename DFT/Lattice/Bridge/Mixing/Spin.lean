/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Threshold
import DFT.Lattice.Bridge.SpinBreaking.Minimum

/-!
# Spin of a minimizing determinant and the restricted charge cycle

## Main results

* `cycle_spin` identifies the amplitude of the undamped cycle with the spin
  distortion in the collinear minimizer. Its square is independent of the spin axis.
-/

namespace DFT.Lattice.Bridge.Mixing

open SpinBreaking

theorem cycle_spin {t K : ℝ} (ht : 0 < t) (hk : t < K) :
    let r := swing t K 1
    let G := step (ratio t K (fun _ => 1)) 1
    0 < r ∧ G r = -r ∧ G (-r) = r ∧ moment (best t (2*K)) = r ∧
      ∀ s : Sector, s.determinant → s.energy t (2*K) = minimum t (2*K) →
        s.left = 1 ∧ s.right = 1 ∧ s.spin = r^2 := by
  have hp := ht.trans hk
  obtain ⟨hr, ha, hb, _⟩ := cold_cycle ht hp (a := 1) ⟨zero_lt_one, le_rfl⟩
    (by linarith [(one_lt_div ht).mpr hk])
  have ho : optimum t (2*K) = t/K := by
    rw [optimum, ite_eq_right (by linarith)]
    field_simp
  have he : swing t K 1 = distortion (optimum t (2*K)) := by
    rw [swing, distortion, ho]
    norm_num
  have hx := opt_range ht (2*K)
  have hc := circle_eq hx.1.le hx.2
  refine ⟨hr.1, ha, hb, ?_, ?_⟩
  · rw [he, best]
    exact (trial_data hc).2.2.1
  intro s hs hsmin
  obtain ⟨_, _, hl, hr', hspin⟩ := optimal_data ht (by positivity) hs hsmin
  refine ⟨hl, hr', ?_⟩
  rw [hspin, he]
  linarith

end DFT.Lattice.Bridge.Mixing
