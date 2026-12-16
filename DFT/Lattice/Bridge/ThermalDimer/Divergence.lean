/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalDimer.Odds

/-!
# Saturation of the dimer populations

The energy separation diverges as the first occupation hits
zero or one, including simultaneous saturation at half filling.

## Main results

* `gap_top` gives the endpoint behavior needed for inversion.
-/

namespace DFT.Lattice.Bridge.ThermalDimer

noncomputable section
open Real Filter Topology Propagator QM.Finite.Bands.Response

variable {t v a β n x d : ℝ}

lemma large_gap (hb : 0 < β) (hd : 0 ≤ d) (hu : d < cap n) (M : ℝ)
    (h : exp (β * M) * rightPop n d * (1 - leftPop n d) <
      (1 - rightPop n d) * leftPop n d) : M < gap β n d := by
  obtain ⟨hp,hq⟩ := valid hd hu
  rw [← mul_lt_mul_iff_right₀ hb,← Real.exp_lt_exp,gap,mul_sub,Real.exp_sub,
    level,level,mul_div_cancel₀ _ hb.ne',mul_div_cancel₀ _ hb.ne',
    exp_log (ratio_pos hq),exp_log (ratio_pos hp),lt_div_iff₀ (ratio_pos hp)]
  have hp0 := hp.1
  have hq0 := hq.1
  field_simp
  nlinarith only [h]

lemma at_cap (hn : 0 < cap n) :
    rightPop n (cap n) * (1 - leftPop n (cap n)) = 0 ∧
    0 < (1 - rightPop n (cap n)) * leftPop n (cap n) := by
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hn
  unfold rightPop leftPop cap
  rcases le_total n (2-n) with h|h
  · rw [min_eq_left h]
    exact ⟨by ring,mul_pos (by linarith) (by linarith)⟩
  rw [min_eq_right h]
  exact ⟨by ring,mul_pos (by linarith) (by linarith)⟩

theorem gap_top (hb : 0 < β) (hn : 0 < cap n) :
    Tendsto (gap β n) (𝓝[<] (cap n)) atTop := by
  apply tendsto_atTop.2
  intro M
  have hc : Continuous (fun d => exp (β * M) * rightPop n d * (1 - leftPop n d)) := by
    unfold rightPop leftPop
    fun_prop
  have he : Continuous (fun d => (1 - rightPop n d) * leftPop n d) := by
    unfold rightPop leftPop
    fun_prop
  have hh : exp (β * M) * rightPop n (cap n) * (1 - leftPop n (cap n)) <
      (1 - rightPop n (cap n)) * leftPop n (cap n) := by
    rw [mul_assoc,(at_cap hn).1,mul_zero]
    exact (at_cap hn).2
  have hu := (hc.tendsto (cap n)).eventually_lt (he.tendsto (cap n)) hh
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds hn),self_mem_nhdsWithin] with d h h0 hd
  exact (large_gap hb (le_of_lt h0) hd M h).le

end

end DFT.Lattice.Bridge.ThermalDimer
