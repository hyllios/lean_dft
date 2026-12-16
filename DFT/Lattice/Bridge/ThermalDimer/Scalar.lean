/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalDimer.Divergence

/-!
# A single scalar equation for arbitrary dimer data

At fixed imbalance and total charge, vary the population split.
The hopping inferred from the two occupations rises from zero
to infinity as the split traverses the admissible interval.

## Main results

* `solve` determines the unique split at any positive hopping.
-/

namespace DFT.Lattice.Bridge.ThermalDimer

noncomputable section
open Real Filter Topology Propagator QM.Finite.Bands.Response

variable {t v a β n x d : ℝ}

def scale (x d : ℝ) := √(1 - (x / d) ^ 2)
def coupling (β n x d : ℝ) := gap β n d * scale x d

lemma scale_cont (hd : |x| ≤ d) : ContinuousAt (scale x) d := by
  rcases eq_or_ne x 0 with rfl|hx
  · rw [show scale 0 = fun _ => 1 by ext; simp [scale]]
    exact continuousAt_const
  have hh : 0 < d := lt_of_lt_of_le (abs_pos.mpr hx) hd
  unfold scale
  fun_prop (disch := positivity)

lemma scaled_lt (hd : |x| < d) : |x / d| < 1 := by
  have hh := lt_of_le_of_lt (abs_nonneg x) hd
  rw [abs_div,abs_of_pos hh,div_lt_one hh]
  exact hd

lemma scale_pos (hd : |x| < d) : 0 < scale x d := by
  apply Real.sqrt_pos.mpr
  nlinarith [scaled_lt hd,sq_abs (x/d),abs_nonneg (x/d)]

lemma scale_mono {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) (x : ℝ) :
    scale x u ≤ scale x v := by
  apply Real.sqrt_le_sqrt
  rw [div_pow,div_pow]
  exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hu)
    (pow_le_pow_left₀ hu.le hv _)) _

lemma coupling_strict (hb : 0 < β) (n x : ℝ) :
    StrictMonoOn (coupling β n x) (Set.Ioo |x| (cap n)) := by
  intro u hu v hv h
  have hu0 := lt_of_le_of_lt (abs_nonneg x) hu.1
  have hv0 := hu0.trans h
  exact (mul_lt_mul_of_pos_right (increasing hb n ⟨hu0.le,hu.2⟩ ⟨hv0.le,hv.2⟩ h)
    (scale_pos hu.1)).trans_le (mul_le_mul_of_nonneg_left
      (scale_mono hu0 h.le x) (gap_pos hb hv0 hv.2).le)

lemma start (β n x : ℝ) : coupling β n x |x| = 0 := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp [coupling,gap,leftPop,rightPop]
  simp [coupling,scale,div_pow,sq_abs,div_self (pow_ne_zero 2 hx)]

lemma regular (β : ℝ) (hd : |x| ≤ d) (hu : d < cap n) :
    ContinuousAt (coupling β n x) d := by
  obtain ⟨hp,hq⟩ := valid ((abs_nonneg x).trans hd) hu
  have hr : ContinuousAt (rightPop n) d := by unfold rightPop; fun_prop
  have hl : ContinuousAt (leftPop n) d := by unfold leftPop; fun_prop
  exact (((continuous_level β hq).comp hr).sub ((continuous_level β hp).comp hl)).mul
    (scale_cont hd)

theorem solve (hb : 0 < β) (ht : 0 < t) (hx : |x| < cap n) :
    ∃! d, d ∈ Set.Ioo |x| (cap n) ∧ coupling β n x d = 2 * t := by
  have hh : Tendsto (coupling β n x) (𝓝[<] (cap n)) atTop :=
    Tendsto.atTop_mul_pos (scale_pos hx) (gap_top hb ((abs_nonneg _).trans_lt hx))
      (scale_cont hx.le).continuousWithinAt
  have hu' : ∀ᶠ u in 𝓝[<] (cap n), 2 * t < coupling β n x u ∧ |x| < u ∧ u < cap n := by
    filter_upwards [hh.eventually (eventually_gt_atTop (2 * t)),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx),self_mem_nhdsWithin] with u ha hl hr
    exact ⟨ha,hl,hr⟩
  obtain ⟨u,hu,hl,hr⟩ := hu'.exists
  have hc : ContinuousOn (coupling β n x) (Set.Icc |x| u) :=
    fun d hd => (regular β hd.1 (lt_of_le_of_lt hd.2 hr)).continuousWithinAt
  obtain ⟨d,hd,he⟩ := intermediate_value_Ioo hl.le hc (show 2*t ∈
    Set.Ioo (coupling β n x |x|) (coupling β n x u) from
      ⟨by rw [start]; positivity,hu⟩)
  have hi : d ∈ Set.Ioo |x| (cap n) := ⟨hd.1,hd.2.trans hr⟩
  exact ⟨d,⟨hi,he⟩,fun y hy => (coupling_strict hb n x).injOn hy.1 hi (hy.2.trans he.symm)⟩

end

end DFT.Lattice.Bridge.ThermalDimer
