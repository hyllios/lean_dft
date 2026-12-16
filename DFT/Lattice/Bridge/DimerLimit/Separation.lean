/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Reference
import DFT.Lattice.Bridge.DimerLimit.Response
import DFT.Lattice.Bridge.DimerLimit.Scale

/-!
# Selection of the free bias on separating two sites

At a fixed physical bias the ionic density saturates. Its distance from
saturation still determines which free orbital splitting is selected.

## Main results

* `neutral_charge`, `threshold_charge` and `ionic_charge` give the three limits.
* `ionic_tail` resolves the small remaining occupation.
* `selected_bias` and `selected_gap` give the signed bias and the orbital gap.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Real Filter Topology

variable {t U V r : ℝ}

private lemma eventually_above (hu : 0 < U) (hr : |r| < 1) (hv : U*r < V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, r < coordinate t U (-V) := by
  filter_upwards [self_mem_nhdsWithin,(fixed_ratio hu hr).1.eventually
    (Ioi_mem_nhds (show -V < -U*r by linarith))] with t ht he
  obtain ⟨ha,hb⟩ := coordinate_spec ht hu.le (-V)
  exact (decreasing ht hu.le).lt_iff_gt (abs_lt.mp ha) (abs_lt.mp hr) |>.mp (by rw [hb]; exact he)

private lemma ratio_one (hu : 0 < U) (hv : U ≤ V) :
    Tendsto (fun t => coordinate t U (-V)) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨r,hr,hr'⟩ := exists_between (max_lt ha (by norm_num : (-1:ℝ) < 1))
    have hh := abs_lt.mpr ⟨(max_lt_iff.mp hr).2,hr'⟩
    filter_upwards [eventually_above hu hh (by nlinarith : U*r < V)] with t ht
    exact (max_lt_iff.mp hr).1.trans ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (abs_lt.mp (coordinate_spec ht hu.le (-V)).1).2.trans hb

theorem neutral_charge (hu : 0 < U) (hv : 0 ≤ V) (hl : V < U) :
    Tendsto (fun t => observe t U (-V)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r,hr,hr'⟩ := exists_between ((div_lt_one hu).mpr hl)
  have hp := lt_of_le_of_lt (div_nonneg hv hu.le) hr
  have ha : |r| < 1 := by rwa [abs_of_pos hp]
  have hb : -U*r < -V := by linarith [(div_lt_iff₀ hu).mp hr]
  have he := (fixed_ratio hu ha).1.eventually (Iio_mem_nhds hb)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto (fun t => charge t U r) (𝓝[>] 0) (𝓝 0) := by
    have hh := (fixed_ratio hu ha).2.mul (ht.pow 2)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t h
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (show 0 < t from h).ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t h
    obtain ⟨hc,hd⟩ := coordinate_spec h hu.le (-V)
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    have hn : 0 ≤ coordinate t U (-V) := by
      apply ((decreasing h hu.le).le_iff_ge (abs_lt.mp hc) h0).mp
      rw [hd]
      simpa [potential] using hv
    exact mul_nonneg hn (range_root h hu.le hc).1.le
  filter_upwards [self_mem_nhdsWithin,he] with t h ht'
  obtain ⟨hc,hd⟩ := coordinate_spec h hu.le (-V)
  refine ((increasing h hu.le) (abs_lt.mp hc) (abs_lt.mp ha) ?_).le
  apply ((decreasing h hu.le).lt_iff_gt (abs_lt.mp ha) (abs_lt.mp hc)).mp
  rwa [hd]

private lemma gap_at_bias (ht : 0 < t) (hu : 0 < U) (hv : 0 < V) :
    gap t U (coordinate t U (-V)) = 2*V / coordinate t U (-V) - U := by
  obtain ⟨_,he⟩ := coordinate_spec ht hu.le (-V)
  unfold potential at he
  have hn : coordinate t U (-V) ≠ 0 := by
    intro h
    rw [h] at he
    linarith
  field_simp
  linarith

theorem threshold_charge (hu : 0 < U) :
    Tendsto (fun t => observe t U (-U)) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hr := ratio_one hu le_rfl
  have hh := (hr.const_mul 2).div (((hr.const_add 2).add (hr.pow 2))) (by norm_num)
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨ha,hb⟩ := coordinate_spec ht hu.le (-U)
  let r := coordinate t U (-U)
  have hn : r ≠ 0 := by
    intro h
    unfold potential at hb
    change coordinate t U (-U) = 0 at h
    rw [h] at hb
    linarith
  have hd : 0 < den t U r := den_pos ht hu.le ha
  have hp : 0 < 2 + r + r ^ 2 := by linarith [(abs_lt.mp ha).1,sq_nonneg r]
  change 2*r / (2+r+r^2) = r * ((gap t U r - U) / den t U r)
  field_simp
  unfold den
  have hg : gap t U r = 2*U / r - U := gap_at_bias ht hu hu
  rw [hg]
  field_simp
  ring

private lemma ionic_gap (hu : 0 < U) (hv : U < V) :
    Tendsto (fun t => gap t U (coordinate t U (-V))) (𝓝[>] 0) (𝓝 (2*V-U)) := by
  have hh := ((tendsto_const_nhds (x := 2*V)).div (ratio_one hu hv.le)
    one_ne_zero).sub_const U
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (gap_at_bias ht hu (hu.trans hv)).symm

theorem ionic_charge (hu : 0 < U) (hv : U < V) :
    Tendsto (fun t => observe t U (-V)) (𝓝[>] 0) (𝓝 1) := by
  have hr := ratio_one hu hv.le
  have hg := ionic_gap hu hv
  have hh := hr.mul ((hg.sub_const U).div (hg.sub ((hr.pow 2).const_mul U)) (by linarith))
  rw [one_pow,mul_one,one_mul,div_self (by linarith : 2*V-U-U ≠ 0)] at hh
  exact hh

private lemma tail_formula (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    (1 - charge t U r ^ 2) / t ^ 2 =
      16 * (gap t U r ^ 2 - U ^ 2 * r ^ 2) /
        ((gap t U r ^ 2 - U ^ 2) * den t U r ^ 2) := by
  have hd := den_pos ht hu hr
  have hp := strict ht U hr
  have hg : 0 < gap t U r ^ 2 - U ^ 2 := by nlinarith
  have he : 1 - charge t U r ^ 2 =
      (1-r^2) * (gap t U r ^ 2 - U ^ 2 * r ^ 2) / den t U r ^ 2 := by
    rw [charge,root]
    field_simp
    unfold den
    ring
  rw [he]
  field_simp
  linear_combination (gap t U r ^ 2 - U ^ 2 * r ^ 2) * identity t U hr

theorem ionic_tail (hu : 0 < U) (hv : U < V) :
    Tendsto (fun t => (1 - observe t U (-V) ^ 2) / t ^ 2)
      (𝓝[>] 0) (𝓝 (4 / (V-U)^2)) := by
  have hr := ratio_one hu hv.le
  have hg := ionic_gap hu hv
  have hp : 0 < (2*V-U)^2 - U^2 := by nlinarith
  have hz : 0 < 2*V-U-U*1^2 := by linarith
  have hh := ((((hg.pow 2).sub ((hr.pow 2).const_mul (U^2))).const_mul 16).div
    (((hg.pow 2).sub_const (U^2)).mul ((hg.sub ((hr.pow 2).const_mul U)).pow 2))
    (mul_pos hp (sq_pos_of_pos hz)).ne')
  rw [one_pow,mul_one,mul_one,mul_comm 16, mul_div_mul_left _ _ hp.ne'] at hh
  rw [show 16 / (2*V-U-U)^2 = 4 / (V-U)^2 by
    rw [show 2*V-U-U = 2*(V-U) by ring,mul_pow]
    have h := sub_pos.mpr hv
    field_simp
    norm_num] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (tail_formula ht hu.le (coordinate_spec ht hu.le (-V)).1).symm

private lemma observe_lt (ht : 0 < t) (hu : 0 < U) (V : ℝ) :
    |observe t U (-V)| < 1 := by
  have hh := physical ht hu.le (coordinate_spec ht hu.le (-V)).1
  exact hh.1.trans_le hh.2

private lemma small_bias (hu : 0 < U) {x : ℝ} (hx : |x| < 1)
    (he : Tendsto (fun t => observe t U (-V)) (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun t => fit t 0 (observe t U (-V))) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := ((ht.const_mul (-2)).mul he).div ((he.pow 2).const_sub 1).sqrt
    (Real.sqrt_pos.mpr (margin hx)).ne'
  rw [mul_zero,zero_mul,zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  exact (reference h (observe_lt h hu V)).1.symm

theorem selected_bias (hu : 0 < U) (hv : 0 ≤ V) :
    Tendsto (fun t => fit t 0 (observe t U (-V))) (𝓝[>] 0) (𝓝 (-max (V-U) 0)) := by
  rcases lt_trichotomy V U with h|h|h
  · rw [max_eq_right (sub_nonpos.mpr h.le),neg_zero]
    exact small_bias hu (by norm_num) (neutral_charge hu hv h)
  · subst V
    rw [sub_self,max_self,neg_zero]
    exact small_bias hu (by norm_num) (threshold_charge hu)
  have hp := sub_pos.mpr h
  have hh := ((ionic_charge hu h).const_mul (-2)).div (ionic_tail hu h).sqrt (by positivity)
  have hs : √(4 / (V-U)^2) = 2/(V-U) := by
    rw [Real.sqrt_div (by norm_num),Real.sqrt_sq hp.le]
    norm_num
  rw [hs,show (-2:ℝ) * 1 / (2/(V-U)) = -(V-U) by field_simp] at hh
  rw [max_eq_left hp.le]
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hx := observe_lt ht' hu V
  simp only [Pi.div_apply]
  rw [(reference ht' hx).1,Real.sqrt_div (margin hx).le,Real.sqrt_sq ht'.le,div_div_eq_mul_div]
  ring

theorem selected_gap (hu : 0 < U) (hv : 0 ≤ V) :
    Tendsto (fun t => √(fit t 0 (observe t U (-V)) ^ 2 + 4*t^2))
      (𝓝[>] 0) (𝓝 (max (V-U) 0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (((selected_bias hu hv).pow 2).add ((ht.pow 2).const_mul 4)).sqrt
  simpa only [neg_sq,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
    Real.sqrt_sq (le_max_right (V-U) 0)] using hh

end

end DFT.Lattice.Bridge.DimerLimit
