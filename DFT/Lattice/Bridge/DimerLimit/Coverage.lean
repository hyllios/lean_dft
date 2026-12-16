/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Order

/-!
# Coverage of the open density interval and all finite fields

Approaching the endpoint of the ratio interval sends the auxiliary
gap to infinity. The root tends to one and the physical field is
unbounded.

## Main results

* `all_charges` and `all_fields` give both scalar inversions.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

lemma charge_cont (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    ContinuousAt (charge t U) r := by
  have hd := (den_pos ht hu hr).ne'
  have he := (margin hr).ne'
  unfold den gap at hd
  unfold charge root den gap
  fun_prop (disch := assumption)

lemma potential_cont (t U : ℝ) (hr : |r| < 1) :
    ContinuousAt (potential t U) r := by
  have he := (margin hr).ne'
  unfold potential gap
  fun_prop (disch := assumption)

lemma near_one : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ |r| < 1 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
    self_mem_nhdsWithin] with r hr hs
  have h : 0 < r := hr
  exact ⟨h,by rw [abs_of_pos h]; exact hs⟩

lemma gap_top (ht : 0 < t) (U : ℝ) : Tendsto (gap t U) (𝓝[<] 1) atTop := by
  have hm : Tendsto (fun r : ℝ => 1 - r ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,near_one.mono fun r hr => margin hr.2⟩
    have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using (hid.pow 2).const_sub 1
  have hh := (tendsto_inv_nhdsGT_zero.comp hm).const_mul_atTop
    (show 0 < 16 * t ^ 2 by positivity)
  apply Real.tendsto_sqrt_atTop.comp
  refine tendsto_atTop_mono (fun r => ?_) hh
  simp only [Function.comp_apply,div_eq_mul_inv]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma root_end (ht : 0 < t) (hu : 0 ≤ U) :
    Tendsto (root t U) (𝓝[<] 1) (𝓝 1) := by
  have hd : Tendsto (den t U) (𝓝[<] 1) atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(gap_top ht U).eventually (eventually_ge_atTop (b+U)),near_one] with r hr hs
    unfold den
    linarith [mul_nonneg hu (margin hs.2).le]
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hh := ((((hid.pow 2).const_sub 1).const_mul U).mul hd.inv_tendsto_atTop).const_sub 1
  rw [mul_zero,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [near_one] with r hr
  have hn := den_pos ht hu hr.2
  rw [root,Pi.inv_apply]
  field_simp
  unfold den
  ring

lemma endpoints (ht : 0 < t) (hu : 0 ≤ U) :
    Tendsto (charge t U) (𝓝[<] 1) (𝓝 1) ∧ Tendsto (fun r => -potential t U r) (𝓝[<] 1) atTop := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  refine ⟨by have h := hid.mul (root_end ht hu); rw [one_mul] at h; exact h,?_⟩
  have hh := (Tendsto.pos_mul_atTop zero_lt_one hid (gap_top ht U)).atTop_mul_const
    (show (0 : ℝ) < 1/2 by norm_num)
  refine tendsto_atTop_mono' _ ?_ hh
  filter_upwards [near_one] with r hr
  unfold potential
  nlinarith [mul_nonneg hr.1.le hu]

lemma symmetric {a : ℝ} (ha : 0 < a) (hh : |a| < 1) :
    -a ≤ a ∧ Set.Icc (-a) a ⊆ Set.Ioo (-1 : ℝ) 1 := by
  rw [abs_of_pos ha] at hh
  exact ⟨by linarith,fun r h => ⟨by linarith [h.1],by linarith [h.2]⟩⟩

theorem all_charges (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    ∃! r, |r| < 1 ∧ charge t U r = x := by
  obtain ⟨a,⟨ha,hh⟩,he⟩ := (near_one.and ((endpoints ht hu).1.eventually
    (Ioi_mem_nhds hx))).exists
  obtain ⟨hl,hs⟩ := symmetric ha hh
  have hc : ContinuousOn (charge t U) (Set.Icc (-a) a) :=
    fun r hr => (charge_cont ht hu (abs_lt.mpr (hs hr))).continuousWithinAt
  have hb : |x| < charge t U a := he
  obtain ⟨r,hr,hf⟩ := intermediate_value_Icc hl hc
    (show x ∈ Set.Icc (charge t U (-a)) (charge t U a) by
      rw [(reflect t U a).1]; exact ⟨(abs_lt.mp hb).1.le,(abs_lt.mp hb).2.le⟩)
  exact ⟨r,⟨abs_lt.mpr (hs hr),hf⟩,fun y hy =>
    (increasing ht hu).injOn (abs_lt.mp hy.1) (hs hr) (hy.2.trans hf.symm)⟩

theorem all_fields (ht : 0 < t) (hu : 0 ≤ U) (v : ℝ) :
    ∃! r, |r| < 1 ∧ potential t U r = v := by
  obtain ⟨a,⟨ha,hh⟩,he⟩ := (near_one.and ((endpoints ht hu).2.eventually
    (eventually_gt_atTop |v|))).exists
  obtain ⟨hl,hs⟩ := symmetric ha hh
  have hc : ContinuousOn (potential t U) (Set.Icc (-a) a) :=
    fun r hr => (potential_cont t U (abs_lt.mpr (hs hr))).continuousWithinAt
  obtain ⟨r,hr,hf⟩ := intermediate_value_Icc' hl hc
    (show v ∈ Set.Icc (potential t U a) (potential t U (-a)) by
      rw [(reflect t U a).2]; exact ⟨by linarith [(abs_lt.mp he).1],(abs_lt.mp he).2.le⟩)
  exact ⟨r,⟨abs_lt.mpr (hs hr),hf⟩,fun y hy =>
    (decreasing ht hu).injOn (abs_lt.mp hy.1) (hs hr) (hy.2.trans hf.symm)⟩

end

end DFT.Lattice.Bridge.DimerLimit
