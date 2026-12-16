/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Outer

/-!
# Necessity of the density scaling law

For each trial ratio the limiting field determines the ordering
of its charge relative to a target. Use these comparisons to
bound the target charge on the scale of the hopping squared.

## Main results

* `field_window` and `balanced_window` give exact bias intervals at finite hopping.
* `bound_left` converts a limiting field comparison to a one-sided density estimate.
* `endpoint_iff` and `positive_iff` characterize selection of either endpoint.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

variable {f : ℝ → ℝ} {v : ℝ}

lemma profile_cont (hu : 0 < U) (hr : |r| < 1) : ContinuousAt (profile U) r := by
  have hh := margin hr
  unfold profile
  fun_prop (disch := positivity)

lemma profile_top (hu : 0 < U) : Tendsto (profile U) (𝓝[<] 1) atTop := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hd : Tendsto (fun r : ℝ => U ^ 2 * (1 - r ^ 2) ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (((hid.pow 2).const_sub 1).pow 2).const_mul (U ^ 2)
    filter_upwards [near_one] with r hr
    exact mul_pos (sq_pos_of_pos hu) (sq_pos_of_pos (margin hr.2))
  have hh := Tendsto.pos_mul_atTop (show 0 < (8 : ℝ) * 1 by norm_num) (hid.const_mul 8)
    (tendsto_inv_nhdsGT_zero.comp hd)
  unfold profile
  simpa only [Function.comp_apply,← div_eq_mul_inv] using
    (show Tendsto (fun r => 8 * r * (U ^ 2 * (1 - r ^ 2) ^ 2)⁻¹) (𝓝[<] 1) atTop from hh)

lemma order_iff (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) (hx : |x| < 1) :
    fit t U x < potential t U r ↔ charge t U r < x := by
  obtain ⟨hs,he⟩ := spec ht hu hx
  rw [fit,(decreasing ht hu).lt_iff_gt (abs_lt.mp hs) (abs_lt.mp hr),
    ← (increasing ht hu).lt_iff_lt (abs_lt.mp hr) (abs_lt.mp hs),he]

private lemma fit_le_iff {a b : ℝ} (ht : 0 < t) (hu : 0 ≤ U)
    (ha : |a| < 1) (hb : |b| < 1) : fit t U b ≤ fit t U a ↔ a ≤ b := by
  obtain ⟨hr,he⟩ := spec ht hu hb
  rw [← not_lt, ← not_lt (a := b), show fit t U b = potential t U (ratio t U b) from rfl,
    order_iff ht hu hr ha, he]

/-- Every bias between the two extremal fits is attainable. -/
theorem field_window (ht : 0 < t) (hu : 0 ≤ U) {a b : ℝ}
    (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) (v : ℝ) :
    (∃ x ∈ Set.Icc a b, Contact t U x v) ↔ fit t U b ≤ v ∧ v ≤ fit t U a := by
  have hl := abs_lt.mpr ⟨ha,hab.trans_lt hb⟩
  have hr := abs_lt.mpr ⟨ha.trans_le hab,hb⟩
  constructor
  · rintro ⟨x,⟨h1,h2⟩,hc⟩
    have hx := abs_lt.mpr ⟨ha.trans_le h1,h2.trans_lt hb⟩
    rw [(inverse ht hu hx v).mp hc, fit_le_iff ht hu hx hr, fit_le_iff ht hu hl hx]
    exact ⟨h2,h1⟩
  obtain ⟨r,⟨h1,h2⟩,_⟩ := all_fields ht hu v
  have hp := physical ht hu h1
  have hx := hp.1.trans_le hp.2
  have hc := (support_iff ht hu h1 v).mpr h2.symm
  rw [(inverse ht hu hx v).mp hc, fit_le_iff ht hu hx hr, fit_le_iff ht hu hl hx]
  exact fun h => ⟨_,⟨h.2,h.1⟩,(inverse ht hu hx _).mpr rfl⟩

/-- Symmetric uncertainty about one electron per site. -/
theorem balanced_window (ht : 0 < t) (hu : 0 ≤ U) {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d < 1) (v : ℝ) :
    (∃ x, |x| ≤ d ∧ Contact t U x v) ↔ |v| ≤ -fit t U d := by
  have he := field_window ht hu (neg_lt_neg hd1) (neg_le_self hd) hd1 v
  rw [reflected ht hu (by rwa [abs_of_nonneg hd])] at he
  simpa only [abs_le,Set.mem_Icc,neg_neg] using he

/-- The measured density allows biases more than seven times the hopping. -/
theorem window_example (v : ℝ) :
    (∃ x, |x| ≤ 15/217 ∧ Contact 1 12 x v) ↔ |v| ≤ 15/2 := by
  have ht : (0 : ℝ) < 1 := by norm_num
  have hu : (0 : ℝ) ≤ 12 := by norm_num
  have hr : |(3 : ℝ)/5| < 1 := by norm_num
  have hg : gap 1 12 (3/5) = 13 := by
    unfold gap
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hc := (support_iff ht hu hr _).mpr rfl
  have hq : charge 1 12 (3/5) = 15/217 := by norm_num [charge,root,den,hg]
  have hv : potential 1 12 (3/5) = -(15/2) := by norm_num [potential,hg]
  rw [hq,hv,inverse ht hu (by norm_num)] at hc
  rw [balanced_window ht hu (by norm_num) (by norm_num),← hc,neg_neg]

lemma bound_left (hu : 0 < U) (hr : |r| < 1) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 v)) (h : v < -U * r)
    {a : ℝ} (ha : a < profile U r) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a < f t / t ^ 2 := by
  obtain ⟨hp,hq⟩ := fixed_ratio hu hr
  filter_upwards [self_mem_nhdsWithin,interior hf,hv.eventually_lt hp h,
    hq.eventually (Ioi_mem_nhds ha)] with t ht hx hh he
  exact lt_trans he (div_lt_div_of_pos_right ((order_iff ht hu.le hr hx).mp hh)
    (sq_pos_of_pos (show 0 < t from ht)))

lemma endpoint_iff (hu : 0 < U) (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 (-U)) ↔
      Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) atTop := by
  refine ⟨fun hv => tendsto_atTop.2 fun a => ?_,fun hh => (both_edges hu hf hh).1⟩
  obtain ⟨r,⟨_,hr⟩,ha⟩ := (near_one.and ((profile_top hu).eventually
    (eventually_gt_atTop a))).exists
  have hh : -U < -U * r := by nlinarith [(abs_lt.mp hr).2]
  exact (bound_left hu hr hf hv hh ha).mono fun _ he => he.le

lemma negative_fit (hu : 0 < U) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t => fit t U (-f t)) (𝓝[>] 0) (𝓝 (-v)) := by
  refine hv.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin,interior hf] with t ht hy
  exact (reflected ht hu.le hy).symm

theorem positive_iff (hu : 0 < U) (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 U) ↔
      Tendsto (fun t => -f t / t ^ 2) (𝓝[>] 0) atTop := by
  have hn : Tendsto (fun t => -f t) (𝓝[>] 0) (𝓝 0) := by simpa using hf.neg
  rw [← endpoint_iff hu hn]
  exact ⟨negative_fit hu hf,fun hv => by simpa using negative_fit hu hn hv⟩

end

end DFT.Lattice.Bridge.DimerLimit
