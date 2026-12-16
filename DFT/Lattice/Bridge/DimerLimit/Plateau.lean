/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Selection
import DFT.Lattice.Bridge.Fractional.Reference

/-!
# Complete selection on the zero-hopping interval

Every convergent potential with charges tending to balance lies
on the atomic interval. Within it the scaled density determines
the field and conversely.

## Main results

* `atomic` identifies the interval at zero hopping.
* `cluster` constrains every finite limit.
* `interior_iff` gives the two-way asymptotic law.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

variable {f : ℝ → ℝ} {v : ℝ}

theorem atomic (hu : 0 ≤ U) (v : ℝ) :
    Fractional.GroundCharge U (-v/2) 1 ↔ |v| ≤ U := by
  rw [Fractional.charge_iff hu]
  constructor
  · rintro ⟨_,h⟩
    have hl := h 0 (by norm_num)
    have hr := h 2 (by norm_num)
    norm_num at hl hr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro h
  refine ⟨by norm_num,fun w _ => ?_⟩
  have he := mul_le_mul_of_nonneg_right h (abs_nonneg (w-1))
  rw [← abs_mul] at he
  simp only [sub_self,mul_zero,abs_zero,add_zero]
  linarith [neg_le_abs (v * (w-1))]

lemma left_end (hu : 0 < U) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 v)) : -U ≤ v := by
  have hh : |(1 : ℝ) / 2| < 1 := by norm_num
  have he := edge (f := fun _ => 1/2) hu hh tendsto_const_nhds (large (by norm_num))
  apply le_of_tendsto_of_tendsto he hv
  filter_upwards [self_mem_nhdsWithin,interior hf,
    hf.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with t ht hx hl
  obtain ⟨hr,ha⟩ := spec ht hu.le hx
  have hc := (order_iff ht hu.le hr hh).mpr (by rwa [ha])
  exact hc.le

theorem cluster (hu : 0 < U) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 v)) : |v| ≤ U := by
  have hn : Tendsto (fun t => -f t) (𝓝[>] 0) (𝓝 0) := by simpa using hf.neg
  exact abs_le.mpr ⟨left_end hu hf hv,neg_le_neg_iff.mp
    (left_end hu hn (negative_fit hu hf hv))⟩

lemma lower_scaled (hu : 0 < U) (hr : |r| < 1) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 (-U * r)))
    {a : ℝ} (ha : a < profile U r) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a < f t / t ^ 2 := by
  have hh : ∀ᶠ s in 𝓝[<] r, s < r ∧ |s| < 1 ∧ a < profile U s := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_abs.continuousAt.eventually (Iio_mem_nhds hr)),
      mem_nhdsWithin_of_mem_nhds ((profile_cont hu hr).eventually (Ioi_mem_nhds ha))]
      with s hs h1 h2 using ⟨hs,h1,h2⟩
  obtain ⟨s,hs,h1,h2⟩ := hh.exists
  exact bound_left hu h1 hf hv (by nlinarith) h2

theorem interior_iff (hu : 0 < U) (hr : |r| < 1) (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 (-U * r)) ↔
      Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) (𝓝 (profile U r)) := by
  refine ⟨fun hv => tendsto_order.mpr ⟨fun _ h => lower_scaled hu hr hf hv h,?_⟩,
    resolution hu hr⟩
  intro a ha
  have hn : Tendsto (fun t => -f t) (𝓝[>] 0) (𝓝 0) := by simpa using hf.neg
  have hh := negative_fit hu hf hv
  rw [← mul_neg] at hh
  have hl := lower_scaled hu (show |-r| < 1 by rwa [abs_neg]) hn hh
    (show -a < profile U (-r) by
      rw [show profile U (-r) = -profile U r by simp [profile,neg_div]]
      exact neg_lt_neg ha)
  simpa only [neg_div,neg_lt_neg_iff] using hl

end

end DFT.Lattice.Bridge.DimerLimit
