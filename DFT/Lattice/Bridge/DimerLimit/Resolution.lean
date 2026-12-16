/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Scale

/-!
# How density precision translates to the fitted field

Squeeze the fitted ratio using two nearby fixed ratios. The
argument works for arbitrary target paths and only assumes
a limit for the leading density coefficient.

## Main results

* `resolution` recovers the limiting field from the scaled charge.
* `accurate` treats errors smaller than the square of the hopping.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

variable {f : ℝ → ℝ}

lemma vanishing {c : ℝ} (hf : Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) (𝓝 c)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := hf.mul (ht.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hp
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hp))

lemma interior (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, |f t| < 1 :=
  hf.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))

lemma below (hu : 0 < U) (hr : |r| < 1) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hh : ∀ᶠ t : ℝ in 𝓝[>] 0, charge t U r / t ^ 2 < f t / t ^ 2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, r < ratio t U (f t) := by
  filter_upwards [self_mem_nhdsWithin,interior hf,hh] with t ht hx h
  have hp : 0 < t := ht
  obtain ⟨hl,he⟩ := spec hp hu.le hx
  apply (increasing hp hu.le).lt_iff_lt (abs_lt.mp hr) (abs_lt.mp hl) |>.mp
  rw [he]
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < t ^ 2)).mp h

lemma ratio_limit (hu : 0 < U) (hr : |r| < 1)
    (hf : Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) (𝓝 (profile U r))) :
    Tendsto (fun t => ratio t U (f t)) (𝓝[>] 0) (𝓝 r) := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hr
  have hz := vanishing hf
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨s,hs,he⟩ := exists_between (max_lt hl ha)
    have hu' : |s| < 1 := abs_lt.mpr ⟨(max_lt_iff.mp hs).2,he.trans hb⟩
    have hc := strict_scale hu (abs_lt.mp hu') (abs_lt.mp hr) he
    have hh := ((fixed_ratio hu hu').2).eventually_lt hf hc
    exact (below hu hu' hz hh).mono fun _ h => (max_lt_iff.mp hs).1.trans h
  intro l hl
  obtain ⟨s,he,hs⟩ := exists_between (lt_min hl hb)
  have hu' : |s| < 1 := abs_lt.mpr ⟨ha.trans he,(lt_min_iff.mp hs).2⟩
  have hc := strict_scale hu (abs_lt.mp hr) (abs_lt.mp hu') he
  have hh := hf.eventually_lt (fixed_ratio hu hu').2 hc
  filter_upwards [self_mem_nhdsWithin,interior hz,hh] with t ht hx h
  have hp : 0 < t := ht
  obtain ⟨hd,hg⟩ := spec hp hu.le hx
  apply lt_trans _ (lt_min_iff.mp hs).1
  apply (increasing hp hu.le).lt_iff_lt (abs_lt.mp hd) (abs_lt.mp hu') |>.mp
  rw [hg]
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < t ^ 2)).mp h

theorem resolution (hu : 0 < U) (hr : |r| < 1)
    (hf : Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) (𝓝 (profile U r))) :
    Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 (-U*r)) :=
  potential_limit hu.le hr (ratio_limit hu hr hf)

theorem accurate (hu : 0 < U)
    (hf : Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 0) := by
  simpa using resolution (f := f) hu (by norm_num : |(0 : ℝ)| < 1)
    (by simpa [profile] using hf)

end

end DFT.Lattice.Bridge.DimerLimit
