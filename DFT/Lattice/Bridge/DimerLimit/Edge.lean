/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Resolution

/-!
# Approaching the two edges of the atomic plateau

The same positive side of the ratio interval describes a fixed
asymmetric density and densities tending to balance more slowly
than the square of the hopping.

## Main results

* `edge` selects the negative endpoint for all such paths.
* `both_edges` includes the reflected density.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

variable {f : ℝ → ℝ}

lemma ratio_edge (hu : 0 < U) (hf : ∀ᶠ t : ℝ in 𝓝[>] 0, |f t| < 1)
    (hh : Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) atTop) :
    Tendsto (fun t => ratio t U (f t)) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨s,hs,he⟩ := exists_between (max_lt hl (show (-1 : ℝ) < 1 by norm_num))
    have hr : |s| < 1 := abs_lt.mpr ⟨(max_lt_iff.mp hs).2,he⟩
    have ha := ((fixed_ratio hu hr).2).eventually (Iio_mem_nhds
      (show profile U s < profile U s + 1 by linarith))
    filter_upwards [self_mem_nhdsWithin,hf,ha,hh.eventually
      (eventually_gt_atTop (profile U s + 1))] with t ht hx h1 h2
    have hp : 0 < t := ht
    obtain ⟨hd,hg⟩ := spec hp hu.le hx
    apply lt_trans (max_lt_iff.mp hs).1
    apply (increasing hp hu.le).lt_iff_lt (abs_lt.mp hr) (abs_lt.mp hd) |>.mp
    rw [hg]
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < t ^ 2)).mp (lt_trans h1 h2)
  intro u h
  filter_upwards [self_mem_nhdsWithin,hf] with t ht hx
  exact (abs_lt.mp (spec ht hu.le hx).1).2.trans h

def zFit (t U x : ℝ) := root t U (ratio t U x)

lemma z_edge (hu : 0 < U) (hx : |x| < 1) (hf : Tendsto f (𝓝[>] 0) (𝓝 x))
    (hh : Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) atTop) :
    Tendsto (fun t => zFit t U (f t)) (𝓝[>] 0) (𝓝 x) := by
  have ha := hf.abs.eventually (Iio_mem_nhds hx)
  have hr := ratio_edge hu ha hh
  have he := hf.div hr one_ne_zero
  rw [div_one] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ha,hr.eventually (Ioi_mem_nhds zero_lt_one)]
    with t ht hy hp
  have h := (spec ht hu.le hy).2
  rw [charge] at h
  rw [Pi.div_apply,div_eq_iff (ne_of_gt hp),zFit,mul_comm]
  exact h.symm

lemma eliminate (ht : 0 < t) (hu : 0 < U) (hr : |r| < 1) :
    gap t U r * (1 - root t U r) = U * (1 - root t U r * r ^ 2) := by
  have hd := den_pos ht hu.le hr
  rw [root]
  field_simp
  unfold den
  ring

theorem edge (hu : 0 < U) (hx : |x| < 1) (hf : Tendsto f (𝓝[>] 0) (𝓝 x))
    (hh : Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) atTop) :
    Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 (-U)) := by
  have ha := hf.abs.eventually (Iio_mem_nhds hx)
  have hr := ratio_edge hu ha hh
  have hz := z_edge hu hx hf hh
  have hn := (sub_pos.mpr (abs_lt.mp hx).2).ne'
  have hg := ((((hz.mul (hr.pow 2)).const_sub 1).const_mul U).div (hz.const_sub 1) hn)
  rw [one_pow,mul_one,mul_div_cancel_right₀ _ hn] at hg
  have he := (hr.neg.mul (hg.const_add U)).div_const 2
  rw [show -(1 : ℝ) * (U + U) / 2 = -U by ring] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ha,(hz.const_sub 1).eventually_ne hn] with t ht hy h
  have heq := (div_eq_iff h).mpr (eliminate ht hu (spec ht hu.le hy).1).symm
  rw [Pi.div_apply]
  simp only [zFit] at heq ⊢
  rw [heq]
  rfl

lemma reflected (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    fit t U (-x) = -fit t U x := by
  obtain ⟨hr,he⟩ := spec ht hu hx
  obtain ⟨hs,hf⟩ := spec ht hu (show |-x| < 1 by rwa [abs_neg])
  have hg : ratio t U (-x) = -ratio t U x := by
    refine (increasing ht hu).injOn (abs_lt.mp hs) (abs_lt.mp (by rwa [abs_neg])) ?_
    rw [(reflect _ _ _).1,he,hf]
  rw [fit,hg,(reflect _ _ _).2]
  rfl

theorem both_edges (hu : 0 < U) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hh : Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) atTop) :
    Tendsto (fun t => fit t U (f t)) (𝓝[>] 0) (𝓝 (-U)) ∧
    Tendsto (fun t => fit t U (-f t)) (𝓝[>] 0) (𝓝 U) := by
  have he := edge hu (by norm_num : |(0 : ℝ)| < 1) hf hh
  refine ⟨he,?_⟩
  have hl := he.neg
  rw [neg_neg] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin,interior hf] with t ht hy
  exact (reflected ht hu.le hy).symm

end

end DFT.Lattice.Bridge.DimerLimit
