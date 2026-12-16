/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseCubic.Local.Cold
import DFT.Lattice.Bridge.BoseCubic.Inverse

/-!
# A uniform estimate for the ideal cubic inverse

## Main results

* `uniform_cooling` controls both fitted fields for every colder gas
  and every target with depletion above a fixed positive floor.
-/

noncomputable section

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Local

open Filter Topology Real Set

variable {β ρ U : ℝ}

open QM.ManyBody.BoseMode

variable {b d δ z : ℝ}

private lemma colder (hb : 0 < b) (ht : b ≤ β) (n : ℕ) {e : ℝ} (he : 0 < e) :
    density β n e ≤ density b n e := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hp := add_pos_of_pos_of_nonneg he (energy_nonneg p)
  exact (inv_le_inv₀ (depletion_den_pos (hb.trans_le ht) hp)
    (depletion_den_pos hb hp)).mpr <|
    sub_le_sub_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hp.le)) _

lemma fit_bound (hb : 0 < b) (ht : b ≤ β) (n : ℕ) (hd : 0 < δ) (hf : δ ≤ d) (hz : |z| ≤ 1) :
    let q := inverse (hb.trans_le ht) n d z
    Represents β n d z q ∧ ‖q.2‖ ≤ q.1 ∧ q.1 ≤ gap (box hb n).toProfile δ 0 := by
  have hp := hb.trans_le ht
  have hh := hd.trans_le hf
  have hr := (uniform_inverse hp n hh z _).mpr rfl
  obtain ⟨hg, he⟩ := finite_equation (box hb n) hd le_rfl
  simp only [total, zero_div, zero_pow (by decide : 2 ≠ 0), zero_add] at he
  refine ⟨hr, ?_, ?_⟩
  · dsimp only [inverse]
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs z,
      Real.norm_of_nonneg (show 0 ≤ gap (box hp n).toProfile d 0 from hr.1.le)]
    exact mul_le_of_le_one_right hr.1.le hz
  · by_contra! hn
    have hu := (box hb n).strict (mem_Ioi.mpr hg) (mem_Ioi.mpr hr.1) hn
    exact (hf.trans (hr.2.1.symm.le.trans (colder hb ht n hr.1))).not_gt (hu.trans_eq he)

theorem uniform_cooling (hd : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ β ≥ b, ∀ d ≥ δ, ∀ z : ℝ, |z| ≤ 1 →
        ∃! q, Represents β n d z q ∧ q.1 < ε ∧ ‖q.2‖ < ε := by
  obtain ⟨b, hb, hh⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (critical_cooling.eventually (gt_mem_nhds hd))).exists
  have hl := zero_gap_limit hb hd
  rw [edge_zero (le_of_lt (show cloud b 0 < δ from hh))] at hl
  refine ⟨b, hb, fun ε he ↦ ?_⟩
  filter_upwards [hl.eventually (gt_mem_nhds he)] with n hn
  intro β ht d hf z hz
  obtain ⟨hr, hs, hg⟩ := fit_bound hb ht n hd hf hz
  exact ⟨_, ⟨hr, hg.trans_lt hn, hs.trans_lt (hg.trans_lt hn)⟩, fun q hq ↦
    (uniform_inverse (hb.trans_le ht) n (hd.trans_le hf) z q).mp hq.1⟩

end DFT.Lattice.Bridge.BoseCloud.Cubic.Local
