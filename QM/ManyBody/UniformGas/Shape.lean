/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Complement

/-! # The shape-independent canonical thermodynamic limit -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

variable {A B : Set X} {c : ℝ} {m : ℕ}

private lemma lower_shape (ha : MeasurableSet A) {v : X} {r : ℝ} (hr : 0 < r)
    (hi : A ⊆ cell v r) (hc : 0 < c)
    (h : Profile (flat c A)) (g : Profile (flat c (cell v r \ A)))
    {a : ℝ} (ha' : a < bulk * (volume.real A * c ^ (4 / 3 : ℝ))) :
    ∀ᶠ n : ℕ in atTop, a < search (dense (flat c A) n) / (n : ℝ) ^ (4 / 3 : ℝ) := by
  have he : bulk * (∫ x, flat c (cell v r \ A) x ^ (4 / 3 : ℝ)) <
      bulk * (r ^ 3 * c ^ (4 / 3 : ℝ)) - a := by
    rw [flat_integral ((cell_measurable _ _).diff ha), measureReal_sdiff hi ha
      (by rw [cell_volume v hr.le]; exact ENNReal.ofReal_ne_top),
      show volume.real (cell v r) = r ^ 3 by
        rw [Measure.real, cell_volume v hr.le, ENNReal.toReal_ofReal (by positivity)]]
    linarith
  obtain ⟨b, hb, hu⟩ := exists_between he
  have ht := (((outer_limit hr hc).pow 3).mul_const (c ^ (4 / 3 : ℝ))).const_mul bulk
  filter_upwards [eventually_gt_atTop 0, high_density g hb,
    ht.eventually (lt_mem_nhds (lt_sub_iff_add_lt.mp hu))] with n hn h₁ h₂
  have hh := enclosure_bound ha hr hi hc hn h g
  linarith

/-- All integer multiples, including non-cubes. The region may be disconnected. -/
theorem shape (ha : MeasurableSet A) (hb : Bornology.IsBounded A)
    (hn : volume (frontier A) = 0) (hc : 0 < c) (hm : volume.real A * c = m) :
    Tendsto (fun n : ℕ ↦ search (dense (flat c A) n) / (n : ℝ) ^ (4 / 3 : ℝ))
      atTop (𝓝 (bulk * (volume.real A * c ^ (4 / 3 : ℝ)))) ∧
    Tendsto (fun n : ℕ ↦ search (measure (slow (flat c A) n)) / n)
      atTop (𝓝 (bulk * (volume.real A * c ^ (4 / 3 : ℝ)))) := by
  have h := flat_profile ha hb.measure_lt_top.ne (interior_full hn) hc.le hm
  suffices ht : Tendsto (fun n : ℕ ↦ search (dense (flat c A) n) / (n : ℝ) ^ (4 / 3 : ℝ))
      atTop (𝓝 (bulk * (volume.real A * c ^ (4 / 3 : ℝ)))) from
    ⟨ht, ht.congr' ((eventually_gt_atTop 0).mono fun _ he ↦ (slow_energy h he).symm)⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha'
    let s := c ^ (1 / 3 : ℝ)
    have hs : 0 < s := by unfold s; positivity
    obtain ⟨v, k, hk, hi⟩ := enclose hb hs
    have hh : s ^ 3 = c := third hc.le
    have g := complement_profile ha hn hs (m := m) (by rwa [hh]) hi
    rw [hh] at g
    exact lower_shape ha (by positivity) hi hc h g ha'
  · intro b hu
    exact high_density h (by rwa [flat_integral ha])

end QM.ManyBody.UniformGas
end
