/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Inverse

/-!
# Inverting uniform data from a sequence of growing lattices

## Main results

* `target_limit` treats positive limiting depletion on either side of saturation.
* `vanishing_depletion` shows that vanishing depletion requires a diverging gap.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic

open QM.ManyBody.BoseMode Filter Topology Set Real
noncomputable section

variable {β d : ℝ} {D : ℕ → ℝ} {Z : ℕ → ℂ} {z : ℂ}
  (hb : 0 < β) (hp : ∀ n, 0 < D n)

include hb hp

private lemma below {x : ℝ} (hx : 0 < x) (ht : Tendsto D atTop (𝓝 d)) (h : d < cloud β x) :
    ∀ᶠ n in atTop, x < gap (box hb n).toProfile (D n) 0 := by
  filter_upwards [ht.eventually_lt (thermodynamic_limit hb hx) h] with n hn
  obtain ⟨hg, he⟩ := finite_equation (box hb n) (hp n) le_rfl
  simp only [total, zero_div, zero_pow (by decide : 2 ≠ 0), zero_add] at he
  exact ((box hb n).strict.lt_iff_gt hg hx).mp (he.trans_lt hn)

lemma varying_gap (hd : 0 < d) (ht : Tendsto D atTop (𝓝 d)) :
    Tendsto (fun n ↦ gap (box hb n).toProfile (D n) 0) atTop (𝓝 (edge β d)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : 0 < x
    · have hl : d < cloud β 0 := lt_of_not_ge fun hu ↦ h.not_ge (hx.le.trans_eq (edge_zero hu))
      obtain ⟨he, heq⟩ := edge_spec hb hd hl
      exact below hb hp h ht (heq.symm.trans_lt
        (strict hb (mem_Ici.mpr h.le) (mem_Ici.mpr he.le) hx))
    exact Eventually.of_forall fun n ↦ (le_of_not_gt h).trans_lt
      (finite_equation (box hb n) (hp n) le_rfl).1
  intro x hx
  have hh : 0 < x ∧ cloud β x < d := by
    rcases lt_or_ge d (cloud β 0) with hl | hl
    · obtain ⟨he, heq⟩ := edge_spec hb hd hl
      exact ⟨he.trans hx, (strict hb (mem_Ici.mpr he.le)
        (mem_Ici.mpr (he.trans hx).le) hx).trans_eq heq⟩
    rw [edge_zero hl] at hx
    exact ⟨hx, (strict hb (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx).trans_le hl⟩
  filter_upwards [(thermodynamic_limit hb hh.1).eventually_lt ht hh.2] with n hn
  obtain ⟨hg, he⟩ := finite_equation (box hb n) (hp n) le_rfl
  simp only [total, zero_div, zero_pow (by decide : 2 ≠ 0), zero_add] at he
  exact ((box hb n).strict.lt_iff_gt hh.1 hg).mp (hn.trans_eq he.symm)

/-- Neither the rate nor the side of approach to the critical density is prescribed. -/
theorem target_limit (hd : 0 < d) (ht : Tendsto D atTop (𝓝 d)) (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n ↦ inverse hb n (D n) (Z n)) atTop (𝓝 (edge β d, (edge β d : ℂ) * z)) ∧
    Tendsto (fun n ↦ onsite (inverse hb n (D n) (Z n))) atTop (𝓝 (6 + edge β d)) := by
  have hg := varying_gap hb hp hd ht
  exact ⟨hg.prodMk_nhds ((Complex.continuous_ofReal.continuousAt.tendsto.comp hg).mul hz),
    tendsto_const_nhds.add hg⟩

omit hp in
lemma source_ne_zero (hd : 0 < d) (hl : d < cloud β 0) (hz : z ≠ 0) :
    (edge β d : ℂ) * z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (edge_spec hb hd hl).1.ne') hz

theorem vanishing_depletion (ht : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun n ↦ gap (box hb n).toProfile (D n) 0) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  have hh : 0 < max x 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc : 0 < cloud β (max x 1) :=
    (summable hb hh.le).tsum_pos (fun _ ↦ (term_pos _ _ _).le) 0 (term_pos _ _ _)
  exact (below hb hp hh ht hc).mono fun _ h ↦ (le_max_left _ _).trans h.le

end
end DFT.Lattice.Bridge.BoseCloud.Cubic
