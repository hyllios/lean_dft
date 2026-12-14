/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Moment

/-!
# Necessary inverse temperature for a fixed free XXZ moment

## Main results

* A logarithmic obstruction to reaching a quarter of a spin per site.
-/
namespace QM.ManyBody.XXZ
open QM.ManyBody.MerminWagner Filter
open scoped Topology
noncomputable section

/-- Mean moment with the volume lower limit taken before removing the field. -/
def freeSpontaneous (β Δ : ℝ) :=
  liminf (fun h => liminf (fun N => freeMoment N β Δ h) atTop) (𝓝[>] 0)

private lemma abs_lower_limit {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ} {m : ℝ}
    (hu : ∀ᶠ i in l, |f i| ≤ m) : |liminf f l| ≤ m := by
  have hl := hu.mono fun _ hi => (abs_le.mp hi).1
  have hh := hu.mono fun _ hi => (abs_le.mp hi).2
  have hi := isBoundedUnder_of_eventually_le hh
  have lo := isBoundedUnder_of_eventually_ge hl
  exact abs_le.mpr ⟨le_liminf_of_le hi.isCoboundedUnder_ge hl,
    (liminf_le_limsup hi lo).trans (limsup_le_of_le lo.isCoboundedUnder_le hh)⟩

variable {β Δ : ℝ}

theorem free_logarithmic (hb : 0 < β) (hd : 0 < Δ) (hu : 18 * Δ < 1) :
    |freeSpontaneous β Δ| ≤ Real.sqrt ((459 / 8 * β) / (-Real.log (18 * Δ))) := by
  let q := fun h => scale 1 1 (1 / 2) Δ h
  have eq : q 0 = 18 * Δ := by simp [q, scale, strength, abs_of_pos hd]; ring
  have hq : 0 < q 0 := by rw [eq]; positivity
  have hs : q 0 < 1 := eq.trans_lt hu
  let B := fun h => Real.sqrt ((459 / 8 * β) / (-Real.log (q h)))
  have ht : ContinuousAt q 0 := by unfold q scale; fun_prop
  have hc : ContinuousAt B 0 := by
    have hm : -Real.log (q 0) ≠ 0 := neg_ne_zero.mpr (Real.log_neg hq hs).ne
    have hn := hq.ne'
    unfold B
    fun_prop
  rw [← eq]
  apply le_of_forall_gt_imp_ge_of_dense
  intro m hm
  have he : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < q h ∧ q h < 1 ∧ B h < m :=
    (ht.eventually (lt_mem_nhds hq)).and
      ((ht.eventually (gt_mem_nhds hs)).and (hc.eventually (gt_mem_nhds hm)))
  apply abs_lower_limit
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with h hh
  apply abs_lower_limit
  apply Eventually.of_forall
  intro N
  let : Nonempty (Basis N) := ⟨plus N⟩
  apply Half.average_le
  intro x
  have ht := logarithmic (Half.spins N) Δ h (Half.nearby N) hb x hh.1 hh.2.1
  rw [show 3 * (exchangeCost 1 1 (1 / 2) β + 9 * (1 / 2) * (β * (1 / 2 * (1 / 2)))) =
      459 / 8 * β by norm_num [exchangeCost]; ring] at ht
  exact (Real.le_sqrt_of_sq_le ht).trans hh.2.2.le

/-- A quarter-spin moment requires inverse temperature at least logarithmic
in the reciprocal easy-axis anisotropy. -/
theorem quarter_necessary (hb : 0 < β) (hd : 0 < Δ)
    (hm : 1 / 4 ≤ freeSpontaneous β Δ) :
    -Real.log (18 * Δ) / 918 ≤ β := by
  by_cases hu : 18 * Δ < 1
  · have hn := Real.log_neg (by positivity) hu
    have ht := hm.trans ((le_abs_self _).trans (free_logarithmic hb hd hu))
    have hh := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (div_nonneg (by positivity : 0 ≤ 459 / 8 * β) (neg_pos.mpr hn).le)).mp ht
    have := (le_div_iff₀ (neg_pos.mpr hn)).mp hh
    linarith
  · linarith [Real.log_nonneg (le_of_not_gt hu)]

end
end QM.ManyBody.XXZ
