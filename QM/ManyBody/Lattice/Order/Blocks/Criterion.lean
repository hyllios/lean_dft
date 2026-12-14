/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Blocks.Deviation
import QM.ManyBody.Lattice.Order.Weak

/-!
# Spontaneous order and zero-field probabilities

## Main results

* A lower bound m on spontaneous magnetization is equivalent to
  subexponential cost in the volume for every measured mean spin
  threshold strictly below m, at zero field and with free boundaries.
-/

namespace QM.ManyBody.XXZ.Blocks
open QM.ManyBody.Ising Finset Filter
open scoped Topology
noncomputable section

variable {β Δ h m r c : ℝ}

private lemma lower (hb : 0 < β) (Δ h : ℝ) :
    -1 / 2 ≤ liminf (fun N => freeMoment N β Δ h) atTop :=
  le_liminf_of_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun N => free_upper N hb Δ h)).isCoboundedUnder_ge
    (Eventually.of_forall fun N => field_lower N hb Δ h)

private lemma upper (hb : 0 < β) (Δ h : ℝ) :
    liminf (fun N => freeMoment N β Δ h) atTop ≤ 1 / 2 := by
  have he := Eventually.of_forall (f := atTop) fun N => free_upper N hb Δ h
  have hl := isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (f := atTop) fun N => field_lower N hb Δ h)
  exact (liminf_le_limsup (isBoundedUnder_of_eventually_le he) hl).trans
    (limsup_le_of_le hl.isCoboundedUnder_le he)

private lemma small_field (hb : 0 < β) (hr : r < freeSpontaneous β Δ) (hc : 0 < c) :
    ∃ h : ℝ, 0 < h ∧ β * h < c ∧ ∀ᶠ N in atTop, r < freeMoment N β Δ h := by
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, r < liminf (fun N => freeMoment N β Δ h) atTop :=
    eventually_lt_of_lt_liminf hr (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun h => lower hb Δ h))
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, h < c / β :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hc hb))
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,ht,hu⟩ := (hp.and (hs.and he)).exists
  refine ⟨h,hh,by linarith [(lt_div_iff₀ hb).mp ht], ?_⟩
  exact eventually_lt_of_lt_liminf hu (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall fun N => field_lower N hb Δ h))

private lemma tail_necessary (hb : 0 < β) (hr : r < freeSpontaneous β Δ) (hc : 0 < c) :
    ∀ᶠ N in atTop, Real.exp (-c * (Ising.box N).card) ≤ upperTail N β Δ r := by
  obtain ⟨s,hrs,hs⟩ := exists_between hr
  obtain ⟨h,hh,ht,hu⟩ := small_field hb hs hc
  have hv : Tendsto (fun N => ((Ising.box N).card : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro N
    rw [sites]
    exact_mod_cast (show N ≤ (2 * N + 1) ^ 2 by nlinarith)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hv.const_mul_atTop (sub_pos.mpr ht))).const_mul (1 + |r|)
  rw [mul_zero] at he
  filter_upwards [hu, he.eventually (gt_mem_nhds (sub_pos.mpr hrs))] with N hN hE
  by_contra! hbad
  have hi := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hbad
    (Real.exp_pos (β * h * (Ising.box N).card))) (by positivity : 0 < 1 + |r|)
  rw [← Real.exp_add, show β * h * (Ising.box N).card + -c * (Ising.box N).card =
    -((c - β * h) * (Ising.box N).card) by ring] at hi
  simp only [Function.comp_def] at hE
  linarith only [hE, hi, hN, response_le_tail N hb hh Δ r]

theorem spontaneous_iff (hb : 0 < β) :
    m ≤ freeSpontaneous β Δ ↔
      ∀ r : ℝ, r < m → ∀ c : ℝ, 0 < c →
        ∀ᶠ N in atTop, Real.exp (-c * (Ising.box N).card) ≤ upperTail N β Δ r := by
  refine ⟨fun hm r hr _ hc => tail_necessary hb (hr.trans_le hm) hc, ?_⟩
  intro ht
  apply le_of_forall_lt_imp_le_of_dense
  intro s hs
  obtain ⟨r,hsr,hr⟩ := exists_between hs
  apply le_liminf_of_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun h => upper hb Δ h)).isCoboundedUnder_ge
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  filter_upwards [hp] with h hh
  apply le_liminf_of_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun N => free_upper N hb Δ h)).isCoboundedUnder_ge
  filter_upwards [ht r hr ((r - s) * (β * h)) (mul_pos (sub_pos.mpr hsr) (mul_pos hb hh))]
    with N he
  have hu := response_of_tail hb hh he
  rw [mul_div_cancel_right₀ _ (mul_pos hb hh).ne', sub_sub_cancel] at hu
  exact hu

end
end QM.ManyBody.XXZ.Blocks
