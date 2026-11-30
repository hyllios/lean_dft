/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Coordinate derivatives of square-summable sequences

A continuous square-summable derivative determines a strong derivative up to the endpoints of a closed interval.
-/

open Set MeasureTheory

/-- For a continuous square-summable source, the coordinate equations on the closed
time interval imply the strong Hilbert-space derivative, also at its endpoints. -/
theorem lp.hasDerivWithinAt_of_apply {ι : Type*} {T : ℝ}
    {ψ F : ℝ → lp (fun _ : ι => ℂ) 2} (hF : ContinuousOn F (Icc 0 T))
    (hd : ∀ p t, t ∈ Icc 0 T → HasDerivWithinAt (fun u => ψ u p) (F t p) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt ψ (F t) (Icc 0 T) t := by
  let g := IccExtend (ht.1.trans ht.2) ((Icc 0 T).domRestrict F)
  have hc : Continuous g := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hF)
  have hg u (hu : u ∈ Icc 0 T) : g u = F u := IccExtend_of_mem _ _ hu
  have sol u (hu : u ∈ Icc 0 T) : ψ u = ψ 0 + ∫ s in (0 : ℝ)..u, g s := by
    apply lp.ext
    funext p
    let ev := lp.evalCLM ℂ (fun _ : ι => ℂ) 2 p
    have sub : Icc (0 : ℝ) u ⊆ Icc 0 T := Icc_subset_Icc le_rfl hu.2
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
      (show ContinuousOn (fun s => ψ s p) (Icc 0 u) from
        fun s hs => ((hd p s (sub hs)).continuousWithinAt).mono sub)
      (fun s hs => (hd p s (sub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le hu.2)))
      (((ev.continuous.comp_continuousOn hF).mono sub).intervalIntegrable_of_Icc hu.1)
    change ψ u p = ψ 0 p + ev (∫ s in (0 : ℝ)..u, g s)
    rw [← ev.intervalIntegral_comp_comm (hc.intervalIntegrable 0 u)]
    apply eq_add_of_sub_eq'
    refine H.symm.trans (intervalIntegral.integral_congr fun s hs => ?_)
    rw [uIcc_of_le hu.1] at hs
    rw [hg s (sub hs)]
    rfl
  have d := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
    (s := Icc 0 T)
  rw [hg t ht] at d
  exact (d.const_add (ψ 0)).congr sol (sol t ht)
