/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Propagator.Boundary
import DFT.Lattice.Bridge.Ensemble.Gaps

/-!
# A site zero without a zero eigenchannel

The site Green function averages two different eigenchannels.
At the middle of the chemical gap they cancel for every hopping
and interaction. Compare the inner pole separation directly to
charged and neutral ensemble slopes.

## Main results

* `local_zero` characterizes diagonal cancellation throughout the gap.
* `middle` shows that both eigenchannels remain nonzero there.
* `gap_order` orders the spectral, Kohn–Sham and two singlet gaps.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green QM.Green.Dimer
open scoped InnerProductSpace

def site (t U w : ℝ) := (channel t U t w+channel t U (-t) w)/2

theorem diagonal (t U w : ℝ) (i : Fin 4) :
    value t U w i i = (site t U w : ℂ) := by
  have hh := site_blocks i
  rw [value,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,hh.1,hh.2,
    smul_eq_mul,smul_eq_mul,site]
  push_cast
  ring

variable {t U w : ℝ}

theorem local_zero (ht : 0 < t) (hw : Inside t U w) : site t U w = 0 ↔ w = 0 := by
  have hb := negative hw (abs_of_pos ht)
  have ha := negative hw (show |-t| = t by simp [abs_of_pos ht])
  have he : (w-3*t)*denom t U (-t) w + denom t U t w*(w-3*(-t)) =
      2*w*(w^2-5*t^2-(cD t U/2)^2) := by
    unfold denom
    ring
  have hn : w^2-5*t^2-(cD t U/2)^2 < 0 := by
    unfold Inside width at hw
    nlinarith [sq_abs w,abs_nonneg w]
  rw [site,channel,channel,div_add_div _ _ hb.ne ha.ne,he]
  simp [mul_ne_zero hb.ne ha.ne,div_eq_zero_iff,hn.ne]

theorem middle (ht : 0 < t) (hu : 0 < U) :
    Inside t U 0 ∧ site t U 0 = 0 ∧ 0 < channel t U t 0 ∧ channel t U (-t) 0 < 0 := by
  have hw : Inside t U 0 := by
    rw [Inside,abs_zero,width]
    linarith [strong_split ht hu]
  refine ⟨hw,(local_zero ht hw).mpr rfl,(sign hw (abs_of_pos ht)).1.mpr (by linarith),?_⟩
  apply div_neg_of_pos_of_neg (by linarith) (negative hw (by simp [abs_of_pos ht]))

open Ensemble.Dimer

theorem gap_order (ht : 0 < t) (hu : 0 < U) (η p q : ℝ) :
    let separation := (U+cD t U)/2-t-((U-cD t U)/2+t)
    separation = deriv (centred t U) η ∧
    2*t < separation ∧ separation < deriv (fun s => neutral t U s q) p ∧
    deriv (fun s => neutral t U s q) p < deriv (neutral t U p) q ∧
    deriv (neutral t U p) q = cD t U := by
  obtain ⟨ha,hb,hc⟩ := gap_slopes t U p q η
  dsimp only
  rw [ha.deriv,hb.deriv,hc.deriv,show HubbardDimer.cH t U = cD t U from rfl]
  have hs := strong_split ht hu
  have he := cD_sq (t := t) (U := U)
  have hh : cD t U < U+4*t := by nlinarith
  have hg : U < cD t U := by nlinarith
  refine ⟨by ring,by linarith,by linarith,by linarith,rfl⟩

end

end DFT.Lattice.Bridge.Propagator
