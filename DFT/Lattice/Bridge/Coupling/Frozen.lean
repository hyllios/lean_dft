/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Constraints
import DFT.Lattice.Bridge.Coupling.Instability
import DFT.Lattice.Bridge.Coupling.Matched

/-!
# A variational test for a bond functional

Use the balanced trial coordinate until the prescribed imbalance forces it
up to the edge of the allowed interval. At the edge the minority double
occupation vanishes. This retains a variational bound but can lose convexity.

## Main results

* `frozen_stable` excludes a lower energy at a nonzero imbalance.
* `frozen_limit` gives the strong-coupling limit of the error.
* `frozen_response` recovers the exact quadratic cost at balance.
* `frozen_midpoint` disproves convexity for a repulsive dimer.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.KohnSham DFT.Lattice.HK DFT.Lattice.Spin DFT.Lattice.TDDFT

variable {t U x : ℝ}

def width (t U : ℝ) := 1 - U / cH t U

def frozen (t U x : ℝ) :=
  if |x| < width t U then
    U / 2 * (width t U + x ^ 2 / width t U) - 2 * t * dimerS x (width t U)
  else U * |x| - 2 * t * dimerS x |x|

private lemma width_eq (ht : 0 < t) (hu : 0 ≤ U) : width t U = zFit t U 0 := by
  have he := (pair_coordinates ht hu (by norm_num : |(0 : ℝ)| < 1)).2.2
  rw [center ht hu] at he
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at he
  unfold width zFit
  linarith

private lemma width_mem (ht : 0 < t) (hu : 0 ≤ U) : width t U ∈ Set.Ioc 0 1 := by
  rw [width_eq ht hu]
  simpa using root_physical ht hu (by norm_num : |(0 : ℝ)| < 1)

theorem frozen_bound (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    search t U x ≤ frozen t U x := by
  unfold frozen
  split
  · rename_i h
    obtain ⟨hn,hp,hq⟩ := dimerTrial_spec t U (show width t U ∈ Set.Ioc |x| 1 from
      ⟨h,(width_mem ht hu).2⟩)
    have hh := lieb_le_qf (hubD_isSymm t U) occD hn
    rw [hp,hq] at hh
    exact hh
  exact edge_trial t hu hx

theorem frozen_balance (ht : 0 < t) (hu : 0 ≤ U) :
    frozen t U 0 = search t U 0 := by
  rw [frozen,ite_eq_left (by simpa using (width_mem ht hu).1),
    search_value ht hu (by norm_num),← width_eq ht hu,center ht hu]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,width]
  ring

theorem frozen_stable (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) (hne : x ≠ 0) :
    frozen t U 0 < frozen t U x := by
  rw [frozen_balance ht hu]
  exact (equilibrium ht hu hx hne).trans_le (frozen_bound ht hu hx)

theorem frozen_free (ht : 0 < t) (hx : |x| < 1) :
    frozen t 0 x = search t 0 x := by
  rw [free ht hx]
  simp [frozen,width,hx,dimerS]
  ring_nf
  simp

theorem frozen_atomic (hu : 0 ≤ U) (hx : |x| < 1) :
    frozen 0 U x = search 0 U x := by
  rw [atomic_search hu hx]
  rcases hu.eq_or_lt with he|hp
  · subst U
    simp [frozen]
  have hw : width 0 U = 0 := by simp [width,cH,Real.sqrt_sq hp.le,hp.ne']
  simp [frozen,hw,not_lt.mpr (abs_nonneg x)]

theorem frozen_limit (ht : 0 < t) (hx : |x| < 1) :
    Tendsto (fun U => frozen t U x - search t U x) atTop (𝓝 0) := by
  by_cases he : x = 0
  · subst x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hu
    rw [frozen_balance ht hu,sub_self]
  have hw := root_limit ht (by norm_num : |(0 : ℝ)| < 1)
  rw [abs_zero] at hw
  have hf := (strong ht hx).const_sub (-2*t*√(2*|x| * (1-|x|)))
  rw [sub_self] at hf
  refine hf.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ),hw.eventually (Iio_mem_nhds
    (abs_pos.mpr he))] with U hu hb
  have hn : ¬ |x| < width t U := by rw [width_eq ht hu]; exact not_lt.mpr (le_of_lt hb)
  have hs : dimerS x |x| = √(2*|x| * (1-|x|)) := by
    unfold dimerS
    congr 1
    nlinarith [sq_abs x]
  rw [frozen,ite_eq_right hn,hs]
  ring

private lemma balanced_sqrt (ht : 0 < t) (U : ℝ) :
    dimerS 0 (width t U) = 4*t / cH t U := by
  have hc := (abs_nonneg U).trans_lt (abs_lt_cH (U := U) ht.ne')
  rw [dimerS,Real.sqrt_eq_iff_eq_sq _ (by positivity)]
  · unfold width
    field_simp
    linarith [cH_sq (t := t) (U := U)]
  · unfold width
    field_simp
    nlinarith [cH_sq (t := t) (U := U)]

private lemma quadratic (ht : 0 < t) :
    U / (2 * width t U) + 2*t / (dimerS 0 (width t U) + dimerS 0 (width t U)) =
      1 / (2 * chi t U) := by
  have hc := (abs_nonneg U).trans_lt (abs_lt_cH (U := U) ht.ne')
  have hp := sub_pos.mpr (le_abs_self U |>.trans_lt (abs_lt_cH (U := U) ht.ne'))
  rw [balanced_sqrt ht,width,show 1 - U / cH t U = (cH t U - U) / cH t U by
    rw [sub_div,div_self hc.ne'],chi]
  field_simp
  linear_combination -8 * (cH t U + U) * cH_sq (t := t) (U := U)

theorem frozen_response (ht : 0 < t) (hu : 0 ≤ U) :
    Tendsto (fun x => (frozen t U x - frozen t U 0) / x ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / (2 * chi t U))) := by
  have hb := width_mem ht hu
  have h0 : |(0 : ℝ)| < width t U := by simpa using hb.1
  have hs : 0 < dimerS 0 (width t U) := Real.sqrt_pos.mpr (dimerS_pos ⟨h0,hb.2⟩)
  have hc : ContinuousAt (fun x => U / (2 * width t U) +
      2*t / (dimerS 0 (width t U) + dimerS x (width t U))) 0 := by
    have hd : Continuous (fun x => dimerS x (width t U)) := by unfold dimerS; fun_prop
    exact continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.add hd.continuousAt) (add_pos hs hs).ne')
  rw [← quadratic ht]
  refine (hc.continuousWithinAt (s := {0}ᶜ)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuous_abs.continuousAt.eventually (Iio_mem_nhds h0))] with x hx h
  have hn : x ≠ 0 := hx
  have h1 : |x| < width t U := h
  have hz := hb.1
  have hd : 0 < dimerS 0 (width t U) + dimerS x (width t U) :=
    add_pos_of_pos_of_nonneg hs (Real.sqrt_nonneg _)
  have he : dimerS 0 (width t U) ^ 2 - dimerS x (width t U) ^ 2 = x ^ 2 := by
    rw [dimerS,dimerS,Real.sq_sqrt (dimerS_pos ⟨h0,hb.2⟩).le,
      Real.sq_sqrt (dimerS_pos ⟨h1,hb.2⟩).le]
    ring
  rw [frozen,frozen,ite_eq_left h1,ite_eq_left h0]
  field_simp
  linear_combination -4 * t * width t U * he

theorem frozen_midpoint :
    2 * frozen 1 3 (2/5) > frozen 1 3 (3/10) + frozen 1 3 (1/2) := by
  have hc : cH 1 3 = 5 := by norm_num [cH]
  have hw : width 1 3 = 2/5 := by rw [width,hc]; norm_num
  have hi : √((12:ℝ)/25) < 70/100 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12/25)]
  have hj : 74/100 < √((11:ℝ)/20) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11/20),Real.sqrt_nonneg ((11:ℝ)/20)]
  have hk : 70/100 < √((1:ℝ)/2) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),Real.sqrt_nonneg ((1:ℝ)/2)]
  norm_num [frozen,hw,dimerS] at hi hj hk ⊢
  linarith

end

end DFT.Lattice.Bridge.Coupling
