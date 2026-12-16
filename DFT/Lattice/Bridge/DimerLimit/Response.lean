/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Coverage

/-!
# Static response of the half-filled Hubbard dimer

The ratio tends to zero with the field. Its explicit relation
to that field reduces the derivative to a continuous quotient.

## Main results

* `response` computes the interacting derivative at balance.
* `free_response` gives the free derivative.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

def coordinate (t U v : ℝ) :=
  if h : 0 < t ∧ 0 ≤ U then (all_fields h.1 h.2 v).choose else 0

def observe (t U v : ℝ) := charge t U (coordinate t U v)

lemma coordinate_spec (ht : 0 < t) (hu : 0 ≤ U) (v : ℝ) :
    |coordinate t U v| < 1 ∧ potential t U (coordinate t U v) = v := by
  rw [coordinate,dite_eq_left (show 0 < t ∧ 0 ≤ U from ⟨ht,hu⟩)]
  exact (all_fields ht hu v).choose_spec.1

lemma gap_zero (t U : ℝ) : gap t U 0 = cH t U := by simp [gap,cH]

lemma gap_ge (t U : ℝ) (hr : |r| < 1) : cH t U ≤ gap t U r := by
  rw [← gap_zero]
  exact gap_le t U hr (by simp)

lemma coord_bound (ht : 0 < t) (hu : 0 ≤ U) (v : ℝ) :
    |coordinate t U v| ≤ 2 * |v| / (U + cH t U) := by
  obtain ⟨hr,he⟩ := coordinate_spec ht hu v
  have hp := (abs_nonneg U).trans_lt (abs_lt_cH (U := U) ht.ne')
  have hh := gap_ge t U hr
  have hg := hp.trans_le hh
  rw [le_div_iff₀ (by positivity)]
  have ha := congrArg abs he
  rw [potential,abs_div,abs_mul,abs_neg,
    abs_of_pos (show 0 < U + gap t U (coordinate t U v) by positivity),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
  linarith [mul_le_mul_of_nonneg_left hh (abs_nonneg (coordinate t U v))]

lemma coord_zero (ht : 0 < t) (hu : 0 ≤ U) : coordinate t U 0 = 0 := by
  have hh := coord_bound ht hu 0
  simpa using hh

lemma coord_limit (ht : 0 < t) (hu : 0 ≤ U) :
    Tendsto (coordinate t U) (𝓝[≠] 0) (𝓝 0) := by
  have hid : Tendsto (fun v : ℝ => v) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (hid.abs.const_mul 2).div_const (U + cH t U)
  rw [abs_zero,mul_zero,zero_div] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => abs_nonneg _) (coord_bound ht hu)

def chi (t U : ℝ) := 32 * t ^ 2 / (cH t U * (cH t U + U) ^ 2)

theorem response (ht : 0 < t) (hu : 0 ≤ U) :
    HasDerivAt (observe t U) (-chi t U) 0 := by
  have hp := (abs_nonneg U).trans_lt (abs_lt_cH (U := U) ht.ne')
  have hc : ContinuousAt (fun r => -2 * root t U r / (U + gap t U r)) 0 := by
    have hg : ContinuousAt (gap t U) 0 := by unfold gap; fun_prop (disch := norm_num)
    have hd : den t U 0 ≠ 0 := (den_pos ht hu (by norm_num : |(0 : ℝ)| < 1)).ne'
    have hh : U + gap t U 0 ≠ 0 := by rw [gap_zero]; positivity
    unfold den at hd
    unfold root den
    fun_prop (disch := assumption)
  have he := hc.tendsto.comp (coord_limit ht hu)
  have hi : -2 * root t U 0 / (U + gap t U 0) = -chi t U := by
    rw [root,den,gap_zero,chi,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,add_comm U]
    field_simp
    linear_combination -2 * cH_sq (t := t) (U := U)
  rw [hi] at he
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  obtain ⟨hr,hv'⟩ := coordinate_spec ht hu v
  have hg := hp.trans_le (gap_ge t U hr)
  have hn : v ≠ 0 := hv
  simp only [Function.comp_apply,smul_eq_mul,observe,charge,zero_add,coord_zero ht hu,
    zero_mul,sub_zero]
  rw [potential] at hv'
  field_simp
  linear_combination 2 * root t U (coordinate t U v) * hv'

theorem free_response (ht : 0 < t) : chi t 0 = 1 / (2 * t) := by
  have he : cH t 0 = 4 * t := by
    nlinarith [cH_sq (t := t) (U := 0),cH_nonneg (t := t) (U := 0)]
  rw [chi,he]
  field_simp
  ring

end

end DFT.Lattice.Bridge.DimerLimit
