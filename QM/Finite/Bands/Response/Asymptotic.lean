/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.DimerBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Competing small contributions to the insulating response

Normalize the thermal and interband terms separately.
Their relative errors go to zero independently of the ratio
between the two scales.

## Main results

* `relative` gives the joint asymptotic response including q equal to zero.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

namespace Insulator
open Filter Topology

variable {α : Type*} {l : Filter α} {B Q : α → ℝ}

def leading (β q : ℝ) := β*exp (-β) + q^2/8

def carrier (β q : ℝ) := cos (q/2)^2/(1+exp (-β))^2

def interband (β q : ℝ) := (1-2*fermi β 1)*sinc (q/2)^2

lemma decompose (β q : ℝ) :
    response β q = β*exp (-β)*carrier β q + q^2/8*interband β q := by
  have he : sin (q/2) = q/2*sinc (q/2) := by
    by_cases hz : q/2 = 0
    · simp [hz]
    rw [sinc_of_ne_zero hz,mul_div_cancel₀ _ hz]
  rw [response,carrier,interband,slope,mul_one,he,exp_neg]
  field_simp
  ring

lemma coefficients (hb : Tendsto B l atTop) (hq : Tendsto Q l (𝓝 0)) :
    Tendsto (fun k => carrier (B k) (Q k)) l (𝓝 1) ∧
    Tendsto (fun k => interband (B k) (Q k)) l (𝓝 1) := by
  have hx := hq.div_const 2
  rw [zero_div] at hx
  have ht := continuous_cos.continuousAt.tendsto.comp hx
  have hs := continuous_sinc.continuousAt.tendsto.comp hx
  have he := tendsto_exp_neg_atTop_nhds_zero.comp hb
  have hf : Tendsto (fun k => fermi (B k) 1) l (𝓝 0) := by
    have hh := (he.div ((tendsto_const_nhds (x := (1 : ℝ))).add he) (by norm_num))
    rw [zero_div] at hh
    refine hh.congr fun k => ?_
    change exp (-B k)/(1+exp (-B k)) = _
    rw [fermi,mul_one,exp_neg]
    field_simp
    ring
  constructor
  · have hh := (ht.pow 2).div (((tendsto_const_nhds (x := (1 : ℝ))).add he).pow 2)
      (by norm_num)
    simpa [carrier,Function.comp_def,Pi.div_def] using hh
  · have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hf.const_mul 2)).mul (hs.pow 2)
    simpa [interband,Function.comp_def] using hh

lemma mix {a b u v : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    min u v ≤ (a*u+b*v)/(a+b) ∧ (a*u+b*v)/(a+b) ≤ max u v := by
  have hp := add_pos_of_pos_of_nonneg ha hb
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (min_le_left u v) ha.le,
      mul_le_mul_of_nonneg_left (min_le_right u v) hb]
  · linarith [mul_le_mul_of_nonneg_left (le_max_left u v) ha.le,
      mul_le_mul_of_nonneg_left (le_max_right u v) hb]

theorem relative (hb : Tendsto B l atTop) (hq : Tendsto Q l (𝓝 0)) :
    Tendsto (fun k => response (B k) (Q k) / leading (B k) (Q k)) l (𝓝 1) := by
  obtain ⟨hl,hr⟩ := coefficients hb hq
  have h := hl.min hr
  have h' := hl.max hr
  rw [min_self] at h
  rw [max_self] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h h' ?_ ?_ <;>
    filter_upwards [hb.eventually (eventually_gt_atTop 0)] with k hk <;>
    rw [decompose,leading]
  · exact (mix (by positivity) (by positivity)).1
  · exact (mix (by positivity) (by positivity)).2

end Insulator

end

end QM.Finite.Bands.Response
