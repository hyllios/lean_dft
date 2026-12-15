/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Bose.Packet

/-!
# Spontaneous order in a repulsive macroscopic Bose mode

## Main results

* `solution` gives the unique positive-field branch above the spontaneous amplitude.
* `bulk` gives the Gibbs density and amplitude in the thermodynamic limit.
* `order_of_limits` compares removal of the source before and after that limit.
-/

namespace QM.ManyBody.Bose.Repulsive
open Filter Topology Set
noncomputable section

variable {μ h β x : ℝ}

def radius (μ : ℝ) := Real.sqrt (μ / 2)

lemma radius_pos (hp : 0 < μ) : 0 < radius μ := by unfold radius; positivity

lemma radius_sq (hp : 0 < μ) : radius μ ^ 2 = μ / 2 :=
  Real.sq_sqrt (by positivity)

lemma above (hp : 0 < μ) (hx : radius μ < x) : 0 < 2 * x ^ 2 - μ := by
  nlinarith [radius_pos hp, radius_sq hp]

private lemma mono (hp : 0 < μ) :
    StrictMonoOn (fun x => x * (2 * x ^ 2 - μ)) (Ioi (radius μ)) := by
  intro x hx y hy he
  have hx' := (radius_pos hp).trans hx
  exact mul_lt_mul_of_pos_of_nonneg' he (by nlinarith : 2 * x ^ 2 - μ ≤ 2 * y ^ 2 - μ)
    (above hp hx) (hx'.trans he).le

theorem solution (hp : 0 < μ) (hh : 0 < h) :
    ∃! x : ℝ, radius μ < x ∧ x * (2 * x ^ 2 - μ) = h := by
  let y := radius μ + h + 1
  have hr := radius_pos hp
  have hy : radius μ ≤ y := by unfold y; linarith
  have hz : h ≤ y * (2 * y ^ 2 - μ) := by
    have hu : 1 ≤ 2 * y ^ 2 - μ := by unfold y; nlinarith [radius_sq hp]
    exact (show h ≤ y by unfold y; linarith).trans (le_mul_of_one_le_right (hr.le.trans hy) hu)
  obtain ⟨z, hz', he⟩ := intermediate_value_Ioc hy
    (show ContinuousOn (fun x => x * (2 * x ^ 2 - μ)) (Icc (radius μ) y) by fun_prop)
    (show h ∈ Ioc (radius μ * (2 * radius μ ^ 2 - μ)) (y * (2 * y ^ 2 - μ)) from
      ⟨by rw [radius_sq hp]; linarith, hz⟩)
  refine ⟨z, ⟨hz'.1, he⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  exact (mono hp).injOn hw hz'.1 (hw'.trans he.symm)

def branch (μ h : ℝ) : ℝ :=
  if e : 0 < μ ∧ 0 < h then (solution e.1 e.2).exists.choose else radius μ

lemma branch_spec (hp : 0 < μ) (hh : 0 < h) :
    radius μ < branch μ h ∧ branch μ h * (2 * branch μ h ^ 2 - μ) = h := by
  rw [branch, dite_eq_left ⟨hp, hh⟩]
  exact (solution hp hh).exists.choose_spec

theorem branch_limit (hp : 0 < μ) :
    Tendsto (branch μ) (𝓝[>] 0) (𝓝 (radius μ)) := by
  have he : Tendsto (fun h => radius μ + h / μ) (𝓝[>] (0 : ℝ)) (𝓝 (radius μ)) := by
    simpa using (tendsto_const_nhds (x := radius μ)).add
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ)))).div_const μ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (branch_spec hp hh).1.le
  filter_upwards [self_mem_nhdsWithin] with h hh
  obtain ⟨hx, hx'⟩ := branch_spec hp hh
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  have hr := radius_pos hp
  have hl : μ ≤ 2 * branch μ h * (branch μ h + radius μ) := by
    nlinarith [radius_sq hp]
  have hf : h = (branch μ h - radius μ) * (2 * branch μ h * (branch μ h + radius μ)) := by
    linear_combination -hx' + 2 * branch μ h * radius_sq hp
  exact (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx.le)).trans_eq hf.symm

private lemma from_square {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto (fun n => (u n - a) ^ 2) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hu.sqrt

theorem bulk (hb : 0 < β) (hp : 0 < μ) (hh : 0 < h) :
    Tendsto (fun k => amplitude k β μ h) atTop (𝓝 (branch μ h)) ∧
    Tendsto (fun k => density k β μ h) atTop (𝓝 (branch μ h ^ 2)) := by
  let x := branch μ h
  obtain ⟨hl, he⟩ := branch_spec hp hh
  have hd := above hp hl
  have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht := ((tendsto_const_nhds (x := 2 * x ^ 2 + 2 * h * x + 8 / β)).add hi).mul hi
  rw [mul_zero] at ht
  have hu := upper hb hp.le hh.le x
  constructor
  · apply from_square
    have hc := ht.div_const (2 * x ^ 2 - μ)
    rw [zero_div] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hu] with k hk
    rw [le_div_iff₀ hd, mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans ((lower k β μ h x he hd.le).trans hk)
  apply from_square
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => sq_nonneg _) ?_
  filter_upwards [hu] with k hk
  exact (le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))).trans
    ((lower k β μ h x he hd.le).trans hk)

/-- Removing the real source first yields zero, while removing it after
the volume limit yields a strictly positive quadrature. -/
theorem order_of_limits (hb : 0 < β) (hp : 0 < μ) :
    (∀ k, Tendsto (amplitude k β μ) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ h : ℝ, 0 < h → Tendsto (fun k => amplitude k β μ h) atTop (𝓝 (branch μ h))) ∧
    Tendsto (branch μ) (𝓝[>] 0) (𝓝 (radius μ)) ∧ 0 < radius μ :=
  ⟨fun k => source_first k β μ, fun _ hh => (bulk hb hp hh).1, branch_limit hp, radius_pos hp⟩

end
end QM.ManyBody.Bose.Repulsive
