/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Miguel A. L. Marques
-/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Attainment of a dual variational problem

## Main results

* `exists_max_dual_iInf` uses bounded-cost competitors on a neighborhood of zero
  to obtain a maximizer of the lower envelope of affine functions on the dual.
-/

public section

open Set Filter Topology

namespace ForMathlib

theorem exists_max_dual_iInf {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nonempty ι]
    (cost : ι → ℝ) (d : ι → X)
    (hb : ∀ v : StrongDual ℝ X, BddBelow (range fun i => cost i + v (d i)))
    {r M : ℝ} (hr : 0 < r) (hlocal : ∀ x : X, ‖x‖ ≤ r → ∃ i, d i = x ∧ cost i ≤ M) :
    ∃ v : StrongDual ℝ X, ∀ w : StrongDual ℝ X,
      (⨅ i, cost i + w (d i)) ≤ ⨅ i, cost i + v (d i) := by
  let G (v : WeakDual ℝ X) := ⨅ i, cost i + v (d i)
  have lower (v : WeakDual ℝ X) (i : ι) : G v ≤ cost i + v (d i) :=
    ciInf_le (hb v.toStrongDual) i
  have usc : UpperSemicontinuous G := by
    intro v b hv
    obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt hv
    have hc : Continuous (fun w : WeakDual ℝ X => cost i + w (d i)) :=
      continuous_const.add (WeakDual.eval_continuous _)
    exact (hc.continuousAt.eventually_lt continuousAt_const hi).mono fun w hw =>
      (lower w i).trans_lt hw
  have local_le (v : WeakDual ℝ X) (x : X) (hx : ‖x‖ ≤ r) : G v ≤ M + v x := by
    obtain ⟨i, hi, hM⟩ := hlocal x hx
    simpa only [hi] using (lower v i).trans (add_le_add_left hM (v (d i)))
  have hM : 0 ≤ M - G 0 := by
    have := local_le 0 0 (by simpa using hr.le)
    exact sub_nonneg.mpr (by simpa using this)
  let R := (M - G 0) / r
  have hR : 0 ≤ R := div_nonneg hM hr.le
  have bounded (v : WeakDual ℝ X) (hv : G 0 ≤ G v) : ‖v.toStrongDual‖ ≤ R := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hR
    intro x hx
    have hpos := local_le v (r • x) (by simp [norm_smul, hx, abs_of_pos hr])
    have hneg := local_le v (-(r • x)) (by simp [norm_smul, hx, abs_of_pos hr])
    simp only [map_neg, map_smul, smul_eq_mul] at hpos hneg
    change |v x| ≤ (M - G 0) / r
    rw [le_div_iff₀ hr, mul_comm, ← abs_of_pos hr, ← abs_mul, abs_le]
    constructor <;> linarith
  let K := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) R
  have hzero : (0 : WeakDual ℝ X) ∈ K := by simpa [K] using hR
  obtain ⟨v, _, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨0, hzero⟩
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) R) (usc.upperSemicontinuousOn K)
  refine ⟨v.toStrongDual, fun w => ?_⟩
  change G w.toWeakDual ≤ G v
  by_cases hw : G 0 ≤ G w.toWeakDual
  · apply hmax
    simpa only [K, mem_preimage, Metric.mem_closedBall, dist_zero_right] using bounded _ hw
  · exact (le_of_not_ge hw).trans (hmax hzero)

/-- A lower bound on a ball in the kernel of the mass functional controls the norm
of a dual potential once its value on a transverse vector is fixed to zero. -/
theorem dual_norm_le_of_lower_on_ker {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (mass : StrongDual ℝ X) {v : StrongDual ℝ X} {ρ1 : X} {m r A : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hρ1 : mass ρ1 = m) (hv1 : v ρ1 = 0) (hA : ∀ h : X, mass h = 0 → ‖h‖ ≤ r → -A ≤ v h) :
    ‖v‖ ≤ A / r * (1 + ‖mass‖ * ‖ρ1‖ / m) := by
  have hA0 : 0 ≤ A := by simpa using hA 0 (map_zero _) (by rw [norm_zero]; exact hr.le)
  have hX0 : ∀ h : X, mass h = 0 → |v h| ≤ A / r * ‖h‖ := by
    intro h hh
    rcases eq_or_ne h 0 with rfl | hne
    · simp
    · have hnp : 0 < ‖h‖ := norm_pos_iff.2 hne
      set h1 := (r / ‖h‖) • h
      have hh1 : mass h1 = 0 := by simp [h1, hh]
      have hn1 : ‖h1‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hnp.ne']
      have e1 := hA h1 hh1 hn1
      have e2 := hA (-h1) (by simp [hh1]) (by rw [norm_neg]; exact hn1)
      have hv1 : v h1 = r / ‖h‖ * v h := by simp [h1]
      rw [map_neg, hv1] at e2
      rw [hv1] at e1
      have hb : |r / ‖h‖ * v h| ≤ A := by rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_pos (by positivity : 0 < r / ‖h‖)] at hb
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      calc |v h| * r = r / ‖h‖ * |v h| * ‖h‖ := by field_simp
        _ ≤ A * ‖h‖ := mul_le_mul_of_nonneg_right hb hnp.le
  set κ := 1 + ‖mass‖ * ‖ρ1‖ / m
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  set h0 := e - (mass e / m) • ρ1
  have hh0 : mass h0 = 0 := by
    simp only [h0, map_sub, map_smul, smul_eq_mul, hρ1]; field_simp; ring
  have hve : v e = v h0 := by
    simp only [h0, map_sub, map_smul, smul_eq_mul, hv1, mul_zero, sub_zero]
  have hn0 : ‖h0‖ ≤ κ * ‖e‖ := by
    calc ‖h0‖ ≤ ‖e‖ + ‖(mass e / m) • ρ1‖ := norm_sub_le _ _
      _ = ‖e‖ + |mass e| / m * ‖ρ1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hm]
      _ ≤ ‖e‖ + ‖mass‖ * ‖e‖ / m * ‖ρ1‖ := by
          gcongr; rw [← Real.norm_eq_abs]; exact mass.le_opNorm e
      _ = κ * ‖e‖ := by simp only [κ]; ring
  rw [Real.norm_eq_abs, hve]
  calc |v h0| ≤ A / r * ‖h0‖ := hX0 h0 hh0
    _ ≤ A / r * (κ * ‖e‖) := mul_le_mul_of_nonneg_left hn0 (by positivity)
    _ = A / r * κ * ‖e‖ := by ring

end ForMathlib
