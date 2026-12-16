/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Positive
import Mathlib.Analysis.PSeries

/-!
# Bose pressure from the one-particle heat trace

## Main results

* `pressure_sum` gives the convergent expansion at a stable potential.
* `stable_of_sum` detects the boundary by harmonic divergence.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open Set Real Filter Topology ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState Thermal QM.ManyBody.BoseMode

variable {v w : RingDual} {s : RingSpectrum free v} {u : RingSpectrum free w} {β : ℝ}

/-- Inverse temperature at the (n+1)-st term of the expansion. -/
def time (β : ℝ) (n : ℕ) := (n + 1 : ℝ) * β

lemma time_pos (hb : 0 < β) (n : ℕ) : 0 < time β n := by unfold time; positivity

/-- Two-channel pressure, including the factor 1/β. -/
def pressure (s : RingSpectrum free v) (β : ℝ) :=
  ∑' n, s.partition (time β n) / time β n

lemma heat_factor (β x : ℝ) (n : ℕ) :
    exp (-time β n * x) = exp (-β * x) ^ n * exp (-β * x) := by
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  unfold time
  ring

lemma gap_exists (he : ∀ i, 0 < s.E i) : ∃ a > 0, ∀ i, a ≤ s.E i := by
  classical
  have hf := (s.heat_sum one_pos).tendsto_cofinite_zero.eventually_lt_const (exp_pos (-1))
  let S := {i | ¬ exp (-1 * s.E i) < exp (-1)}
  have hs : S.Finite := hf
  let f := insert 1 (hs.toFinset.image s.E)
  obtain ⟨a, ha, low⟩ := Finset.exists_min_image f id ⟨1, Finset.mem_insert_self ..⟩
  have one : a ≤ 1 := low 1 (Finset.mem_insert_self ..)
  refine ⟨a, ?_, fun i ↦ ?_⟩
  · rcases Finset.mem_insert.mp ha with rfl | h
    · norm_num
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact he i
  · by_cases hi : i ∈ S
    · exact low _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hs.mem_toFinset.mpr hi)))
    · simp [S] at hi
      linarith

lemma heat_decay (hb : 0 < β) {a : ℝ} (low : ∀ i, a ≤ s.E i) (n : ℕ) :
    s.partition (time β n) ≤ exp (-β * a) ^ n * s.partition β := by
  refine hasSum_le ?_ (s.heat_sum (time_pos hb n)).hasSum
    ((s.heat_sum hb).hasSum.mul_left _)
  intro i
  rw [heat_factor]
  apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
  exact pow_le_pow_left₀ (exp_nonneg _) (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (low i) (neg_nonpos.mpr hb.le))) _

lemma geom_lt (hb : 0 < β) {a : ℝ} (ha : 0 < a) : ‖exp (-β * a)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hb) ha

lemma heat_sum (hb : 0 < β) (he : ∀ i, 0 < s.E i) :
    Summable fun n ↦ s.partition (time β n) := by
  obtain ⟨a, ha, low⟩ := gap_exists he
  exact ((summable_geometric_of_norm_lt_one (geom_lt hb ha)).mul_right _).of_nonneg_of_le
    (fun n ↦ (s.partition_pos (time_pos hb n)).le) (heat_decay hb low)

theorem pressure_sum (hb : 0 < β) (he : ∀ i, 0 < s.E i) :
    HasSum (fun n ↦ s.partition (time β n) / time β n) (pressure s β) := by
  apply Summable.hasSum
  apply ((heat_sum hb he).div_const β).of_nonneg_of_le
  · exact fun n ↦ (div_pos (s.partition_pos (time_pos hb n)) (time_pos hb n)).le
  intro n
  exact div_le_div_of_nonneg_left (s.partition_pos (time_pos hb n)).le hb
    (by unfold time; nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem stable_of_sum (hb : 0 < β)
    (h : Summable fun n ↦ s.partition (time β n) / time β n) (i : s.Index) :
    0 < s.E i := by
  by_contra! hi
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff 1).mp
  apply (h.mul_right β).of_nonneg_of_le (fun _ ↦ by positivity)
  intro n
  have ht := time_pos hb n
  have he : 1 ≤ s.partition (time β n) :=
    (one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.le) hi)).trans
      ((s.heat_sum ht).le_tsum i (fun _ _ ↦ exp_nonneg _))
  push_cast
  unfold time at *
  field_simp
  exact he

lemma trial_le (s : RingSpectrum free v) (hb : 0 < β) (Γ : FormEnsemble 0) :
    exp (-β * (ensembleFreeEnergy free β Γ + v Γ.density)) ≤ s.partition β := by
  rw [← le_log_iff_exp_le (s.partition_pos hb)]
  have h := (s.helmholtz_minimum hb).2 (mem_range_self Γ)
  have := (div_le_iff₀ hb).mp h
  linarith

lemma trial_eq (s : RingSpectrum free v) (hb : 0 < β) :
    exp (-β * (ensembleFreeEnergy free β (s.gibbs_ensemble hb) +
      v (s.gibbs_ensemble hb).density)) = s.partition β := by
  rw [show ensembleFreeEnergy free β (s.gibbs_ensemble hb) + v _ =
      -log (s.partition β) / β from s.gibbs_helmholtz hb,
    show -β * (-log (s.partition β) / β) = log (s.partition β) by field_simp,
    exp_log (s.partition_pos hb)]

end DFT.Continuum.Torus.Bose
