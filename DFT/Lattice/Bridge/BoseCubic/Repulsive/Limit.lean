/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Repulsive.Bath
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Thermodynamic limit of the constrained modes

## Main results

* `bath_limit` proves convergence by approximating the occupation by polynomials
  in the Boltzmann factor. All moments are cubic heat traces.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive

open Filter Topology Set Real
noncomputable section

private lemma moment (n : ℕ) (s : ℝ) :
    average n (fun x ↦ exp (-(s * x))) = trace n s ^ 3 := by
  let f (i : Fin (n + 1)) := kernel s (mesh n i)
  have he (k : Mode n) : exp (-(s * energy k)) = f k.1 * f k.2.1 * f k.2.2 := by
    unfold f energy kernel
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  unfold average
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  change _ = ((∑ i, f i) / (↑(n + 1 : ℕ) : ℝ)) ^ 3
  ring

private lemma polynomial (β : ℝ) (p : Polynomial ℝ) :
    ∃ a, Tendsto (fun n ↦ average n (fun x ↦ p.eval (exp (-(β * x))))) atTop (𝓝 a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, (ha.add hb).congr' (Eventually.of_forall fun n ↦ ?_)⟩
    simp [average, Finset.sum_add_distrib, add_div]
  | monomial m a =>
    refine ⟨_, (((trace_limit (m * β)).pow 3).const_mul a).congr'
      (Eventually.of_forall fun n ↦ ?_)⟩
    rw [← moment]
    simp only [average, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_monomial, ← exp_nat_mul]
    ring_nf

/-- Bulk population per site in nonzero momentum modes. -/
def population (β μ : ℝ) := limUnder atTop fun n ↦ bath β n μ

theorem bath_limit {β : ℝ} (hb : 0 < β) (μ : ℝ) :
    Tendsto (fun n ↦ bath β n μ) atTop (𝓝 (population β μ)) := by
  have hc : CauchySeq (fun n ↦ average n (occupation β μ)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hh : ContinuousOn (ratio (exp (β * μ))) (Icc 0 1) := by
      unfold ratio
      refine (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
      intro x hx
      exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (exp_pos _).le hx.1)).ne'
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hh (ε / 4) (by positivity)
    let g (x : ℝ) := p.eval (exp (-(β * x)))
    have hd (n : ℕ) : dist (average n g) (average n (occupation β μ)) ≤ ε / 4 := by
      rw [Real.dist_eq]
      apply average_close
      intro x hx
      rw [occupation_eq]
      exact (hp _ ⟨(exp_pos _).le, exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hb.le hx.1))⟩).le
    obtain ⟨a, ha⟩ := polynomial β p
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq (ε / 4) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    apply lt_of_le_of_lt (dist_triangle4 _ (average i g) (average j g) _)
    rw [dist_comm _ (average i g)]
    exact lt_of_le_of_lt (add_le_add (add_le_add (hd i) (hN i hi j hj).le) (hd j))
      (by linarith)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have ht := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  apply tendsto_nhds_limUnder
  refine ⟨a - 0, (ha.sub (ht.const_div_atTop (occupation β μ 0))).congr' ?_⟩
  exact Eventually.of_forall fun n ↦ (bath_eq β n μ).symm

variable {β : ℝ} (hb : 0 < β)
include hb

lemma full_limit (μ : ℝ) :
    Tendsto (fun n ↦ average n (occupation β μ)) atTop (𝓝 (population β μ)) := by
  have ht := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hh := (bath_limit hb μ).add (ht.const_div_atTop (occupation β μ 0))
  rw [add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun n ↦ by
    change bath β n μ + occupation β μ 0 / (↑(n + 1 : ℕ) : ℝ) ^ 3 = _
    rw [bath_eq, sub_add_cancel])

lemma population_mono : Monotone (population β) :=
  fun a b hab ↦ le_of_tendsto_of_tendsto' (bath_limit hb a) (bath_limit hb b)
    fun n ↦ bath_mono hb n hab

lemma population_pos (μ : ℝ) : 0 < population β μ := by
  apply lt_of_lt_of_le (pos β μ 12)
  apply ge_of_tendsto (full_limit hb μ)
  filter_upwards with n
  rw [← average_const n (occupation β μ 12)]
  apply average_mono
  intro x hx
  unfold occupation
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (add_le_add_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub hx.2 le_rfl) hb.le)) _)

lemma population_continuous : Continuous (population β) := by
  have hh (a b : ℝ) : |population β a - population β b| ≤ |exp (β * a) - exp (β * b)| := by
    apply le_of_tendsto ((full_limit hb a).sub (full_limit hb b)).abs
    filter_upwards with n
    apply average_close
    intro x hx
    rw [occupation_eq, occupation_eq]
    let q := exp (-(β * x))
    have hq : 0 < q := exp_pos _
    have hl : q ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le hx.1))
    have hr (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
        |ratio u q - ratio v q| ≤ |u - v| := by
      have he : ratio u q - ratio v q = (u - v) * q / ((1 + u * q) * (1 + v * q)) := by
        unfold ratio
        field_simp
        ring
      rw [he, abs_div, abs_mul, abs_of_pos hq,
        abs_of_pos (by positivity : 0 < (1 + u * q) * (1 + v * q))]
      exact div_le_of_le_mul₀ (by positivity) (by positivity) (mul_le_mul_of_nonneg_left
        (hl.trans (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith))) (abs_nonneg _))
    exact hr _ _ (exp_pos _) (exp_pos _)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : Continuous (fun t ↦ exp (β * t)) := by fun_prop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hc.continuousAt (x := x)) ε hε] with y hy
  rw [Real.dist_eq]
  exact (hh y x).trans_lt (by rwa [Real.dist_eq] at hy)

end
end DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive
