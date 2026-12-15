/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Cloud
import ForMathlib.MeasureTheory.Integral.IntervalIntegral.UniformMesh

/-!
# Thermodynamic limit at fixed positive gap

## Main results

* `expansion` writes the finite cubic sum as a series of heat traces.
* `thermodynamic_limit` proves convergence with no assumptions about the finite
  density at zero gap.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic

open QM.ManyBody.BoseMode Filter Topology Set Real
noncomputable section

/-- Normalized one-dimensional heat trace. -/
def trace (n : ℕ) (s : ℝ) :=
  (∑ k : Fin (n + 1), kernel s (mesh n k)) / (↑(n + 1 : ℕ) : ℝ)

lemma trace_limit (s : ℝ) : Tendsto (fun n ↦ trace n s) atTop (𝓝 (heat s)) := by
  have hh := (intervalIntegral.tendsto_rightEndpoint
    (continuous_kernel s).continuousOn).comp (tendsto_add_atTop_nat 1)
  apply hh.congr'
  filter_upwards with n
  simp only [Function.comp_apply, trace, mesh]
  rw [← Fin.sum_univ_eq_sum_range, one_div, mul_comm, div_eq_mul_inv]

lemma trace_bounds (n : ℕ) {s : ℝ} (hs : 0 < s) : 0 ≤ trace n s ∧ trace n s ≤ 1 := by
  have hp : 0 < (↑(n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le) hp.le, (div_le_one hp).mpr ?_⟩
  have hh (k : Fin (n + 1)) : kernel s (mesh n k) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (band_nonneg _))
  simpa using Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hh k

variable {β e : ℝ}

lemma geometric (hb : 0 < β) (he : 0 < e) : HasSum (weight β e) (depletion β e) := by
  let r := exp (-(β * e))
  have hr : r < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hb he))
  have hh := (hasSum_geometric_of_lt_one (exp_pos _).le hr).mul_left r
  have heq : r * (1 - r)⁻¹ = depletion β e := by
    have hn := (depletion_den_pos hb he).ne'
    unfold r depletion
    rw [exp_neg]
    field_simp
  rw [heq] at hh
  apply hh.congr_fun
  intro m
  rw [mul_comm, ← pow_succ]
  unfold weight time
  rw [← exp_nat_mul]
  congr 1
  ring

private lemma product_trace (n : ℕ) (β e : ℝ) (m : ℕ) :
    (∑ k : Mode n, weight β (e + energy k) m) / (↑(n + 1 : ℕ) : ℝ) ^ 3 =
      weight β e m * trace n (time β m) ^ 3 := by
  let f (i : Fin (n + 1)) := kernel (time β m) (mesh n i)
  have he (k : Mode n) : weight β (e + energy k) m =
      weight β e m * f k.1 * f k.2.1 * f k.2.2 := by
    unfold f weight energy kernel
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  change _ = weight β e m * ((∑ i, f i) / (↑(n + 1 : ℕ) : ℝ)) ^ 3
  ring

theorem expansion (hb : 0 < β) (he : 0 < e) (n : ℕ) :
    HasSum (fun m ↦ weight β e m * trace n (time β m) ^ 3) (density β n e) := by
  have hh := hasSum_sum (s := Finset.univ) fun k (_ : k ∈ (Finset.univ : Finset (Mode n))) ↦
    geometric hb (add_pos_of_pos_of_nonneg he (energy_nonneg k))
  exact (hh.div_const ((↑(n + 1 : ℕ) : ℝ) ^ 3)).congr_fun fun m ↦ (product_trace n β e m).symm

theorem thermodynamic_limit (hb : 0 < β) (he : 0 < e) :
    Tendsto (fun n ↦ (box hb n).D e) atTop (𝓝 (cloud β e)) := by
  have hh : (fun n ↦ (box hb n).D e) =
      fun n ↦ ∑' m, weight β e m * trace n (time β m) ^ 3 :=
    funext fun n ↦ (expansion hb he n).tsum_eq.symm
  rw [hh]
  refine tendsto_tsum_of_dominated_convergence (geometric hb he).summable
    (fun m ↦ ((trace_limit (time β m)).pow 3).const_mul _) ?_
  filter_upwards with n m
  obtain ⟨hn, hu⟩ := trace_bounds n (time_pos hb m)
  have hp : 0 ≤ weight β e m := (exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg hp (pow_nonneg hn _))]
  exact mul_le_of_le_one_right hp (pow_le_one₀ hn hu)

end
end DFT.Lattice.Bridge.BoseCloud.Cubic
