/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.SpecialFunctions.Boltzmann
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Entropy and the Gibbs inequality for summable Boltzmann weights

## Main results

* `Real.gibbs_series` proves entropy summability and the sharp free-energy
  inequality, including its equality case, for an arbitrary discrete distribution.
-/

namespace Real

theorem gibbs_series {ι : Type*} [Nonempty ι] {p x : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hm : HasSum p 1) (hx : Summable (fun i => p i * x i))
    (hZ : Summable (fun i => exp (-x i))) :
    let Z := ∑' i, exp (-x i)
    Summable (fun i => negMulLog (p i)) ∧
      (∑' i, negMulLog (p i)) ≤ (∑' i, p i * x i) + log Z ∧
      ((∑' i, negMulLog (p i)) = (∑' i, p i * x i) + log Z ↔
        ∀ i, p i = exp (-x i) / Z) := by
  let Z := ∑' i, exp (-x i)
  let q i := exp (-x i) / Z
  have hpos : 0 < Z := (exp_pos _).trans_le
    (hZ.le_tsum (Classical.arbitrary ι) (fun _ _ => exp_nonneg _))
  have hq : HasSum q 1 := by simpa [q, Z, div_self hpos.ne'] using hZ.hasSum.div_const Z
  have hlog i : log (q i) = -x i - log Z := by
    change log (exp (-x i) / Z) = _
    rw [log_div (exp_pos _).ne' hpos.ne', log_exp]
  let b i := p i * x i + p i * log Z - p i + q i
  have hb : HasSum b ((∑' i, p i * x i) + log Z) := by
    simpa [b] using (((hx.hasSum.add (hm.mul_right (log Z))).sub hm).add hq)
  have excess i : b i - negMulLog (p i) =
      p i * log (p i) - p i * log (q i) - (p i - q i) := by
    rw [hlog, negMulLog_eq_neg]
    dsimp [b]
    ring
  have hnn i : 0 ≤ b i - negMulLog (p i) := by
    rw [excess]; exact gibbs_term_nonneg (hp i) (div_pos (exp_pos _) hpos)
  have hs : Summable (fun i => negMulLog (p i)) := hb.summable.of_nonneg_of_le
    (fun i => negMulLog_nonneg (hp i) (hm.tsum_eq ▸ hm.summable.le_tsum i (fun j _ => hp j)))
    (fun i => sub_nonneg.mp (hnn i))
  refine ⟨hs, hasSum_le (fun i => sub_nonneg.mp (hnn i)) hs.hasSum hb, ?_⟩
  have hd := hb.sub hs.hasSum
  constructor
  · intro he i
    have H := hd.summable.le_tsum i (fun j _ => hnn j)
    rw [hd.tsum_eq, he, sub_self] at H
    exact gibbs_term_eq_zero (hp i) (div_pos (exp_pos _) hpos)
      ((excess i).symm.trans (le_antisymm H (hnn i)))
  · intro he
    apply hs.hasSum.unique
    apply hb.congr_fun
    intro i
    have := excess i
    rw [show p i = q i from he i] at this ⊢
    linarith

/-- Equality in the exponential tangent bound at an upper bound on the mean forces
the energy to be constant on the positive support. -/
theorem exp_tangent_support {ι : Type*} {p x : ι → ℝ} {μ t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hm : HasSum p 1) (hx : HasSum (fun i => x i * p i) μ)
    (ht : t ≤ μ) (he : HasSum (fun i => exp (x i) * p i) (exp t)) :
    ∀ i, 0 < p i → x i = t := by
  let a := exp t
  let l i := a * (1 - t) * p i + a * (x i * p i)
  have hl : HasSum l (a * (1-t) + a * μ) := by
    simpa [l] using (hm.mul_left (a*(1-t))).add (hx.mul_left a)
  have iden i : l i = (a * (x i - t + 1)) * p i := by dsimp [l]; ring
  have bound i : l i ≤ exp (x i) * p i := by
    rw [iden, show exp (x i) = a * exp (x i - t) by
      dsimp [a]; rw [← exp_add]; congr 1; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_nonneg t)) (hp i)
  intro i hi
  by_contra hne
  have lt : l i < exp (x i) * p i := by
    rw [iden, show exp (x i) = a * exp (x i - t) by
      dsimp [a]; rw [← exp_add]; congr 1; ring]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (add_one_lt_exp (sub_ne_zero.mpr hne)) (exp_pos t)) hi
  have hh := hasSum_lt bound lt hl he
  change _ < a at hh
  nlinarith [mul_le_mul_of_nonneg_left ht (exp_nonneg t)]

end Real
