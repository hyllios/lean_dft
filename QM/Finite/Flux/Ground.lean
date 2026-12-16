/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Flux.Order
import QM.Finite.Flux.Expansion

/-!
# The variational ground level as a function of flux

The lowest mode bounds the form on every orbital. In the
interior of a winding interval any minimizing orbital lies
on the selected plane-wave ray.

## Main results

* `ground_eq` gives the ground energy in a flux interval.
* `periodic` gives its period.
* `lower` and `simple` establish the variational statements.
-/

namespace QM.Finite.Flux

noncomputable section
open Matrix Real
open scoped ComplexConjugate

namespace Uniform

variable {L : ℕ} [NeZero L] {Φ t : ℝ}

def energy (L : ℕ) [NeZero L] (t Φ : ℝ) :=
  sInf (Set.range (level t Φ : ZMod L → ℝ))

theorem ground_eq (L : ℕ) [NeZero L] (ht : 0 < t) {m : ℤ} (h : |Φ - 2 * π * m| ≤ π) :
    energy L t Φ = branch L t m Φ := by
  apply IsLeast.csInf_eq
  refine ⟨⟨(m : ZMod L), at_winding L t Φ m⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact branch_min ht h k

theorem periodic (L : ℕ) [NeZero L] (t : ℝ) :
    Function.Periodic (energy L t) (2 * π) := by
  intro Φ
  unfold energy
  have he (k : ZMod L) : level t (Φ + 2 * π) k = level t Φ (k - 1) := by
    have h := translate Φ 1 k
    rw [Int.cast_one, Int.cast_one, mul_one] at h
    rw [level, level, h]
  apply congrArg sInf
  apply Set.ext
  intro e
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k - 1, (he k).symm⟩
  rintro ⟨k,rfl⟩
  exact ⟨k + 1, by rw [he, add_sub_cancel_right]⟩

lemma term_nonneg (ht : 0 < t) {m : ℤ} (h : |Φ - 2 * π * m| ≤ π)
    (v : ZMod L → ℂ) (k : ZMod L) :
    0 ≤ (L : ℝ)⁻¹ * ‖ZMod.dft v k‖ ^ 2 * (level t Φ k - branch L t m Φ) :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (branch_min ht h k))

theorem lower (ht : 0 < t) {m : ℤ} (h : |Φ - 2 * π * m| ≤ π) (v : ZMod L → ℂ) :
    0 ≤ excess t Φ (energy L t Φ) v := by
  rw [ground_eq L ht h, energy_sum]
  exact Finset.sum_nonneg fun k _ => term_nonneg ht h v k

theorem simple (ht : 0 < t) {m : ℤ} (h : |Φ - 2 * π * m| < π)
    {v : ZMod L → ℂ} (hv : excess t Φ (energy L t Φ) v = 0) :
    ∃ z : ℂ, v = z • mode (m : ZMod L) := by
  rw [ground_eq L ht h.le, energy_sum] at hv
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => term_nonneg ht h.le v k).mp hv
  refine ⟨(L : ℂ)⁻¹ * ZMod.dft v (m : ZMod L), ?_⟩
  conv_lhs => rw [decompose v]
  refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) ?_
  intro k _ hne
  have hh : branch L t m Φ < level t Φ k := by
    rw [level_shift t Φ m]
    exact level_lt ht h (sub_ne_zero.mpr hne)
  have he := (mul_eq_zero.mp (hz k (Finset.mem_univ k))).resolve_right (sub_pos.mpr hh).ne'
  have hp := length_pos L
  have hd := (mul_eq_zero.mp he).resolve_left (inv_ne_zero hp.ne')
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hd), mul_zero, zero_smul]

end Uniform

end

end QM.Finite.Flux
