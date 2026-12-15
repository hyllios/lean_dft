/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Bose.Displacement

/-!
# Unitary displacement on the ladder domains

## Main results

* `Actions.adjoint` and `Actions.norm_identity` include domain conditions.
* `Actions.shift` and `Actions.unshift` transport both actions with the Weyl unitary.
-/

namespace QM.ManyBody.BoseMode

open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- Both coefficientwise actions have square-summable output. -/
structure Actions (x y z : Ladder) : Prop where
  down : lower 0 x = ⇑y
  up : raise 0 x = ⇑z

namespace Actions

variable {x y z a b c : Ladder}

lemma lower_entry (h : Actions x y z) (n : ℕ) :
    y n = (Real.sqrt (↑n + 1) : ℂ) * x (n + 1) := by
  simpa [lower] using (congrFun h.down n).symm

lemma raise_entry (h : Actions x y z) (n : ℕ) :
    z n = (Real.sqrt n : ℂ) * x (n - 1) := by
  simpa [raise] using (congrFun h.up n).symm

theorem adjoint (h : Actions x y z) (k : Actions a b c) :
    ⟪z, a⟫_ℂ = ⟪x, b⟫_ℂ := by
  apply (lp.hasSum_inner (𝕜 := ℂ) z a).unique
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.range_one, Finset.sum_singleton, h.raise_entry, Nat.cast_zero,
    Real.sqrt_zero, Complex.ofReal_zero, zero_mul, inner_zero_left, sub_zero, Nat.add_sub_cancel]
  refine (lp.hasSum_inner (𝕜 := ℂ) x b).congr_fun fun n => ?_
  rw [k.lower_entry n, RCLike.inner_apply, RCLike.inner_apply]
  simp only [Nat.cast_add, Nat.cast_one, map_mul, Complex.conj_ofReal]
  ring

lemma norm_sum (x : Ladder) : HasSum (fun n => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) x

lemma particles (h : Actions x y z) :
    HasSum (fun n : ℕ => (n : ℝ) * ‖x n‖ ^ 2) (‖y‖ ^ 2) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  refine (norm_sum y).congr_fun fun n => ?_
  rw [h.lower_entry, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]

theorem norm_identity (h : Actions x y z) : ‖z‖ ^ 2 = ‖y‖ ^ 2 + ‖x‖ ^ 2 := by
  apply (norm_sum z).unique
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.range_one, Finset.sum_singleton, h.raise_entry, Nat.cast_zero,
    Real.sqrt_zero, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, Nat.add_sub_cancel]
  refine (h.particles.add (norm_sum x)).congr_fun fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem smul (h : Actions x y z) (u : ℂ) : Actions (u • x) (u • y) (u • z) := by
  constructor <;> funext n <;>
    simp only [lower, raise, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h.lower_entry,
      h.raise_entry, map_zero] <;> ring

private lemma test (φ : ℂ) (n : ℕ) :
    Actions (displaced φ n)
      (φ • displaced φ n + (Real.sqrt n : ℂ) • displaced φ (n - 1))
      (conj φ • displaced φ n + (Real.sqrt (↑n + 1) : ℂ) • displaced φ (n + 1)) :=
  ⟨lower_displaced φ n, raise_displaced φ n⟩

private lemma coord (φ : ℂ) (n : ℕ) (x : Ladder) :
    ⟪displaced φ n, x⟫_ℂ = (displace φ).symm x n := by
  rw [displaced, LinearIsometryEquiv.inner_map_eq_flip, basisVec, lp.inner_single_left]
  simp [RCLike.inner_apply]

theorem unshift (h : Actions x y z) (φ : ℂ) :
    Actions ((displace φ).symm x) ((displace φ).symm (y - φ • x))
      ((displace φ).symm (z - conj φ • x)) := by
  constructor
  · funext n
    have he := (test φ n).adjoint h
    simp only [inner_add_left, inner_smul_left, starRingEnd_self_apply,
      Complex.conj_ofReal, coord] at he
    rw [lower, zero_mul, zero_add, ← coord φ n, inner_sub_right, inner_smul_right, coord, coord]
    exact eq_sub_of_add_eq' he
  funext n
  have he := congrArg (conj : ℂ → ℂ) (h.adjoint (test φ n))
  simp only [inner_conj_symm, inner_add_left, inner_smul_left,
    Complex.conj_ofReal, coord] at he
  rw [raise, map_zero, zero_mul, zero_add, ← coord φ n, inner_sub_right,
    inner_smul_right, coord, coord]
  exact eq_sub_of_add_eq' he.symm

private lemma undo (φ : ℂ) (v : Ladder) : (displace (-φ)).symm v = displace φ v := by
  have hv : (displace (-φ)).symm v - displace φ v ∈
      (Submodule.span ℂ (Set.range coherent))ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, rfl⟩ := hw
      have hh : displace φ (displace (-φ) (coherent u)) = coherent u := by
        rw [displace_coherent, map_smul, displace_coherent, add_assoc, neg_add_cancel, add_zero,
          smul_smul, factor, factor, ← Complex.exp_add]
        simp only [map_neg]
        convert one_smul ℂ (coherent u) using 2
        convert Complex.exp_zero using 2
        ring
      rw [inner_sub_right, ← LinearIsometryEquiv.inner_map_eq_flip,
        ← (displace φ).inner_map_map (displace (-φ) (coherent u)) v, hh, sub_self]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul a b _ hb => rw [inner_smul_left, hb, mul_zero]
  rw [Submodule.topologicalClosure_eq_top_iff.mp coherent_total] at hv
  exact sub_eq_zero.mp hv

theorem shift (h : Actions x y z) (φ : ℂ) :
    Actions (displace φ x) (displace φ (y + φ • x))
      (displace φ (z + conj φ • x)) := by
  simpa only [undo, map_neg, neg_smul, sub_neg_eq_add] using h.unshift (-φ)

end Actions
end
end QM.ManyBody.BoseMode
