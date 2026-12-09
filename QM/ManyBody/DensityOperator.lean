/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Pairing
import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.RankOne

/-!
# Vector densities in the trace-class Banach space

## Main results

The density operator of a vector depends continuously on the vector in trace
norm. Pairing it with a bounded observable gives the vector expectation.
Every positive trace-class operator is a trace-norm sum of countably many
vector densities.
-/

noncomputable section

open PhyslibAlpha.ProbabilisticTheory InnerProductSpace
open scoped InnerProductSpace ComplexOrder

namespace QM.ManyBody

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The unnormalized pure density operator in the trace-class norm. -/
def vectorDensity (x : H) : TraceClass H :=
  TraceClass.ofOperator (rankOne ℂ x x) (isTraceClass_rankOne_self x)

theorem norm_vectorDensity (x : H) : ‖vectorDensity x‖ = ‖x‖ ^ 2 := traceNorm_rankOne_self x

private lemma rankOne_bound (x y : H) :
    ∃ h : IsTraceClass (rankOne ℂ x y), traceNorm _ h ≤ ‖x‖ * ‖y‖ := by
  by_cases hy : y = 0
  · subst y
    simpa using (show ∃ h : IsTraceClass (0 : H →L[ℂ] H), traceNorm _ h ≤ 0 from
      ⟨isTraceClass_zero, traceNorm_zero.le⟩)
  let a := (↑‖y‖ : ℂ)⁻¹ • y
  have ha : ‖a‖ = 1 := by simp [a, norm_smul, norm_ne_zero_iff.mpr hy]
  have hfac : rankOne ℂ x a * rankOne ℂ a a * rankOne ℂ a y = rankOne ℂ x y := by
    simp [ContinuousLinearMap.mul_def, rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, ha]
  rw [← hfac]
  have h := isTraceClass_mul_mul (A := rankOne ℂ x a) (B := rankOne ℂ a y)
    (isTraceClass_rankOne_self a)
  exact ⟨h, by simpa [traceNorm_rankOne_self, ha] using
    traceNorm_mul_mul_le (isTraceClass_rankOne_self a) h⟩

@[simp] theorem vectorDensity_zero : vectorDensity (0 : H) = 0 := by
  apply Subtype.ext
  change rankOne ℂ 0 0 = 0
  simp

theorem vectorDensity_real_smul (r : ℝ) (x : H) :
    vectorDensity ((r : ℂ) • x) = r ^ 2 • vectorDensity x := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  apply Subtype.ext
  change rankOne ℂ ((r : ℂ) • x) ((r : ℂ) • x) = ((r ^ 2 : ℝ) : ℂ) • rankOne ℂ x x
  apply ContinuousLinearMap.ext
  intro z
  change inner ℂ ((r : ℂ) • x) z • (r : ℂ) • x = ((r ^ 2 : ℝ) : ℂ) • inner ℂ x z • x
  rw [inner_smul_left, Complex.conj_ofReal, smul_smul, smul_smul, Complex.ofReal_pow]
  congr 1
  ring

theorem norm_vectorDensity_sub_le (x y : H) :
    ‖vectorDensity x - vectorDensity y‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  obtain ⟨h₁, hb₁⟩ := rankOne_bound (x - y) x
  obtain ⟨h₂, hb₂⟩ := rankOne_bound y (x - y)
  let S := TraceClass.ofOperator _ h₁
  let T := TraceClass.ofOperator _ h₂
  have he : vectorDensity x - vectorDensity y = S + T := by
    apply Subtype.ext
    change rankOne ℂ x x - rankOne ℂ y y = rankOne ℂ (x-y) x + rankOne ℂ y (x-y)
    simp only [map_sub, sub_apply]
    abel
  rw [he]
  change ‖S + T‖ ≤ _
  refine (norm_add_le S T).trans ?_
  change traceNorm _ h₁ + traceNorm _ h₂ ≤ _
  linarith

theorem continuous_vectorDensity : Continuous (vectorDensity (H := H)) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h := (continuous_norm.continuousAt.tendsto.add_const ‖y‖).mul
    ((continuous_id.sub (continuous_const (y := y))).norm.tendsto y)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun x => norm_vectorDensity_sub_le x y) (by simpa using h)

theorem tracePairing_vectorDensity (A : H →L[ℂ] H) (x : H) :
    TraceClass.tracePairing A (vectorDensity x) = inner ℂ x (A x) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [TraceClass.tracePairing_apply, trace_eq_of_hilbertBasis _ b]
  simpa [vectorDensity, ContinuousLinearMap.mul_def, rankOne_apply, inner_smul_right] using
    b.tsum_inner_mul_inner x (A x)

/-- Forgetting the trace-class norm gives a contraction into bounded operators. -/
def densityInclusion : TraceClass H →L[ℂ] (H →L[ℂ] H) :=
  let incl : TraceClass H →ₗ[ℂ] (H →L[ℂ] H) := (traceClassSubmodule H).subtype
  incl.mkContinuous 1 fun T => by
    rw [one_mul]
    exact opNorm_le_traceNorm (TraceClass.isTraceClass_coe T)

/-- Expected squared norm after application of a bounded operator. -/
def squareExpectation (A : H →L[ℂ] H) : TraceClass H →L[ℝ] ℝ :=
  Complex.reCLM.comp ((TraceClass.tracePairing (A.adjoint * A)).restrictScalars ℝ)

theorem squareExpectation_vectorDensity (A : H →L[ℂ] H) (x : H) :
    squareExpectation A (vectorDensity x) = ‖A x‖ ^ 2 := by
  change (TraceClass.tracePairing _ _).re = _
  rw [tracePairing_vectorDensity]
  change (inner ℂ x (A.adjoint (A x))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Decompose a positive trace-class operator as an absolutely convergent
series of vector densities using the columns of its positive square root. -/
theorem exists_vectorDensity_series (D : TraceClass H) (hD : 0 ≤ D.val) :
    ∃ v : ℕ → H, HasSum (fun i => vectorDensity (v i)) D := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let S := CFC.sqrt D.val
  let x (i : ι) := S (b i)
  have hs : S.adjoint = S := (ContinuousLinearMap.star_eq_adjoint S).symm.trans
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D.val))
  have hss : S * S = D.val := CFC.sqrt_mul_sqrt_self _ hD
  have hsq : Summable (fun i => ‖x i‖ ^ 2) := by
    have h := (isTraceClass_iff.mp D.property ι b).congr (sqrt_abs_diagonal_eq_norm_sq b)
    simpa only [CFC.abs_of_nonneg _ hD] using h
  have hsum : Summable (fun i => vectorDensity (x i)) := Summable.of_norm
    (by simpa only [norm_vectorDensity] using hsq)
  have hseries : HasSum (fun i => vectorDensity (x i)) D := by
    convert hsum.hasSum using 1
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let ev := (ContinuousLinearMap.apply ℂ H z).comp densityInclusion
    have h := hsum.hasSum.mapL ev
    have h' := (b.hasSum_repr (S z)).mapL S
    have h'' : HasSum (fun i => ev (vectorDensity (x i))) (D.val z) := by
      rw [← hss]
      apply h'.congr_fun
      intro i
      symm
      change S (b.repr (S z) i • b i) = inner ℂ (S (b i)) z • S (b i)
      rw [map_smul, b.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left S z (b i), hs]
    exact h''.unique h
  let I := Function.support x
  have hI : I.Countable := hsq.countable_support.mono fun i hi => by
    change x i ≠ 0 at hi
    simpa [Function.mem_support] using hi
  let : Countable I := hI.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat I
  let v := Function.extend e (fun i : I => x i.val) 0
  refine ⟨v, (he.hasSum_iff (f := fun j => vectorDensity (v j)) ?_).mp ?_⟩
  · intro j hj
    rw [show v j = 0 from Function.extend_apply' _ _ _ hj]
    exact vectorDensity_zero
  · have hsub := (hasSum_subtype_iff_of_support_subset (s := I) (f := fun i => vectorDensity (x i))
        (by
          intro i hi
          change x i ≠ 0
          intro hz
          apply hi
          change vectorDensity (x i) = 0
          rw [hz, vectorDensity_zero])).mpr hseries
    simpa [v, Function.comp_def, he.extend_apply] using hsub

end QM.ManyBody
