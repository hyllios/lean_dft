/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.HeatTrace
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Weighted comparison of equilibrium states

## Main results

* `operator_tangent` prices a symmetric insertion by its double commutator.
* `weighted_tangent` charges a squared difference of the weights across each transition.
* `gram_tangent` gives a supporting line for the exponential against a Gram matrix.
-/
namespace QM.Finite.HeatTrace
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ)

/-- The density matrix after multiplying each amplitude by a real weight. -/
def sandwich (f : ι → ℝ) (M : Matrix ι ι ℝ) := diagonal f * M * diagonal f

lemma sandwich_apply (f : ι → ℝ) (M : Matrix ι ι ℝ) (i j : ι) :
    sandwich f M i j = f i * M i j * f j := by simp [sandwich]

lemma sandwich_trace (f : ι → ℝ) (M : Matrix ι ι ℝ) :
    trace (sandwich f M) = ∑ i, f i ^ 2 * M i i := by
  simp only [Matrix.trace, diag_apply, sandwich_apply]
  exact sum_congr rfl fun _ _ => by ring

/-- Symmetric exchange flux of a weight, also valid for signed generators. -/
def weightLoss (f : ι → ℝ) :=
  (∑ i, ∑ j, (f i - f j)^2 * A i j * exp A j i) / 2

lemma weightLoss_eq (ha : A.IsSymm) (f : ι → ℝ) :
    weightLoss A f =
      (∑ i, f i ^ 2 * (A * exp A) i i) - trace (A * sandwich f (exp A)) := by
  have he : (exp A).IsSymm := by
    rw [IsSymm, ← Matrix.exp_transpose, ha.eq]
  let r (i j : ι) := f i ^ 2 * (A i j * exp A j i) - A i j * (f j * exp A j i * f i)
  have hh (i j : ι) : (f i - f j) ^ 2 * A i j * exp A j i = r i j + r j i := by
    unfold r
    rw [show A j i = A i j from congrArg (fun M => M i j) ha.eq,
      show exp A i j = exp A j i from congrArg (fun M => M j i) he.eq]
    ring
  have hu : ∑ i, ∑ j, r i j =
      (∑ i, f i ^ 2 * (A * exp A) i i) - trace (A * sandwich f (exp A)) := by
    simp only [r,Matrix.trace,diag_apply,Matrix.mul_apply,sandwich_apply,Finset.mul_sum,
      sum_sub_distrib]
  simp only [weightLoss,hh,sum_add_distrib]
  rw [sum_comm (f := fun i j => r j i),hu]
  ring

lemma twoPoint_derivative (Q : Matrix ι ι ℝ) :
    HasDerivAt (twoPoint A B Q)
      (trace ((Q * B * Q - Q * Q * A) * exp A)) 0 := by
  let L := (traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  have hu : HasDerivAt (fun s => heat B s) B 0 := by
    simpa [heat] using! hasDerivAt_exp_smul_const' B (0 : ℝ)
  have hv : HasDerivAt (fun s => heat A (1-s)) (-(A * exp A)) 0 := by
    simpa [heat,Function.comp_def] using!
      (hasDerivAt_exp_smul_const' A (1-0)).scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_sub 1)
  have he := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (((hu.const_mul Q).mul_const Q).mul hv)
  change HasDerivAt (twoPoint A B Q)
    (trace (Q * B * Q * heat A (1-0) + Q * heat B 0 * Q * -(A * exp A))) 0 at he
  simpa only [heat,sub_zero,one_smul,zero_smul,exp_zero,Matrix.mul_one,
    Matrix.mul_neg,Matrix.mul_assoc,← sub_eq_add_neg,Matrix.sub_mul] using he

/-- Twice the quadratic error for an insertion, as a double commutator. -/
def recoil (Q : Matrix ι ι ℝ) := Q * (Q * A - A * Q) - (Q * A - A * Q) * Q

lemma recoil_trace (ha : A.IsSymm) (Q : Matrix ι ι ℝ) (hq : Q.IsSymm) :
    trace (recoil A Q * exp A) =
      2 * (trace (Q * Q * A * exp A) - trace (Q * A * Q * exp A)) := by
  have he : trace (A * Q * Q * exp A) = trace (Q * Q * A * exp A) := by
    rw [← trace_transpose (A * Q * Q * exp A)]
    simp only [transpose_mul,← Matrix.exp_transpose,ha.eq,hq.eq]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [recoil,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,trace_sub,he]
  ring

/-- Tangent inequality with an arbitrary symmetric insertion and a scalar shift.
The only loss from noncommutation is the thermal double commutator. -/
theorem operator_tangent (ha : A.IsSymm) (hb : B.IsSymm)
    (Q : Matrix ι ι ℝ) (hq : Q.IsSymm) (c : ℝ) :
    (1-c) * trace (Q * Q * exp A) + trace (Q * (B-A) * Q * exp A) -
      trace (recoil A Q * exp A) / 2 ≤ Real.exp (-c) * trace (Q * Q * exp B) := by
  let D := B - c • (1 : Matrix ι ι ℝ)
  have hs : D.IsSymm := hb.sub (by simp [Matrix.IsSymm])
  have ht := dyadic_tangent (twoPoint_derivative A D Q) (operator_mid A D ha hs Q hq)
  have hh : twoPoint A D Q 1 = Real.exp (-c) * trace (Q * Q * exp B) := by
    have hu : heat D 1 = Real.exp (-c) • exp B := by simpa [D,heat] using heat_shift B c 1
    rw [twoPoint,hu,sub_self,show heat A 0 = 1 by simp [heat],Matrix.mul_one,
      Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm,
      ← Matrix.mul_assoc]
  have hz : twoPoint A D Q 0 = trace (Q * Q * exp A) := by simp [twoPoint,heat]
  rw [hh,hz] at ht
  unfold D at ht
  rw [recoil_trace A ha Q hq]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,trace_sub,trace_smul,smul_eq_mul] at ht ⊢
  linarith only [ht]

lemma recoil_diagonal (ha : A.IsSymm) (f : ι → ℝ) :
    trace (recoil A (diagonal f) * exp A) / 2 = weightLoss A f := by
  rw [recoil_trace A ha _ (isSymm_diagonal f),mul_div_cancel_left₀ _ (by norm_num),
    weightLoss_eq A ha f]
  congr 1
  · rw [← sandwich_trace,sandwich,Matrix.trace_mul_comm _ (diagonal f)]
    simp only [Matrix.mul_assoc]
  unfold sandwich
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem weighted_tangent (ha : A.IsSymm) (hb : B.IsSymm) (f : ι → ℝ) :
    trace (sandwich f (exp A)) + trace ((B - A) * sandwich f (exp A)) -
        weightLoss A f ≤ trace (sandwich f (exp B)) := by
  have hh := operator_tangent A B ha hb _ (isSymm_diagonal f) 0
  have he (M : Matrix ι ι ℝ) : trace (diagonal f * diagonal f * M) = trace (sandwich f M) := by
    rw [sandwich,trace_mul_comm _ (diagonal f),Matrix.mul_assoc]
  have hx : trace (diagonal f * (B-A) * diagonal f * exp A) =
      trace ((B-A) * sandwich f (exp A)) := by
    rw [sandwich,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simpa only [recoil_diagonal A ha,he,hx,sub_zero,neg_zero,Real.exp_zero,one_mul] using hh

theorem gram_tangent (hb : B.IsSymm) {G R : Matrix ι ι ℝ} (hg : G = R * Rᵀ) (c : ℝ) :
    Real.exp c * ((1 - c) * trace G + trace (B * G)) ≤ trace (exp B * G) := by
  let D := B - c • (1 : Matrix ι ι ℝ)
  let L := ((Matrix.traceLinearMap ι ℝ ℝ).comp
    (LinearMap.mulRight ℝ G)).toContinuousLinearMap
  have hd : HasDerivAt (fun t => trace (heat D t * G)) (trace (D * G)) 0 := by
    have hh := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_const' D 0)
    simp only [zero_smul, exp_zero, Matrix.mul_one] at hh
    exact hh
  have hs : D.IsSymm := hb.sub (by simp [Matrix.IsSymm])
  let F (t : ℝ) := heat D (t/2) * R
  have he (x y : ℝ) : trace ((F x)ᵀ * F y) = trace (heat D ((x+y)/2) * G) := by
    unfold F
    rw [transpose_mul,symmetric D hs,Matrix.mul_assoc,← Matrix.mul_assoc (heat D _),
      semigroup,Matrix.trace_mul_comm,Matrix.mul_assoc,hg,add_div]
  have hm (t : ℝ) : 2 * trace (heat D (t/2) * G) ≤
      trace (heat D 0 * G) + trace (heat D t * G) := by
    have h (x : ℝ) : trace ((F x)ᵀ * F x) = trace (heat D x * G) := by
      rw [he,show (x+x)/2 = x by ring]
    rw [← h 0,← h t,← show trace ((F 0)ᵀ * F t) = trace (heat D (t/2) * G) by rw [he,zero_add]]
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,Finset.mul_sum,
      ← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
      linarith only [sq_nonneg (F 0 j i - F t j i)]
  have hh := dyadic_tangent hd hm
  rw [show heat D 0 = 1 by simp [heat], Matrix.one_mul, show heat D 1 =
    Real.exp (-c) • exp B by simpa [heat,D] using heat_shift B c 1,
    Matrix.smul_mul, trace_smul, smul_eq_mul] at hh
  rw [show trace (D * G) = trace (B * G) - c * trace G by
    simp [D, Matrix.sub_mul]] at hh
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)] at hh
  linarith only [hh]

/-- A bound on the instantaneous insertion along the interpolation controls
the difference of the two observed partition functions. -/
theorem insertion_bound (P : Matrix ι ι ℝ) {c : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, trace (P * heat A t * (A - B) * heat B (1 - t)) ≤ c) :
    trace (P * exp A) ≤ trace (P * exp B) + c := by
  let L := ((traceLinearMap ι ℝ ℝ).comp (LinearMap.mulLeft ℝ P)).toContinuousLinearMap
  let f (t : ℝ) := trace (P * (heat A t * heat B (1 - t))) - t*c
  have hd (t : ℝ) : HasDerivAt f (trace (P * heat A t * (A - B) * heat B (1 - t)) - c) t := by
    have hu : HasDerivAt (heat A) (heat A t * A) t := hasDerivAt_exp_smul_const A t
    have hv : HasDerivAt (fun s => heat B (1-s)) (-(B * heat B (1 - t))) t := by
      simpa only [one_smul,neg_smul,Function.comp_def,heat] using!
        (hasDerivAt_exp_smul_const' B (1 - t)).scomp t ((hasDerivAt_id' t).const_sub 1)
    have hw := L.hasFDerivAt.comp_hasDerivAt t (hu.mul hv)
    have hw' : HasDerivAt (fun s => trace (P * (heat A s * heat B (1-s))))
        (trace (P * (heat A t * A * heat B (1 - t) + heat A t * -(B * heat B (1 - t))))) t := hw
    rw [show P * heat A t * (A - B) * heat B (1 - t) =
        P * (heat A t * A * heat B (1 - t) + heat A t * -(B * heat B (1 - t))) by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc,Matrix.mul_neg,← sub_eq_add_neg,Matrix.mul_sub]]
    simpa only [one_mul] using! hw'.sub ((hasDerivAt_id' t).mul_const c)
  have hm : AntitoneOn f (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
    exact fun t ht => sub_nonpos.mpr (h t (interior_subset ht))
  have hh := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simpa [f,heat, sub_le_iff_le_add] using hh

end
end QM.Finite.HeatTrace
