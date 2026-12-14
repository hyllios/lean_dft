/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.HeatWeights

/-!
# Mixing two Hamiltonians by a diagonal measurement

## Main results

* `binary_trace` bounds the partition function of a mixture whose coefficients
  vary with the spin configuration. The error depends on the quadratic
  changes of the coefficients across transitions.
-/
namespace QM.Finite.HeatTrace
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C : Matrix ι ι ℝ} {r : ℝ}

lemma heat_factor (ha : A.IsSymm) :
    exp A = heat A (1/2) * (heat A (1/2))ᵀ := by
  rw [symmetric A ha,semigroup,show (1:ℝ)/2+1/2 = 1 by norm_num,heat,one_smul]

lemma diagonal_positive (ha : A.IsSymm) (i : ι) : 0 ≤ exp A i i := by
  rw [heat_factor ha,Matrix.mul_apply]
  exact sum_nonneg fun k _ => mul_self_nonneg _

lemma heat_cross (ha : A.IsSymm) (i j : ι) : 2 * |exp A i j| ≤ exp A i i + exp A j j := by
  rw [heat_factor ha]
  simp only [Matrix.mul_apply,transpose_apply]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul]
  nlinarith only [sq_nonneg (|heat A (1/2) i k| - |heat A (1/2) j k|),
    sq_abs (heat A (1/2) i k),sq_abs (heat A (1/2) j k)]

/-- A row sum bound on the error in a trial Hamiltonian. -/
lemma row_estimate (ha : A.IsSymm) (hb : B.IsSymm)
    (hr : ∀ i, ∑ j, |B i j| ≤ r) :
    trace (B * exp A) ≤ r * trace (exp A) := by
  let d (i : ι) := exp A i i
  have he (i j : ι) : 2 * (B i j * exp A j i) ≤ |B i j| * d i + |B j i| * d j := by
    rw [show B j i = B i j from congrArg (fun M => M i j) hb.eq]
    have h := le_abs_self (B i j * exp A j i)
    rw [abs_mul] at h
    unfold d
    linarith only [h,mul_le_mul_of_nonneg_left (heat_cross ha j i) (abs_nonneg (B i j))]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => he i j
  simp only [← Finset.mul_sum,sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => |B j i| * d j)] at hh
  have hu : ∑ i, ∑ j, |B i j| * d i ≤ r * trace (exp A) := by
    rw [Matrix.trace,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (diagonal_positive ha i)
  change 2 * trace (B * exp A) ≤ _ at hh
  linarith only [hh,hu]

lemma trial_weight (ha : A.IsSymm) (hb : B.IsSymm) (f : ι → ℝ)
    (hf : ∀ i, f i ^ 2 ≤ 1) (c : ℝ) :
    (1-c) * trace (sandwich f (exp A)) + trace (sandwich f B * exp A) -
      ∑ i, f i ^ 2 * (A * exp A) i i ≤ Real.exp (-c) * trace (exp B) := by
  let H := B - c • (1 : Matrix ι ι ℝ)
  have he : H.IsSymm := hb.sub (by simp [Matrix.IsSymm])
  have hh := weighted_tangent A H ha he f
  have hx : trace (sandwich f (exp H)) ≤ trace (exp H) := by
    rw [sandwich_trace]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (diagonal_positive he i) (hf i)
  have hs : exp H = Real.exp (-c) • exp B := by simpa [H,heat] using heat_shift B c 1
  have ht := hh.trans hx
  have hu : trace (B * sandwich f (exp A)) = trace (sandwich f B * exp A) := by
    unfold sandwich
    simp only [← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm _ (diagonal f)]
    simp only [Matrix.mul_assoc]
  rw [hs,trace_smul,smul_eq_mul,weightLoss_eq A ha,
    Matrix.sub_mul,trace_sub] at ht
  unfold H at ht
  rw [Matrix.sub_mul,trace_sub,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,hu] at ht
  linarith only [ht]


lemma binary_trial (ha : A.IsSymm) (hb : B.IsSymm) (hc : C.IsSymm)
    (f g : ι → ℝ) (hw : ∀ i, f i ^ 2 + g i ^ 2 = 1)
    (he : ∀ i, ∑ j, |(A - (sandwich f B + sandwich g C)) i j| ≤ r) :
    trace (exp A) ≤ Real.exp r * (trace (exp B) + trace (exp C)) := by
  have hh (U : Matrix ι ι ℝ) (hu : U.IsSymm) (v : ι → ℝ) :
      (sandwich v U).IsSymm := by
    simp [sandwich,Matrix.IsSymm,hu.eq,Matrix.mul_assoc]
  have hr := row_estimate ha (ha.sub ((hh _ hb f).add (hh _ hc g))) he
  rw [Matrix.sub_mul,trace_sub,Matrix.add_mul,trace_add] at hr
  have hf := trial_weight ha hb f (fun i => by linarith only [hw i,sq_nonneg (g i)]) (-r)
  have hg := trial_weight ha hc g (fun i => by linarith only [hw i,sq_nonneg (f i)]) (-r)
  have hd (U : Matrix ι ι ℝ) :
      (∑ i, f i ^ 2 * U i i) + (∑ i, g i ^ 2 * U i i) = trace U := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← add_mul,hw,one_mul,diag_apply]
  have ht := add_le_add hf hg
  rw [sandwich_trace,sandwich_trace,sub_add_sub_comm,add_add_add_comm,
    ← mul_add,hd,hd,← mul_add] at ht
  rw [neg_neg] at ht
  linarith only [hr,ht]

private def amplitude (x : ℝ) := Real.sqrt ((1+x)/2)

private lemma amplitude_sq {x : ℝ} (h : |x| ≤ 1 / 2) :
    amplitude x ^ 2 = (1+x)/2 := Real.sq_sqrt (by linarith [(abs_le.mp h).1])

private lemma amplitude_lower {x : ℝ} (h : |x| ≤ 1 / 2) : 1 / 2 ≤ amplitude x :=
  Real.le_sqrt_of_sq_le (by linarith [(abs_le.mp h).1])

private lemma amplitude_error {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |(1 + (x+y)/2)/2 - amplitude x * amplitude y| ≤ (x-y)^2/2 := by
  have hx' := amplitude_sq hx
  have hy' := amplitude_sq hy
  have hs : 1 ≤ amplitude x + amplitude y := by
    linarith [amplitude_lower hx,amplitude_lower hy]
  have he : |amplitude x - amplitude y| ≤ |x-y| := by
    have hh := le_mul_of_one_le_right (abs_nonneg (amplitude x - amplitude y)) hs
    rw [← abs_of_pos (zero_lt_one.trans_le hs),← abs_mul,mul_comm (amplitude x - _),← sq_sub_sq,
      hx',hy',
      show (1+x)/2 - (1+y)/2 = (x-y)*(1/2) by ring,abs_mul,abs_of_pos (by norm_num :
        (0:ℝ) < 1 / 2)] at hh
    linarith only [hh,abs_nonneg (x-y)]
  have hw := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,sq_abs] at hw
  exact abs_le.mpr (by constructor <;>
    linarith only [hw,hx',hy',sq_nonneg (amplitude x - amplitude y),sq_nonneg (x-y)])


/-- Mix two exponents using the mean of the input and output weights. -/
theorem binary_trace (ha : A.IsSymm) (hb : B.IsSymm) (hc : C.IsSymm)
    (u : ι → ℝ) (hu : ∀ i, |u i| ≤ 1 / 2)
    (he : ∀ i j, A i j =
      (1 + (u i + u j) / 2) / 2 * B i j + (1 - (u i + u j) / 2) / 2 * C i j)
    (hB : ∀ i, ∑ j, (u i - u j) ^ 2 * |B i j| ≤ r)
    (hC : ∀ i, ∑ j, (u i - u j) ^ 2 * |C i j| ≤ r) :
    trace (exp A) ≤ Real.exp r * (trace (exp B) + trace (exp C)) := by
  have hn (i : ι) : |-u i| ≤ 1 / 2 := by rw [abs_neg]; exact hu i
  refine binary_trial ha hb hc (fun i => amplitude (u i)) (fun i => amplitude (-u i)) ?_ ?_
  · intro i
    rw [amplitude_sq (hu i),amplitude_sq (hn i)]
    ring
  intro i
  have hh (j : ι) : |(A - (sandwich (fun k => amplitude (u k)) B +
      sandwich (fun k => amplitude (-u k)) C)) i j| ≤
      ((u i-u j) ^ 2 * |B i j| + (u i-u j) ^ 2 * |C i j|)/2 := by
    have hl := amplitude_error (hu i) (hu j)
    have hr := amplitude_error (hn i) (hn j)
    rw [show -u i - -u j = -(u i - u j) by ring,neg_sq] at hr
    simp only [Matrix.sub_apply,Matrix.add_apply,sandwich_apply,he]
    refine le_trans (le_of_eq ?_) ((abs_add_le
      (((1+(u i+u j)/2)/2 - amplitude (u i)*amplitude (u j)) * B i j)
      (((1+(-u i + -u j)/2)/2 - amplitude (-u i)*amplitude (-u j)) * C i j)).trans ?_)
    · congr 1
      ring
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg (B i j)),
      mul_le_mul_of_nonneg_right hr (abs_nonneg (C i j))]
  refine (sum_le_sum (fun j _ => hh j)).trans ?_
  rw [← Finset.sum_div,sum_add_distrib]
  linarith only [hB i,hC i]

end
end QM.Finite.HeatTrace
