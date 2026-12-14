/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Interpolation for mixed heat traces

## Main results

* A trace bound for a short interval of perturbed evolution in a longer
  imaginary-time interval, with no commutation assumption.
* `exit_tangent` compares the weights of an event under two generators
  agreeing on its principal submatrix, with a correction from exits.
-/

namespace QM.Finite.HeatTrace
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ)

def heat (A : Matrix ι ι ℝ) (t : ℝ) := exp (t • A)

lemma semigroup (s t : ℝ) : heat A s * heat A t = heat A (s+t) := by
  unfold heat
  rw [add_smul,Matrix.exp_add_of_commute _ _
    (((Commute.refl A).smul_left s).smul_right t)]

lemma symmetric (ha : A.IsSymm) (t : ℝ) : (heat A t)ᵀ = heat A t := by
  unfold heat
  rw [← Matrix.exp_transpose]
  simp [ha.eq]

private def mixed (b t : ℝ) := trace (heat B t * heat A (b-t))

private def factor (b t : ℝ) := heat B (t/2) * heat A ((b-t)/2)

private lemma inner (ha : A.IsSymm) (hb : B.IsSymm) (b x y : ℝ) :
    trace ((factor A B b x)ᵀ * factor A B b y) = mixed A B b ((x+y)/2) := by
  unfold factor mixed
  rw [Matrix.transpose_mul,symmetric _ ha,symmetric _ hb,← Matrix.mul_assoc,
    Matrix.mul_assoc (heat A _), semigroup,Matrix.mul_assoc,Matrix.trace_mul_comm,
    Matrix.mul_assoc, semigroup]
  ring_nf

private lemma midpoint (ha : A.IsSymm) (hb : B.IsSymm) (b x y : ℝ) :
    2 * mixed A B b ((x+y)/2) ≤ mixed A B b x + mixed A B b y := by
  have hh (t : ℝ) : trace ((factor A B b t)ᵀ * factor A B b t) = mixed A B b t := by
    rw [inner A B ha hb,show (t+t)/2 = t by ring]
  rw [← inner A B ha hb,← hh x,← hh y]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  nlinarith only [sq_nonneg (factor A B b x j i - factor A B b y j i)]

private lemma endpoint_bound (ha : A.IsSymm) (hb : B.IsSymm) {b t : ℝ}
    (ht : 0 ≤ t) (htb : t ≤ b) (h : trace (heat B b) ≤ trace (heat A b)) :
    trace (heat B t * heat A (b-t)) ≤ trace (heat A b) := by
  have hf : Continuous (mixed A B b) := by
    unfold mixed heat
    fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (ht.trans htb)) hf.continuousOn
  apply (hm (show t ∈ Set.Icc (0 : ℝ) b from ⟨ht,htb⟩)).trans
  rcases le_total (2*x) b with hl|hr
  · have hh := midpoint A B ha hb b 0 (2*x)
    rw [show (0+2*x)/2 = x by ring] at hh
    have hz : mixed A B b 0 = trace (heat A b) := by simp [mixed,heat]
    have hu : mixed A B b (2*x) ≤ mixed A B b x :=
      hm (show 2*x ∈ Set.Icc (0 : ℝ) b from ⟨by linarith [hx.1],hl⟩)
    linarith
  · have hh := midpoint A B ha hb b b (2*x-b)
    rw [show (b+(2*x-b))/2 = x by ring] at hh
    have hz : mixed A B b b = trace (heat B b) := by simp [mixed,heat]
    have hu : mixed A B b (2*x-b) ≤ mixed A B b x :=
      hm (show 2*x-b ∈ Set.Icc (0 : ℝ) b from ⟨by linarith, by linarith [hx.2]⟩)
    linarith

lemma heat_shift (c t : ℝ) :
    heat (B - c • (1 : Matrix ι ι ℝ)) t = Real.exp (-(t*c)) • heat B t := by
  have hc : (algebraMap ℝ (Matrix ι ι ℝ)) (exp (-(t*c))) =
      exp ((algebraMap ℝ (Matrix ι ι ℝ)) (-(t*c))) :=
    NormedSpace.map_exp _ (continuous_algebraMap ℝ (Matrix ι ι ℝ)) _
  unfold heat
  rw [smul_sub,smul_smul,sub_eq_add_neg, ← neg_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    ← Algebra.algebraMap_eq_smul_one, ← hc, Algebra.algebraMap_eq_smul_one,
    Matrix.mul_smul,Matrix.mul_one,Real.exp_eq_exp_ℝ]

/-- A cost proportional to total time at the endpoint becomes proportional
to elapsed time for the mixed trace. The matrices need not commute. -/
theorem interpolate (ha : A.IsSymm) (hb : B.IsSymm) {b t c : ℝ}
    (ht : 0 ≤ t) (htb : t ≤ b)
    (h : trace (heat B b) ≤ Real.exp (b * c) * trace (heat A b)) :
    trace (heat B t * heat A (b - t)) ≤ Real.exp (t * c) * trace (heat A b) := by
  have hs : (B - c • (1 : Matrix ι ι ℝ)).IsSymm := by
    unfold Matrix.IsSymm
    simp [hb.eq]
  have he : trace (heat (B - c • (1 : Matrix ι ι ℝ)) b) ≤ trace (heat A b) := by
    rw [heat_shift,Matrix.trace_smul,smul_eq_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h
  have hu := endpoint_bound A _ ha hs ht htb he
  rw [heat_shift,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at hu
  exact hu
private lemma sandwich_entry (ha : A.IsSymm) (K : Matrix ι ι ℝ) (i : ι) :
    (heat A (1/2) * K * heat A (1/2)) i i =
      ∑ j, ∑ k, heat A (1/2) i k * K k j * heat A (1/2) i j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [show heat A (1/2) j i = heat A (1/2) i j from
    congrArg (fun M => M i j) (symmetric A ha (1/2))]

/-- Insert the observation between two half steps. The remaining evolution
uses A alone. A comparison on selected rows at half time and a full-time
partition bound suffice to control the event at any time b ≥ 1. -/
theorem localize (ha : A.IsSymm) (hb : B.IsSymm) {b c d : ℝ} (hlt : 1 ≤ b)
    (pa : ∀ t : ℝ, 0 ≤ t → ∀ i j, 0 ≤ heat A t i j)
    (pb : ∀ i j, 0 ≤ heat B (1/2) i j)
    (hz : trace (heat B b) ≤ Real.exp (b * c) * trace (heat A b))
    (E : Finset ι) (hc : ∀ i ∈ E, ∀ j, Real.exp (d/2) * heat A (1/2) i j ≤ heat B (1/2) i j) :
    ∑ i ∈ E, heat A b i i ≤ Real.exp (c-d) * trace (heat A b) := by
  let K := heat A (b-1)
  have hk (i j : ι) : 0 ≤ K i j := pa _ (sub_nonneg.mpr hlt) i j
  have he : heat A b = heat A (1/2) * K * heat A (1/2) := by
    unfold K
    rw [semigroup,semigroup,show (1/2 : ℝ) + (b-1) + 1/2 = b by ring]
  let L := heat B (1/2) * K * heat B (1/2)
  have hm : Real.exp d * (∑ i ∈ E, heat A b i i) ≤ trace L := by
    rw [Finset.mul_sum,Matrix.trace]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ E) ?_)
    · refine sum_le_sum fun i hi => ?_
      unfold L
      rw [diag_apply,he,sandwich_entry A ha,sandwich_entry B hb]
      simp only [Finset.mul_sum]
      refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      have hp (l : ι) := mul_nonneg (Real.exp_pos (d/2)).le
        (pa (1/2) (by norm_num) i l)
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul (hc i hi k) (hc i hi j) (hp j) (pb i k)) (hk k j)
      rw [mul_mul_mul_comm (Real.exp _) _ (Real.exp _) _, ← Real.exp_add,
        show d/2 + d/2 = d by ring] at hh
      convert hh using 1 <;> ring
    · intro i _ _
      unfold L
      rw [diag_apply,sandwich_entry B hb]
      exact sum_nonneg fun j _ => sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (pb i k) (hk k j)) (pb i j)
  have hu := interpolate A B ha hb zero_le_one hlt hz
  have ht : trace L = trace (heat B 1 * K) := by
    unfold L
    rw [Matrix.trace_mul_cycle,semigroup,show (1/2 : ℝ) + 1/2 = 1 by norm_num]
  rw [ht] at hm
  apply le_of_mul_le_mul_left _ (Real.exp_pos d)
  rw [← mul_assoc, ← Real.exp_add, add_sub_cancel, ← one_mul c]
  exact hm.trans hu

open Filter Topology

/-- Supporting line at zero, using only dyadic subdivisions of the first unit interval. -/
lemma dyadic_tangent {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (hm : ∀ t, 2 * f (t / 2) ≤ f 0 + f t) : f 0 + d ≤ f 1 := by
  let u (n : ℕ) := (1/2 : ℝ)^n
  have hp (n : ℕ) : 0 < u n := by unfold u; positivity
  have hh (n : ℕ) : f (u n) - f 0 ≤ u n * (f 1 - f 0) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [show u (n+1) = u n / 2 by simp [u,pow_succ,div_eq_mul_inv,mul_comm]]
      linarith [hm (u n)]
  have hu : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num), Eventually.of_forall fun n => (hp n).ne'⟩
  have hv : d ≤ f 1 - f 0 := by
    apply le_of_tendsto (hd.tendsto_slope_zero.comp hu)
    filter_upwards with n
    simp only [Function.comp_apply,zero_add,smul_eq_mul]
    exact (inv_mul_le_iff₀ (hp n)).mpr (hh n)
  linarith

private def restricted (E : Finset ι) (t : ℝ) :=
  ∑ i ∈ E, ∑ j ∈ E, heat B t i j * heat A (1-t) j i

private def mask (E : Finset ι) : Matrix ι ι ℝ :=
  diagonal (fun i => if i ∈ E then 1 else 0)

private lemma restricted_trace (E : Finset ι) (t : ℝ) :
    restricted A B E t = trace (mask E * heat B t * mask E * heat A (1-t)) := by
  simp only [restricted,Matrix.trace,diag_apply,Matrix.mul_apply,mask,diagonal_apply,
    ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one]
  simp

/-- Two imaginary-time insertions of a real diagonal observable. -/
def inserted (f : ι → ℝ) (t : ℝ) :=
  trace (diagonal f * heat B t * diagonal f * heat A (1-t))

/-- Two imaginary-time insertions of a real symmetric operator. -/
def twoPoint (Q : Matrix ι ι ℝ) (t : ℝ) := trace (Q * heat B t * Q * heat A (1-t))

lemma operator_mid (ha : A.IsSymm) (hb : B.IsSymm) (Q : Matrix ι ι ℝ) (hq : Q.IsSymm) (t : ℝ) :
    2 * twoPoint A B Q (t/2) ≤ twoPoint A B Q 0 + twoPoint A B Q t := by
  let F (x : ℝ) := heat B (x/2) * Q * heat A ((1-x)/2)
  have he (x y : ℝ) : trace ((F x)ᵀ * F y) = twoPoint A B Q ((x+y)/2) := by
    unfold twoPoint
    unfold F
    rw [Matrix.transpose_mul,Matrix.transpose_mul,symmetric _ ha,symmetric _ hb,
      hq.eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (heat B _),semigroup,Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [semigroup]
    ring_nf
  have hh (x : ℝ) : trace ((F x)ᵀ * F x) = twoPoint A B Q x := by
    rw [he,show (x+x)/2 = x by ring]
  rw [← hh 0,← hh t,← show trace ((F 0)ᵀ * F t) = twoPoint A B Q (t/2) by
    rw [he,zero_add]]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,Finset.mul_sum,
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    nlinarith only [sq_nonneg (F 0 j i - F t j i)]

lemma inserted_mid (ha : A.IsSymm) (hb : B.IsSymm) (f : ι → ℝ) (t : ℝ) :
    2 * inserted A B f (t/2) ≤ inserted A B f 0 + inserted A B f t :=
  operator_mid A B ha hb _ (isSymm_diagonal f) t

private lemma restricted_mid (ha : A.IsSymm) (hb : B.IsSymm) (E : Finset ι) (t : ℝ) :
    2 * restricted A B E (t/2) ≤ restricted A B E 0 + restricted A B E t := by
  simp only [restricted_trace]
  exact inserted_mid A B ha hb _ t

/-- Gibbs weight of exchanges from the event E to its complement. -/
def exitFlux (E : Finset ι) :=
  ∑ i ∈ E, ∑ j ∈ univ \ E, A i j * exp A j i

lemma heat_pair_deriv (i j : ι) : HasDerivAt (fun t => heat B t i j * heat A (1-t) j i)
    (B i j * exp A j i - (1 : Matrix ι ι ℝ) i j * (A * exp A) j i) 0 := by
  let L (i j : ι) := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hl : HasDerivAt (fun t => heat B t i j) (B i j) 0 := by
    have hh := (L i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_const' B 0)
    simp only [zero_smul,exp_zero,Matrix.mul_one] at hh
    exact hh
  have hr : HasDerivAt (fun t => heat A (1-t) j i) (-(A * exp A) j i) 0 := by
    have hh := (L j i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_exp_smul_const' A (1-0)).scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_sub 1))
    simp only [sub_zero,neg_smul,one_smul] at hh
    exact hh
  simpa [heat,sub_eq_add_neg] using! hl.mul hr

private lemma restricted_deriv (E : Finset ι) :
    HasDerivAt (restricted A B E)
      (∑ i ∈ E, ((∑ j ∈ E, B i j * exp A j i) - (A * exp A) i i)) 0 := by
  apply HasDerivAt.fun_sum
  intro i hi
  simpa [sum_sub_distrib,Matrix.one_apply,ite_mul,hi] using
    (HasDerivAt.fun_sum (u := E) (fun j _ => heat_pair_deriv A B i j))

/-- The restricted trace comparison also applies when the generators differ
inside the event. In that case the internal gain is retained explicitly. -/
theorem restricted_tangent (ha : A.IsSymm) (hb : B.IsSymm) (E : Finset ι) (c : ℝ) :
    (1+c) * (∑ i ∈ E, exp A i i) +
      (∑ i ∈ E, ∑ j ∈ E, (B i j - A i j) * exp A j i) - exitFlux A E ≤
      Real.exp c * ∑ i ∈ E, exp B i i := by
  let D := B - (-c) • (1 : Matrix ι ι ℝ)
  have hs : D.IsSymm := by unfold D Matrix.IsSymm; simp [hb.eq]
  have hh := dyadic_tangent (restricted_deriv A D E) (restricted_mid A D ha hs E)
  have h₀ : restricted A D E 0 = ∑ i ∈ E, exp A i i := by
    unfold restricted
    apply sum_congr rfl
    intro i hi
    simp [heat,Matrix.one_apply,ite_mul,hi]
  have h₁ : restricted A D E 1 = Real.exp c * ∑ i ∈ E, exp B i i := by
    unfold restricted D
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [heat_shift]
    simp [show heat A 0 = 1 by simp [heat],show heat B 1 = exp B by simp [heat],
      Matrix.one_apply,mul_ite,hi]
  have hrow (i : ι) (hi : i ∈ E) :
      (∑ j ∈ E, D i j * exp A j i) - (A * exp A) i i =
        c * exp A i i + (∑ j ∈ E, (B i j - A i j) * exp A j i) -
          ∑ j ∈ univ \ E, A i j * exp A j i := by
    have hu : ∑ j ∈ E, D i j * exp A j i =
        (∑ j ∈ E, B i j * exp A j i) + c * exp A i i := by
      simp [D,Matrix.one_apply,ite_mul,mul_ite,add_mul,sum_add_distrib,hi]
    rw [hu,Matrix.mul_apply,← sum_sdiff (subset_univ E)]
    simp only [sub_mul,sum_sub_distrib]
    ring
  rw [h₀,h₁,sum_congr rfl hrow,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at hh
  unfold exitFlux
  linarith

/-- If two symmetric generators agree inside E, the exchange flux across
its boundary controls the loss in the restricted heat trace. The real
parameter c is a freely chosen scalar shift of the second generator. -/
theorem exit_tangent (ha : A.IsSymm) (hb : B.IsSymm) (E : Finset ι)
    (he : ∀ i ∈ E, ∀ j ∈ E, B i j = A i j) (c : ℝ) :
    (1+c) * (∑ i ∈ E, exp A i i) - exitFlux A E ≤
      Real.exp c * ∑ i ∈ E, exp B i i := by
  have hz : (∑ i ∈ E, ∑ j ∈ E, (B i j - A i j) * exp A j i) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => by simp [he i hi j hj]
  simpa only [hz,add_zero] using restricted_tangent A B ha hb E c

end
end QM.Finite.HeatTrace
