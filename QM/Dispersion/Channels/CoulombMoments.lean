/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.HydrogenInteraction
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Uniform square-Coulomb moments of the two-atom density

A translated inverse-square singularity is integrable on the unit ball in
three dimensions. Splitting at distance one gives uniform bounds, including
the moving electron-electron singularity.
-/

namespace QM.Dispersion
open MeasureTheory Set Real Filter
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "vol₂" => (Measure.prod (volume : Measure E) volume)

noncomputable def atomicWeight (k : ℕ) (x : E) := slaterMoment 0 x * (1+‖x‖)^k

theorem atomicWeight_integrable (k : ℕ) : Integrable (atomicWeight k) := integrable_slaterMoment_one_add_norm 0 k

private lemma weight_nn (k : ℕ) (x : E) : 0 ≤ atomicWeight k x :=
  mul_nonneg (slaterMoment_nonneg ..) (by positivity)

private lemma weight_bound (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, atomicWeight k x ≤ B := by
  refine ⟨(k.factorial:ℝ)*exp 1/π,by positivity,fun x => ?_⟩
  have h := Real.pow_div_factorial_le_exp (1+‖x‖) (show 0 ≤ 1+‖x‖ by positivity) k
  have h' := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp h
  have b := mul_le_mul_of_nonneg_right h' (exp_pos (-(2*‖x‖))).le
  have e : exp (1+‖x‖)*exp (-(2*‖x‖)) ≤ exp 1 := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [norm_nonneg x])
  have c := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (k.factorial:ℝ))
  simp only [atomicWeight,slaterMoment,pow_zero,one_mul]
  rw [div_mul_eq_mul_div,neg_mul]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  linarith only [b,c]

private noncomputable def localKernel (x : E) : ℝ := (Metric.ball (0:E) 1).indicator (fun y => (‖y‖⁻¹)^2) x

private lemma kernel_pos (x : E) : 0 ≤ localKernel x := indicator_nonneg (fun _ _ => sq_nonneg _) _

private lemma kernel_int : Integrable localKernel := by
  apply IntegrableOn.integrable_indicator _ Metric.isOpen_ball.measurableSet
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by norm_num)
  · filter_upwards with x
    simp [Real.rpow_neg (norm_nonneg _)]
  · fun_prop

/-- All translated inverse-square potentials have uniformly bounded moments
against a polynomial times the atomic 1s density. -/
theorem atomicWeight_coulomb_sq (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : E,
      Integrable (fun x => atomicWeight k x * (‖x-c‖⁻¹)^2) ∧
      (∫ x, atomicWeight k x * (‖x-c‖⁻¹)^2) ≤ B := by
  obtain ⟨M,hM,hw⟩ := weight_bound k
  refine ⟨(∫ x, atomicWeight k x) + M * ∫ x, localKernel x,
    add_nonneg (integral_nonneg (weight_nn k)) (mul_nonneg hM (integral_nonneg kernel_pos)),fun c => ?_⟩
  have mp := measurePreserving_sub_right volume c
  have emb := (Homeomorph.subRight c).measurableEmbedding
  have hk : Integrable (fun x => localKernel (x-c)) := (mp.integrable_comp_emb emb).2 kernel_int
  have hi := (atomicWeight_integrable k).add (hk.const_mul M)
  have major (x : E) : atomicWeight k x * (‖x-c‖⁻¹)^2 ≤ atomicWeight k x + M * localKernel (x-c) := by
    by_cases h : x-c ∈ Metric.ball (0:E) 1
    · rw [localKernel,indicator_of_mem h]
      exact (mul_le_mul_of_nonneg_right (hw x) (sq_nonneg _)).trans (le_add_of_nonneg_left (weight_nn k x))
    · rw [localKernel,indicator_of_notMem h,mul_zero,add_zero]
      have hd : 1 ≤ ‖x-c‖ := le_of_not_gt (by simpa only [Metric.mem_ball,dist_zero_right] using h)
      have hh : ‖x-c‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd
      exact mul_le_of_le_one_right (weight_nn k x) (by nlinarith [inv_nonneg.mpr (norm_nonneg (x-c))])
  have integr : Integrable (fun x => atomicWeight k x * (‖x-c‖⁻¹)^2) := by
    apply hi.mono' (by unfold atomicWeight slaterMoment; fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nn ..) (sq_nonneg _))]
    exact major x
  refine ⟨integr,?_⟩
  have b := integral_mono integr hi major
  simpa only [Pi.add_apply,integral_add (atomicWeight_integrable k) (hk.const_mul M),
    integral_const_mul,mp.integral_comp emb localKernel] using b

/-- Product of two polynomially weighted atomic densities. -/
noncomputable def pairWeight (k : ℕ) (p : E × E) := atomicWeight k p.1 * atomicWeight k p.2

theorem pairWeight_integrable (k : ℕ) : Integrable (pairWeight k) vol₂ :=
  (atomicWeight_integrable k).mul_prod (atomicWeight_integrable k)

theorem pairWeight_nonneg (k : ℕ) (p : E × E) : 0 ≤ pairWeight k p := mul_nonneg (weight_nn ..) (weight_nn ..)

private lemma moving_kernel (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : E → E, Measurable c →
      let f := fun p : E × E => pairWeight k p * (‖p.2-c p.1‖⁻¹)^2
      Integrable f vol₂ ∧ (∫ p, f p ∂vol₂) ≤ B := by
  obtain ⟨M,hM,hw⟩ := atomicWeight_coulomb_sq k
  refine ⟨M*∫ x, atomicWeight k x,mul_nonneg hM (integral_nonneg (weight_nn k)),fun c hc => ?_⟩
  intro f
  have meas : AEStronglyMeasurable f vol₂ := by dsimp [f,pairWeight,atomicWeight,slaterMoment]; fun_prop
  have nn (p : E × E) : 0 ≤ f p := mul_nonneg (pairWeight_nonneg ..) (sq_nonneg _)
  have row (x : E) : Integrable (fun y => f (x,y)) := by
    simpa only [f,pairWeight,mul_assoc] using (hw (c x)).1.const_mul (atomicWeight k x)
  have le (x : E) : (∫ y, f (x,y)) ≤ M*atomicWeight k x := by
    simp only [f,pairWeight,mul_assoc,integral_const_mul]
    simpa only [mul_comm M] using mul_le_mul_of_nonneg_left (hw (c x)).2 (weight_nn k x)
  have integ : Integrable f vol₂ := by
    apply (integrable_prod_iff meas).2
    refine ⟨Eventually.of_forall row,((atomicWeight_integrable k).const_mul M).mono'
      meas.norm.integral_prod_right' ?_⟩
    filter_upwards with x
    simp_rw [Real.norm_of_nonneg (nn _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun y => nn (x,y))]
    exact le x
  refine ⟨integ,?_⟩
  rw [integral_prod f integ,← integral_const_mul]
  exact integral_mono integ.integral_prod_left ((atomicWeight_integrable k).const_mul M) le

/-- All four interatomic Coulomb terms together have uniformly bounded
squared norm even at their moving singularities. -/
theorem interatomicCoulomb_weighted_sq (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ), 1 ≤ R → ∀ n : E,
      Integrable (fun p => pairWeight k p * (interatomicCoulomb R n p)^2) vol₂ ∧
      (∫ p, pairWeight k p * (interatomicCoulomb R n p)^2 ∂vol₂) ≤ B := by
  obtain ⟨M,hM,hw⟩ := moving_kernel k
  let W := pairWeight k
  let m := ∫ p, W p ∂vol₂
  refine ⟨4*(m+3*M),by have hm : 0 ≤ m := integral_nonneg (pairWeight_nonneg k); positivity,fun R hr n => ?_⟩
  let z := R • n
  let A (p : E × E) := W p * (‖p.2-(p.1-z)‖⁻¹)^2
  let D (p : E × E) := W p * (‖p.2-(-z)‖⁻¹)^2
  let G (p : E × E) := W p * (‖p.1-z‖⁻¹)^2
  have a := hw (fun x => x-z) (by fun_prop)
  have d := hw (fun _ => -z) measurable_const
  have g := hw (fun _ => z) measurable_const
  change Integrable A vol₂ ∧ _ ≤ M at a
  change Integrable D vol₂ ∧ _ ≤ M at d
  let g' (p : E × E) := W p * (‖p.2-z‖⁻¹)^2
  change Integrable g' vol₂ ∧ _ ≤ M at g
  have sw (p : E × E) : g' p.swap = G p := by simp [g',G,W,pairWeight,mul_comm]
  have gi : Integrable G vol₂ := g.1.swap.congr (Eventually.of_forall sw)
  have gv : (∫ p, G p ∂vol₂) ≤ M := by
    calc _ = ∫ p, g' p.swap ∂vol₂ := integral_congr_ae (Eventually.of_forall fun p => (sw p).symm)
         _ ≤ M := (integral_prod_swap g').le.trans g.2
  let major (p : E × E) := 4*(W p+A p+D p+G p)
  have hi : Integrable major vol₂ := ((((pairWeight_integrable k).add a.1).add d.1).add gi).const_mul 4
  have bd (p : E × E) : W p * (interatomicCoulomb R n p)^2 ≤ major p := by
    have hh : z+(p.2-p.1) = p.2-(p.1-z) := by abel
    have he : z+p.2 = p.2-(-z) := by abel
    change W p*(1/R + 1/‖z+(p.2-p.1)‖ - 1/‖z-p.1‖ - 1/‖z+p.2‖)^2 ≤ _
    rw [hh,he,norm_sub_rev z p.1]
    have one : (1/R)^2 ≤ 1 := by
      rw [one_div]
      exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hr)) (inv_le_one_of_one_le₀ hr)
    have sq4 (a b c d : ℝ) : (a+b-c-d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
      nlinarith only [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (a+d),sq_nonneg (b+c),sq_nonneg (b+d),sq_nonneg (c-d)]
    have h := mul_le_mul_of_nonneg_left (sq4 (1/R) (1/‖p.2-(p.1-z)‖) (1/‖p.1-z‖) (1/‖p.2- -z‖)) (pairWeight_nonneg k p)
    dsimp [major,A,D,G]
    simp only [one_div] at h one ⊢
    nlinarith only [h,mul_le_mul_of_nonneg_left one (pairWeight_nonneg k p)]
  have fi : Integrable (fun p => W p * (interatomicCoulomb R n p)^2) vol₂ := by
    apply hi.mono' (by dsimp [W,pairWeight,atomicWeight,slaterMoment,interatomicCoulomb]; fun_prop)
    filter_upwards with p
    rw [Real.norm_of_nonneg (mul_nonneg (pairWeight_nonneg ..) (sq_nonneg _))]
    exact bd p
  refine ⟨fi,(integral_mono fi hi bd).trans ?_⟩
  have wi : Integrable W vol₂ := pairWeight_integrable k
  change (∫ p, 4*(W p+A p+D p+G p) ∂vol₂) ≤ _
  rw [integral_const_mul,integral_add (f := fun p => W p + A p + D p) ((wi.add a.1).add d.1) gi,
    integral_add (f := fun p => W p + A p) (wi.add a.1) d.1,integral_add wi a.1]
  change 4*(m+_+_+_) ≤ _
  linarith only [a.2,d.2,gv]

end QM.Dispersion
