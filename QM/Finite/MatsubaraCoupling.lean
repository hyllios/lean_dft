/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Matsubara
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Small-coupling expansion of the Matsubara Green's function

## Main results

* `exists_matsubaraCoupling_radius` gives one disc of absolute Taylor convergence for all
  imaginary times and observable pairs.
* `matsubaraCoupling_eq_real` identifies the quotient with the physical thermal trace.
* `matsubaraCoupling_coefficients` gives the normalized coefficients through second order.
* `matsubaraCoupling_coeff_one` writes the first-order coefficient as the imaginary-time integral
  of the connected correlation of the perturbation with the two observables.
* `matsubaraCoupling_coeff_two` evaluates the quadratic coefficient with ordered Duhamel insertions
  on the two imaginary-time intervals and the partition-function corrections.
-/

namespace QM.Finite

open Matrix Complex Filter Topology
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private noncomputable def thermalEvolution (H V : Matrix d d ℂ) (s : ℝ) (z : ℂ) :=
  NormedSpace.exp ((-(s : ℂ)) • (H + z • V))

/-- Partition function continued in the complex coupling of the perturbation. -/
noncomputable def couplingPartition (H V : Matrix d d ℂ) (β : ℝ) (z : ℂ) : ℂ :=
  trace (thermalEvolution H V β z)

/-- Unnormalized ordered trace with the Matsubara minus sign. -/
noncomputable def couplingNumerator (H V A B : Matrix d d ℂ) (β τ : ℝ) (z : ℂ) : ℂ :=
  -trace (thermalEvolution H V (β - τ) z * A * thermalEvolution H V τ z * B)

/-- Complex coupling continuation of the nonnegative-time branch wherever the partition
function is nonzero. -/
noncomputable def matsubaraCoupling (H V A B : Matrix d d ℂ) (β τ : ℝ) (z : ℂ) : ℂ :=
  couplingNumerator H V A B β τ z / couplingPartition H V β z

/-- Coefficient of the nth power of the coupling in the Taylor expansion at zero. -/
noncomputable def couplingCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / n.factorial

private lemma analytic_evolution (H V : Matrix d d ℂ) (s : ℝ) (z : ℂ) :
    AnalyticAt ℂ (thermalEvolution H V s) z := by
  have ha : AnalyticAt ℂ (fun w : ℂ => (-(s : ℂ)) • (H + w • V)) z := by fun_prop
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ha

private lemma analytic_trace {f : ℂ → Matrix d d ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => trace (f w)) z :=
  ((Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap.analyticAt (f z)).comp hf

private lemma analytic_partition (H V : Matrix d d ℂ) (β : ℝ) (z : ℂ) :
    AnalyticAt ℂ (couplingPartition H V β) z :=
  analytic_trace (analytic_evolution H V β z)

private lemma analytic_numerator (H V A B : Matrix d d ℂ) (β τ : ℝ) (z : ℂ) :
    AnalyticAt ℂ (couplingNumerator H V A B β τ) z :=
  (analytic_trace ((((analytic_evolution H V (β - τ) z).mul analyticAt_const).mul
    (analytic_evolution H V τ z)).mul analyticAt_const)).neg

private lemma partition_real (H V : Matrix d d ℂ) (β g : ℝ)
    (hK : (H + (g : ℂ) • V).IsHermitian) :
    couplingPartition H V β g = (partitionFn (H + (g : ℂ) • V) β : ℂ) := by
  simpa only [couplingPartition, thermalEvolution, boltzmann_eq_exp hK, Complex.ofReal_neg] using
    trace_boltzmann hK β

private lemma partition_zero_ne [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V : Matrix d d ℂ) (β : ℝ) : couplingPartition H V β 0 ≠ 0 := by
  have h := partition_real H V β 0 (by simpa using hH)
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
  rw [h]
  exact_mod_cast (partitionFn_pos hH β).ne'

/-- For real coupling the quotient reproduces the nonnegative-time Matsubara branch. -/
theorem matsubaraCoupling_eq_real {H V : Matrix d d ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) (A B : Matrix d d ℂ) (β g : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (ζ : ℂ) :
    matsubaraCoupling H V A B β τ g = matsubaraGreen (H + (g : ℂ) • V) β ζ A B τ := by
  let K := H + (g : ℂ) • V
  have hK : K.IsHermitian := hH.add (hV.smul (by simp [IsSelfAdjoint]))
  rw [matsubaraCoupling, partition_real H V β g hK, matsubaraGreen, ite_eq_left hτ,
    heisIm_eq_exp, gibbs_eq_exp hK]
  simp only [couplingNumerator, thermalEvolution, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_sub]
  rw [← Matrix.mul_assoc _ (NormedSpace.exp ((τ : ℂ) • K) * A) _, ← Matrix.mul_assoc,
    exp_smul_mul_exp_smul, show -(β : ℂ) + τ = -((β : ℂ) - τ) by ring]
  ring

/-- One disc around zero works for all observables and imaginary times. On it the
partition function is nonzero and the normalized Taylor series converges absolutely. -/
theorem exists_matsubaraCoupling_radius [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V : Matrix d d ℂ) (β : ℝ) : ∃ r : ℝ, 0 < r ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, couplingPartition H V β z ≠ 0) ∧
      ∀ (A B : Matrix d d ℂ) (τ : ℝ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) r →
        let G := matsubaraCoupling H V A B β τ
        HasSum (fun n => couplingCoeff G n * z ^ n) (G z) ∧
          Summable (fun n => ‖couplingCoeff G n * z ^ n‖) := by
  have he := (analytic_partition H V β 0).continuousAt.eventually_ne (partition_zero_ne hH V β)
  obtain ⟨r, hr, hZ⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, hr, hZ, ?_⟩
  intro A B τ z hz
  let G := matsubaraCoupling H V A B β τ
  have hd : DifferentiableOn ℂ G (Metric.ball 0 r) := fun w hw =>
    ((analytic_numerator H V A B β τ w).div (analytic_partition H V β w)
      (hZ hw)).differentiableAt.differentiableWithinAt
  have hs : HasSum (fun n => couplingCoeff G n * z ^ n) (G z) := by
    simpa only [couplingCoeff, div_eq_mul_inv, sub_zero, smul_eq_mul, mul_comm, mul_left_comm,
      mul_assoc] using Complex.hasSum_taylorSeries_on_ball hd hz
  exact ⟨hs, hs.summable.norm⟩

/-- Taylor coefficients of the normalized thermal trace, up to quadratic order. -/
theorem matsubaraCoupling_coefficients [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V A B : Matrix d d ℂ) (β τ : ℝ) :
    let Z := couplingCoeff (couplingPartition H V β)
    let N := couplingCoeff (couplingNumerator H V A B β τ)
    let G := couplingCoeff (matsubaraCoupling H V A B β τ)
    G 0 = N 0 / Z 0 ∧ G 1 = (N 1 - Z 1 * G 0) / Z 0 ∧
      G 2 = (N 2 - Z 1 * G 1 - Z 2 * G 0) / Z 0 := by
  let Z := couplingPartition H V β
  let N := couplingNumerator H V A B β τ
  let G := matsubaraCoupling H V A B β τ
  have hZ : Z 0 ≠ 0 := partition_zero_ne hH V β
  have az := analytic_partition H V β 0
  have ag : AnalyticAt ℂ G 0 := (analytic_numerator H V A B β τ 0).div az hZ
  have prod : Z * G =ᶠ[𝓝 0] N := by
    filter_upwards [az.continuousAt.eventually_ne hZ] with z hz
    exact mul_div_cancel₀ (N z) hz
  have coeff (n : ℕ) := (iteratedDeriv_mul (n := n) (f := Z) (g := G) az.contDiffAt
    ag.contDiffAt).symm.trans (prod.iteratedDeriv_eq n)
  have h1 := coeff 1
  have h2 := coeff 2
  norm_num [Finset.sum_range_succ, Nat.choose] at h1 h2
  change couplingCoeff G 0 = couplingCoeff N 0 / couplingCoeff Z 0 ∧
    couplingCoeff G 1 = (couplingCoeff N 1 - couplingCoeff Z 1 * couplingCoeff G 0) /
    couplingCoeff Z 0 ∧ couplingCoeff G 2 = (couplingCoeff N 2 - couplingCoeff Z 1 *
      couplingCoeff G 1 - couplingCoeff Z 2 * couplingCoeff G 0) / couplingCoeff Z 0
  norm_num [couplingCoeff, Nat.factorial]
  refine ⟨rfl, (eq_div_iff hZ).mpr ?_, (eq_div_iff hZ).mpr ?_⟩
  · linear_combination h1
  · linear_combination h2 / 2

/-! ### First order -/

/-- `e^{-sM}` as a function of real imaginary time. -/
private noncomputable def ev (M : Matrix d d ℂ) (s : ℝ) : Matrix d d ℂ :=
  NormedSpace.exp ((-(s : ℂ)) • M)

private lemma continuous_exp' : Continuous (NormedSpace.exp : Matrix d d ℂ → Matrix d d ℂ) :=
  continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

private lemma ev_eq (M : Matrix d d ℂ) (s : ℝ) : ev M s = NormedSpace.exp ((s : ℂ) • -M) := by
  simp [ev, smul_neg, neg_smul]

private lemma hasDerivAt_ev (M : Matrix d d ℂ) (s : ℝ) :
    HasDerivAt (ev M) (ev M s * -M) s := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-M) (s : ℂ)).scomp s
    Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def, ofRealCLM_apply, ← ev_eq, Complex.ofReal_one, one_smul] using h

private lemma hasDerivAt_ev' (M : Matrix d d ℂ) (s : ℝ) :
    HasDerivAt (ev M) (-M * ev M s) s := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-M) (s : ℂ)).scomp s
    Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def, ofRealCLM_apply, ← ev_eq, Complex.ofReal_one, one_smul] using h

private lemma continuous_ev (M : Matrix d d ℂ) : Continuous (ev M) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_ev M s).continuousAt

private lemma ev_zero (M : Matrix d d ℂ) : ev M 0 = 1 := by simp [ev]

private lemma ev_mul_ev (M : Matrix d d ℂ) (a b : ℝ) : ev M a * ev M b = ev M (a + b) := by
  simp only [ev]
  rw [exp_smul_mul_exp_smul]
  congr 2
  push_cast
  ring

private lemma ev_mul_ev_assoc (M : Matrix d d ℂ) (a b : ℝ) (X : Matrix d d ℂ) :
    ev M a * (ev M b * X) = ev M (a + b) * X := by
  rw [← Matrix.mul_assoc, ev_mul_ev]

/-- Duhamel's formula in imaginary time:
`e^{-s(M+P)} - e^{-sM} = -∫₀^s e^{-(s-u)M} P e^{-u(M+P)} du`. -/
private lemma ev_add_sub (M P : Matrix d d ℂ) (s : ℝ) :
    ev (M + P) s - ev M s = -∫ u in (0 : ℝ)..s, ev M (s - u) * P * ev (M + P) u := by
  have hd (u : ℝ) : HasDerivAt (fun u => ev M (s - u) * ev (M + P) u)
      (-(ev M (s - u) * P * ev (M + P) u)) u := by
    have h1 := (hasDerivAt_ev M (s - u)).scomp u ((hasDerivAt_id u).const_sub s)
    have h2 := hasDerivAt_ev' (M + P) u
    refine (h1.mul h2).congr_deriv ?_
    simp only [Function.comp_apply, neg_smul, one_smul, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hc : Continuous fun u => -(ev M (s - u) * P * ev (M + P) u) := by
    have := continuous_ev M; have := continuous_ev (M + P); fun_prop
  rw [← intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable _ _)]
  simp [ev_zero]

/-- First-order variation of `e^{-s(H+zV)}` at `z = 0`. -/
private lemma hasDerivAt_ev_coupling (H V : Matrix d d ℂ) (s : ℝ) :
    HasDerivAt (fun z : ℂ => ev (H + z • V) s)
      (-∫ u in (0 : ℝ)..s, ev H (s - u) * V * ev H u) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  let I : ℂ → Matrix d d ℂ := fun z => ∫ u in (0 : ℝ)..s, ev H (s - u) * V * ev (H + z • V) u
  have hI : Continuous I := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z u => ev H (s - u) * V * ev (H + z • V) u) ?_ 0 s
    have he : Continuous fun p : ℂ × ℝ => ev (H + p.1 • V) p.2 :=
      continuous_exp'.comp (by fun_prop)
    have := continuous_ev H
    exact ((this.comp (by fun_prop)).mul continuous_const).mul he
  have hs : slope (fun z : ℂ => ev (H + z • V) s) 0 =ᶠ[𝓝[≠] 0] fun z => -I z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h := ev_add_sub H (z • V) s
    simp only [Matrix.mul_smul, Matrix.smul_mul, intervalIntegral.integral_smul] at h
    rw [slope_def_module, sub_zero, zero_smul, add_zero, h, smul_neg, smul_smul,
      inv_mul_cancel₀ hz, one_smul]
  refine Tendsto.congr' hs.symm ?_
  have h0 : -I 0 = -∫ u in (0 : ℝ)..s, ev H (s - u) * V * ev H u := by simp [I]
  rw [← h0]
  exact (hI.neg.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The trace functional `X ↦ tr(P X Q)`. -/
private noncomputable def traceCLM (P Q : Matrix d d ℂ) : Matrix d d ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((traceLinearMap d ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ P) ∘ₗ (LinearMap.mulRight ℂ Q))

private lemma traceCLM_apply (P Q X : Matrix d d ℂ) : traceCLM P Q X = trace (P * (X * Q)) :=
  rfl

private lemma trace_integral (P Q : Matrix d d ℂ) {f : ℝ → Matrix d d ℂ} (hf : Continuous f)
    (a b : ℝ) :
    trace (P * ((∫ u in a..b, f u) * Q)) = ∫ u in a..b, trace (P * (f u * Q)) := by
  rw [← traceCLM_apply, ← (traceCLM P Q).intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]
  rfl

private lemma heisIm_ev (H X : Matrix d d ℂ) (u : ℝ) : heisIm H u X = ev H (-u) * X * ev H u := by
  simp [heisIm_eq_exp, ev]

private lemma coeff_zero (f : ℂ → ℂ) : couplingCoeff f 0 = f 0 := by simp [couplingCoeff]

private lemma coeff_one {f : ℂ → ℂ} {f' : ℂ} (h : HasDerivAt f f' 0) : couplingCoeff f 1 = f' := by
  simp [couplingCoeff, h.deriv]

/-- **First-order coefficient.** The linear coefficient of the coupling expansion is the
imaginary-time integral of the connected correlation of the perturbation with the
two observables. For `0 ≤ τ ≤ β` the two integrals combine into
`∫₀^β (⟨T V(u) A(τ) B⟩₀ - ⟨V⟩₀ ⟨A(τ) B⟩₀) du`. -/
theorem matsubaraCoupling_coeff_one [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V A B : Matrix d d ℂ) (β τ : ℝ) :
    couplingCoeff (matsubaraCoupling H V A B β τ) 1 =
      (∫ u in τ..β, trace (gibbs H β * heisIm H u V * heisIm H τ A * B)) +
      (∫ u in (0 : ℝ)..τ, trace (gibbs H β * heisIm H τ A * heisIm H u V * B)) -
      β * trace (gibbs H β * V) * trace (gibbs H β * heisIm H τ A * B) := by
  obtain ⟨h0, h1, -⟩ := matsubaraCoupling_coefficients hH V A B β τ
  set Z : ℂ := trace (ev H β)
  have hZ : couplingPartition H V β 0 = Z := by
    simp only [couplingPartition, thermalEvolution, Z, ev, zero_smul, add_zero]
  have hZ0 : Z ≠ 0 := hZ ▸ partition_zero_ne hH V β
  have hP : (partitionFn H β : ℂ) = Z := by
    have h := partition_real H V β 0 (by simpa using hH)
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
    rw [← h, hZ]
  have hgibbs : gibbs H β = Z⁻¹ • ev H β := by
    rw [gibbs, hP, boltzmann_eq_exp hH]
    simp [ev]
  have hE (s : ℝ) : HasDerivAt (fun z : ℂ => ev (H + z • V) s)
      (-∫ u in (0 : ℝ)..s, ev H (s - u) * V * ev H u) 0 :=
    hasDerivAt_ev_coupling H V s
  have hcont (s : ℝ) : Continuous fun u => ev H (s - u) * V * ev H u := by
    have := continuous_ev H; fun_prop
  let trCLM := (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap
  -- coefficients of the partition function
  have hZc0 : couplingCoeff (couplingPartition H V β) 0 = Z := by rw [coeff_zero, hZ]
  have hZ1 : couplingCoeff (couplingPartition H V β) 1 = -(β * trace (ev H β * V)) := by
    refine coeff_one ((trCLM.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hE β)).congr_deriv ?_)
    change trace (-∫ u in (0 : ℝ)..β, ev H (β - u) * V * ev H u) = _
    have h := trace_integral 1 1 (hcont β) 0 β
    simp only [Matrix.one_mul, Matrix.mul_one] at h
    rw [trace_neg, h]
    have hc : ∀ u ∈ Set.uIcc (0 : ℝ) β,
        trace (ev H (β - u) * V * ev H u) = trace (ev H β * V) := fun u _ => by
      rw [trace_mul_cycle, ev_mul_ev, add_sub_cancel]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul]
  -- coefficients of the numerator
  have hN0 : couplingCoeff (couplingNumerator H V A B β τ) 0 =
      -trace (ev H (β - τ) * (A * (ev H τ * B))) := by
    rw [coeff_zero]
    simp only [couplingNumerator, thermalEvolution, ev, zero_smul, add_zero, Matrix.mul_assoc]
  have hN1 : couplingCoeff (couplingNumerator H V A B β τ) 1 =
      (∫ w in (0 : ℝ)..β - τ, trace (ev H (β - τ - w) * (V * (ev H w * (A * (ev H τ * B)))))) +
      ∫ u in (0 : ℝ)..τ, trace (ev H (β - τ) * (A * (ev H (τ - u) * (V * (ev H u * B))))) := by
    have h := (((hE (β - τ)).mul_const A).mul (hE τ)).mul_const B
    refine coeff_one (((trCLM.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h).neg).congr_deriv ?_)
    change -trace (((-∫ u in (0 : ℝ)..β - τ, ev H (β - τ - u) * V * ev H u) * A *
      ev (H + (0 : ℂ) • V) τ + ev (H + (0 : ℂ) • V) (β - τ) * A *
      (-∫ u in (0 : ℝ)..τ, ev H (τ - u) * V * ev H u)) * B) = _
    have e1 := trace_integral 1 (A * (ev H τ * B)) (hcont (β - τ)) 0 (β - τ)
    have e2 := trace_integral (ev H (β - τ) * A) B (hcont τ) 0 τ
    simp only [Matrix.one_mul, Matrix.mul_assoc] at e1 e2
    simp only [zero_smul, add_zero, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, trace_add,
      trace_neg, neg_add, neg_neg, Matrix.mul_assoc, e1, e2]
  -- the Gibbs-state expressions
  have T1 : (∫ u in τ..β, trace (gibbs H β * heisIm H u V * heisIm H τ A * B)) = Z⁻¹ *
      ∫ w in (0 : ℝ)..β - τ, trace (ev H (β - τ - w) * (V * (ev H w * (A * (ev H τ * B))))) := by
    simp only [hgibbs, heisIm_ev, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc,
      ev_mul_ev_assoc]
    rw [intervalIntegral.integral_const_mul]
    refine congrArg (Z⁻¹ * ·) ?_
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := β - τ)
      (fun u => trace (ev H (β + -u) * (V * (ev H (u + -τ) * (A * (ev H τ * B)))))) τ
    rw [add_zero, add_sub_cancel] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [show β + -(τ + w) = β - τ - w by ring, show τ + w + -τ = w by ring]
  have T2 : (∫ u in (0 : ℝ)..τ, trace (gibbs H β * heisIm H τ A * heisIm H u V * B)) = Z⁻¹ *
      ∫ u in (0 : ℝ)..τ, trace (ev H (β - τ) * (A * (ev H (τ - u) * (V * (ev H u * B))))) := by
    simp only [hgibbs, heisIm_ev, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc,
      ev_mul_ev_assoc]
    rw [intervalIntegral.integral_const_mul]
    simp only [sub_eq_add_neg]
  have T3 : trace (gibbs H β * V) = Z⁻¹ * trace (ev H β * V) := by
    simp only [hgibbs, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have T4 : trace (gibbs H β * heisIm H τ A * B) =
      Z⁻¹ * trace (ev H (β - τ) * (A * (ev H τ * B))) := by
    simp only [hgibbs, heisIm_ev, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc,
      ev_mul_ev_assoc, sub_eq_add_neg]
  rw [h1, h0, hN0, hN1, hZ1, hZc0, T1, T2, T3, T4]
  field_simp

/-! ### Second order -/

/-- Positive-sign, ordered Duhamel insertions. At order zero this is the free evolution.
At order two the inner time runs from zero to the outer time. -/
noncomputable def matsubaraInsertion (H V : Matrix d d ℂ) : ℕ → ℝ → Matrix d d ℂ
  | 0, t => NormedSpace.exp ((-(t : ℂ)) • H)
  | n + 1, t => ∫ u in (0 : ℝ)..t,
      NormedSpace.exp ((-((t - u : ℝ) : ℂ)) • H) * V * matsubaraInsertion H V n u

-- Leave the rightmost propagator perturbed in the Duhamel remainder.
private noncomputable def insertionRemainder (H V : Matrix d d ℂ) :
    ℕ → ℂ → ℝ → Matrix d d ℂ
  | 0, z, t => ev (H + z • V) t
  | n + 1, z, t => ∫ u in (0 : ℝ)..t, ev H (t - u) * V * insertionRemainder H V n z u

private lemma continuous_remainder (H V : Matrix d d ℂ) (n : ℕ) :
    Continuous (insertionRemainder H V n).uncurry := by
  induction n with
  | zero => exact continuous_exp'.comp (by fun_prop)
  | succ n ih =>
    change Continuous fun p : ℂ × ℝ =>
      ∫ u in (0 : ℝ)..p.2, ev H (p.2 - u) * V * insertionRemainder H V n p.1 u
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_snd
    change Continuous fun p : (ℂ × ℝ) × ℝ =>
      ev H (p.1.2 - p.2) * V * insertionRemainder H V n p.1.1 p.2
    exact (((continuous_ev H).comp (by fun_prop)).mul continuous_const).mul
      (ih.comp (show Continuous (fun p : (ℂ × ℝ) × ℝ => (p.1.1, p.2)) by fun_prop))

private lemma remainder_zero (H V : Matrix d d ℂ) (n : ℕ) (t : ℝ) :
    insertionRemainder H V n 0 t = matsubaraInsertion H V n t := by
  induction n generalizing t with
  | zero => simp [insertionRemainder, matsubaraInsertion, ev]
  | succ n ih => simp only [insertionRemainder, matsubaraInsertion, ih, ev]

-- Duhamel gives the first divided difference. Integrating once more gives the
-- divided difference of the one-insertion remainder, without commuting any matrices.
private lemma remainder_sub (H V : Matrix d d ℂ) (n : ℕ) (z : ℂ) (t : ℝ) :
    insertionRemainder H V n z t - insertionRemainder H V n 0 t =
      (-z) • insertionRemainder H V (n + 1) z t := by
  induction n generalizing t with
  | zero =>
    simpa [insertionRemainder, Matrix.mul_smul, Matrix.smul_mul, intervalIntegral.integral_smul]
      using ev_add_sub H (z • V) t
  | succ n ih =>
    let f (w : ℂ) (u : ℝ) := ev H (t - u) * V * insertionRemainder H V n w u
    have hc (w : ℂ) : Continuous (f w) :=
      (((continuous_ev H).comp (by fun_prop)).mul continuous_const).mul
        ((continuous_remainder H V n).comp (continuous_const.prodMk continuous_id))
    change (∫ u in (0 : ℝ)..t, f z u) - (∫ u in (0 : ℝ)..t, f 0 u) = _
    rw [← intervalIntegral.integral_sub ((hc z).intervalIntegrable _ _)
      ((hc 0).intervalIntegrable _ _)]
    simp only [f, ← Matrix.mul_sub, ih, Matrix.mul_smul, intervalIntegral.integral_smul,
      insertionRemainder]

private lemma remainder_deriv (H V : Matrix d d ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun z => insertionRemainder H V n z t) (-matsubaraInsertion H V (n + 1) t) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, ← remainder_zero]
  have hc : Continuous fun z => -insertionRemainder H V (n + 1) z t :=
    ((continuous_remainder H V (n + 1)).comp (continuous_id.prodMk continuous_const)).neg
  apply Tendsto.congr' _ ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_module, sub_zero, remainder_sub, smul_smul, mul_neg,
    inv_mul_cancel₀ hz, neg_one_smul]

private structure TaylorTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (a b c : E) : Prop where
  analytic : ∀ z, AnalyticAt ℂ f z
  value : f 0 = a
  linear : HasDerivAt f b 0
  quadratic : HasDerivAt (deriv f) (c + c) 0

private lemma evolution_taylorTwo (H V : Matrix d d ℂ) (t : ℝ) :
    TaylorTwo (thermalEvolution H V t) (matsubaraInsertion H V 0 t)
      (-matsubaraInsertion H V 1 t) (matsubaraInsertion H V 2 t) := by
  let F := thermalEvolution H V t
  let S := dslope F 0
  have ha (z : ℂ) : AnalyticAt ℂ S z := (analytic_evolution H V t z).dslope 0
  have hs : S = fun z => -insertionRemainder H V 1 z t := by
    funext z
    by_cases hz : z = 0
    · subst z
      rw [show S 0 = deriv F 0 from dslope_same _ _, remainder_zero]
      exact (remainder_deriv H V 0 t).deriv
    · rw [show S z = slope F 0 z from dslope_of_ne _ hz, slope_def_module, sub_zero]
      change z⁻¹ • (insertionRemainder H V 0 z t - insertionRemainder H V 0 0 t) = _
      rw [remainder_sub, smul_smul, mul_neg, inv_mul_cancel₀ hz, neg_one_smul]
  have hd : HasDerivAt S (matsubaraInsertion H V 2 t) 0 := by
    rw [hs]
    exact (remainder_deriv H V 1 t).neg.congr_deriv (neg_neg _)
  have rep : F = fun z => z • S z + F 0 := by
    funext z
    symm
    apply eq_sub_iff_add_eq.mp
    simpa [S] using sub_smul_dslope F 0 z
  have df : deriv F = fun z => S z + z • deriv S z := by
    funext z
    conv_lhs => rw [rep]
    have h := (((hasDerivAt_id z).smul (ha z).differentiableAt.hasDerivAt).add_const (F 0)).deriv
    simpa [add_comm] using h
  refine ⟨analytic_evolution H V t, remainder_zero H V 0 t, remainder_deriv H V 0 t, ?_⟩
  change HasDerivAt (deriv F) _ 0
  rw [df]
  apply (hd.add ((hasDerivAt_id (0 : ℂ)).smul (ha 0).deriv.differentiableAt.hasDerivAt)).congr_deriv
  simp [hd.deriv]

private lemma TaylorTwo.mul {f g : ℂ → Matrix d d ℂ} {a b c p q r : Matrix d d ℂ}
    (hf : TaylorTwo f a b c) (hg : TaylorTwo g p q r) :
    TaylorTwo (fun z => f z * g z) (a * p) (b * p + a * q) (c * p + b * q + a * r) := by
  have df : deriv (fun z => f z * g z) = fun z => deriv f z * g z + f z * deriv g z := by
    funext z
    exact (((hf.analytic z).differentiableAt.hasDerivAt).mul
      (hg.analytic z).differentiableAt.hasDerivAt).deriv
  refine ⟨fun z => (hf.analytic z).mul (hg.analytic z), by rw [hf.value, hg.value],
    (hf.linear.mul hg.linear).congr_deriv (by rw [hf.value, hg.value]), ?_⟩
  rw [df]
  apply ((hf.quadratic.mul hg.linear).add (hf.linear.mul hg.quadratic)).congr_deriv
  simp only [hf.value, hg.value, hf.linear.deriv, hg.linear.deriv, Matrix.add_mul, Matrix.mul_add]
  abel

private lemma TaylorTwo.const (a : Matrix d d ℂ) : TaylorTwo (fun _ => a) a 0 0 := by
  refine ⟨fun _ => analyticAt_const, rfl, hasDerivAt_const _ _, ?_⟩
  simpa using hasDerivAt_const (0 : ℂ) (0 : Matrix d d ℂ)

private lemma TaylorTwo.map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {a b c : E}
    (hf : TaylorTwo f a b c) (L : E →L[ℂ] F) :
    TaylorTwo (fun z => L (f z)) (L a) (L b) (L c) := by
  have df : deriv (fun z => L (f z)) = fun z => L (deriv f z) := by
    funext z
    exact (L.hasFDerivAt.comp_hasDerivAt z (hf.analytic z).differentiableAt.hasDerivAt).deriv
  refine ⟨fun z => (L.analyticAt _).comp (hf.analytic z), congrArg L hf.value,
    L.hasFDerivAt.comp_hasDerivAt _ hf.linear, ?_⟩
  rw [df]
  exact (L.hasFDerivAt.comp_hasDerivAt _ hf.quadratic).congr_deriv (map_add L c c)

/-- The first insertion differentiates the thermal exponential in the coupling. -/
theorem hasDerivAt_thermalEvolution (H V : Matrix d d ℂ) (s : ℝ) :
    HasDerivAt (fun z : ℂ ↦ NormedSpace.exp ((-(s : ℂ)) • (H + z • V)))
      (-matsubaraInsertion H V 1 s) 0 :=
  (evolution_taylorTwo H V s).linear

private lemma TaylorTwo.coeffs {f : ℂ → ℂ} {a b c : ℂ} (hf : TaylorTwo f a b c) :
    couplingCoeff f 0 = a ∧ couplingCoeff f 1 = b ∧ couplingCoeff f 2 = c := by
  refine ⟨(coeff_zero f).trans hf.value, coeff_one hf.linear, ?_⟩
  change iteratedDeriv (1 + 1) f 0 / _ = c
  rw [iteratedDeriv_succ', iteratedDeriv_one, hf.quadratic.deriv]
  norm_num [Nat.factorial]

private lemma partition_taylorTwo (H V : Matrix d d ℂ) (β : ℝ) :
    let Z := fun j => trace (matsubaraInsertion H V j β)
    TaylorTwo (couplingPartition H V β) (Z 0) (-Z 1) (Z 2) := by
  intro Z
  let L := (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap
  have h := (evolution_taylorTwo H V β).map L
  change TaylorTwo (fun z => trace (thermalEvolution H V β z)) _ _ _
  simpa only [Z, L, LinearMap.coe_toContinuousLinearMap',
    Matrix.traceLinearMap_apply, trace_neg] using h

/-- The first two real coupling derivatives of the partition trace at zero. -/
theorem partitionFn_coupling_derivatives {H V : Matrix d d ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) (β : ℝ) :
    let P := fun g : ℝ => partitionFn (H + (g : ℂ) • V) β
    let Z := fun j => (trace (matsubaraInsertion H V j β)).re
    HasDerivAt P (-Z 1) 0 ∧ HasDerivAt (deriv P) (Z 2 + Z 2) 0 := by
  intro P Z
  let f := couplingPartition H V β
  have hp := partition_taylorTwo H V β
  have he (g : ℝ) : (f g).re = P g := by
    rw [show f g = _ from partition_real H V β g (hH.add (hV.smul (by simp [IsSelfAdjoint])))]
    rfl
  have hd (g : ℝ) : HasDerivAt P (deriv f (g : ℂ)).re g := by
    rw [show P = (fun x : ℝ => (f x).re) from (funext he).symm]
    exact (analytic_partition H V β g).differentiableAt.hasDerivAt.real_of_complex
  constructor
  · simpa only [Complex.ofReal_zero, hp.linear.deriv, Complex.neg_re, f, Z] using hd 0
  · rw [show deriv P = fun g : ℝ => (deriv f (g : ℂ)).re from funext fun g => (hd g).deriv]
    have h : HasDerivAt (deriv f) _ ((0 : ℝ) : ℂ) := hp.quadratic
    exact h.real_of_complex

/-- The derivative of the unnormalized thermal expectation, in the real coupling. -/
theorem boltzmann_trace_deriv {H V : Matrix d d ℂ} (hH : H.IsHermitian) (hV : V.IsHermitian)
    (β : ℝ) :
    HasDerivAt (fun t : ℝ => (trace (boltzmann (H + (t : ℂ) • V) β * V)).re)
      (-(trace (matsubaraInsertion H V 1 β * V)).re) 0 := by
  let L := traceCLM (1 : Matrix d d ℂ) V
  have hd := ((evolution_taylorTwo H V β).map L).linear
  have hc : HasDerivAt (fun z => L (thermalEvolution H V β z))
      (L (-matsubaraInsertion H V 1 β)) ((0 : ℝ) : ℂ) := hd
  have hreal := hc.real_of_complex
  have he (t : ℝ) : (trace (boltzmann (H + (t : ℂ) • V) β * V)).re =
      (L (thermalEvolution H V β t)).re := by
    have hh := hH.add (hV.smul (by simp [IsSelfAdjoint]) : ((t : ℂ) • V).IsHermitian)
    rw [boltzmann_eq_exp hh]
    simp only [thermalEvolution, L, traceCLM_apply, Matrix.one_mul, Complex.ofReal_neg]
  simp_rw [he]
  simpa only [L, traceCLM_apply, Matrix.one_mul, Matrix.neg_mul, trace_neg, Complex.neg_re]
    using hreal

/-- The quadratic coefficient of the normalized Matsubara Green's function, expressed in
positive-sign ordered insertions on the two imaginary-time intervals. -/
theorem matsubaraCoupling_coeff_two [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V A B : Matrix d d ℂ) (β τ : ℝ) :
    let K := matsubaraInsertion H V
    let Z := fun j => trace (K j β)
    let T := fun j => ∑ k ∈ Finset.range (j + 1), trace (K k (β - τ) * A * K (j - k) τ * B)
    couplingCoeff (matsubaraCoupling H V A B β τ) 2 =
      -(T 2) / Z 0 + (T 1 * Z 1 + T 0 * Z 2) / Z 0 ^ 2 - T 0 * Z 1 ^ 2 / Z 0 ^ 3 := by
  intro K Z T
  let L := (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap
  have hP : TaylorTwo (couplingPartition H V β) (Z 0) (-Z 1) (Z 2) := partition_taylorTwo H V β
  have hN : TaylorTwo (couplingNumerator H V A B β τ) (-T 0) (T 1) (-T 2) := by
    have h := (((((evolution_taylorTwo H V (β - τ)).mul (TaylorTwo.const A)).mul
      (evolution_taylorTwo H V τ)).mul (TaylorTwo.const B)).map (-L))
    change TaylorTwo (fun z => (-L) (thermalEvolution H V (β - τ) z * A *
      thermalEvolution H V τ z * B)) _ _ _
    convert h using 1 <;>
      simp [T, K, L, Finset.sum_range_succ, Matrix.add_mul, trace_add]
    abel
  obtain ⟨z0, z1, z2⟩ := hP.coeffs
  obtain ⟨n0, n1, n2⟩ := hN.coeffs
  obtain ⟨g0, g1, g2⟩ := matsubaraCoupling_coefficients hH V A B β τ
  have hz : Z 0 ≠ 0 := hP.value ▸ partition_zero_ne hH V β
  rw [g2, g1, g0, n0, n1, n2, z0, z1, z2]
  field_simp [hz]
  ring

/-- A scalar shift of the interaction contributes the same exponential to the numerator
and partition function, at every complex coupling. -/
theorem matsubaraCoupling_sub_scalar (H V A B : Matrix d d ℂ) (β τ : ℝ) (m : ℂ) :
    matsubaraCoupling H (V - m • 1) A B β τ = matsubaraCoupling H V A B β τ := by
  funext z
  have he (t : ℝ) : thermalEvolution H (V - m • 1) t z =
      Complex.exp ((t : ℂ) * z * m) • thermalEvolution H V t z := by
    have hg : (-(t : ℂ)) • (H + z • (V - m • 1)) =
        ((t : ℂ) * z * m) • (1 : Matrix d d ℂ) + (-(t : ℂ)) • (H + z • V) := by
      simp only [smul_add, smul_sub, smul_smul, neg_mul, neg_smul]
      module
    unfold thermalEvolution
    rw [hg, Matrix.exp_add_of_commute _ _ (((Commute.one_left _).smul_left _))]
    have hs (c : ℂ) : NormedSpace.exp (c • (1 : Matrix d d ℂ)) = Complex.exp c • 1 := by
      simpa only [Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ] using
        (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix d d ℂ) c).symm
    rw [hs, Matrix.smul_mul, Matrix.one_mul]
  simp only [matsubaraCoupling, couplingNumerator, couplingPartition, he, Matrix.smul_mul,
    Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  rw [Complex.ofReal_sub, sub_mul, sub_mul, add_sub_cancel]
  field_simp [Complex.exp_ne_zero]

/-- The single vacuum insertion has constant trace along the imaginary-time interval. -/
theorem trace_matsubaraInsertion_one (H V : Matrix d d ℂ) (β : ℝ) :
    trace (matsubaraInsertion H V 1 β) = β * trace (matsubaraInsertion H V 0 β * V) := by
  have hc : Continuous fun u => ev H (β - u) * V * ev H u := by
    have := continuous_ev H
    fun_prop
  have he := trace_integral 1 1 hc 0 β
  simp only [Matrix.one_mul, Matrix.mul_one] at he
  change trace (∫ u in (0 : ℝ)..β, ev H (β - u) * V * ev H u) = _
  rw [he]
  have ht (u : ℝ) : trace (ev H (β - u) * V * ev H u) = trace (ev H β * V) := by
    rw [trace_mul_cycle, ev_mul_ev, add_sub_cancel]
  simp only [ht, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  rfl

/-- Splitting a second-order vacuum insertion at an arbitrary external time gives the same
trace as the unsplit ordered triangle. -/
theorem trace_matsubaraInsertion_two_split (H V : Matrix d d ℂ) (β τ : ℝ) :
    let K := matsubaraInsertion H V
    trace (K 2 β) = ∑ k ∈ Finset.range 3, trace (K k (β-τ) * K (2-k) τ) := by
  intro K
  let L := (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap
  have e := (evolution_taylorTwo H V β).map L
  have p := ((evolution_taylorTwo H V (β-τ)).mul (evolution_taylorTwo H V τ)).map L
  have h : (fun z => L (thermalEvolution H V (β-τ) z * thermalEvolution H V τ z)) =
      (fun z => L (thermalEvolution H V β z)) := by
    funext z
    simp only [thermalEvolution, exp_smul_mul_exp_smul, Complex.ofReal_sub, neg_sub,
      show (τ : ℂ) - β + -τ = -β by ring]
  have hp := p.coeffs.2.2
  rw [h, e.coeffs.2.2] at hp
  change trace (K 2 β) = trace (K 2 (β-τ) * K 0 τ + -K 1 (β-τ) * -K 1 τ +
    K 0 (β-τ) * K 2 τ) at hp
  rw [hp]
  simp [Finset.sum_range_succ, trace_add, add_comm, add_left_comm, add_assoc]

end QM.Finite
