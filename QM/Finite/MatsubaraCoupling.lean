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

end QM.Finite
