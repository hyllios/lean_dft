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

end QM.Finite
