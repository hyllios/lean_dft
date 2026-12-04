/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.KMS
import ForMathlib.Analysis.ODE.Linear
import ForMathlib.Analysis.ODE.UnitaryDuhamel
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Kubo linear response to a continuous drive

The perturbation enters the Hamiltonian as `+g f(s) B`. The real coupling derivative
is taken for the actual Schrödinger propagator on a finite time interval.

## Main results

* `hasDerivAt_kubo` gives the two-time commutator formula for any initial density matrix.
* `hasDerivAt_kubo_stationary` expresses the response as a retarded convolution.
-/

namespace QM.Finite

open Set Filter Topology MeasureTheory Complex
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private abbrev Mat (d : Type*) := Matrix d d ℂ

/-- Schrödinger's equation for the drive `H + g f(s) B`, with identity initial value. -/
def IsDrivenPropagator (H B : Matrix d d ℂ) (f : ℝ → ℝ) (g T : ℝ)
    (U : ℝ → Matrix d d ℂ) : Prop :=
  U 0 = 1 ∧ ∀ s ∈ Icc 0 T, HasDerivWithinAt U
    (((-I) • (H + (g * f s) • B)) * U s) (Icc 0 T) s

/-- Each real coupling has a propagator when the drive is continuous on the time interval. -/
theorem exists_drivenPropagator (H B : Matrix d d ℂ) {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (g : ℝ) :
    ∃ U, IsDrivenPropagator H B f g T U := by
  let F (s : ℝ) := f (projIcc 0 T hT s)
  have hc : Continuous F := (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  obtain ⟨U, h0, hU⟩ := ForMathlib.exists_linear_ode
    (A := fun s => (-I) • (H + (g * F s) • B)) (by fun_prop) hT
  exact ⟨U, h0, fun s hs => by simpa [F, projIcc_of_mem hT hs] using hU s hs⟩

private noncomputable def freeU (H : Mat d) (s : ℝ) : Mat d :=
  NormedSpace.exp (s • ((-I) • H))

private lemma freeU_zero (H : Mat d) : freeU H 0 = 1 := by simp [freeU]

private lemma freeU_add (H : Mat d) (s t : ℝ) : freeU H (s + t) = freeU H s * freeU H t := by
  unfold freeU
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl ((-I) • H)).smul_left s).smul_right t)

private lemma freeU_star {H : Mat d} (hH : H.IsHermitian) (s : ℝ) :
    star (freeU H s) = freeU H (-s) := by
  have hh : star H = H := hH
  simp [freeU, NormedSpace.star_exp, star_smul, hh, neg_smul]

private lemma freeU_heis (H X : Mat d) (s : ℝ) :
    freeU H (-s) * X * freeU H s = heisC H s X := by
  have q (r : ℝ) : freeU H r = NormedSpace.exp ((-(I * (r : ℂ))) • H) := by
    unfold freeU
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    congr 2
    change (r : ℂ) * -I = -(I * (r : ℂ))
    ring
  simp only [q, Complex.ofReal_neg, mul_neg, neg_neg, heisC]

-- A bounded skew-adjoint evolution has a first-order expansion in its coupling.
-- Two time-derivative bounds give a quadratic remainder uniformly on the interval.
private lemma interaction_deriv [Nonempty d] {T : ℝ} {K : ℝ → Mat d} {W : ℝ → ℝ → Mat d}
    (hc : ContinuousOn K (Icc 0 T)) (hsk : ∀ s ∈ Icc 0 T, star (K s) = -K s)
    (h0 : ∀ g, W g 0 = 1)
    (hD : ∀ g s, s ∈ Icc 0 T → HasDerivWithinAt (W g) (g • (K s * W g s)) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun g => W g t) (∫ s in (0 : ℝ)..t, K s) 0 := by
  have hnorm (g s : ℝ) (hs : s ∈ Icc 0 T) : ‖W g s‖ = 1 := by
    have hd (r : ℝ) (hr : r ∈ Icc 0 T) :
        HasDerivWithinAt (fun x => star (W g x) * W g x) 0 (Icc 0 T) r := by
      apply (((hD g r hr).star).mul (hD g r hr)).congr_deriv
      simp [star_smul, star_mul, hsk r hr, mul_assoc]
    have hn := norm_image_sub_le_of_norm_deriv_le_segment' hd (C := 0) (by simp) s hs
    have he : star (W g s) * W g s = 1 := by simpa [h0, sub_eq_zero] using hn
    have := CStarRing.norm_star_mul_self (x := W g s)
    rw [he, norm_one] at this
    nlinarith [norm_nonneg (W g s)]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hC0 := (norm_nonneg _).trans (hC t ht)
  have hnear (g s : ℝ) (hs : s ∈ Icc 0 T) : ‖W g s - 1‖ ≤ |g| * C * s := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (hD g)
      (C := |g| * C) (fun r hr => ?_) s hs
    · simpa [h0] using h
    · rw [norm_smul, Real.norm_eq_abs]
      gcongr
      have hr' := Ico_subset_Icc_self hr
      exact (norm_mul_le ..).trans (by simpa [hnorm g r hr'] using hC r hr')
  have hz : W 0 t = 1 := by simpa [sub_eq_zero] using hnear 0 t ht
  let J (s : ℝ) := ∫ r in (0 : ℝ)..s, K r
  have hrem (g : ℝ) : ‖W g t - 1 - g • J t‖ ≤ (|g| * C) * (|g| * C * T) * t := by
    have hd (r : ℝ) (hr : r ∈ Icc 0 T) : HasDerivWithinAt
        (fun s => W g s - 1 - g • J s) (g • (K r * (W g r - 1))) (Icc 0 T) r := by
      have hj := ForMathlib.integral_hasDerivWithinAt_Icc (ht.1.trans ht.2) hc hr
      apply (((hD g r hr).sub_const 1).sub (hj.const_smul g)).congr_deriv
      simp [mul_sub, smul_sub]
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hd (C := |g| * C * (|g| * C * T))
      (fun r hr => ?_) t ht
    · simpa [h0, J] using h
    · rw [norm_smul, Real.norm_eq_abs]
      have hr' := Ico_subset_Icc_self hr
      calc
        _ ≤ |g| * (‖K r‖ * ‖W g r - 1‖) := by gcongr; exact norm_mul_le ..
        _ ≤ |g| * (C * (|g| * C * T)) := by
          gcongr
          · exact hC r hr'
          · exact (hnear g r hr').trans (by gcongr; exact hr'.2)
        _ = _ := by ring
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have small : ∀ᶠ g : ℝ in 𝓝 0, |g| * (C * C * T * t) < ε := by
    have hc' : Continuous (fun g : ℝ => |g| * (C * C * T * t)) := by fun_prop
    exact hc'.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [small] with g hg
  simp only [hz, sub_zero, Real.norm_eq_abs]
  exact (hrem g).trans (by nlinarith [mul_le_mul_of_nonneg_right hg.le (abs_nonneg g)])

private lemma freeU_inv (H : Mat d) (s : ℝ) : freeU H s * freeU H (-s) = 1 := by
  rw [← freeU_add, add_neg_cancel, freeU_zero]

private lemma interaction_ode {H B : Mat d} {f : ℝ → ℝ} {g T : ℝ} {U : ℝ → Mat d}
    (hU : IsDrivenPropagator H B f g T U) {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => freeU H (-r) * U r)
      (g • (((-I) • (f s • (freeU H (-s) * B * freeU H s))) * (freeU H (-s) * U s)))
      (Icc 0 T) s := by
  have hd : HasDerivAt (fun r => freeU H (-r)) (freeU H (-s) * (I • H)) s := by
    simpa [freeU, neg_smul] using hasDerivAt_exp_smul_const (I • H) s
  apply (hd.hasDerivWithinAt.mul (hU.2 s hs)).congr_deriv
  simp only [smul_add, add_mul, mul_add, mul_smul_comm, smul_mul_assoc,
    neg_smul, neg_mul, mul_neg, mul_smul, mul_assoc]
  rw [← mul_assoc (freeU H s) (freeU H (-s)), freeU_inv, one_mul]
  simp only [smul_comm g I, smul_neg]
  abel

private noncomputable def expectation (ρ : Mat d) : Mat d →L[ℝ] ℂ :=
  ((Matrix.traceLinearMap d ℝ ℂ).comp (LinearMap.mulLeft ℝ ρ)).toContinuousLinearMap

private noncomputable def variation (ρ A : Mat d) : Mat d →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => expect ρ (star Y * A + A * Y)
      map_add' := fun X Y => by
        simp only [expect, star_add, add_mul, mul_add, Matrix.trace_add]
        abel
      map_smul' := fun r X => by
        simp only [expect, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, ← smul_add,
          Matrix.trace_smul, RingHom.id_apply] }

private lemma variation_generator (ρ A : Mat d) {X : Mat d} (hX : star X = X) (r : ℝ) :
    variation ρ A ((-I) • (r • X)) = -I * (r : ℂ) * expect ρ ⁅A, X⁆ := by
  change expect ρ (star ((-I) • (r • X)) * A + A * ((-I) • (r • X))) = _
  simp only [expect, Ring.lie_def, star_smul, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, star_trivial, hX, neg_smul, mul_neg,
    smul_mul_assoc, mul_smul_comm, mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, Complex.real_smul]
  ring

private lemma observable_deriv {W : ℝ → Mat d} {J : Mat d} (ρ A : Mat d)
    (hW : HasDerivAt W J 0) (h0 : W 0 = 1) :
    HasDerivAt (fun g => expect ρ (star (W g) * A * W g)) (variation ρ A J) 0 := by
  have hd := (expectation ρ).hasFDerivAt.comp_hasDerivAt 0 ((hW.star.mul_const A).mul hW)
  apply hd.congr_deriv
  simp only [h0, mul_one, star_one, one_mul]
  rfl

/-- Kubo's formula for a continuous drive with the plus sign in the Hamiltonian.
The derivative is in the real coupling, and the initial state may be nonstationary. -/
theorem hasDerivAt_kubo [Nonempty d] {H B : Matrix d d ℂ} (hH : H.IsHermitian)
    (hB : B.IsHermitian) (ρ A : Matrix d d ℂ) {T t : ℝ} (ht : t ∈ Icc 0 T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) {U : ℝ → ℝ → Matrix d d ℂ}
    (hU : ∀ g, IsDrivenPropagator H B f g T (U g)) :
    HasDerivAt (fun g => expect ρ (star (U g t) * A * U g t))
      (∫ s in (0 : ℝ)..t, -I * (f s : ℂ) * expect ρ ⁅heisC H t A, heisC H s B⁆) 0 := by
  let W (g s : ℝ) := freeU H (-s) * U g s
  let X (s : ℝ) := freeU H (-s) * B * freeU H s
  let K (s : ℝ) := (-I) • (f s • X s)
  have hcV : Continuous (freeU H) := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_exp_smul_const ((-I) • H) s).continuousAt
  have hcX : Continuous X := (hcV.comp continuous_neg).mul continuous_const |>.mul hcV
  have hcK : ContinuousOn K (Icc 0 T) := (hf.smul hcX.continuousOn).const_smul (-I)
  have hx (s : ℝ) : star (X s) = X s := by
    simp [X, star_mul, freeU_star hH, show star B = B from hB, mul_assoc]
  have hsk (s : ℝ) (_ : s ∈ Icc 0 T) : star (K s) = -K s := by
    simp [K, star_smul, hx, neg_smul]
  have h0 (g : ℝ) : W g 0 = 1 := by simp [W, freeU_zero, (hU g).1]
  have hd (g s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (W g) (g • (K s * W g s)) (Icc 0 T) s := interaction_ode (hU g) hs
  have dW := interaction_deriv hcK hsk h0 hd ht
  have hz : W 0 t = 1 := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (hd 0) (C := 0) (by simp) t ht
    simpa [h0, sub_eq_zero] using this
  let At := heisC H t A
  have original (g : ℝ) : star (W g t) * At * W g t = star (U g t) * A * U g t := by
    simp only [At, ← freeU_heis, W, star_mul, freeU_star hH, neg_neg, mul_assoc]
    simp only [← mul_assoc (freeU H t) (freeU H (-t)), freeU_inv, one_mul]
  have dObs := observable_deriv ρ At dW hz
  change HasDerivAt (fun g => expect ρ (star (W g t) * At * W g t)) _ 0 at dObs
  simp_rw [original] at dObs
  apply dObs.congr_deriv
  rw [← (variation ρ At).intervalIntegral_comp_comm
    ((hcK.mono (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable)]
  apply intervalIntegral.integral_congr
  intro s _
  change variation ρ At ((-I) • (f s • X s)) = -I * (f s : ℂ) * expect ρ ⁅At, heisC H s B⁆
  rw [← freeU_heis H B s]
  exact variation_generator ρ At (hx s) (f s)

/-- Retarded commutator susceptibility for a positive perturbation in the Hamiltonian.
The value at zero is fixed to zero, in agreement with the retarded one-body convention. -/
noncomputable def retardedSusceptibility (H ρ A B : Matrix d d ℂ) (u : ℝ) : ℂ :=
  if 0 < u then -I * expect ρ ⁅heisC H u A, B⁆ else 0

private lemma stationary_kernel {H ρ : Mat d} (hρ : Commute ρ H) (A B : Mat d) (t s : ℝ) :
    expect ρ ⁅heisC H t A, heisC H s B⁆ = expect ρ ⁅heisC H ((t - s : ℝ) : ℂ) A, B⁆ := by
  let V := freeU H
  have inv (s : ℝ) : V s * V (-s) = 1 := freeU_inv H s
  have com (s : ℝ) : ρ * V s = V s * ρ :=
    (((hρ.smul_right (-I)).smul_right s).exp_right).eq
  have invariant (C : Mat d) : expect ρ (V (-s) * C * V s) = expect ρ C := by
    unfold expect
    rw [← mul_assoc ρ _ (V s), Matrix.trace_mul_comm _ (V s)]
    rw [← mul_assoc (V s) ρ, ← com s]
    simp only [mul_assoc]
    rw [← mul_assoc (V s) (V (-s)), inv, one_mul]
  let X := heisC H ((t - s : ℝ) : ℂ) A
  have evolve : V (-s) * X * V s = heisC H t A := by
    dsimp only [X]
    rw [← freeU_heis H A (t - s), ← freeU_heis H A t]
    change V (-s) * (V (-(t - s)) * A * V (t - s)) * V s = V (-t) * A * V t
    have left : V (-s) * V (-(t - s)) = V (-t) := by
      rw [← freeU_add]; congr 1; ring
    have right : V (t - s) * V s = V t := by rw [← freeU_add, sub_add_cancel]
    simp only [mul_assoc, ← mul_assoc (V (-s)) (V (-(t - s))), left, right]
  rw [← evolve, ← freeU_heis H B s, ← invariant ⁅X, B⁆]
  congr 1
  change ⁅V (-s) * X * V s, V (-s) * B * V s⁆ = V (-s) * ⁅X, B⁆ * V s
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  simp only [← mul_assoc (V s) (V (-s)), inv, one_mul]

/-- In a stationary state Kubo's derivative is the causal convolution with the drive. -/
theorem hasDerivAt_kubo_stationary [Nonempty d] {H B ρ : Matrix d d ℂ} (hH : H.IsHermitian)
    (hB : B.IsHermitian) (hρ : Commute ρ H) (A : Matrix d d ℂ) {T t : ℝ} (ht : t ∈ Icc 0 T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) {U : ℝ → ℝ → Matrix d d ℂ}
    (hU : ∀ g, IsDrivenPropagator H B f g T (U g)) :
    HasDerivAt (fun g => expect ρ (star (U g t) * A * U g t))
      (∫ s in (0 : ℝ)..t, (f s : ℂ) * retardedSusceptibility H ρ A B (t - s)) 0 := by
  apply (hasDerivAt_kubo hH hB ρ A ht hf hU).congr_deriv
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne t] with s hst
  intro hs
  rw [uIoc_of_le ht.1] at hs
  rw [retardedSusceptibility, ite_eq_left (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)),
    stationary_kernel hρ]
  ring

end QM.Finite
