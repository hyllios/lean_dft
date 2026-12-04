/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Model.HighEnergy
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The H³ energy derivative of the one-particle model

## Main results

* `model_classical_H3_rate` differentiates the exact H³ energy of a classical
  trajectory and gives the dissipative estimate of line 550.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Topology
open scoped ComplexConjugate lp
variable {D : ℕ}
local notation "P" => Fin 1 → Mom D
local notation "X" => ℓ²(P, ℂ)

private theorem ham_zero (ψ : Wf 1 D) : hamK 0 0 ψ = kinAct ψ := by
  rw [rg_hamK_eq]
  have hz : veeAct 0 ψ = 0 := by funext p; simp [veeAct]
  simp [hz]

private theorem regularized_rate (ψ v : Wf 1 D) (W : Fn D) (hψ : MemHsN 2 ψ)
    (hY : MemL2N (potAct W ψ))
    (heq : ∀ p, I * v p = (kSqN p : ℂ) * ψ p + potAct W ψ p) (M : ℝ) :
    rgD 0 0 M W ψ - rgD 0 0 0 W ψ =
      2 * ∑' p, rgB M (totalMom p) ^ 2 * (kSqN p * (conj (ψ p) * v p).re) := by
  let z (p : P) := conj (kinAct (rgMul (rgB M) ψ) p) * rgMul (rgB M) (potAct W ψ) p
  have hs : Summable z := ne_summable_inner (ne_kinAct_bound (rg_memHsN_rgMul_b 2 M hψ)).1
    (rg_memL2N_rgMul_b M hY)
  have hzero (y : Wf 1 D) : rgMul (rgB 0) y = 0 := by
    funext p
    simp [rgMul, rgB, min_eq_right (kSq_nonneg _)]
  rw [rgD, rgD, ham_zero, ham_zero, ham_zero, hzero, hzero]
  simp only [innerN, Pi.zero_apply, mul_zero, tsum_zero, Complex.zero_im, add_zero]
  change _ + 2 * (∑' p, z p).im - _ = _
  rw [add_sub_cancel_left, Complex.im_tsum hs]
  congr 1
  refine tsum_congr fun p => ?_
  have hYp := eq_sub_of_add_eq' (heq p).symm
  change potAct W ψ p = I * v p - (kSqN p : ℂ) * ψ p at hYp
  simp only [z, kinAct, rgMul, hYp, map_mul, conj_ofReal, mul_im, mul_re, conj_im, conj_re,
    ofReal_re, ofReal_im, I_im, I_re, sub_re, sub_im]
  ring

private theorem weighted_norm {x : X} {ψ : Wf 1 D}
    (hx : ∀ p, x p = (√(1 + kSqN p ^ 3) : ℂ) * ψ p) :
    ‖x‖ ^ 2 = normHsSqN 3 ψ ∧ MemHsN 3 ψ := by
  have he p : ‖x p‖ ^ 2 = (1 + kSqN p ^ 3) * ‖ψ p‖ ^ 2 := by
    rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt]
    have := kSqN_nonneg p
    positivity
  constructor
  · simpa only [normHsSqN, ← he, ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  · have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp x.property
    simpa [MemHsN, ← he] using h

set_option maxHeartbeats 700000 in -- Compare the real cutoffs before transporting the Fourier sums.
private theorem classical_rate_limit (hD : D ≤ 3) {ψ v : Wf 1 D} {W : Fn D}
    (hψ : MemHsN 3 ψ) (hv : MemHsN 3 v) (hWr : IsReal W) (hW : MemHs 2 W)
    (heq : ∀ p, I * v p = (kSqN p : ℂ) * ψ p + potAct W ψ p) :
    Tendsto (fun n : ℕ => rgD 0 0 n W ψ - rgD 0 0 0 W ψ) atTop
      (𝓝 (2 * ∑' p, (1 + kSqN p ^ 3) * (conj (ψ p) * v p).re)) := by
  have h2 : MemHsN 2 ψ := (hψ.mul_left 2).of_nonneg_of_le (fun p => by positivity) (fun p => by
    rw [← mul_assoc (2 : ℝ)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hx := kSqN_nonneg p
    nlinarith [mul_nonneg hx (sq_nonneg (kSqN p - 1)), sq_nonneg (kSqN p - 1)])
  have h0 : VeeAssumption (0 : Fn D) := by
    refine ⟨fun _ => rfl, fun _ => by simp, 0, fun _ _ => ?_⟩; simp
  have hEq : I • v = hamAct 0 W ψ := by
    funext p
    simpa [hamAct, kinAct, veeAct, Pi.add_apply] using heq p
  have hW0 : MemHs 0 W := memHs_mono (Nat.zero_le 2) hW
  have hm := fb_pairS_zero_of_ham (N := 1) (a := ψ) (b := v) hD h0 hWr hW0 h2
    (memL2N_of_memHsN (s := 3) hv) hEq
  have hi : innerN v ψ + innerN ψ v = 0 := by simpa [innerN, pairS] using hm
  rw [ne_inner_conj v ψ] at hi
  let z p := (conj (ψ p) * v p).re
  have hs := ne_summable_inner (a := ψ) (b := v) (memL2N_of_memHsN hψ) (memL2N_of_memHsN hv)
  have hzr : (∑' p, z p) = 0 := by
    have h := congrArg Complex.re hi
    simp only [add_re, conj_re, zero_re] at h
    rw [innerN, Complex.re_tsum hs] at h
    dsimp only [z]
    linarith
  have hbound := (model_weighted_pair (fun p => 1 + kSqN p ^ 3) (fun p => by
    have := kSqN_nonneg p; positivity) hψ hv).1
  have hz p : ‖z p‖ ≤ ‖ψ p‖ * ‖v p‖ := by
    simpa only [Real.norm_eq_abs, z, norm_mul, Complex.norm_conj] using
      (Complex.abs_re_le_norm (conj (ψ p) * v p))
  have hbig : Summable (fun p => kSqN p ^ 3 * ‖z p‖) := hbound.of_nonneg_of_le
    (fun p => mul_nonneg (pow_nonneg (kSqN_nonneg p) _) (norm_nonneg _)) (fun p => by
      exact mul_le_mul (by linarith) (hz p) (norm_nonneg _)
        (by have := kSqN_nonneg p; positivity))
  have hP (p : P) : kSq (totalMom p) = kSqN p := by
    rw [show totalMom p = p 0 from Fin.sum_univ_one _]
    exact (Fin.sum_univ_one (fun j => kSq (p j))).symm
  have hmaj : Summable (fun p => kSq (totalMom p) ^ 2 * ‖((kSqN p * z p : ℝ) : ℂ)‖) := by
    apply hbig.congr
    intro p
    rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (kSqN_nonneg _), hP]
    ring
  have hlim := (Complex.continuous_re.continuousAt.tendsto.comp
    (model_clip_tendsto totalMom (fun p => ((kSqN p * z p : ℝ) : ℂ)) hmaj)).const_mul 2
  have hY := rg_potAct_memL2N hD hW h2
  simp_rw [fun n : ℕ => regularized_rate ψ v W h2 hY heq n]
  have hsum (a : P → ℝ) :
      (∑' p, ((a p : ℝ) : ℂ) * ((kSqN p * z p : ℝ) : ℂ)).re = ∑' p, a p * (kSqN p * z p) := by
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_tsum, ofReal_re]
  have he : (∑' p, (1 + kSqN p ^ 3) * z p) = ∑' p, kSq (totalMom p) ^ 2 * (kSqN p * z p) := by
    have hsc : Summable fun p => kSqN p ^ 3 * z p := Summable.of_norm_bounded hbig fun p => by
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (kSqN_nonneg _) _)]
    rw [show (fun p => (1 + kSqN p ^ 3) * z p) = (fun p => z p + kSqN p ^ 3 * z p)
        by funext p; ring, (Complex.hasSum_re hs.hasSum).summable.tsum_add hsc, hzr, zero_add]
    refine tsum_congr fun p => ?_
    rw [hP]; ring
  simpa only [Function.comp_apply, hsum, he, z] using hlim

/-- A classical model curve differentiable into ordinary H³. The `ℓ²` curve
is its exact weighted Fourier representative. Sufficient regularity to read
the dissipative term is `div j ∈ H²`. All hypotheses are at the time being
differentiated, apart from the definition of the representative. -/
theorem model_classical_H3_rate (hD : D ≤ 3) :
    ∃ C ≥ (0 : ℝ), ∀ (V : Fn D) (ψ : ℝ → Wf 1 D) (v : Wf 1 D) (x : ℝ → X) (y : X) (t : ℝ),
      IsReal V → MemHs 2 V → MemHs 2 (divCurrent (ψ t)) →
      (∀ s p, x s p = (√(1 + kSqN p ^ 3) : ℂ) * ψ s p) →
      (∀ p, y p = (√(1 + kSqN p ^ 3) : ℂ) * v p) → HasDerivAt x y t →
      (∀ p, I * v p = (kSqN p : ℂ) * ψ t p + potAct (modelPotential V (ψ t)) (ψ t) p) →
      ∃ r, HasDerivAt (fun s => normHsSqN 3 (ψ s)) r t ∧
        r ≤ -(1/2) * normHsSq 2 (divCurrent (ψ t)) + C * normHsSq 2 V +
          C * normHsSqN 3 (ψ t) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := model_H3_rate_bound hD
  refine ⟨C, hC, fun V ψ v x y t hVr hV hd hx hy ht heq => ?_⟩
  obtain ⟨_, hψ⟩ := weighted_norm (hx t)
  obtain ⟨_, hv⟩ := weighted_norm hy
  obtain ⟨_, _, hg⟩ := modelGradSq_bound hD
  have hW : MemHs 2 (modelPotential V (ψ t)) :=
    (show MemHs 2 (V + modelGradSq (ψ t)) by simpa using hV.sub (hg _ hψ).1.neg).sub hd
  have hWr : IsReal (modelPotential V (ψ t)) := by
    apply IsReal.sub _ (isReal_divCurrent _)
    intro q
    simp only [Pi.add_apply, modelGradSq, Finset.sum_apply, hVr q, map_add, map_sum,
      fun j => isReal_density (derivCoeff (ψ t) j) q]
  let r := 2 * ∑' p, (1 + kSqN p ^ 3) * (conj (ψ t p) * v p).re
  refine ⟨r, ?_, hb V (ψ t) hVr hV hψ hd r (classical_rate_limit hD hψ hv hWr hW heq)⟩
  simp_rw [fun s => (weighted_norm (hx s)).1.symm]
  apply ht.norm_sq.congr_deriv
  congr 1
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun p => ?_
  rw [hx, hy]
  rw [Complex.inner, mul_comm]
  change ((conj ((√(1 + kSqN p ^ 3) : ℂ) * ψ t p) *
    ((√(1 + kSqN p ^ 3) : ℂ) * v p)).re) = _
  rw [map_mul, conj_ofReal, show (√(1 + kSqN p ^ 3) : ℂ) * conj (ψ t p) *
      ((√(1 + kSqN p ^ 3) : ℂ) * v p) = ((√(1 + kSqN p ^ 3) ^ 2 : ℝ) : ℂ) *
        (conj (ψ t p) * v p) by push_cast; ring, Real.sq_sqrt, Complex.re_ofReal_mul]
  have := kSqN_nonneg p
  positivity

end DFT.Continuum.Torus.TimeDependent.Density
