/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Model.Gradient
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Differences

/-!
# Removing the momentum cutoff in the one-particle energy estimate

## Main results

* `model_commutator_limit_bound` compares the untruncated cubic kinetic rate with
  the homogeneous order-two pairing of the potential and current divergence.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter Topology
open scoped ComplexConjugate
variable {D : ℕ}

/-- Cauchy–Schwarz in a weighted coefficient sequence and absolute convergence. -/
theorem model_weighted_pair {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {a b : ι → ℂ} (ha : Summable fun i => w i * ‖a i‖ ^ 2)
    (hb : Summable fun i => w i * ‖b i‖ ^ 2) :
    Summable (fun i => w i * (‖a i‖ * ‖b i‖)) ∧
      (∑' i, w i * (‖a i‖ * ‖b i‖)) ≤
        √(∑' i, w i * ‖a i‖ ^ 2) * √(∑' i, w i * ‖b i‖ ^ 2) := by
  let f (c : ι → ℂ) i := √(w i) * ‖c i‖
  have hpow (c : ι → ℂ) i : f c i ^ 2 = w i * ‖c i‖ ^ 2 := by
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hmul i : f a i * f b i = w i * (‖a i‖ * ‖b i‖) := by
    dsimp [f]
    rw [show _ * ‖a i‖ * (_ * ‖b i‖) = √(w i) ^ 2 * (‖a i‖ * ‖b i‖) by ring,
      Real.sq_sqrt (hw i)]
  have h := ForMathlib.summable_mul_and_tsum_mul_sq_le
    (f := f a) (g := f b) (fun i => by dsimp [f]; positivity) (fun i => by dsimp [f]; positivity)
    (by simpa only [hpow] using ha) (by simpa only [hpow] using hb)
  simp only [hmul, hpow] at h
  rw [← Real.sqrt_mul (tsum_nonneg fun i => mul_nonneg (hw i) (sq_nonneg _))]
  exact ⟨h.1, Real.le_sqrt_of_sq_le h.2⟩

private theorem eventual_clip (p : Mom D) :
    ∀ᶠ n : ℕ in atTop, rgB n p = kSq p := by
  obtain ⟨N, hN⟩ := exists_nat_ge (√(kSq p))
  filter_upwards [eventually_ge_atTop N] with n hn
  apply min_eq_left
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (hN.trans (show (N : ℝ) ≤ n by exact_mod_cast hn)) 2
  rwa [Real.sq_sqrt (kSq_nonneg _)] at h

/-- Dominated removal of the squared momentum cutoff for an absolutely convergent
weighted pairing. -/
theorem model_clip_tendsto {ι : Type*} (P : ι → Mom D) (a : ι → ℂ)
    (ha : Summable fun i => kSq (P i) ^ 2 * ‖a i‖) :
    Tendsto (fun n : ℕ => ∑' i, ((rgB n (P i) ^ 2 : ℝ) : ℂ) * a i) atTop
      (𝓝 (∑' i, ((kSq (P i) ^ 2 : ℝ) : ℂ) * a i)) := by
  apply tendsto_tsum_of_dominated_convergence ha
  · intro i
    exact tendsto_const_nhds.congr' ((eventual_clip (P i)).mono fun n hn => by simp only [hn])
  · exact Eventually.of_forall fun n i => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rgB_nonneg _ _) (rgB_le _ _) 2)
        (norm_nonneg _)

private theorem zero_vee : VeeAssumption (0 : Fn D) := by
  refine ⟨fun _ => rfl, fun _ => by simp, 0, fun _ _ => ?_⟩
  simp

private theorem bounded_split (hD : D ≤ 3) :
    ∃ C ≥ (0 : ℝ), ∀ M : ℝ, 0 ≤ M → ∀ (W : Fn D) (ψ : Wf 1 D),
      IsReal W → MemHs 2 W → MemHsN 3 ψ →
      |rgD 0 0 M W ψ - (∑' q, conj (W q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent ψ q).re| ≤
        C * √(normHsSq 2 W) * normHsSqN 3 ψ := by
  obtain ⟨K, hK, h⟩ := paper_aux_rgD_split (N := 1) hD zero_vee (K := 0) le_rfl
  refine ⟨16 * K, by positivity, fun M hM W ψ hWr hW hψ => ?_⟩
  obtain ⟨h12, h12b⟩ := model_H12_le hψ
  have h2 : MemHsN 2 ψ := (hψ.mul_left 2).of_nonneg_of_le
    (fun p => by positivity) (fun p => by
      rw [← mul_assoc (2 : ℝ)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hx := kSqN_nonneg p
      nlinarith [mul_nonneg hx (sq_nonneg (kSqN p - 1)), sq_nonneg (kSqN p - 1)])
  have hsym : IsSymm false ψ := by
    intro σ p
    have hs : σ = Equiv.refl _ := Subsingleton.elim _ _
    simp [hs]
  have he := h M W ψ false hM hWr hW h2 hsym
  rw [paper_aux_current_eq M _ hWr] at he
  have hX := du_totNormSq_le h12
  have hE := rg_rgEbar_le_H12 M (ne_memHsN_one h2).1 h12
  have hX0 : 0 ≤ totNormSq 2 (fun p => ‖ψ p‖) :=
    tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg _ _) (sq_nonneg _)
  have hE0 := rg_rgEbar_nonneg M ψ
  have hprod : √(totNormSq 2 (fun p => ‖ψ p‖)) * √(rgEbar M ψ) ≤ 3 * normH12Sq ψ := by
    nlinarith [sq_nonneg (√(totNormSq 2 (fun p => ‖ψ p‖)) - √(rgEbar M ψ)),
      Real.sq_sqrt hX0, Real.sq_sqrt hE0, du_normH12Sq_nonneg ψ]
  exact he.trans (calc _ ≤ K * √(normHsSq 2 W) * (16 * normHsSqN 3 ψ) := by
                        gcongr
                        change √(totNormSq 2 _) * _ + _ ≤ _
                        linarith
                      _ = _ := by ring)

/-- The squared cutoffs select precisely the homogeneous H² current pairing after
subtracting the zero-cutoff kinetic rate. The bound is uniform on the H³ domain;
it applies whenever the regularized cubic rate has a finite limit. -/
theorem model_commutator_limit_bound (hD : D ≤ 3) :
    ∃ C ≥ (0 : ℝ), ∀ (W : Fn D) (ψ : Wf 1 D), IsReal W → MemHs 2 W → MemHsN 3 ψ →
      MemHs 2 (divCurrent ψ) → ∀ r : ℝ,
      Tendsto (fun n : ℕ => rgD 0 0 n W ψ - rgD 0 0 0 W ψ) atTop (𝓝 r) →
      |r - (∑' q, ((kSq q ^ 2 : ℝ) : ℂ) * (conj (W q) * divCurrent ψ q)).re| ≤
        C * √(normHsSq 2 W) * normHsSqN 3 ψ := by
  obtain ⟨C, hC, hsplit⟩ := bounded_split hD
  refine ⟨2 * C, by positivity, fun W ψ hWr hW hψ hd r hr => ?_⟩
  let a q := conj (W q) * divCurrent ψ q
  have hpair := (model_weighted_pair (fun q => 1 + kSq q^2) (fun q => by positivity) hW hd).1
  have hn q : ‖a q‖ = ‖W q‖ * ‖divCurrent ψ q‖ := by simp [a]
  have hsa (m : ℝ) (hm : ∀ q, rgB m q ^ 2 ≤ kSq q ^ 2) :
      Summable (fun q => ((rgB m q ^ 2 : ℝ) : ℂ) * a q) :=
    Summable.of_norm_bounded hpair fun q => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hn]
      exact mul_le_mul_of_nonneg_right (by linarith [hm q]) (by positivity)
  have hsa₀ : Summable a := Summable.of_norm_bounded hpair fun q => by
    rw [hn]; exact le_mul_of_one_le_left (by positivity) (by linarith [sq_nonneg (kSq q)])
  have hsa' : Summable fun q => kSq q ^ 2 * ‖a q‖ := hpair.of_nonneg_of_le
    (fun q => by positivity) (fun q => by rw [hn]; gcongr; linarith)
  have hj (m : ℝ) :
      (∑' q, conj (W q) * ((1 + rgB m q ^ 2 : ℝ) : ℂ) * divCurrent ψ q).re =
        (∑' q, a q).re + (∑' q, ((rgB m q ^ 2 : ℝ) : ℂ) * a q).re := by
    rw [← Complex.add_re, ← hsa₀.tsum_add (hsa m (fun q =>
      pow_le_pow_left₀ (rgB_nonneg _ _) (rgB_le _ _) 2))]
    apply congrArg Complex.re
    refine tsum_congr fun q => ?_
    dsimp [a]; push_cast; ring
  have h0 := hsplit 0 le_rfl W ψ hWr hW hψ
  rw [hj] at h0
  simp [rgB, min_eq_right (kSq_nonneg _)] at h0
  have hlim := (hr.sub (Complex.continuous_re.continuousAt.tendsto.comp
    (model_clip_tendsto id a hsa'))).abs
  apply le_of_tendsto' hlim
  intro n
  have hM := hsplit n (Nat.cast_nonneg _) W ψ hWr hW hψ
  rw [hj] at hM
  change |rgD 0 0 n W ψ - rgD 0 0 0 W ψ - (∑' q, ((rgB n q ^ 2 : ℝ) : ℂ) * a q).re| ≤ _
  rw [abs_le] at hM h0 ⊢
  constructor <;> linarith

end DFT.Continuum.Torus.TimeDependent.Density
