/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Dispersion.Hamaker
import QM.Dispersion.London
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Dilute dielectric limit and the integrated London potential

## Main results

* `halfSpaceLondonEnergy_eq` integrates the sheet interaction over both depths.
* `DiluteDielectrics.tendsto_freeEnergyPerArea` identifies the leading quadratic
  term in density with the resulting pairwise half-space energy.
-/

open Real MeasureTheory Set Filter Topology

namespace QM.Dispersion

/-- Pairwise energy per area from integrating the London sheet kernel over both depths. -/
noncomputable def halfSpaceLondonEnergy (C6 ρ₁ ρ₂ D : ℝ) : ℝ :=
  ρ₁ * ρ₂ * ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), sheetEnergyPerArea C6 1 1 (D + u + v)

private lemma integral_shift (f : ℝ → ℝ) (s : ℝ) :
    ∫ x in Ioi (0 : ℝ), f (s + x) = ∫ y in Ioi s, f y := by
  have he : (fun x : ℝ => s + x) ⁻¹' Ioi s = Ioi 0 := by ext; simp
  rw [← he]
  exact (measurePreserving_add_left volume s).setIntegral_preimage_emb
    (measurableEmbedding_addLeft s) f _

private lemma depth_four {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), ((s + x) ^ 4)⁻¹ = (s ^ 3)⁻¹ / 3 := by
  rw [integral_shift (fun y : ℝ => (y ^ 4)⁻¹)]
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hs
  convert h using 1 <;> norm_num

private lemma depth_three {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), ((s + x) ^ 3)⁻¹ = (s ^ 2)⁻¹ / 2 := by
  rw [integral_shift (fun y : ℝ => (y ^ 3)⁻¹)]
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hs
  convert h using 1 <;> norm_num

theorem halfSpaceLondonEnergy_eq (C6 ρ₁ ρ₂ : ℝ) {D : ℝ} (hD : 0 < D) :
    halfSpaceLondonEnergy C6 ρ₁ ρ₂ D = -π * ρ₁ * ρ₂ * C6 / (12 * D ^ 2) := by
  let c := -(π / 2) * C6
  have inner (u : ℝ) (hu : 0 < u) :
      ∫ v in Ioi (0 : ℝ), sheetEnergyPerArea C6 1 1 (D + u + v) =
        (c / 3) * ((D + u) ^ 3)⁻¹ := by
    calc
      _ = ∫ v in Ioi (0 : ℝ), c * ((D + u + v) ^ 4)⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        dsimp only
        rw [sheetEnergyPerArea_eq _ _ _ (by linarith [hv.out])]
        simp [c, div_eq_mul_inv]
      _ = _ := by rw [integral_const_mul, depth_four (add_pos hD hu)]; ring
  unfold halfSpaceLondonEnergy
  have hi : (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), sheetEnergyPerArea C6 1 1 (D + u + v)) =
      ∫ u in Ioi (0 : ℝ), (c / 3) * ((D + u) ^ 3)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hu => inner _ hu)
  rw [hi, integral_const_mul, depth_three hD]
  dsimp [c]
  ring

/-- Nonnegative densities and imaginary-frequency polarizabilities in volume units. -/
structure DiluteDielectrics where
  ρ₁ : ℝ
  ρ₂ : ℝ
  α₁ : ℕ → ℝ
  α₂ : ℕ → ℝ
  density_left : 0 ≤ ρ₁
  density_right : 0 ≤ ρ₂
  polar_left : ∀ n, 0 ≤ α₁ n
  polar_right : ∀ n, 0 ≤ α₂ n

namespace DiluteDielectrics

variable (p : DiluteDielectrics)

private noncomputable def slope (ρ α : ℝ) := 2 * π * ρ * α

/-- Linear dielectric model at density scale `t`. Only its positive branch enters the limit. -/
noncomputable def pair (t : ℝ) : HalfSpacePair where
  left n := 1 + 2 * max t 0 * slope p.ρ₁ (p.α₁ n)
  right n := 1 + 2 * max t 0 * slope p.ρ₂ (p.α₂ n)
  left_ge_one n := by
    have := p.density_left
    have := p.polar_left n
    apply le_add_of_nonneg_right
    dsimp [slope]
    positivity
  right_ge_one n := by
    have := p.density_right
    have := p.polar_right n
    apply le_add_of_nonneg_right
    dsimp [slope]
    positivity

/-- Thermal London pair coefficient, with half weight at zero frequency. -/
noncomputable def thermalC6 (θ : ℝ) : ℝ :=
  6 * θ * ∑' n, HalfSpacePair.weight n * (p.α₁ n * p.α₂ n)

private noncomputable def reduced (t x : ℝ) := x / (1 + t * x)

private lemma reduced_bounds {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ reduced t x ∧ reduced t x ≤ x := by
  have hp := mul_nonneg ht hx
  exact ⟨div_nonneg hx (by linarith), div_le_self hx (by linarith)⟩

private lemma reflection_eq {t : ℝ} (x : ℝ) (ht : 0 ≤ t) :
    HalfSpacePair.reflection (1 + 2 * max t 0 * x) = t * reduced t x := by
  simp only [HalfSpacePair.reflection, max_eq_left ht, reduced]
  rw [show 1 + 2 * t * x + 1 = 2 * (1 + t * x) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma summable_cubes :
    Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3 := by
  exact HalfSpacePair.cube_summable

private noncomputable def factor (a : ℝ) := ∑' k : ℕ, a ^ k / ((k : ℝ) + 1) ^ 3

private lemma trilog_factor (a : ℝ) : Lifshitz.trilog a = a * factor a := by
  simp only [Lifshitz.trilog, factor, ← tsum_mul_left]
  congr 1
  funext k
  rw [pow_succ]
  ring

private lemma factor_bound {a : ℝ} (h : 0 ≤ a) (h' : a ≤ 1) (k : ℕ) :
    ‖a ^ k / ((k : ℝ) + 1) ^ 3‖ ≤ 1 / ((k : ℝ) + 1) ^ 3 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ h h') (by positivity)

private lemma factor_limit : Tendsto factor (𝓝[Set.Icc 0 1] 0) (𝓝 1) := by
  have h := tendsto_tsum_of_dominated_convergence (f := fun (a : ℝ) (k : ℕ) =>
    a ^ k / ((k : ℝ) + 1) ^ 3) (g := fun k => (0 : ℝ) ^ k / ((k : ℝ) + 1) ^ 3)
    summable_cubes (fun k => ((continuous_id.pow k).div_const _).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Icc 0 1)).mono
        fun a ha k => factor_bound ha.1 ha.2 k)
  have hz : (∑' k : ℕ, (0 : ℝ) ^ k / ((k : ℝ) + 1) ^ 3) = 1 := by
    rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
    norm_num
  unfold factor
  simpa only [hz] using h

private lemma factor_norm {a : ℝ} (ha : a ∈ Icc 0 1) :
    ‖factor a‖ ≤ ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 := by
  have hb := factor_bound ha.1 ha.2
  have hs := summable_cubes.of_nonneg_of_le (fun k => norm_nonneg _) hb
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb summable_cubes)

private noncomputable def scaledProduct (t : ℝ) (n : ℕ) :=
  reduced t (slope p.ρ₁ (p.α₁ n)) * reduced t (slope p.ρ₂ (p.α₂ n))

private noncomputable def leadingProduct (n : ℕ) :=
  slope p.ρ₁ (p.α₁ n) * slope p.ρ₂ (p.α₂ n)

private lemma product_bounds {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ p.scaledProduct t n ∧ p.scaledProduct t n ≤ p.leadingProduct n := by
  have hx := p.density_left
  have hy := p.density_right
  have ha := p.polar_left n
  have hb := p.polar_right n
  obtain ⟨hl, hl'⟩ := reduced_bounds ht (show 0 ≤ slope p.ρ₁ (p.α₁ n) by unfold slope; positivity)
  obtain ⟨hr, hr'⟩ := reduced_bounds ht (show 0 ≤ slope p.ρ₂ (p.α₂ n) by unfold slope; positivity)
  exact ⟨mul_nonneg hl hr, mul_le_mul hl' hr' hr (hl.trans hl')⟩

private lemma contrast_eq {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (p.pair t).contrast n = t ^ 2 * p.scaledProduct t n := by
  unfold HalfSpacePair.contrast pair scaledProduct
  simp only [reflection_eq _ ht]
  ring

private lemma product_limit (n : ℕ) :
    Tendsto (fun t => p.scaledProduct t n) (𝓝[>] 0) (𝓝 (p.leadingProduct n)) := by
  have h (x : ℝ) : ContinuousAt (fun t => reduced t x) 0 := by
    unfold reduced
    fun_prop (disch := norm_num)
  simpa [scaledProduct, leadingProduct, reduced, Pi.mul_def] using
    ((h (slope p.ρ₁ (p.α₁ n))).mul (h (slope p.ρ₂ (p.α₂ n)))).continuousWithinAt.tendsto
      (s := Ioi 0)

private lemma contrast_mem (t : ℝ) (n : ℕ) : (p.pair t).contrast n ∈ Icc 0 1 := by
  obtain ⟨hl, hu⟩ := (p.pair t).contrast_bounds n
  exact ⟨hl, hu.le⟩

private noncomputable def scaledTerm (t : ℝ) (n : ℕ) :=
  HalfSpacePair.weight n * p.scaledProduct t n * factor ((p.pair t).contrast n)

private lemma scaledTerm_limit (n : ℕ) :
    Tendsto (fun t => p.scaledTerm t n) (𝓝[>] 0)
      (𝓝 (HalfSpacePair.weight n * p.leadingProduct n)) := by
  have ht : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.pow_def] using (continuous_id.pow 2).continuousAt.continuousWithinAt.tendsto
      (x := (0 : ℝ)) (s := Ioi 0)
  have hc : Tendsto (fun t => (p.pair t).contrast n) (𝓝[>] 0) (𝓝 0) := by
    apply Tendsto.congr' _ (by simpa using ht.mul (p.product_limit n))
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (p.contrast_eq (le_of_lt ht') n).symm
  have hf := factor_limit.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hc, Eventually.of_forall fun t => p.contrast_mem t n⟩)
  simpa [scaledTerm, Function.comp_def] using
    ((p.product_limit n).const_mul (HalfSpacePair.weight n)).mul hf

private lemma leading_eq (n : ℕ) : p.leadingProduct n =
    (4 * π ^ 2 * p.ρ₁ * p.ρ₂) * (p.α₁ n * p.α₂ n) := by
  unfold leadingProduct slope
  ring

private lemma scaledSum_limit (hs : Summable fun n => p.α₁ n * p.α₂ n) :
    Tendsto (fun t => ∑' n, p.scaledTerm t n) (𝓝[>] 0)
      (𝓝 (∑' n, HalfSpacePair.weight n * p.leadingProduct n)) := by
  let Z := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3
  have hl : Summable p.leadingProduct := by
    exact (hs.mul_left (4 * π ^ 2 * p.ρ₁ * p.ρ₂)).congr (fun n => (p.leading_eq n).symm)
  apply tendsto_tsum_of_dominated_convergence (hl.mul_right Z) p.scaledTerm_limit
  filter_upwards [self_mem_nhdsWithin] with t ht n
  have hw := HalfSpacePair.weight_bounds n
  have hb := p.product_bounds (le_of_lt ht) n
  unfold scaledTerm
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.1.le hb.1)]
  exact mul_le_mul ((mul_le_of_le_one_left hb.1 hw.2).trans hb.2)
    (factor_norm (p.contrast_mem t n)) (norm_nonneg _) (hb.1.trans hb.2)

/-- The quadratic density coefficient equals the spatially integrated London interaction. -/
theorem tendsto_freeEnergyPerArea (θ : ℝ) {D : ℝ} (hD : 0 < D)
    (hs : Summable fun n => p.α₁ n * p.α₂ n) :
    Tendsto (fun t => (p.pair t).freeEnergyPerArea θ D / t ^ 2) (𝓝[>] 0)
      (𝓝 (halfSpaceLondonEnergy (p.thermalC6 θ) p.ρ₁ p.ρ₂ D)) := by
  let c := -(3 * θ / 2) / (12 * π * D ^ 2)
  have h := (p.scaledSum_limit hs).const_mul c
  have he (t : ℝ) (ht : 0 < t) (n : ℕ) :
      (p.pair t).coefficientTerm n = t ^ 2 * p.scaledTerm t n := by
    rw [HalfSpacePair.coefficientTerm, trilog_factor]
    unfold scaledTerm
    rw [p.contrast_eq ht.le n]
    ring
  have hl (n : ℕ) : HalfSpacePair.weight n * p.leadingProduct n =
      (4 * π ^ 2 * p.ρ₁ * p.ρ₂) * (HalfSpacePair.weight n * (p.α₁ n * p.α₂ n)) := by
    rw [p.leading_eq]
    ring
  rw [halfSpaceLondonEnergy_eq _ _ _ hD, thermalC6]
  simp only [hl, tsum_mul_left] at h
  convert h.congr' (f₂ := fun t => (p.pair t).freeEnergyPerArea θ D / t ^ 2) ?_ using 2
  · dsimp [c]
    field_simp
    ring
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [HalfSpacePair.freeEnergyPerArea_eq _ hD, HalfSpacePair.hamaker]
    simp only [he t ht, tsum_mul_left]
    dsimp [c]
    field_simp [ne_of_gt (show 0 < t from ht)]

end DiluteDielectrics
end QM.Dispersion
